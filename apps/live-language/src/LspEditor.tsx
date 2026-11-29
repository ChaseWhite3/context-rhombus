import { useEffect, useRef } from 'react';
import { MonacoVscodeApiWrapper } from 'monaco-languageclient/vscodeApiWrapper';
import { useWorkerFactory, Worker as WorkerSpec } from 'monaco-languageclient/workerFactory';
import { EditorApp } from 'monaco-languageclient/editorApp';
import { LanguageClientWrapper, LcWebSocket } from 'monaco-languageclient/lcwrapper';
import * as monaco from 'monaco-editor';
import * as vscode from 'vscode';
import editorWorkerUrl from '@codingame/monaco-vscode-editor-api/esm/vs/editor/editor.worker.js?worker&url';

export type Point = { line: number; character: number };
export type SourceRange = { start: Point; end: Point };
export type SourceLocation = { uri: string; range: SourceRange };
export type Diagnostic = { range: SourceRange; message: string; severity?: number };
export type Document = { id: string; name: string; uri: string; source: string; hash: string };
export type Registration = { id: string; name: string; kind: 'variable' | 'transformer' | 'binding'; phase: number | null; space: string; definition: SourceLocation | null; occurrences: { location: SourceLocation; role: 'definition' | 'reference' }[] };
export type Expansion = { id: string; bindingId: string; name: string; space: string; phase: number; definition: SourceLocation; use: SourceLocation; code: string; truncated: boolean; boundNames: { name: string; location: SourceLocation; phase: number; space: string }[] };
export type ExpansionIndex = { uri: string; version: number; current: boolean; ok: boolean; message?: string; truncated: boolean; bindings: Registration[]; expansions: Expansion[]; literalOrigins: { location: SourceLocation; expansionIds: string[] }[] };
export type CompilerDetails = { state: 'loading' | 'ready' | 'unavailable'; index?: ExpansionIndex; message?: string };
export type Binding = { name: string; version: number; selected: SourceLocation; definition: SourceLocation; references: SourceLocation[]; compiler?: CompilerDetails };
export type SourceLiteral = { kind: 'symbol' | 'keyword'; name: string; spelling: string; quoted: boolean; range: SourceRange };
export type LiteralInspection = { uri: string; version: number; literal: SourceLiteral; occurrences: SourceLiteral[]; compiler?: CompilerDetails };
export type Inspection = { kind: 'binding'; binding: Binding } | { kind: 'literal'; literal: LiteralInspection };
type LiteralIndex = { uri: string; version: number; current: boolean; ok: boolean; literals: SourceLiteral[] };
type AnalysisStatus = { uri: string; version: number; state: string };
type DiagnosticResult = { uri: string; version: number; diagnostics: Diagnostic[] };
export type EditorHandle = { jump(location: SourceLocation): void; text(): string; uri(): string | undefined; restart(): Promise<void> };

let apiReady: Promise<void> | undefined;
function initializeApi(workspaceUri: string) {
  if (!apiReady) {
    const api = new MonacoVscodeApiWrapper({
      $type: 'classic', viewsConfig: { $type: 'EditorService' }, logLevel: 4,
      workspaceConfig: { workspaceProvider: { trusted: true,
        workspace: { folderUri: vscode.Uri.parse(workspaceUri) }, async open() { return false; } } },
      monacoWorkerFactory: () => useWorkerFactory({ workerLoaders: {
        editorWorkerService: () => new WorkerSpec(editorWorkerUrl, { type: 'module' }),
      } }),
      userConfiguration: { json: JSON.stringify({ 'editor.semanticHighlighting.enabled': true,
        'editor.wordBasedSuggestions': 'off', 'editor.minimap.enabled': false }) },
    });
    apiReady = api.start().then(() => {
      monaco.languages.register({ id: 'rhombus', extensions: ['.rhm'] });
      monaco.languages.setLanguageConfiguration('rhombus', { comments: { lineComment: '//', blockComment: ['/*', '*/'] },
        brackets: [['(', ')'], ['[', ']'], ['{', '}']],
        autoClosingPairs: [{ open: '(', close: ')' }, { open: '[', close: ']' }, { open: '{', close: '}' }, { open: '"', close: '"' }],
        wordPattern: /[\p{L}_][\p{L}\p{N}_?!]*/u });
      monaco.languages.setMonarchTokensProvider('rhombus', {
        tokenizer: { root: [[/\/\/.*$/, 'comment'], [/"([^"\\]|\\.)*"/, 'string'],
          [/#lang\b.*/, 'keyword'], [/\b(?:fun|def|val|match|if|else|block|import|export|open|meta|class)\b/, 'keyword'],
          [/\b\d+(?:\.\d+)?\b/, 'number'], [/[+*<>=:|\-]+/, 'operator'], [/[\p{L}_][\p{L}\p{N}_?!]*/u, 'identifier']] },
      });
      monaco.editor.defineTheme('closer', { base: 'vs', inherit: true,
        rules: [{ token: 'comment', foreground: '87917F' }, { token: 'keyword', foreground: '246C60' },
          { token: 'number', foreground: '9B642E' }, { token: 'string', foreground: '8B6554' }],
        colors: { 'editor.background': '#FCFCF8', 'editor.foreground': '#283E34',
          'editorLineNumber.foreground': '#A4ADA1', 'editor.selectionBackground': '#CFE5DA', 'editor.lineHighlightBackground': '#F0F3EC' } });
    });
  }
  return apiReady;
}

function locations(value: unknown): SourceLocation[] {
  if (!value) return [];
  const items = Array.isArray(value) ? value : [value];
  return items.map(item => 'targetUri' in item
    ? { uri: item.targetUri, range: item.targetSelectionRange || item.targetRange } : item);
}
export const locationKey = (loc: SourceLocation) => `${loc.uri}:${loc.range.start.line}:${loc.range.start.character}`;
const asRange = (r: SourceRange) => new monaco.Range(r.start.line + 1, r.start.character + 1, r.end.line + 1, r.end.character + 1);

type Props = {
  document: Document; workspaceUri: string;
  onText(text: string): void;
  onStatus(state: string, version: number): void;
  onDiagnostics(diagnostics: Diagnostic[]): void;
  onInspection(inspection: Inspection | null, message: string): void;
  onReady(handle: EditorHandle): void;
  onSave(): void;
  onError(message: string): void;
};

export default function LspEditor(props: Props) {
  const container = useRef<HTMLDivElement>(null);
  const latest = useRef(props); latest.current = props;
  const open = useRef<((doc: Document) => Promise<void>) | undefined>(undefined);
  useEffect(() => {
    let disposed = false, editorApp: EditorApp | undefined, wrapper: LanguageClientWrapper | undefined;
    let timer: ReturnType<typeof setTimeout>, query = 0;
    let currentAnalysis: AnalysisStatus | undefined;
    let literalIndex: { uri: string; version: number; result: Promise<LiteralIndex> } | undefined;
    let expansionIndex: { uri: string; version: number; result: Promise<ExpansionIndex> } | undefined;
    const published = new Map<string, DiagnosticResult>();
    const subscriptions: { dispose(): void }[] = [];
    let decorations: monaco.editor.IEditorDecorationsCollection | undefined;
    const currentEditor = () => editorApp?.getEditor();
    const isCurrent = (uri: string, version: number) => {
      const model = currentEditor()?.getModel();
      return !disposed && model?.uri.toString() === uri && model.getVersionId() === version;
    };
    const clearBinding = (message: string) => {
      query++; decorations?.clear(); latest.current.onInspection(null, message);
    };
    const inspect = async () => {
      const editor = currentEditor(), model = editor?.getModel(), selection = editor?.getSelection();
      const pos = selection && !selection.isEmpty() ? selection.getStartPosition() : editor?.getPosition();
      const client = wrapper?.getLanguageClient();
      if (!model || !pos || !client || disposed) return;
      const uri = model.uri.toString(), version = model.getVersionId();
      const token = ++query;
      const word = model.getWordAtPosition(pos);
      const analysisReady = () => currentAnalysis?.uri === uri && currentAnalysis.version === version && currentAnalysis.state === 'ready';
      const withCompilerDetails = async (inspection: Inspection) => {
        const publish = (compiler: CompilerDetails) => {
          if (!isCurrent(uri, version) || token !== query) return;
          latest.current.onInspection(inspection.kind === 'binding'
            ? { kind: 'binding', binding: { ...inspection.binding, compiler } }
            : { kind: 'literal', literal: { ...inspection.literal, compiler } }, '');
        };
        if (!analysisReady()) {
          publish({ state: 'unavailable', message: 'Expansion details need successful analysis of this revision.' });
          return;
        }
        publish({ state: 'loading' });
        try {
          if (expansionIndex?.uri !== uri || expansionIndex.version !== version) {
            expansionIndex = { uri, version, result: client.sendRequest<ExpansionIndex>('closer/expansionDetails', { uri, version }) };
          }
          const result = await expansionIndex.result;
          if (!result.current) { expansionIndex = undefined; publish({ state: 'unavailable', message: 'Waiting for current expansion details…' }); return; }
          publish(result.ok ? { state: 'ready', index: result } : { state: 'unavailable', message: result.message || 'Expansion details unavailable.' });
        } catch (error) {
          expansionIndex = undefined;
          publish({ state: 'unavailable', message: error instanceof Error ? error.message : String(error) });
        }
      };
      try {
        if (literalIndex?.uri !== uri || literalIndex.version !== version) {
          literalIndex = { uri, version, result: client.sendRequest<LiteralIndex>('closer/sourceLiterals', { uri, version }) };
        }
        const index = await literalIndex.result;
        if (!isCurrent(uri, version) || token !== query) return;
        if (!index.current) { literalIndex = undefined; clearBinding('Waiting for current source inspection…'); return; }
        const point = { line: pos.lineNumber - 1, character: pos.column - 1 };
        const before = (a: Point, b: Point) => a.line < b.line || (a.line === b.line && a.character < b.character);
        const literal = index.ok && (index.literals.find(l => !before(point, l.range.start) && before(point, l.range.end))
          // Keep an identifier-shaped literal selected when the caret is just
          // after its final letter, as it is after typing or double-clicking.
          || (word?.endColumn === pos.column && index.literals.find(l => l.range.end.line === point.line && l.range.end.character === point.character)));
        if (literal) {
          decorations?.set([{ range: asRange(literal.range), options: { inlineClassName: 'inspected-literal' } }]);
          void withCompilerDetails({ kind: 'literal', literal: { uri, version, literal,
            occurrences: index.literals.filter(l => l.kind === literal.kind && l.name === literal.name) } });
          return;
        }
        if (!word) { clearBinding('Select a name or a symbol literal in the code.'); return; }
        if (!currentAnalysis || currentAnalysis.uri !== uri || currentAnalysis.version !== version || currentAnalysis.state !== 'ready') {
          clearBinding(currentAnalysis?.state === 'error' ? 'Fix the source error to see bindings for this edit.' : 'Waiting for current binding analysis…');
          return;
        }
        const barrier = await client.sendRequest<{ current: boolean }>('closer/currentAnalysis', { uri, version });
        if (!barrier.current || !isCurrent(uri, version) || token !== query) return;
        const params = { textDocument: { uri }, position: { line: pos.lineNumber - 1, character: word.startColumn - 1 } };
        const [defs, refs] = await Promise.all([
          client.sendRequest('textDocument/definition', params),
          client.sendRequest('textDocument/references', { ...params, context: { includeDeclaration: false } }),
        ]);
        if (!isCurrent(uri, version) || token !== query) return;
        const definition = locations(defs)[0];
        if (!definition) { clearBinding(`No definition was reported for “${word.word}”.`); return; }
        const selected = { uri, range: { start: params.position, end: { line: pos.lineNumber - 1, character: word.endColumn - 1 } } };
        const references = [...new Map(locations(refs).filter(r => locationKey(r) !== locationKey(definition)).map(r => [locationKey(r), r])).values()];
        decorations?.set([definition, ...references].filter(r => r.uri === uri).map(r => ({ range: asRange(r.range),
          options: { inlineClassName: locationKey(r) === locationKey(definition) ? 'binding-definition' : 'binding-reference' } })));
        void withCompilerDetails({ kind: 'binding', binding: { name: word.word, version, selected, definition, references } });
      } catch (error) {
        literalIndex = undefined;
        if (isCurrent(uri, version) && token === query) clearBinding(`Inspection unavailable: ${error instanceof Error ? error.message : String(error)}`);
      }
    };
    const scheduleInspect = () => { clearTimeout(timer); timer = setTimeout(inspect, 180); };
    const connect = async () => {
      latest.current.onStatus('connecting', 0);
      currentAnalysis = undefined;
      literalIndex = undefined;
      expansionIndex = undefined;
      published.clear();
      wrapper = new LanguageClientWrapper({ languageId: 'rhombus', logLevel: 4,
        connection: { options: { $family: 'WebSocket', realization: () => new LcWebSocket(),
          webSocketUrl: `${location.protocol === 'https:' ? 'wss' : 'ws'}://${location.host}/lsp`, disposeResources: true,
          stopOptions: { onCall: () => {
            if (!disposed) { latest.current.onStatus('disconnected', 0); clearBinding('Language server disconnected. Use Restart server.'); }
          } },
        } },
        clientOptions: { documentSelector: ['rhombus'],
          workspaceFolder: { uri: vscode.Uri.parse(props.workspaceUri), name: 'context', index: 0 },
          middleware: { handleDiagnostics: (uri, diagnostics, next) => {
            const diagnostic = published.get(uri.toString());
            if (diagnostic && isCurrent(diagnostic.uri, diagnostic.version)) next(uri, diagnostics);
          } },
        },
      });
      await wrapper.start();
      if (disposed) { await wrapper.dispose(); return; }
      const client = wrapper.getLanguageClient()!;
      subscriptions.push(client.onNotification('closer/diagnostics', (result: DiagnosticResult) => {
        published.set(result.uri, result);
        if (isCurrent(result.uri, result.version)) latest.current.onDiagnostics(result.diagnostics);
      }));
      subscriptions.push(client.onNotification('closer/analysisStatus', (status: AnalysisStatus) => {
        if (!isCurrent(status.uri, status.version)) return;
        currentAnalysis = status;
        latest.current.onStatus(status.state, status.version);
        if (status.state === 'ready') scheduleInspect();
        else if (status.state === 'error') {
          clearBinding('Fix the source error to see bindings for this edit.');
          scheduleInspect();
        }
      }));
      subscriptions.push(client.onNotification('closer/serverError', ({ message }: { message: string }) => latest.current.onError(message)));
    };
    const setup = async () => {
      await initializeApi(props.workspaceUri);
      if (disposed || !container.current) return;
      await connect();
      if (disposed) return;
      const doc = latest.current.document;
      editorApp = new EditorApp({ id: 'closer-rhombus', codeResources: { modified: { uri: doc.uri, text: doc.source, enforceLanguageId: 'rhombus' } },
        editorOptions: { theme: 'closer', fontSize: 14, fontFamily: "'IBM Plex Mono', monospace", lineHeight: 25,
          minimap: { enabled: false }, padding: { top: 20, bottom: 20 }, scrollBeyondLastLine: false,
          automaticLayout: true, wordWrap: 'on', glyphMargin: false, lineNumbersMinChars: 3,
          occurrencesHighlight: 'off', selectionHighlight: false,
          ariaLabel: 'Rhombus source editor', tabSize: 2, insertSpaces: true, lightbulb: { enabled: monaco.editor.ShowLightbulbIconMode.Off },
        } });
      await editorApp.start(container.current!);
      if (disposed) { await editorApp.dispose(); return; }
      const editor = currentEditor()!;
      decorations = editor.createDecorationsCollection();
      subscriptions.push(editor.onDidChangeCursorPosition(() => { clearBinding('Inspecting this source…'); scheduleInspect(); }));
      subscriptions.push(editor.onDidChangeModelContent(() => {
        const model = editor.getModel()!;
        if (model.uri.toString() !== latest.current.document.uri) return;
        currentAnalysis = undefined;
        literalIndex = undefined;
        expansionIndex = undefined;
        wrapper?.getLanguageClient()?.diagnostics?.delete(vscode.Uri.parse(model.uri.toString()));
        clearBinding('Waiting for analysis of this edit…');
        latest.current.onDiagnostics([]);
        latest.current.onStatus('analyzing', model.getVersionId());
        latest.current.onText(model.getValue());
      }));
      editor.addCommand(monaco.KeyMod.CtrlCmd | monaco.KeyCode.KeyS, () => latest.current.onSave());
      open.current = async next => {
        currentAnalysis = undefined;
        clearBinding('Analyzing this file…'); latest.current.onDiagnostics([]); latest.current.onStatus('analyzing', 0);
        await editorApp!.updateCodeResources({ modified: { uri: next.uri, text: next.source, enforceLanguageId: 'rhombus' } });
        if (next.name === 'bindings.rhm') editor.setPosition({ lineNumber: 9, column: 5 });
        else editor.setPosition({ lineNumber: 1, column: 1 });
      };
      latest.current.onReady({
        text: () => editor.getValue(),
        uri: () => editor.getModel()?.uri.toString(),
        jump: location => {
          if (editor.getModel()?.uri.toString() !== location.uri) return;
          editor.setSelection(asRange(location.range)); editor.revealRangeInCenterIfOutsideViewport(asRange(location.range)); editor.focus(); scheduleInspect();
        },
        restart: async () => {
          clearBinding('Restarting the language server…');
          await wrapper?.dispose(); await connect();
          // The client synchronizes models opened before its initialization.
        },
      });
      if (doc.name === 'bindings.rhm') editor.setPosition({ lineNumber: 9, column: 5 });
      if (doc.uri !== latest.current.document.uri) await open.current(latest.current.document);
    };
    setup().catch(error => { if (!disposed) latest.current.onError(error.message || String(error)); });
    return () => {
      disposed = true; clearTimeout(timer); query++; open.current = undefined;
      subscriptions.forEach(s => s.dispose());
      void editorApp?.dispose(); void wrapper?.dispose().catch(() => {});
    };
  }, [props.workspaceUri]);
  useEffect(() => { void open.current?.(props.document).catch(error => latest.current.onError(error.message)); }, [props.document]);
  return <div className="monaco-host" ref={container} />;
}
