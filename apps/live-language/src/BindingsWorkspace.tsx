import { memo, useEffect, useMemo, useRef, useState } from 'react';
import { Background, Controls, Handle, Position, ReactFlow, useReactFlow, useStore, useNodesInitialized, type Node, type NodeProps, type Edge } from '@xyflow/react';
import LspEditor, { locationKey, type Binding, type Diagnostic, type Document, type EditorHandle, type Inspection, type LiteralInspection, type SourceLocation } from './LspEditor';
import { BindingDetails, LiteralOrigins } from './CompilerDetails';

type Entry = Pick<Document, 'id' | 'name' | 'uri'>;
type BindingNode = Node<{ label: string; kind: string; location: SourceLocation; selected: boolean; jump(location: SourceLocation): void }, 'binding'>;
const filename = (uri: string) => decodeURIComponent(uri.split('/').at(-1) || uri);
const lineLabel = (loc: SourceLocation) => `${filename(loc.uri)}:${loc.range.start.line + 1}:${loc.range.start.character + 1}`;

const SourceNode = memo(function SourceNode({ data }: NodeProps<BindingNode>) {
  return <button className={`binding-node ${data.kind} ${data.selected ? 'chosen' : ''}`} onClick={() => data.jump(data.location)}
    aria-label={`${data.kind} ${data.label} at ${lineLabel(data.location)}`}>
    <Handle type="target" position={Position.Top} isConnectable={false} />
    <span className="binding-kind">{data.kind === 'definition' ? 'BINDS THE NAME' : data.selected ? 'SELECTED USE' : 'REFERENCE'}</span>
    <strong>{data.label}</strong><small>{lineLabel(data.location)}</small>
    <Handle type="source" position={Position.Bottom} isConnectable={false} />
  </button>;
});
const nodeTypes = { binding: SourceNode };

function FitBindingGraph() {
  const { fitView } = useReactFlow();
  const initialized = useNodesInitialized();
  const size = useStore(state => `${state.width}:${state.height}`);
  useEffect(() => {
    if (!initialized) return;
    const timer = setTimeout(() => void fitView({ padding: .2, maxZoom: 1, duration: 0 }), 50);
    return () => clearTimeout(timer);
  }, [size, fitView, initialized]);
  return null;
}

function BindingGraph({ binding, jump }: { binding: Binding; jump(location: SourceLocation): void }) {
  const graph = useMemo(() => {
    const references = binding.references.slice(0, 30);
    const count = references.length;
    const nodes: BindingNode[] = [{ id: 'definition', type: 'binding', position: { x: 0, y: 0 },
      data: { label: binding.name, kind: 'definition', location: binding.definition,
        selected: locationKey(binding.definition) === locationKey(binding.selected), jump } }];
    const edges: Edge[] = [];
    references.forEach((reference, index) => {
      const id = locationKey(reference);
      nodes.push({ id, type: 'binding', position: { x: (index % 3 - (Math.min(count, 3) - 1) / 2) * 232, y: 160 + Math.floor(index / 3) * 150 },
        data: { label: binding.name, kind: 'reference', location: reference, selected: id === locationKey(binding.selected), jump } });
      edges.push({ id: `wire-${id}`, source: 'definition', target: id, type: 'smoothstep', label: 'refers to',
        style: { stroke: '#4f9781', strokeWidth: 1.5 }, labelStyle: { fontSize: 10, fill: '#637c6b' }, labelBgStyle: { fill: '#f8faf5' } });
    });
    return { nodes, edges };
  }, [binding, jump]);
  return <ReactFlow key={`${locationKey(binding.definition)}:${binding.references.length}`} nodes={graph.nodes} edges={graph.edges} nodeTypes={nodeTypes}
    minZoom={.15} maxZoom={1.7}
    nodesConnectable={false} nodesDraggable={false} elementsSelectable={false} zoomOnDoubleClick={false}
    aria-label={`Binding diagram for ${binding.name}`}>
    <FitBindingGraph /><Background color="#d7e1d5" gap={22} size={1} /><Controls showInteractive={false} position="bottom-right" />
  </ReactFlow>;
}

async function api(url: string, init?: RequestInit) {
  const response = await fetch(url, init);
  const result = await response.json();
  if (!response.ok) throw new Error(result.message || 'Unable to access this file.');
  return result;
}
const draftKey = (uri: string) => `closer-draft:${uri}`;

function LiteralDetails({ inspection, jump }: { inspection: LiteralInspection; jump(location: SourceLocation): void }) {
  const { literal, uri, occurrences } = inspection;
  const type = literal.kind === 'symbol' ? 'Symbol' : 'Keyword';
  const selected = { uri, range: literal.range };
  const otherOccurrences = occurrences.filter(l => locationKey({ uri, range: l.range }) !== locationKey(selected));
  return <div className="literal-details" aria-label={`${type} literal inspection`}>
    <div className="literal-value-card">
      <div className="literal-card-label"><span>{type.toUpperCase()} LITERAL</span><span className="syntax-only">Syntax only</span></div>
      <code className="literal-spelling">{literal.spelling}</code>
      <dl><div><dt>Type</dt><dd>{type}</dd></div><div><dt>Name</dt><dd><code>{literal.name}</code></dd></div></dl>
      <p>In standard Rhombus, an expression with this form produces a {type.toLowerCase()} value. A binding pattern with this form matches that value.</p>
    </div>
    {literal.quoted && <div className="literal-context"><strong>Inside quoted syntax</strong><p>This literal form appears inside a syntax quotation. Whether the code produces or matches a value depends on how that syntax is used.</p></div>}
    <div className="literal-binding-note"><span className="literal-note-icon" aria-hidden="true">#′</span><div><strong>No lexical binding to follow</strong><p>The name <code>{literal.name}</code> identifies this {type.toLowerCase()}. It does not look up a variable with that name.</p></div></div>
    <div className="literal-source"><span className="section-kicker">SOURCE LOCATION</span><button onClick={() => jump(selected)}><code>{lineLabel(selected)}</code><span aria-hidden="true">↗</span></button><p>This location belongs to the source syntax. It is not origin information stored in the runtime value.</p></div>
    <LiteralOrigins inspection={inspection} jump={jump} />
    <div className="literal-flow"><span className="section-kicker">VALUE FLOW</span><strong>Runtime tracing unavailable</strong><p>Expansion connections are available above when the compiler retains them. Observing which values reach an interpreter or a matching branch needs an execution trace.</p></div>
    {otherOccurrences.length > 0 && <details className="literal-occurrences"><summary>{otherOccurrences.length} other literal occurrence{otherOccurrences.length === 1 ? '' : 's'} in this file</summary>
      <p>These forms share a name. This list does not establish execution flow between them.</p>
      {otherOccurrences.slice(0, 30).map(l => <button key={locationKey({ uri, range: l.range })} onClick={() => jump({ uri, range: l.range })}><code>{lineLabel({ uri, range: l.range })}</code><span>{l.quoted ? 'quoted syntax' : 'source literal'}</span></button>)}
      {otherOccurrences.length > 30 && <p>Showing the first 30 locations.</p>}
    </details>}
  </div>;
}

export default function BindingsWorkspace() {
  const [entries, setEntries] = useState<Entry[]>([]);
  const [workspaceUri, setWorkspaceUri] = useState('');
  const [document, setDocument] = useState<Document | null>(null);
  const [disk, setDisk] = useState<Document | null>(null);
  const [text, setText] = useState('');
  const [status, setStatus] = useState('connecting');
  const [version, setVersion] = useState(0);
  const [diagnostics, setDiagnostics] = useState<Diagnostic[]>([]);
  const [inspection, setInspection] = useState<Inspection | null>(null);
  const binding = inspection?.kind === 'binding' ? inspection.binding : null;
  const literal = inspection?.kind === 'literal' ? inspection.literal : null;
  const [bindingMessage, setBindingMessage] = useState('Select a name in the code to follow its binding.');
  const [notice, setNotice] = useState('');
  const [error, setError] = useState('');
  const [saving, setSaving] = useState(false);
  const handle = useRef<EditorHandle | null>(null);
  const loadSequence = useRef(0);
  const pendingJump = useRef<SourceLocation | null>(null);
  const diskRef = useRef(disk); diskRef.current = disk;
  const dirty = !!disk && text !== disk.source;

  const load = async (id: string, discardDraft = false) => {
    const sequence = ++loadSequence.current;
    setError(''); setNotice(''); setInspection(null); setDiagnostics([]);
    try {
      const next: Document = await api(`/api/document?id=${encodeURIComponent(id)}`);
      if (sequence !== loadSequence.current) return;
      let source = next.source;
      if (discardDraft) localStorage.removeItem(draftKey(next.uri));
      else {
        const cached = localStorage.getItem(draftKey(next.uri));
        if (cached) {
          const draft = JSON.parse(cached);
          if (typeof draft.text === 'string') {
            source = draft.text;
            if (draft.hash !== next.hash && source !== next.source) {
              setError('A local draft and the file on disk both changed. Copy your draft before reloading; saving is blocked.');
              next.hash = draft.hash;
            }
          }
        }
      }
      setDisk(next); setText(source); setStatus('analyzing');
      setDocument({ ...next, source });
      setBindingMessage('Analyzing this file…');
    } catch (e) { setError(e instanceof Error ? e.message : String(e)); }
  };
  useEffect(() => {
    let active = true;
    api('/api/documents').then(result => {
      if (!active) return;
      setEntries(result.documents); setWorkspaceUri(result.workspaceUri);
      void load(result.documents[0].id);
    }).catch(e => setError(e.message));
    return () => { active = false; };
  }, []);
  const save = async () => {
    const current = diskRef.current;
    if (!current || !handle.current) return;
    if (handle.current.uri() !== current.uri) { setNotice('The selected file is still opening. Try saving again in a moment.'); return; }
    const content = handle.current.text();
    setSaving(true); setError('');
    try {
      const updated = await api('/api/document', { method: 'PUT', headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify({ id: current.id, source: content, hash: current.hash }) });
      if (diskRef.current?.id === current.id) {
        setDisk(updated); setNotice('Saved to disk.');
        // A keystroke during the save must remain an unsaved draft.
        const latestText = handle.current.text();
        if (latestText === content) localStorage.removeItem(draftKey(current.uri));
        else localStorage.setItem(draftKey(current.uri), JSON.stringify({ text: latestText, hash: updated.hash }));
      }
    } catch (e) { setError(e instanceof Error ? e.message : String(e)); }
    finally { setSaving(false); }
  };
  const jump = (location: SourceLocation) => {
    if (location.uri === document?.uri) handle.current?.jump(location);
    else {
      const entry = entries.find(e => e.uri === location.uri);
      if (entry) { pendingJump.current = location; void load(entry.id); }
      else setNotice(`Definition in an installed library: ${decodeURIComponent(location.uri.replace('file://', ''))}:${location.range.start.line + 1}`);
    }
  };
  const statusText = status === 'ready' ? 'Analysis current' : status === 'error' ? 'Source error' : status === 'disconnected' ? 'Disconnected' : status === 'connecting' ? 'Connecting' : 'Analyzing';

  return <div className="bindings-workspace">
    <div className="workspace-intro"><div><div className="section-kicker">FOLLOW A NAME</div><h1>One spelling. Different meanings.</h1>
      <p>Select a name to follow its binding, or a literal such as <code>#'add</code> to inspect its meaning.</p></div>
      <div className={`live-status ${status === 'error' || status === 'disconnected' ? 'warning' : ''}`} role="status"><span className={status === 'analyzing' ? 'pulse' : ''} />{statusText}</div></div>
    <div className="workspace-grid">
      <section className="code-workspace" aria-label="Rhombus file editor">
        <div className="file-toolbar"><select aria-label="Rhombus file" value={document?.id || ''} onChange={e => void load(e.target.value)}>
          {entries.map(entry => <option value={entry.id} key={entry.id}>{entry.name}{entry.id.includes('/examples/') ? ' · example' : ''}</option>)}</select>
          <span className="draft-status">{dirty ? 'Unsaved draft' : 'Saved'}</span>
          <button disabled={!dirty || saving} onClick={() => void save()}>{saving ? 'Saving…' : 'Save file'}</button>
        </div>
        <div className="file-path">{document?.id || 'Loading workspace…'}</div>
        {document && workspaceUri ? <LspEditor document={document} workspaceUri={workspaceUri}
          onText={value => {
            setText(value); setNotice('');
            const current = diskRef.current;
            if (current) localStorage.setItem(draftKey(current.uri), JSON.stringify({ text: value, hash: current.hash }));
          }}
          onStatus={(state, revision) => {
            setStatus(state); setVersion(revision);
            if (state === 'ready' && pendingJump.current) { handle.current?.jump(pendingJump.current); pendingJump.current = null; }
          }}
          onDiagnostics={setDiagnostics} onInspection={(value, message) => { setInspection(value); setBindingMessage(message); }}
          onReady={value => { handle.current = value; }} onSave={() => void save()} onError={message => { setError(message); setStatus('disconnected'); }} />
          : <div className="monaco-host loading-editor">Opening the editor…</div>}
        <div className="file-footer"><span>Rhombus · {version ? `revision ${version}` : 'starting'} · ⌘S to save</span>
          <button onClick={() => { if (document) void load(document.id, true); }}>Reload from disk</button></div>
      </section>
      <section className="binding-inspector" aria-label="Source inspector">
        <div className="binding-heading"><div className="section-kicker">{literal ? 'LITERAL MEANING' : 'LEXICAL CONNECTIONS'}</div><h2>{literal ? <>{literal.literal.kind === 'symbol' ? 'Symbol' : 'Keyword'} literal: <code>{literal.literal.name}</code></> : binding ? <><code>{binding.name}</code> belongs here.</> : 'What does this source mean?'}</h2>
          <p>{literal ? `Read from source · revision ${literal.version}` : binding ? `${binding.references.length} reference${binding.references.length === 1 ? '' : 's'} reported · revision ${binding.version}` : 'Select a name or literal to inspect it.'}</p></div>
        {literal ? <LiteralDetails inspection={literal} jump={jump} /> : <>{binding && <BindingDetails binding={binding} jump={jump} />}<div className="binding-graph">{binding ? <BindingGraph binding={binding} jump={jump} />
          : <div className="binding-empty"><span className="empty-wire">○<i />◎</span><p>{bindingMessage}</p></div>}</div>
        {binding && <div className="binding-locations"><button onClick={() => jump(binding.definition)}><span>Definition</span><code>{lineLabel(binding.definition)}</code><span>↗</span></button>
          {binding.references.slice(0, 30).map(loc => <button key={locationKey(loc)} onClick={() => jump(loc)}><span>Reference</span><code>{lineLabel(loc)}</code><span>↗</span></button>)}
          {binding.references.length > 30 && <p>Showing the first 30 references.</p>}</div>}
        <p className="binding-explainer">These wires connect source uses to definitions. Expression and binding macros can give the same spelling different meanings; the enclosing form selects the space.</p></>}
      </section>
    </div>
    <section className="problems-panel" aria-label="Diagnostics">
      <div className="problems-header"><strong>Diagnostics <span>{diagnostics.length}</span></strong><button onClick={() => { setError(''); void handle.current?.restart().catch(e => setError(e.message)); }}>Restart server</button></div>
      {error && <p className="workspace-error" role="alert">{error}</p>}
      {notice && <p className="workspace-notice" role="status">{notice}</p>}
      {diagnostics.map((d, index) => <button className={`diagnostic-row ${d.severity === 1 ? 'error' : 'hint'}`} key={index} onClick={() => document && jump({ uri: document.uri, range: d.range })}>
        <span>{d.severity === 1 ? 'Error' : d.severity === 2 ? 'Warning' : 'Note'}</span><code>{d.range.start.line + 1}:{d.range.start.character + 1}</code><span>{d.message}</span></button>)}
      {!diagnostics.length && !error && <p>{status === 'ready' ? 'No source errors reported for this revision.' : status === 'error' ? 'Analysis did not complete.' : 'Waiting for current diagnostics…'}</p>}
    </section>
    <footer className="workspace-footer"><span>Local analysis · racket-langserver + Racket expander</span><span>Bindings and expansion origins here. Execution playback in Arithmetic lab.</span></footer>
  </div>;
}
