"use strict";

const {besideSource} = require("./panel-column.cjs");

const {execFile} = require("node:child_process");
const {randomUUID} = require("node:crypto");
const {readFile} = require("node:fs/promises");
const path = require("node:path");
const {isRacketFile} = require("./rkt-stepper-host.cjs");

const command = "reflex.openProofTree";
const hasJudgmentForm = text => /define-(?:extended-)?judgment-form/.test(text);

function runJudgment(engine, action, file, judgment, signal) {
  return new Promise((resolve, reject) => {
    const child = execFile("racket", [engine, action, file], {
      cwd: path.dirname(file), signal, timeout: 20000, killSignal: "SIGKILL",
      windowsHide: true, maxBuffer: 8 * 1024 * 1024
    }, (error, stdout, stderr) => {
      if (error) {
        let detail = stderr.trim() || error.message;
        if (error.code === "ENOENT") detail = "VS Code could not find racket on PATH.";
        else if (error.killed && !signal.aborted)
          detail = "Racket did not finish within 20 seconds. The search for a derivation may not terminate for this judgment.";
        reject(new Error(detail));
      } else {
        try { resolve(JSON.parse(stdout)); } catch (error) { reject(error); }
      }
    });
    child.stdin.on("error", () => {}); // The callback reports an early exit, including a missing Racket.
    child.stdin.end(judgment || "");
  });
}

function registerJudgmentExplorer(context, vscode = require("vscode"), query = runJudgment) {
  const {workspace, window} = vscode;
  const engine = path.join(context.extensionUri.fsPath, "racket", "judgment.rkt");
  const media = vscode.Uri.joinPath(context.extensionUri, "media");
  const cache = new Map();
  const lensesChanged = new vscode.EventEmitter();
  let panel, session, opening = 0, ruleDecoration;

  // Discovery reads syntax only. Building a proof is what runs the model.
  function discover(document) {
    if (!workspace.isTrusted || !isRacketFile(document?.uri) || document.isDirty) return Promise.resolve({forms: []});
    const previous = cache.get(document);
    if (previous?.version === document.version) return previous.promise;
    previous?.controller.abort();
    const entry = {version: document.version, controller: new AbortController()};
    cache.set(document, entry);
    entry.promise = query(engine, "list", document.uri.fsPath, undefined, entry.controller.signal)
      .catch(error => {
        if (cache.get(document) === entry) cache.delete(document);
        throw error;
      });
    return entry.promise;
  }

  const send = message => panel?.webview.postMessage(message);
  function decorate(current) {
    if (!ruleDecoration) return;
    for (const editor of window.visibleTextEditors)
      editor.setDecorations(ruleDecoration, current && editor.document === current.document && current.selected ? [current.selected] : []);
  }
  function clear(current) {
    current.controller?.abort();
    current.controller = undefined;
    current.output = undefined;
    current.ranges = new Map();
    current.selected = undefined;
    decorate(current);
  }
  function catalogMessage(current, catalog, extra) {
    const auto = Boolean(workspace.getWorkspaceFolder?.(current.document.uri)) &&
      workspace.getConfiguration("reflex", current.document.uri).get("autoBuild", true);
    return {type: "catalog", forms: catalog.forms, file: path.basename(current.document.uri.fsPath),
      sourceId: current.sourceId, autoBuild: auto, ...extra};
  }

  async function derive(current, message) {
    const {judgment, requestId} = message;
    if (typeof judgment !== "string") return;
    clear(current);
    const {document} = current;
    const fail = text => send({type: "error", requestId, message: text});
    if (!workspace.isTrusted) return fail("Trust this workspace to run its Redex model.");
    if (document.isDirty) return fail("Save the file, then build the proof again.");
    const controller = new AbortController();
    current.controller = controller;
    const live = () => session === current && current.controller === controller;
    send({type: "building", requestId});
    try {
      if (document.version !== current.version) {
        // The saved source moved on. Reload its judgment forms before running it.
        const catalog = await discover(document);
        if (!live()) return;
        current.version = document.version;
        current.catalog = catalogMessage(current, catalog, {keepInput: true});
        await send(current.catalog);
      }
      const version = document.version;
      const result = await query(engine, "derive", document.uri.fsPath, judgment, controller.signal);
      if (!live()) return;
      if (document.version !== version || document.isDirty) return fail("The source changed while building. Save it and build the proof again.");
      const ranges = new Map();
      const index = (node, id) => {
        if (node.range) {
          const {start, end} = node.range;
          ranges.set(id, new vscode.Range(start.line, start.character, end.line, end.character));
        }
        const {range, ...rest} = node;
        return {...rest, id, hasSource: Boolean(range), line: range ? range.start.line + 1 : undefined,
          premises: node.premises.map((premise, i) => index(premise, id + "." + i))};
      };
      const derivations = result.derivations.map((root, i) => index(root, String(i)));
      current.ranges = ranges;
      current.output = {type: "result", requestId, revision: randomUUID(), judgment: result.judgment,
        count: result.count, terminals: result.terminals, derivations};
      return send(current.output);
    } catch (error) {
      if (live()) return fail(error.message);
    } finally {
      if (current.controller === controller) current.controller = undefined;
    }
  }

  async function reveal(current, message) {
    const range = current.output?.revision === message.revision && current.ranges.get(message.id);
    if (!range) return;
    const {document} = current;
    if (document.version !== current.version || document.isDirty)
      return send({type: "stale", message: "The source changed. Save it and build the proof again to follow its rules."});
    const visible = window.visibleTextEditors.filter(editor => editor.document === document);
    const editor = visible.find(editor => editor.viewColumn === current.column) || visible[0] ||
      await window.showTextDocument(document, {viewColumn: current.column, preserveFocus: true, preview: false});
    if (session !== current || current.output?.revision !== message.revision) return;
    current.selected = range;
    decorate(current);
    editor.revealRange(range, vscode.TextEditorRevealType.InCenterIfOutsideViewport);
  }

  async function handle(current, message) {
    if (message?.type === "ready") {
      current.ready = true;
      await send(current.catalog);
      if (session === current && current.output) await send(current.output);
      return;
    }
    if (message?.sourceId !== current.sourceId) return;
    if (message.type === "derive") return derive(current, message);
    if (message.type === "rule") return reveal(current, message);
  }

  function release() {
    if (!session) return;
    clear(session);
    session = undefined;
  }

  async function open(editor = window.activeTextEditor, prefill) {
    const request = ++opening;
    const document = editor?.document;
    if (!workspace.isTrusted) return window.showWarningMessage("Trust this workspace to build proofs from its Redex model.");
    if (!isRacketFile(document?.uri)) return window.showInformationMessage("Open a Racket file with a define-judgment-form definition.");
    if (document.isDirty) {
      const action = await window.showWarningMessage("Save this Racket file to explore its judgment forms.", "Save and Explore");
      if (request !== opening || action !== "Save and Explore" || !await document.save()) return;
    }
    const version = document.version;
    try {
      const [catalog, template] = await Promise.all([
        discover(document), panel ? undefined : readFile(path.join(media.fsPath, "judgment.html"), "utf8")
      ]);
      if (request !== opening || version !== document.version || document.isDirty || !workspace.isTrusted) return;
      if (!catalog.forms.length) return window.showInformationMessage("No define-judgment-form definition was found in this file.");
      release();
      const file = path.basename(document.uri.fsPath);
      const current = {document, column: editor.viewColumn || vscode.ViewColumn.One, version, sourceId: randomUUID(), ranges: new Map()};
      current.catalog = catalogMessage(current, catalog, {prefill});
      session = current;
      if (panel) {
        panel.title = "Reflex Proof Tree · " + file;
        panel.reveal(panel.viewColumn);
        current.ready = true;
        return send(current.catalog);
      }
      if (!ruleDecoration) {
        ruleDecoration = window.createTextEditorDecorationType({
          borderStyle: "solid", borderWidth: "2px", borderColor: new vscode.ThemeColor("focusBorder"),
          backgroundColor: new vscode.ThemeColor("editor.findMatchHighlightBackground")
        });
        context.subscriptions.push(ruleDecoration);
      }
      const view = window.createWebviewPanel("reflexJudgment", "Reflex Proof Tree · " + file, besideSource(vscode, current.column), {
        enableScripts: true, localResourceRoots: [media], retainContextWhenHidden: true
      });
      panel = view;
      view.onDidDispose(() => { if (panel === view) { opening++; release(); panel = undefined; } });
      view.webview.onDidReceiveMessage(message => {
        if (view === panel && session) return handle(session, message).catch(error => window.showErrorMessage("Reflex · " + error.message));
      });
      const uri = name => view.webview.asWebviewUri(vscode.Uri.joinPath(media, name)).toString();
      view.webview.html = template.replaceAll("{{nonce}}", randomUUID()).replace("{{source}}", view.webview.cspSource)
        .replace("{{mathStyle}}", uri("math.css")).replace("{{mathScript}}", uri("math.js"))
        .replace("{{style}}", uri("judgment.css")).replace("{{script}}", uri("judgment.js"));
    } catch (error) {
      if (request === opening) return window.showErrorMessage("Reflex · " + error.message);
    }
  }

  async function openCommand(uri, form) {
    if (!uri) return open(window.activeTextEditor);
    if (!isRacketFile(uri)) return;
    const document = await workspace.openTextDocument(uri);
    const editor = window.visibleTextEditors.find(entry => entry.document === document) || {document};
    return open(editor, form ? {form} : undefined);
  }

  context.subscriptions.push(
    vscode.languages.registerCodeLensProvider({scheme: "file", pattern: "**/*.rkt"}, {
      onDidChangeCodeLenses: lensesChanged.event,
      async provideCodeLenses(document, token) {
        if (!workspace.isTrusted || document.isDirty || !hasJudgmentForm(document.getText())) return [];
        const version = document.version;
        const catalog = await discover(document).catch(() => undefined);
        if (token.isCancellationRequested || document.version !== version || document.isDirty) return [];
        return (catalog?.forms || []).filter(form => form.supported !== false).map(form => {
          const {line, character} = form.range.start;
          return new vscode.CodeLens(new vscode.Range(line, character, line, character), {
            title: "$(list-tree) Build Proof Tree · " + form.name, tooltip: "Build a derivation of a " + form.name + " judgment beside the source",
            command, arguments: [document.uri, form.name]
          });
        });
      }
    }),
    vscode.commands.registerCommand(command, (uri, form) => openCommand(uri, form).catch(error => window.showErrorMessage("Reflex · " + error.message))),
    workspace.onDidGrantWorkspaceTrust?.(() => lensesChanged.fire()) || {dispose() {}},
    workspace.onDidSaveTextDocument(document => { if (isRacketFile(document.uri)) lensesChanged.fire(); }),
    workspace.onDidChangeTextDocument(({document, contentChanges}) => {
      if (!contentChanges.length || session?.document !== document) return;
      clear(session);
      send({type: "stale", message: "The source changed. Save it and build the proof again."});
    }),
    workspace.onDidCloseTextDocument(document => {
      cache.get(document)?.controller.abort();
      cache.delete(document);
    }),
    window.onDidChangeVisibleTextEditors(() => { if (session) decorate(session); }),
    {dispose() {
      opening++;
      panel?.dispose();
      for (const entry of cache.values()) entry.controller.abort();
      cache.clear();
    }}
  );
  return {discover, open, hasJudgmentForm};
}
module.exports = {registerJudgmentExplorer, runJudgment};
