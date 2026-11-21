"use strict";

const {besideSource} = require("./panel-column.cjs");

const {readFile} = require("node:fs/promises");
const {randomUUID} = require("node:crypto");
const path = require("node:path");
const execFile = require("node:util").promisify(require("node:child_process").execFile);

const command = "reflex.openStepperCall";
const grammarDefinitionCommand = "reflex.openGrammarDefinition";
const hasGrammarDeclaration = text => /define-(?:(?:extended|union)-)?language/.test(text);
const isRacketFile = uri => uri?.scheme === "file" && path.extname(uri.fsPath) === ".rkt";
const normalized = text => text.replace(/^\uFEFF/, "").replace(/\r\n?/g, "\n");

async function runHelper(engine, action, file, position, signal) {
  const args = [engine, action, file];
  if (position) args.push(String(position.line), String(position.character));
  try {
    const {stdout} = await execFile("racket", args, {
      cwd: path.dirname(file), signal, timeout: 20000, killSignal: "SIGKILL", windowsHide: true, maxBuffer: 8 * 1024 * 1024
    });
    return JSON.parse(stdout);
  } catch (error) {
    if (error.code === "ENOENT") throw new Error("VS Code could not find racket on PATH.");
    if (error.killed && !signal.aborted) throw new Error("Racket did not finish within 20 seconds.");
    throw new Error(error.stderr?.trim() || error.message);
  }
}

function registerRacketStepper(context, vscode = require("vscode"), query = runHelper, grammar) {
  const rangeOf = ({start, end}) => new vscode.Range(start.line, start.character, end.line, end.character);
  const engine = path.join(context.extensionUri.fsPath, "racket", "stepper-call.rkt");
  const media = vscode.Uri.joinPath(context.extensionUri, "media");
  // Each saved document owns one discovery and one graph per selected call.
  // The panel has its own navigation state, so a background build never moves it.
  const documents = new Map();
  const lensesChanged = new vscode.EventEmitter();
  const invalidated = new vscode.EventEmitter();
  let panel, run, display, commandRequest, revealSequence = 0;

  function forget(document) {
    const entry = documents.get(document);
    if (!entry) return;
    documents.delete(document);
    entry.controller.abort();
    entry.watcher?.dispose();
    for (const job of entry.jobs.values()) job.controller.abort();
    if (run?.entry === entry) {
      run = undefined;
      show({type: "error", message: "The source file changed. Save it and explore its stepper call again."});
    }
    invalidated.fire(document);
  }

  function scan(document) {
    const cached = documents.get(document);
    if (cached?.version === document.version) return cached;
    forget(document);
    const controller = new AbortController();
    const entry = {document, controller, version: document.version, jobs: new Map()};
    documents.set(document, entry);
    entry.calls = query(engine, "list", document.uri.fsPath, undefined, controller.signal)
      .then(result => result.calls)
      .catch(error => {
        if (documents.get(document) === entry) documents.delete(document);
        throw error;
      });
    return entry;
  }

  function watch(entry) {
    if (entry.watcher) return;
    const {document} = entry;
    const file = document.uri.fsPath;
    const original = normalized(document.getText());
    const watcher = vscode.workspace.createFileSystemWatcher(new vscode.RelativePattern(
      vscode.Uri.file(path.dirname(file)), "*.rkt"));
    entry.watcher = watcher;
    const checkDisk = async uri => {
      if (uri.toString() !== document.uri.toString()) return;
      const current = await readFile(file, "utf8").catch(() => null);
      if (documents.get(document) === entry && (current === null || normalized(current) !== original)) forget(document);
    };
    watcher.onDidChange(checkDisk);
    watcher.onDidCreate(checkDisk);
    watcher.onDidDelete(checkDisk);
  }

  function show(payload) {
    display = payload;
    panel?.webview.postMessage(payload);
  }

  function sendState() {
    const state = run.states.get(run.id);
    show({
      type: "state", revision: randomUUID(), file: path.basename(run.document.uri.fsPath),
      line: run.call.range.start.line + 1, relation: run.call.relation, index: run.past.length,
      hasGrammar: Boolean(run.hasGrammar), terminals: run.terminals, term: state.term, math: state.math,
      limited: Boolean(state.limited),
      options: state.next.map(edge => {
        const next = run.states.get(edge.to);
        return {rule: edge.rule, term: next.term, math: next.math, hasSource: Boolean(edge.range),
          redexMath: edge.redexMath, contractumMath: edge.contractumMath};
      }),
      history: run.past.slice(-2).map(entry => ({term: run.states.get(entry.id).term, rule: entry.rule}))
    });
  }

  async function handleMessage(message) {
    if (message.type === "ready") {
      if (display) await panel.webview.postMessage(display);
      return;
    }
    if (!run?.states || display.type !== "state" || message.revision !== display.revision) return;
    const state = run.states.get(run.id);
    const edge = Number.isInteger(message.choice) ? state.next[message.choice] : undefined;
    if (message.type === "openGrammar" && run.hasGrammar && vscode.workspace.isTrusted) {
      return grammar.open({document: run.document, viewColumn: run.column}, {term: state.term, ...run.grammarDomain});
    }
    if (message.type === "back" && run.past.length) {
      run.id = run.past.pop().id;
      sendState();
    } else if (message.type === "next" && edge) {
      run.past.push({id: run.id, rule: edge.rule});
      run.id = edge.to;
      sendState();
    } else if (message.type === "source" || (message.type === "rule" && edge?.range)) {
      const selected = run;
      const target = rangeOf(message.type === "source" ? run.call.range : edge.range);
      const editor = await vscode.window.showTextDocument(run.document.uri, {viewColumn: run.column, preview: false});
      if (run !== selected || display.revision !== message.revision || !vscode.workspace.isTrusted ||
          run.document.version !== run.entry.version || run.document.isDirty) return;
      editor.selection = new vscode.Selection(target.start, target.end);
      editor.revealRange(target, vscode.TextEditorRevealType.InCenterIfOutsideViewport);
    }
  }

  async function graphFor(entry, call, signal, onBuilding) {
    const {document, jobs} = entry;
    let job = jobs.get(call);
    if (job?.ready) return job.ready;
    onBuilding?.();
    if (signal?.aborted) return {status: "cancelled"};
    if (!job) {
      watch(entry);
      const controller = new AbortController();
      job = {controller, readers: 0};
      jobs.set(call, job);
      job.promise = (async () => {
        try {
          const graph = await query(engine, "run", document.uri.fsPath, call.range.start, controller.signal);
          if (controller.signal.aborted || documents.get(document) !== entry || document.isDirty ||
              document.version !== entry.version) return {status: "cancelled"};
          if (graph.term !== call.term || graph.relation !== call.relation || !rangeOf(graph.range).isEqual(rangeOf(call.range))) {
            forget(document);
            return {status: "cancelled"};
          }
          const states = new Map(graph.states.map(state => [state.id, state]));
          if (!states.has(graph.root) || graph.states.some(state => !state.next.every(edge => states.has(edge.to))))
            throw new Error("Racket returned an incomplete reduction graph.");
          job.ready = {status: "ready", entry, call, states, root: graph.root, grammarDomain: graph.grammarDomain};
          return job.ready;
        } catch (error) {
          if (controller.signal.aborted) return {status: "cancelled"};
          throw error;
        } finally {
          if (!job.ready && jobs.get(call) === job) jobs.delete(call);
        }
      })();
    }
    // A CodeLens and the toolbar can wait for the same Racket process.
    // Only abandon that process if every interested caller has left.
    job.readers++;
    const release = () => {
      if (--job.readers === 0 && !job.ready) {
        if (jobs.get(call) === job) jobs.delete(call);
        job.controller.abort();
      }
    };
    signal?.addEventListener("abort", release, {once: true});
    try {
      const result = await job.promise;
      return signal?.aborted ? {status: "cancelled"} : result;
    } finally {
      signal?.removeEventListener("abort", release);
      if (!signal?.aborted) release();
    }
  }

  async function prepare(editor, {build = false, choose = false, signal, onBuilding, fromLens, rerun = false} = {}) {
    const document = editor?.document;
    if (!isRacketFile(document?.uri)) return {status: "none"};
    if (!vscode.workspace.isTrusted) return {status: "unsupported", message: "Trust this workspace to run its Redex model."};
    if (document.isDirty) return {status: "dirty"};
    if (signal?.aborted) return {status: "cancelled"};
    if (fromLens && fromLens.version !== document.version)
      return {status: "unsupported", message: "The stepper call changed. Select it again in the saved file."};
    if (!document.getText().includes("stepper")) return {status: "none"};
    const entry = scan(document);
    const stale = () => signal?.aborted || documents.get(document) !== entry || document.version !== entry.version || document.isDirty;
    let calls;
    try { calls = await entry.calls; }
    catch (error) {
      if (signal?.aborted || entry.controller.signal.aborted) return {status: "cancelled"};
      throw error;
    }
    if (stale()) return {status: "cancelled"};
    if (!calls.length) return {status: "none"};
    let call;
    if (fromLens) {
      call = calls.find(item => item.range.start.line === fromLens.line && item.range.start.character === fromLens.character);
      if (!call) return {status: "unsupported", message: "The stepper call changed. Select it again in the saved file."};
    } else {
      const cursor = editor.selection?.active;
      for (const candidate of calls) {
        const range = rangeOf(candidate.range);
        if (cursor && range.contains(cursor) && (!call || rangeOf(call.range).contains(range))) call = candidate;
      }
      if (!call) {
        const supported = calls.filter(item => item.supported);
        if (supported.length <= 1) call = supported[0] || calls[0];
        else if (choose) {
          const picked = await vscode.window.showQuickPick(supported.map(item => ({
            label: item.relation, description: "Line " + (item.range.start.line + 1), detail: item.term, call: item
          })), {placeHolder: "Choose a stepper call", matchOnDetail: true});
          if (!picked || stale()) return {status: "cancelled"};
          call = picked.call;
        } else return {status: "choose"};
      }
    }
    if (!call.supported)
      return {status: "unsupported", call, message: call.reason || "This call needs (stepper relation term) with no extra arguments."};
    const cached = entry.jobs.get(call)?.ready;
    if (cached && !rerun) return cached;
    if (!build || (!choose && !vscode.workspace.getWorkspaceFolder(document.uri))) return {status: "available", call};
    if (cached) entry.jobs.delete(call);
    const work = graphFor(entry, call, signal, onBuilding);
    if (rerun) invalidated.fire(document);
    const result = await work;
    if (rerun && result.status === "ready") invalidated.fire(document);
    return result;
  }

  async function openReady(editor, result) {
    if (result?.status !== "ready" || !vscode.workspace.isTrusted) return false;
    const {entry, call} = result;
    const {document} = editor;
    const request = ++revealSequence;
    const current = () => request === revealSequence && documents.get(document) === entry &&
      document.version === entry.version && !document.isDirty;
    if (!current() || !entry.jobs.has(call)) return false;
    const latest = await graphFor(entry, call);
    if (latest.status !== "ready" || !current()) return false;
    const {states, root} = latest;
    const template = panel ? undefined : await readFile(path.join(media.fsPath, "rkt-stepper.html"), "utf8");
    if (!current() || entry.jobs.get(call)?.ready !== latest) return false;
    const column = editor.viewColumn || vscode.ViewColumn.One;
    const title = "Reflex Reduction Stepper · " + path.basename(document.uri.fsPath);
    if (panel) {
      panel.title = title;
      panel.reveal(panel.viewColumn);
    } else {
      const view = vscode.window.createWebviewPanel("redexSourceStepper", title, besideSource(vscode, column), {
        enableScripts: true, localResourceRoots: [media], retainContextWhenHidden: true
      });
      panel = view;
      view.onDidDispose(() => {
        if (panel === view) panel = display = run = undefined;
      });
      view.webview.onDidReceiveMessage(message => {
        if (view === panel) return handleMessage(message).catch(report);
      });
      const local = name => view.webview.asWebviewUri(vscode.Uri.joinPath(media, name)).toString();
      view.webview.html = template.replaceAll("{{nonce}}", randomUUID()).replace("{{source}}", view.webview.cspSource)
        .replace("{{mathStyle}}", local("math.css")).replace("{{mathScript}}", local("math.js"))
        .replace("{{style}}", local("rkt-stepper.css")).replace("{{script}}", local("rkt-stepper.js"));
    }
    if (run?.entry === entry && run.call === call && run.states === states) run.column = column;
    else {
      run = {entry, document, call, states, id: root, column, past: []};
      sendState();
      if (grammar && hasGrammarDeclaration(document.getText())) {
        const target = run;
        // The stepper can open immediately; the source catalog supplies its optional tree link.
        grammar.discover(document).then(({languages}) => {
          if (run !== target || !languages.some(language => language.supported !== false)) return;
          const domain = latest.grammarDomain;
          const declaredLanguage = domain && languages.find(lang => lang.name === domain.language && lang.supported !== false);
          if (declaredLanguage?.nonterminals.includes(domain.nonterminal)) {
            target.grammarDomain = domain;
            target.terminals = declaredLanguage.terminals;
          }
          target.hasGrammar = true;
          display.hasGrammar = true;
          display.terminals = target.terminals;
          return panel.webview.postMessage({type: "grammarAvailable", revision: display.revision, terminals: target.terminals});
        }).catch(() => {}); // Reading a grammar is optional for reductions.
      }
    }
    return true;
  }

  async function open(uri = vscode.window.activeTextEditor?.document.uri, fromLens) {
    commandRequest?.controller.abort();
    const controller = new AbortController();
    commandRequest = {uri, controller};
    const {signal} = controller;
    if (!vscode.workspace.isTrusted) return vscode.window.showWarningMessage("Trust this workspace to run its Redex model.");
    if (!isRacketFile(uri)) return vscode.window.showInformationMessage("Open a saved .rkt file with a Redex stepper call.");
    const document = await vscode.workspace.openTextDocument(uri);
    if (signal.aborted) return;
    if (document.isDirty) {
      const action = await vscode.window.showWarningMessage("Save this Racket file before running its stepper call.", "Save and Explore");
      if (signal.aborted || action !== "Save and Explore" || !await document.save()) return;
    }
    const editor = vscode.window.visibleTextEditors.find(editor => editor.document === document) || {document};
    const result = await prepare(editor, {build: true, choose: true, signal, fromLens, rerun: true});
    if (signal.aborted) return;
    if (result.status === "ready") return openReady(editor, result);
    if (result.status === "none") return vscode.window.showInformationMessage("No supported Redex stepper call was found in this file.");
    if (result.message) return vscode.window.showInformationMessage(result.message);
  }

  function report(error) { return vscode.window.showErrorMessage("Reflex · " + error.message); }

  const openCall = (...args) => open(...args).catch(report);
  context.subscriptions.push(lensesChanged, invalidated,
    vscode.languages.registerCodeLensProvider({scheme: "file", pattern: "**/*.rkt"}, {
      onDidChangeCodeLenses: lensesChanged.event,
      async provideCodeLenses(document, token) {
        if (!vscode.workspace.isTrusted || document.isDirty) return [];
        const version = document.version;
        const text = document.getText();
        const [calls, catalog] = await Promise.all([
          text.includes("stepper") ? scan(document).calls.catch(() => []) : [],
          grammar && hasGrammarDeclaration(text) ? grammar.discover(document).catch(() => undefined) : undefined
        ]);
        if (token.isCancellationRequested || document.version !== version || document.isDirty) return [];
        const lens = (range, action) => new vscode.CodeLens(new vscode.Range(range.start.line, range.start.character,
          range.start.line, range.start.character), action);
        return [
          ...(catalog?.languages || []).filter(language => language.range && language.supported !== false).map(language => lens(language.range, {
            title: "$(type-hierarchy) Open Grammar Tree", tooltip: "Explore a production or build a term’s formation tree in " + language.name,
            command: grammarDefinitionCommand, arguments: [document.uri, language.name, version]
          })),
          ...calls.map(call => lens(call.range, {
            title: "$(play) Open Reduction Stepper", tooltip: "Follow this call’s reductions beside the source",
            command, arguments: [document.uri, {...call.range.start, version}]
          }))
        ];
      }
    }),
    vscode.commands.registerCommand(grammarDefinitionCommand, async (uri, language, version) => {
      if (!grammar || !vscode.workspace.isTrusted || !isRacketFile(uri)) return;
      const document = await vscode.workspace.openTextDocument(uri);
      if (version !== document.version || document.isDirty) return vscode.window.showInformationMessage("Save the grammar and select its definition again.");
      const editor = vscode.window.visibleTextEditors.find(entry => entry.document === document) || {document};
      return grammar.open(editor, {language});
    }),
    vscode.commands.registerCommand(command, openCall),
    vscode.commands.registerCommand("redexProof.openStepperCall", openCall),
    vscode.window.onDidChangeActiveTextEditor(editor => {
      if (editor && commandRequest?.uri?.toString() !== editor.document.uri.toString()) commandRequest?.controller.abort();
    }),
    vscode.workspace.onDidGrantWorkspaceTrust(() => lensesChanged.fire()),
    vscode.workspace.onDidSaveTextDocument(document => { if (isRacketFile(document.uri)) lensesChanged.fire(); }),
    vscode.workspace.onDidChangeTextDocument(({document, contentChanges}) => {
      if (!contentChanges.length) return;
      forget(document);
    }),
    vscode.workspace.onDidCloseTextDocument(forget),
    {dispose() {
      commandRequest?.controller.abort();
      panel?.dispose();
      for (const document of documents.keys()) forget(document);
    }}
  );
  function cachedRuleExample(document, rule) {
    const entry = documents.get(document);
    if (entry?.version !== document.version || document.isDirty || !vscode.workspace.isTrusted) return;
    const clause = rangeOf(rule.range);
    for (const {ready} of entry.jobs.values()) {
      if (!ready || ready.grammarDomain?.language !== rule.language || ready.grammarDomain?.nonterminal !== rule.nonterminal) continue;
      for (const state of ready.states.values()) {
        const edge = state.next.find(item => item.rule === rule.name && item.range && rangeOf(item.range).isEqual(clause));
        if (edge) {
          const next = ready.states.get(edge.to);
          return {found: true, rule: rule.name, before: state.term, after: next.term,
            beforeMath: state.math, afterMath: next.math, redexMath: edge.redexMath, contractumMath: edge.contractumMath,
            example: "stepper call on line " + (ready.call.range.start.line + 1)};
        }
      }
    }
  }

  return {open: () => open().catch(report), prepare, openReady, cachedRuleExample, onDidInvalidate: invalidated.event};
}
module.exports = {registerRacketStepper, isRacketFile, runHelper};
