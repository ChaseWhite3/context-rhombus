"use strict";

const {test} = require("node:test");
const assert = require("node:assert/strict");
const path = require("node:path");
const {registerRacketStepper} = require("../rkt-stepper-host.cjs");

const position = (line, character = 0) => ({line, character});
const region = line => ({start: position(line, 2), end: position(line, 20)});
const file = fsPath => ({fsPath, scheme: "file", toString: () => fsPath});
const compare = (a, b) => a.line - b.line || a.character - b.character;
class Range {
  constructor(sl, sc, el, ec) { this.start = position(sl, sc); this.end = position(el, ec); }
  contains(value) {
    return compare(this.start, value.start || value) <= 0 && compare(value.end || value, this.end) <= 0;
  }
  isEqual(other) { return compare(this.start, other.start) === 0 && compare(this.end, other.end) === 0; }
}

function fixture(t, beforeGraph, grammar, grammarDomain) {
  const events = {}, executions = [], displays = [], notices = [];
  const disposable = {dispose() {}};
  const on = name => fn => { events[name] = fn; return disposable; };
  const document = {uri: file("/workspace/other/model.rkt"), version: 1, isDirty: false, getText: () => "(stepper r t)"};
  const editor = {document, selection: {active: position(8, 6)}, viewColumn: 1};
  const webview = {
    onDidReceiveMessage: on("message"), postMessage: data => { displays.push(data); return Promise.resolve(true); },
    asWebviewUri: uri => uri.toString(), cspSource: "test"
  };
  const makeWatcher = () => ({...disposable, onDidChange: on("disk"), onDidDelete: on("deleted"), onDidCreate: on("created")});
  const api = {
    Range, ViewColumn: {One: 1, Beside: 2},
    Uri: {file, joinPath: (uri, name) => file(path.join(uri.fsPath, name))},
    EventEmitter: class {
      listeners = new Set();
      event = fn => { this.listeners.add(fn); return {dispose: () => this.listeners.delete(fn)}; };
      fire(value) { for (const fn of this.listeners) fn(value); }
      dispose() { this.listeners.clear(); }
    }, RelativePattern: class {},
    CodeLens: class { constructor(range, command) { this.range = range; this.command = command; } },
    workspace: {
      isTrusted: true, openTextDocument: async () => document, getWorkspaceFolder: () => ({uri: file("/workspace")}),
      createFileSystemWatcher: makeWatcher,
      onDidGrantWorkspaceTrust: on("trust"), onDidSaveTextDocument: on("save"),
      onDidChangeTextDocument: on("change"), onDidCloseTextDocument: on("close")
    },
    window: {
      activeTextEditor: editor, visibleTextEditors: [editor], onDidChangeActiveTextEditor: on("active"),
      showErrorMessage: text => notices.push(text), showInformationMessage: text => notices.push(text),
      showWarningMessage: text => { notices.push(text); return undefined; },
      showQuickPick: async () => undefined,
      createWebviewPanel: () => ({webview, onDidDispose: on("dispose"), dispose() {events.dispose();}, reveal() {}})
    },
    languages: { registerCodeLensProvider(selector, provider) { events.lenses = provider.provideCodeLenses; return disposable; } },
    commands: { registerCommand(id, handler) { events[id] = handler; return disposable; } }
  };
  const calls = [2, 8].map(line => ({relation: "r" + line, term: "start", supported: true, range: region(line)}));
  const query = async (_engine, action, filename, start, signal) => {
    executions.push({action, filename, start});
    if (action === "list") return {calls};
    if (beforeGraph) await beforeGraph(signal);
    const call = calls.find(item => compare(start, item.range.start) === 0);
    return {...call, root: 4, grammarDomain, states: [
      {id: 4, term: "start", math: {kind: "symbol", text: "start"},
        next: [{rule: "left", to: 5, range: region(3)}, {rule: "right", to: 6}]},
      {id: 5, term: "a", math: {kind: "symbol", text: "a"}, next: []}, {id: 6, term: "b", next: []}
    ]};
  };
  const context = {extensionUri: file(path.resolve(__dirname, "..")), subscriptions: []};
  const backend = registerRacketStepper(context, api, query, grammar);
  t.after(() => context.subscriptions.forEach(item => item.dispose()));

  return {events, document, editor, backend, displays, executions, notices, calls, api};
}

test("saved Racket call lenses share discovery, run the selected call and reject stale navigation", async t => {
  const {events, document, editor, displays, executions, notices, calls, api} = fixture(t);
  const command = events["reflex.openStepperCall"];
  assert.equal(command, events["redexProof.openStepperCall"]);
  const lenses = await events.lenses(document, {isCancellationRequested: false});
  assert.equal(lenses.length, 2);
  assert.deepEqual(lenses[1].command.arguments[1], {line: 8, character: 2, version: 1});
  await command(...lenses[1].command.arguments);
  const initial = displays.at(-1);
  assert.deepEqual(executions.map(entry => entry.action), ["list", "run"]);
  assert.equal(initial.line, 9);
  assert.equal(initial.relation, "r8");
  assert.deepEqual(initial.options.map(edge => [edge.term, edge.hasSource]), [["a", true], ["b", false]]);
  await events.message({type: "next", revision: initial.revision, choice: 1});
  const right = displays.at(-1);
  assert.equal(right.term, "b");
  assert.deepEqual(right.history, [{term: "start", rule: "right"}]);
  await events.message({type: "back", revision: initial.revision});
  assert.equal(displays.at(-1), right);
  await events.message({type: "back", revision: right.revision});
  assert.equal(displays.at(-1).term, "start");

  editor.selection.active = position(1);
  await command(); // Cancel the picker outside both calls.
  assert.equal(executions.length, 2);
  editor.selection.active = position(2, 3);
  await command();
  assert.deepEqual(executions.at(-1).start, calls[0].range.start);
  document.version++;
  document.isDirty = true;
  events.change({document, contentChanges: [{}]});
  assert.match(displays.at(-1).message, /source file changed/);
  assert.deepEqual(await events.lenses(document, {}), []);
  await command(); // Cancel save.
  assert.equal(executions.length, 3);
  document.isDirty = false;
  await command(...lenses[1].command.arguments);
  assert.match(notices.at(-1), /changed/);
  assert.equal(executions.filter(entry => entry.action === "run").length, 2);
  api.workspace.isTrusted = false;
  await command();
  assert.match(notices.at(-1), /Trust/);
});

test("the toolbar prepares a graph without opening a panel and reopens the same navigation state", async t => {
  const {events, document, editor, backend, displays, executions, api} = fixture(t);
  const inspect = () => backend.prepare(editor, {build: false});
  editor.selection.active = position(0);
  api.window.showQuickPick = () => assert.fail("Passive discovery must not ask for a call");
  assert.equal((await backend.prepare(editor, {build: true})).status, "choose");
  editor.selection.active = position(8, 6);
  assert.equal((await inspect()).status, "available");
  const ready = await backend.prepare(editor, {build: true});
  assert.equal(ready.status, "ready");
  assert.equal(events.message, undefined);
  assert.equal(await inspect(), ready);
  assert.equal(await backend.openReady(editor, ready), true);
  const initial = displays.at(-1);
  await events.message({type: "next", revision: initial.revision, choice: 1});
  const second = displays.at(-1);
  await backend.openReady(editor, ready);
  assert.equal(displays.at(-1), second);
  assert.equal(second.index, 1);
  assert.deepEqual(executions.map(e => e.action), ["list", "run"]);
  editor.selection.active = position(2, 6);
  await backend.prepare(editor, {build: true});
  assert.equal(displays.at(-1), second);
  editor.selection.active = position(8, 6);
  await events["reflex.openStepperCall"]();
  assert.equal(displays.at(-1).index, 0);
  assert.equal(executions.filter(e => e.action === "run").length, 3); // Explicit refresh.
  const fromCurrentVersion = await inspect();
  assert.notEqual(fromCurrentVersion, ready);
  const invalidations = [];
  backend.onDidInvalidate(d => invalidations.push(d));
  document.version++;
  events.change({document, contentChanges: [{}]});
  assert.deepEqual(invalidations, [document]);
  assert.equal(await backend.openReady(editor, fromCurrentVersion), false);
});

test("concurrent consumers share a run; abandoned work cannot become ready", async t => {
  let resume, runningSignal;
  const {backend, editor, executions} = fixture(t, signal => {
    runningSignal = signal;
    return new Promise(resolve => { resume = resolve; });
  });
  const controller = new AbortController();
  const first = backend.prepare(editor, {build: true, signal: controller.signal});
  const second = backend.prepare(editor, {build: true});
  await new Promise(resolve => setImmediate(resolve));
  controller.abort();
  assert.equal(runningSignal.aborted, false);
  resume();
  assert.equal((await first).status, "cancelled");
  assert.equal((await second).status, "ready");
  editor.selection.active = position(2, 6);
  const leaving = new AbortController();
  const abandoned = backend.prepare(editor, {build: true, signal: leaving.signal});
  await new Promise(resolve => setImmediate(resolve));
  leaving.abort();
  assert.equal(runningSignal.aborted, true);
  resume();
  assert.equal((await abandoned).status, "cancelled");
  assert.equal((await backend.prepare(editor)).status, "available");
  assert.deepEqual(executions.map(e => e.action), ["list", "run", "run"]);
});

test("auto-build requires a saved supported call inside a trusted folder and errors can be retried", async t => {
  let fail = true;
  const {backend, editor, document, executions, calls, api} = fixture(t, () => {
    if (fail) throw new Error("model rejected the initial term");
  });
  const auto = () => backend.prepare(editor, {build: true});
  document.isDirty = true;
  assert.equal((await auto()).status, "dirty");
  document.isDirty = false;
  api.workspace.isTrusted = false;
  assert.equal((await auto()).status, "unsupported");
  api.workspace.isTrusted = true;
  calls[1].supported = false;
  assert.equal((await auto()).status, "unsupported");
  calls[1].supported = true;
  api.workspace.getWorkspaceFolder = () => undefined;
  assert.equal((await auto()).status, "available");
  assert.deepEqual(executions.map(e => e.action), ["list"]);
  api.workspace.getWorkspaceFolder = () => ({uri: file("/workspace")});
  await assert.rejects(auto, /model rejected the initial term/);
  fail = false;
  assert.equal((await auto()).status, "ready");
  assert.deepEqual(executions.map(e => e.action), ["list", "run", "run"]);
});


test("CodeLenses and the current reduction open the matching grammar in the source file", async t => {
  const grammar = {open: t.mock.fn(), discover: async () => ({languages: [{name: "Tiny", nonterminals: ["n", "e"], range: region(0)}]})};
  const {api, document, events, displays, editor, backend} = fixture(t, undefined, grammar, {language: "Tiny", nonterminal: "e"});
  document.getText = () => "(define-language Tiny [e number]) (stepper r t)";
  const lenses = await events.lenses(document, {isCancellationRequested: false});
  assert.deepEqual(lenses.map(l => l.command.title), ["$(type-hierarchy) Open Grammar Tree", "$(play) Open Reduction Stepper", "$(play) Open Reduction Stepper"]);
  const {command, arguments: args} = lenses[0].command;
  await events[command](...args);
  assert.deepEqual(grammar.open.mock.calls[0].arguments, [editor, {language: "Tiny"}]);
  api.window.activeTextEditor = undefined;
  const ready = await backend.prepare(editor, {build: true});
  await backend.openReady(editor, ready);
  const start = displays.findLast(message => message.type === "state");
  await events.message({type: "next", choice: 1, revision: start.revision});
  const after = displays.at(-1);
  await events.message({type: "openGrammar", revision: start.revision});
  assert.equal(grammar.open.mock.callCount(), 1);
  await events.message({type: "openGrammar", revision: after.revision, term: "wrong", uri: "file:///other.rkt"});
  assert.deepEqual(grammar.open.mock.calls[1].arguments, [{document, viewColumn: editor.viewColumn}, {term: "b", language: "Tiny", nonterminal: "e"}]);
});

test("grammar cursor reuses only an actual cached transition with the same source range and domain", async t => {
  const domain = {language: "Tiny", nonterminal: "e"};
  const {document, editor, backend, executions} = fixture(t, undefined, undefined, domain);
  const rule = {...domain, name: "left", range: region(3)};
  assert.equal(backend.cachedRuleExample(document, rule), undefined);
  await backend.prepare(editor, {build: true});
  assert.deepEqual(backend.cachedRuleExample(document, rule), {
    found: true, rule: "left", before: "start", after: "a", example: "stepper call on line 9",
    beforeMath: {kind: "symbol", text: "start"}, afterMath: {kind: "symbol", text: "a"},
    redexMath: undefined, contractumMath: undefined
  });
  assert.equal(backend.cachedRuleExample(document, {...rule, range: region(6)}), undefined);
  assert.equal(backend.cachedRuleExample(document, {...rule, language: "Other"}), undefined);
  document.isDirty = true;
  assert.equal(backend.cachedRuleExample(document, rule), undefined);
  assert.deepEqual(executions.map(job => job.action), ["list", "run"]);
});

test("a stepper rule bar uses the range of its displayed edge even across editor focus changes", async t => {
  const {backend, editor, api, events, displays} = fixture(t);
  api.Selection = class {constructor(start, end) {Object.assign(this, {start, end});}};
  api.TextEditorRevealType = {InCenterIfOutsideViewport: 2};
  editor.revealRange = t.mock.fn();
  const ready = await backend.prepare(editor, {build: true});
  await backend.openReady(editor, ready);
  const {revision} = displays.at(-1);
  const select = {type: "rule", revision, choice: 0};
  api.window.showTextDocument = async () => editor;
  await events.message(select);
  assert.deepEqual(editor.revealRange.mock.calls[0].arguments[0], new Range(3, 2, 3, 20));
  let finishOpen;
  api.window.showTextDocument = () => new Promise(resolve => {finishOpen = resolve;});
  const opening = events.message(select);
  await events.message({type: "next", revision, choice: 0});
  finishOpen(editor);
  await opening;
  assert.equal(editor.revealRange.mock.callCount(), 1);
});
