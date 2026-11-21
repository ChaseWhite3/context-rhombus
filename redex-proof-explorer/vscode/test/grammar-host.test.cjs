"use strict";

const {test} = require("node:test");
const assert = require("node:assert/strict");
const fs = require("node:fs/promises");
const path = require("node:path");
const os = require("node:os");
const {registerGrammarExplorer} = require("../grammar-host.cjs");

const tick = () => new Promise(resolve => setImmediate(resolve));
const uri = fsPath => ({scheme: "file", fsPath, toString: () => "file://" + fsPath});
class Range {
  constructor(line, character, endLine, endCharacter) {
    this.start = {line, character}; this.end = {line: endLine, character: endCharacter};
  }
}

async function fixture(t) {
  const directory = await fs.mkdtemp(path.join(os.tmpdir(), "reflex-grammar-"));
  const filename = path.join(directory, "model.rkt");
  const text = "#lang racket\n(require redex/reduction-semantics)\n(define-language G [e ::= (e e) x] [x ::= variable])\n" +
    '(define step (reduction-relation G #:domain e (--> (x_1 x_2) x_1 "first")))\n';
  await fs.writeFile(filename, text);
  const lineText = text.split("\n")[2];
  const span = (pattern, index = lineText.indexOf(pattern)) => new Range(2, index, 2, index + pattern.length);
  const appRange = span("(e e)"), aliasRange = span("x"), varRange = span("variable");
  const variable = {nonterminal: "x", term: "a", production: "variable", range: varRange, children: []};
  const alias = {nonterminal: "e", term: "a", production: "x", range: aliasRange, children: [variable]};
  const tree = {nonterminal: "e", term: "(a a)", production: "(e e)", range: appRange,
    children: [0, 1].map(i => ({...alias, patternPath: [i], termPath: [i]}))};
  const document = {
    uri: uri(filename), version: 1, isDirty: false,
    getText(range) { return range ? lineText.slice(range.start.character, range.end.character) : text; }
  };
  const applications = new Map(), events = {}, logs = [], executions = [], notifications = [];
  const editor = {document, viewColumn: 1, setDecorations: (key, ranges) => applications.set(key, ranges),
    revealRange: t.mock.fn()};
  const subscription = {dispose() {}};
  const on = type => handler => {events[type] = handler; return subscription;};
  const api = {
    commands: {executeCommand: t.mock.fn()},Range, ThemeColor: class {}, RelativePattern: class {}, TextEditorRevealType: {InCenterIfOutsideViewport: 2},
    Hover: class {constructor(contents, range) { Object.assign(this, {contents, range}); }},
    MarkdownString: class {appendText(text) { this.value = text; return this; }},
    languages: {registerHoverProvider: (selector, {provideHover}) => {
      assert.deepEqual(selector, {scheme: "file", pattern: "**/*.rkt"});
      return on("hover")(provideHover);
    }},
    ViewColumn: {One: 1, Beside: 2}, Uri: {file: uri, joinPath: (base, name) => uri(path.join(base.fsPath, name))},
    workspace: {isTrusted: true, onDidChangeTextDocument: on("change"), onDidCloseTextDocument: on("close"),
      createFileSystemWatcher: () => ({...subscription, onDidChange: on("disk"), onDidDelete: on("delete"), onDidCreate: on("create")})},
    window: {activeTextEditor: editor, visibleTextEditors: [editor], onDidChangeVisibleTextEditors: on("visible"),
      onDidChangeTextEditorSelection: on("selection"), onDidChangeWindowState: on("windowState"),
      onDidChangeActiveTextEditor: on("active"), onDidChangeTextEditorVisibleRanges: on("scroll"),
      showErrorMessage: msg => notifications.push(msg), showInformationMessage: msg => notifications.push(msg),
      showWarningMessage: msg => notifications.push(msg), showTextDocument: t.mock.fn(async () => editor),
      createTextEditorDecorationType: () => ({...subscription}),
      createWebviewPanel: t.mock.fn(() => ({viewColumn: 2, visible: true, reveal() {}, onDidChangeViewState: on("view"), onDidDispose: on("dispose"),
        dispose() {events.dispose();}, webview: {asWebviewUri: input => input, cspSource: "test", onDidReceiveMessage: on("message"),
          postMessage: msg => {logs.push(msg); return Promise.resolve(true);}}}))}
  };
  const clause = '(--> (x_1 x_2) x_1 "first")';
  const column = text.split("\n")[3].indexOf(clause);
  const rule = {name: "first", range: new Range(3, column, 3, column + clause.length)};
  const production = {nonterminal: "e", production: "(e e)", range: appRange, example: "(a a)",
    occurrences: [0, 1].map(i => ({nonterminal: "e", patternPath: [i], range: span("e", appRange.start.character + 2 * i + 1)}))};
  const catalog = {languages: [{name: "G", nonterminals: ["e", "x"], supported: true, alternatives: [production]}], rules: [rule]};
  const context = {extensionUri: uri(path.resolve(__dirname, "..")), subscriptions: []};
  let run = async () => ({matched: true, tree});
  const host = registerGrammarExplorer(context, api, async (_engine, action, file, input, signal) => {
    assert.equal(file, filename);
    executions.push(action);
    if (action === "list") return catalog;
    assert.deepEqual([input.language, input.nonterminal], ["G", "e"]);
    return run(input, signal);
  });
  t.after(async () => {
    for (const sub of context.subscriptions) sub.dispose();
    await fs.rm(directory, {recursive: true, force: true});
  });
  async function open() {
    await host.open(editor);
    await events.message({type: "ready"});
    return logs.findLast(message => message.type === "catalog").sourceId;
  }
  const submit = (sourceId, term = "(a a)") => events.message({sourceId, type: "derive", language: "G", nonterminal: "e", term});
  return {document, editor, api, events, logs, applications, host, executions, notifications, open, submit, filename,
    ranges: [appRange, aliasRange, varRange], rule, production, setRun(fn) {run = fn;}};
}

test("a production example builds against the source alternative and its bar reveals the exact RHS", async t => {
  const f = await fixture(t);
  const sourceId = await f.open();
  const value = {kind: "production", language: "G", ...f.production, term: f.production.example};
  await f.host.showCursor(f.document, value, f.production);
  const {cursorId} = f.logs.at(-1);
  const build = {type: "derive", sourceId, cursorId, language: "G", nonterminal: "e", term: "(a a)", requestId: 1};
  const clicked = {type: "selectProduction", sourceId, cursorId, range: f.rule.range};
  await f.events.message({...clicked, cursorId: "older cursor"});
  await f.events.message({...clicked, type: "selectRule"});
  assert.equal(f.editor.revealRange.mock.callCount(), 0);
  await f.events.message(clicked);
  assert.deepEqual(f.editor.revealRange.mock.calls[0].arguments[0], f.production.range);
  const inputs = [];
  f.setRun(async input => {inputs.push(input); return {matched: false};});
  await f.events.message({...build, cursorId: "stale"});
  await f.events.message({...build, nonterminal: "x"});
  await f.events.message({...build, term: "mine"});
  await f.events.message({...build, productionStart: f.rule.range.start});
  assert.deepEqual(inputs.map(input => input.productionStart), [f.production.range.start]);
  await f.submit(sourceId);
  assert.equal(inputs.length, 2);
  assert.equal(inputs[1].productionStart, undefined, "manual terms use ordinary grammar matching");
  await f.host.showCursor(f.document, null);
  await f.events.message(clicked);
  assert.equal(f.editor.revealRange.mock.callCount(), 1);
});

test("editor and panel hover distinguish equal occurrences without moving the source or rerunning the grammar", async t => {
  const f = await fixture(t);
  t.mock.timers.enable({apis: ["setTimeout"]});
  const sourceId = await f.open();
  const value = {kind: "production", language: "G", ...f.production, term: f.production.example};
  await f.host.showCursor(f.document, value, f.production);
  const {cursorId} = f.logs.at(-1);
  const cancelHooks = [];
  const token = {onCancellationRequested(fn) {cancelHooks.push(fn); return {dispose() {}};}};
  const [left, right] = f.production.occurrences.map(item => item.range);
  const hover = pos => f.events.hover(f.document, pos, token);
  assert.equal(hover(left.start), undefined);
  await f.events.message({type: "derive", sourceId, cursorId, language: "G", nonterminal: "e", term: "(a a)"});
  const {revision} = f.logs.at(-1);
  assert.equal(f.logs.at(-1).cursorId, cursorId);
  const key = {type: "hoverOccurrence", sourceId, cursorId, revision};
  const preview = () => [...f.applications.values()][2];
  assert.deepEqual(hover(left.start).range, left);
  assert.deepEqual(f.logs.at(-1), {...key, occurrence: 0});
  assert.deepEqual(preview(), [left]);
  assert.match(hover(right.start).contents.value, /e matches a/);
  assert.deepEqual(f.logs.at(-1), {...key, occurrence: 1});
  assert.deepEqual(preview(), [right]);
  cancelHooks[0](); // A cancellation from the previous token cannot clear the second.
  assert.deepEqual(preview(), [right]);
  assert.equal(hover(right.end), undefined); // Closing delimiter falls outside the half-open token range.
  assert.deepEqual(f.logs.at(-1), {...key, occurrence: null});
  assert.deepEqual(preview(), []);
  hover(right.start);
  const count = f.logs.length;
  await f.events.message({...key, occurrence: 0, range: f.rule.range});
  t.mock.timers.tick(3001);
  assert.equal(f.logs.length, count, "the source pulse cannot clear or echo a newer panel preview");
  assert.deepEqual(preview(), [left]);
  await f.events.message({...key, occurrence: -1});
  await f.events.message({...key, occurrence: 1, revision: "stale"});
  await f.events.message({...key, occurrence: 1, cursorId: "stale"});
  assert.deepEqual(preview(), [left]);
  await f.events.message({...key, occurrence: null});
  assert.deepEqual(preview(), []);
  hover(left.start);
  t.mock.timers.tick(3001);
  assert.deepEqual(f.logs.at(-1), {...key, occurrence: null});
  assert.deepEqual(preview(), []);
  assert.deepEqual(f.executions, ["list", "derive"]);
  assert.equal(f.editor.revealRange.mock.callCount(), 0);
  assert.equal(f.api.window.showTextDocument.mock.callCount(), 0);
  assert.deepEqual([...f.applications.values()].slice(0, 2), [f.ranges, []]);
});

test("manual formation hover follows its exact root and is cleared on stale inputs and view changes", async t => {
  const f = await fixture(t);
  const sourceId = await f.open();
  await f.submit(sourceId);
  const {revision} = f.logs.at(-1);
  assert.equal(f.logs.at(-1).cursorId, undefined);
  const value = {kind: "production", language: "G", ...f.production};
  await f.host.showCursor(f.document, value, f.production);
  const {cursorId} = f.logs.at(-1);
  const key = {type: "hoverOccurrence", sourceId, cursorId, revision, occurrence: 1};
  const right = f.production.occurrences[1].range;
  await f.events.message(key);
  assert.deepEqual([...f.applications.values()][2], [right]);
  const view = f.api.window.createWebviewPanel.mock.calls[0].result;
  view.visible = false;
  f.events.view();
  await f.events.message(key);
  assert.deepEqual([...f.applications.values()][2], []);
  view.visible = true;
  f.events.view();
  const other = {...f.production, range: f.ranges[1]};
  const catalog = await f.host.discover(f.document);
  catalog.languages[0].alternatives.push(other);
  await f.host.showCursor(f.document, {...value, ...other}, other);
  await f.events.message({...key, cursorId: f.logs.at(-1).cursorId});
  assert.deepEqual([...f.applications.values()][2], [], "another production in the same language cannot claim this tree");
  await f.host.showCursor(f.document, value, f.production);
  const active = {...key, cursorId: f.logs.at(-1).cursorId};
  await f.events.message(active);
  f.document.isDirty = true;
  f.document.version++;
  f.events.change({document: f.document, contentChanges: [{}]});
  assert.equal(f.logs.at(-1).type, "stale");
  await f.events.message(active);
  assert.deepEqual([...f.applications.values()][2], []);
});

test("a witnessed inference bar reveals just its source clause and rejects superseded clicks", async t => {
  const f = await fixture(t);
  const sourceId = await f.open();
  const witness = {rule: f.rule.name, before: "(a b)", after: "a"};
  await f.host.showCursor(f.document, witness, f.rule);
  const click = {type: "selectRule", sourceId, cursorId: f.logs.at(-1).cursorId, range: f.ranges[0]};
  await f.events.message({...click, sourceId: "older file"});
  await f.events.message({...click, cursorId: "older rule"});
  assert.equal(f.editor.revealRange.mock.callCount(), 0);
  await f.events.message(click);
  assert.deepEqual(f.editor.revealRange.mock.calls[0].arguments[0], f.rule.range);
  assert.deepEqual([...f.applications.values()][1], [f.rule.range]);
  await f.submit(sourceId);
  const firstClick = f.events.message(click);
  await f.events.message({type: "select", revision: f.logs.at(-1).revision, id: "0"});
  await firstClick;
  assert.deepEqual([...f.applications.values()][1], [f.ranges[0]]);
  await f.host.showCursor(f.document, null);
  await f.events.message(click);
  await f.host.showCursor(f.document, witness, f.rule);
  await fs.appendFile(f.filename, ";; source changed on disk\n");
  await f.events.message({...click, cursorId: f.logs.at(-1).cursorId});
  assert.equal(f.logs.at(-1).type, "stale");
  assert.equal(f.editor.revealRange.mock.callCount(), 2);
});

test("source grammar builds once per request and marks exact used alternatives; selection keeps panel focus", async t => {
  const f = await fixture(t);
  await f.host.discover(f.document);
  assert.equal(f.api.window.createWebviewPanel.mock.callCount(), 0);
  const sourceId = await f.open();
  const create = {type: "createStepper", language: "G", nonterminal: "e", term: "(a a)", uri: "file:///other.rkt"};
  await f.events.message({...create, sourceId: "previous-source"});
  await f.events.message({...create, sourceId, nonterminal: "missing"});
  assert.equal(f.api.commands.executeCommand.mock.callCount(), 0);
  await f.events.message({...create, sourceId});
  assert.deepEqual(f.api.commands.executeCommand.mock.calls[0].arguments,
    ["reflex.createStepper", f.document.uri, {language: "G", nonterminal: "e", term: "(a a)"}]);
  await f.submit("previous-source");
  await f.submit(sourceId);
  assert.deepEqual(f.executions, ["list", "derive"]);
  const result = f.logs.at(-1);
  assert.equal(result.tree.children[1].children[0].id, "0.1.0");
  assert.deepEqual([...f.applications.values()], [f.ranges, [], []]); // Duplicated variable occurrences use one source span.
  f.api.window.visibleTextEditors = [];
  await f.events.message({type: "select", revision: result.revision, id: "0.1.0"});
  const [doc, options] = f.api.window.showTextDocument.mock.calls[0].arguments;
  assert.equal(doc, f.document); assert.equal(options.preserveFocus, true);
  f.api.window.visibleTextEditors = [f.editor]; f.events.visible();
  assert.deepEqual([...f.applications.values()][1], [f.ranges[2]]);
  assert.deepEqual(f.editor.revealRange.mock.calls[0].arguments[0], f.ranges[2]);
  await f.events.message({type: "clear", sourceId});
  assert.deepEqual([...f.applications.values()], [[], [], []]);
  await f.events.message({type: "select", revision: result.revision, id: "0"});
  assert.equal(f.editor.revealRange.mock.callCount(), 1);
  f.setRun(async () => ({matched: false, message: "Outside e."}));
  await f.submit(sourceId, "1");
  assert.equal(f.logs.at(-1).matched, false);
  assert.deepEqual([...f.applications.values()], [[], [], []]);
  assert.deepEqual(f.notifications, []);
});

test("edits, disk changes and disposal invalidate in-flight grammar jobs and cached source ranges", async t => {
  const f = await fixture(t);
  const first = await f.open();
  let resolve, signal;
  f.setRun((_input, token) => {signal = token; return new Promise(done => {resolve = done;});});
  const running = f.submit(first);
  await tick();
  f.document.isDirty = true; f.document.version++;
  f.events.change({document: f.document, contentChanges: [{}]});
  assert.equal(signal.aborted, true);
  resolve({matched: false}); await running;
  assert.equal(f.logs.at(-1).type, "stale");
  f.document.isDirty = false;
  const second = await f.open();
  assert.notEqual(first, second);
  await f.submit(first);
  assert.deepEqual(f.executions, ["list", "derive", "list"]);
  await fs.appendFile(f.filename, ";; external save\n");
  await f.events.disk(f.document.uri);
  assert.equal(f.logs.at(-1).type, "stale");
  const count = f.executions.length;
  f.api.workspace.isTrusted = false;
  await f.host.discover(f.document); await f.host.open(f.editor);
  assert.equal(f.executions.length, count);
  assert.match(f.notifications.at(-1), /Trust/);
  f.events.dispose();
  assert.deepEqual([...f.applications.values()], [[], [], []]);
});

test("an open grammar follows only its own source, replays the cursor once ready, and keeps explicit prefill", async t => {
  const f = await fixture(t), opened = [], closed = [], builds = [];
  const source = {rule: "test integer", language: "G", nonterminal: "e", before: "(a a)", after: "a", example: "example", side: "after"};
  const onOpen = f.host.onOpen(editor => {
    opened.push(editor);
    f.host.showCursor(editor.document, source);
  });
  const onClose = f.host.onClose(document => closed.push(document));
  const onBuild = f.host.onRequestCursorBuild(doc => builds.push(doc));
  assert.equal(f.host.isOpenFor(f.document), false);
  await f.host.open(f.editor);
  assert.deepEqual(opened, [f.editor]);
  assert.equal(f.logs.length, 0, "cursor observations wait until the webview has its grammar catalog");
  await f.events.message({type: "ready"});
  assert.deepEqual(f.logs.map(item => item.type), ["catalog", "cursor"]);
  const first = f.logs.at(-1);
  assert.deepEqual(first.value, source);
  assert.equal(f.host.isOpenFor(f.document), true);
  await f.host.showCursor(f.document, {...source});
  await f.host.showCursor({...f.document}, {...source, side: "before"});
  assert.equal(f.logs.length, 2);
  const view = f.api.window.createWebviewPanel.mock.calls[0].result;
  view.visible = false;
  f.events.view();
  assert.equal(f.host.isOpenFor(f.document), false);
  await f.host.showCursor(f.document, {...source, side: "before"});
  assert.equal(f.logs.length, 2);
  view.visible = true;
  f.events.view();
  assert.equal(opened.length, 2, "bringing the tab back reads the source editor's current cursor");
  await f.host.showCursor(f.document, {rule: "test integer", canBuild: true, message: "Build this example to see a step."});
  const manual = f.logs.at(-1);
  const request = {type: "buildCursor", sourceId: manual.sourceId, cursorId: manual.cursorId};
  await f.events.message({...request, cursorId: first.cursorId});
  await f.events.message(request);
  assert.deepEqual(builds, [f.document]);
  await f.host.showCursor(f.document, null);
  await f.events.message(request);
  assert.deepEqual(builds, [f.document], "old example buttons no longer trigger a build");
  await f.host.open(f.editor, {term: "a", language: "G", nonterminal: "e"});
  assert.deepEqual(opened, [f.editor, f.editor], "an explicit stepper term takes precedence on open");
  assert.equal(f.logs.at(-1).type, "catalog");
  await f.host.open(f.editor);
  assert.deepEqual(opened, [f.editor, f.editor, f.editor]);
  onOpen.dispose(); onBuild.dispose();
  f.events.dispose();
  assert.equal(f.host.isOpenFor(f.document), false);
  assert.deepEqual(closed, [f.document, f.document]);
  onClose.dispose();
});

test("a production inherited from a base language is validated and revealed in its own file", async t => {
  const f = await fixture(t);
  const base = path.join(path.dirname(f.filename), "base.rkt");
  // The same coordinates in the open document hold different text.
  const inherited = {nonterminal: "x", term: "a", production: "variable-not-otherwise-mentioned", file: base,
    range: f.ranges[1], children: []};
  const tree = {nonterminal: "e", term: "(a a)", production: "(e e)", range: f.ranges[0],
    children: [0, 1].map(i => ({...inherited, patternPath: [i], termPath: [i]}))};
  f.setRun(async () => ({matched: true, tree}));
  const other = {uri: {fsPath: base}}, otherEditor = {revealRange: t.mock.fn()};
  f.api.Selection = class {constructor(anchor, active) { Object.assign(this, {anchor, active}); }};
  f.api.workspace.openTextDocument = t.mock.fn(async () => other);
  f.api.window.showTextDocument = t.mock.fn(async () => otherEditor);
  const sourceId = await f.open();
  await f.submit(sourceId);
  const result = f.logs.at(-1);
  assert.equal(result.type, "result");
  assert.equal(result.tree.children[0].file, base);
  assert.deepEqual([...f.applications.values()][0], [f.ranges[0]]); // Only this file's alternative is decorated.
  await f.events.message({type: "select", revision: result.revision, id: "0.1"});
  assert.equal(f.api.workspace.openTextDocument.mock.calls[0].arguments[0].fsPath, base);
  assert.equal(f.api.window.showTextDocument.mock.calls[0].arguments[0], other);
  assert.deepEqual(otherEditor.revealRange.mock.calls[0].arguments[0], f.ranges[1]);
  assert.equal(f.editor.revealRange.mock.callCount(), 0);
});
