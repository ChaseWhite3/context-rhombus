"use strict";

const {test} = require("node:test");
const assert = require("node:assert/strict");
const {registerGrammarCursor, selectedProduction} = require("../grammar-cursor.cjs");

const point = (line, character) => ({line, character});
function rule(name, start) {
  const range = (a, b) => ({start: a, end: b});
  return {name, relation: "step", language: "Tiny", nonterminal: "e",
    range: range(point(start, 3), point(start + 2, 21)),
    lhsRange: range(point(start, 8), point(start, 35)), rhsRange: range(point(start + 1, 8), point(start + 1, 42))};
}
const integerRule = rule("test integer", 27), addRule = rule("add", 36);
const example = {found: true, rule: integerRule.name, example: "example", before: "(integer? 7)", after: "#t"};
const range = (line, start, end) => ({start: point(line, start), end: point(line, end)});
const expression = {nonterminal: "e", production: "x", headRange: range(5, 3, 4), range: range(5, 9, 10), example: "x"};
const hole = {nonterminal: "C", production: "hole", headRange: range(17, 3, 4), range: range(17, 9, 13), example: "hole"};
const application = {nonterminal: "C", production: "(C e)", headRange: hole.headRange, range: range(19, 9, 14),
  premises: ["C", "e"], example: "(hole x)"};
const lambda = {name: "Lambda", nonterminals: ["e", "C"], alternatives: [expression, hole, application]};

function fixture(t, auto = true) {
  const events = {}, sent = [], targets = [], jobs = [];
  const subscribe = key => fn => {events[key] = fn;return {dispose() {}};};
  const document = {uri: {fsPath: "/model.rkt", scheme: "file"}, version: 1};
  const editor = {document, viewColumn: 1, selection: {active: integerRule.rhsRange.end}};
  const workspace = {isTrusted: true, getWorkspaceFolder: () => ({}),
    getConfiguration: () => ({get: () => auto}), onDidChangeConfiguration: subscribe("config"),
    onDidChangeTextDocument: subscribe("change"), onDidCloseTextDocument: subscribe("close")};
  const window = {activeTextEditor: editor, visibleTextEditors: [editor],
    onDidChangeActiveTextEditor: subscribe("active"), onDidChangeTextEditorSelection: subscribe("select")};
  const grammar = {onOpen: subscribe("open"), onClose: subscribe("panelClosed"), onRequestCursorBuild: subscribe("build"),
    isOpenFor: doc => doc === document,
    discover: async () => ({languages: [{name: "Tiny", nonterminals: ["n", "e"]}, lambda], rules: [integerRule, addRule]}),
    showCursor: (_doc, value, target) => {sent.push(value); targets.push(target);}};
  const stepper = {cachedRuleExample: () => undefined};
  const context = {extensionUri: {fsPath: "/extension"}, subscriptions: []};
  const query = (engine, action, filename, start, signal) => {
    assert.equal(action, "witness");
    return new Promise((resolve, reject) => jobs.push({start, signal, resolve, reject}));
  };
  registerGrammarCursor(context, {workspace, window}, grammar, stepper, query);
  t.after(() => context.subscriptions.forEach(item => item.dispose()));
  return {events, sent, targets, jobs, editor, document, workspace, window, grammar, stepper};
}
const turn = () => new Promise(resolve => setImmediate(resolve));

test("the caret in 4-9's (C e) selects the exact alternative even after its closing delimiter with automatic builds off", async t => {
  const f = fixture(t, false);
  for (const position of [point(19, 13), application.range.end]) {
    f.editor.selection.active = position;
    await f.events.open(f.editor);
    assert.equal(f.targets.at(-1), application);
    assert.deepEqual(f.sent.at(-1), {kind: "production", language: "Lambda", ...application, term: "(hole x)", atCursor: true});
  }
  f.editor.selection.active = hole.headRange.start;
  await f.events.open(f.editor);
  assert.equal(f.targets.at(-1), hole);
  f.editor.selection.active = point(22, 13); // A commented-out grammar.
  await f.events.open(f.editor);
  assert.equal(f.sent.at(-1), null);
  assert.deepEqual(f.jobs, [], "reading a BNF alternative never runs the source module");
});

test("opening a grammar-only file from the first line shows a starter while moving off the grammar clears the cursor", async t => {
  const f = fixture(t, false);
  f.grammar.discover = async () => ({languages: [lambda], rules: []});
  f.editor.selection.active = point(0, 0);
  await f.events.open(f.editor);
  assert.equal(f.targets.at(-1), expression);
  assert.equal(f.sent.at(-1).atCursor, false);
  f.editor.selection.active = point(1, 0);
  f.events.select({textEditor: f.editor});
  await new Promise(resolve => setTimeout(resolve, 200));
  assert.equal(f.sent.at(-1), null);
  assert.deepEqual(f.jobs, []);
});

test("opening a different language's CodeLens cancels the old rule search and follows its requested language", async t => {
  const f = fixture(t);
  const first = f.events.open(f.editor);
  await turn();
  await f.events.open(f.editor, {language: "Lambda"});
  assert.ok(f.jobs[0].signal.aborted);
  f.jobs[0].resolve(example);
  await first;
  assert.equal(f.targets.at(-1), expression);
  f.editor.selection.active = application.range.start;
  await f.events.open(f.editor, {language: "Lambda"});
  assert.equal(f.targets.at(-1), application);
});

test("opening the Grammar Tree on a closing RHS bracket follows its result, then reuses the witness for the LHS", async t => {
  const f = fixture(t);
  f.window.activeTextEditor = undefined; // The newly opened webview owns focus.
  const opening = f.events.open(f.editor);
  await turn();
  assert.deepEqual(f.jobs[0].start, integerRule.range.start);
  f.jobs[0].resolve(example);
  await opening;
  assert.deepEqual(f.sent.at(-1), {rule: "test integer", language: "Tiny", nonterminal: "e", side: "after",
    before: example.before, after: example.after, example: "example"});
  f.window.activeTextEditor = f.editor;
  f.editor.selection.active = point(27, 12);
  f.events.select({textEditor: f.editor});
  await new Promise(resolve => setTimeout(resolve, 200));
  assert.equal(f.sent.at(-1).side, "before");
  assert.equal(f.jobs.length, 1);
});

test("manual mode leaves model evaluation to the build button and can still reuse a known graph edge", async t => {
  const f = fixture(t, false);
  await f.events.open(f.editor);
  assert.equal(f.sent.at(-1).canBuild, true);
  assert.equal(f.jobs.length, 0);
  const building = f.events.build(f.document);
  await turn();
  f.jobs[0].resolve({found: false, message: "This example does not reach the rule."});
  await building;
  assert.match(f.sent.at(-1).message, /does not reach/);
  assert.equal(f.sent.at(-1).before, undefined);
  f.stepper.cachedRuleExample = () => ({...example, example: "stepper call on line 71"});
  await f.events.open(f.editor);
  assert.equal(f.sent.at(-1).example, "stepper call on line 71");
  assert.equal(f.jobs.length, 1);
});

test("moving off a rule or changing the source suppresses stale examples", async t => {
  const f = fixture(t);
  const first = f.events.open(f.editor);
  await turn();
  f.editor.selection.active = point(44, 0);
  await f.events.open(f.editor);
  assert.ok(f.jobs[0].signal.aborted);
  f.jobs[0].resolve(example);
  await first;
  assert.equal(f.sent.at(-1), null);
  f.editor.selection.active = integerRule.lhsRange.start;
  const next = f.events.open(f.editor);
  await turn();
  f.document.isDirty = true;
  f.document.version++;
  f.events.change({document: f.document, contentChanges: [{}]});
  f.jobs[1].resolve(example);
  await next;
  assert.ok(f.jobs[1].signal.aborted);
  assert.ok(f.sent.every(value => !value?.before));
});

test("a panel for another file and an untrusted workspace never start a cursor build", async t => {
  const f = fixture(t);
  f.workspace.isTrusted = false;
  await f.events.open(f.editor);
  f.workspace.isTrusted = true;
  f.grammar.isOpenFor = () => false;
  await f.events.open(f.editor);
  assert.deepEqual(f.jobs, []);
  assert.deepEqual(f.sent, []);
});

test("closing the panel cancels an in-flight search", async t => {
  const f = fixture(t);
  const building = f.events.open(f.editor);
  await turn();
  f.events.panelClosed(f.document);
  assert.ok(f.jobs[0].signal.aborted);
  f.jobs[0].resolve(example);
  await building;
  assert.ok(f.sent.every(value => !value?.before));
});

test("the caret selects this file's alternatives and never an inherited one at the same coordinates", () => {
  const file = "/base.rkt";
  const inherited = {...expression, production: "y", range: application.range, headRange: range(19, 3, 4), file, headFile: file};
  const extended = {...application, headRange: range(18, 3, 4)}; // [C .... (C e)] has a local head and RHS.
  const language = {name: "Extended", nonterminals: ["e", "C"], alternatives: [inherited, extended]};
  assert.equal(selectedProduction([language], point(19, 10)).alternative, extended);
  assert.equal(selectedProduction([language], point(18, 3)).alternative, extended);
  assert.equal(selectedProduction([language], point(19, 3)), undefined);
  assert.equal(selectedProduction([language], point(0, 0), undefined, true).alternative, extended);
  const onlyInherited = {...language, alternatives: [inherited]};
  assert.equal(selectedProduction([onlyInherited], point(19, 10)), undefined);
  assert.equal(selectedProduction([onlyInherited], point(0, 0), undefined, true).alternative, inherited);
});
