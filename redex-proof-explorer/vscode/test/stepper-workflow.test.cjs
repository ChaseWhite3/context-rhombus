"use strict";

const {test} = require("node:test");
const assert = require("node:assert/strict");
const fs = require("node:fs/promises");
const os = require("node:os");
const path = require("node:path");
const {createHash} = require("node:crypto");
const {registerStepperWorkflow} = require("../stepper-workflow.cjs");

const source = "#lang racket\n(require redex/reduction-semantics)\n(define-language L (e a b))\n";
const input = {language: "L", nonterminal: "e", term: "a", before: "a", after: "b"};
const planned = {mode: "example", summary: "Change a to b.", snippet: "\n(module+ main\n  (stepper step 'a))\n", callLine: 2, callCharacter: 2};
const uri = fsPath => ({scheme: "file", fsPath, toString: () => "file://" + fsPath});

async function fixture(t) {
  const dir = await fs.mkdtemp(path.join(os.tmpdir(), "reflex-review-"));
  t.after(() => fs.rm(dir, {recursive: true, force: true}));
  const file = path.join(dir, "grammar.rkt");
  await fs.writeFile(file, source);
  let text = source;
  const errors = [], actions = [], choices = [], terms = [], notices = [], handlers = new Map(), panels = [];
  const folder = {uri: uri(dir), name: "tutorial"};
  const document = {uri: uri(file), isDirty: false, version: 1, getText: () => text,
    positionAt(offset) {const lines = text.slice(0, offset).split("\n");return {line: lines.length-1, character: lines.at(-1).length};},
    async save() {await fs.writeFile(file, text); this.isDirty = false; return true;}};
  const editor = {document, viewColumn: 1, async edit(fn) {
    fn({insert(at, addition) {assert.deepEqual(at, document.positionAt(text.length)); text += addition;}});
    document.version++; document.isDirty = true; return true;
  }};
  const context = {extensionUri: uri(path.resolve(__dirname, "..")), subscriptions: []};
  const vscode = {Uri: {file: uri}, ViewColumn: {One: 1, Beside: -2}, Range: class {},
    workspace: {isTrusted: true, workspaceFolders: [folder], getWorkspaceFolder: () => folder, openTextDocument: async () => document,
      asRelativePath: () => "grammar.rkt"},
    commands: {registerCommand(id, callback) {handlers.set(id, callback);return {dispose(){}};},
      executeCommand: async (...args) => actions.push(args)},
    window: {activeTextEditor: editor, visibleTextEditors: [editor], showTextDocument: async () => editor,
      tabGroups: {all: [{viewColumn: 1}, {viewColumn: 2}], activeTabGroup: {viewColumn: 2}},
      showQuickPick: async items => {const label = choices.shift(); return items.find(item => item.label === label);},
      showInputBox: async () => terms.shift(),
      showErrorMessage: async text => errors.push(text), showInformationMessage: async text => notices.push(text),
      showWarningMessage: async text => {notices.push(text);return undefined;},
      createWebviewPanel(_type, _title, column) {
        let receive, disposed;
        const panel = {column, webview: {html: "", postMessage: async () => true, onDidReceiveMessage(fn) {receive=fn;}},
          onDidDispose(fn) {disposed=fn;}, dispose() {disposed();}, click: action => receive({action})};
        panels.push(panel); return panel;
      }}
  };
  const pending = {id: "draft", file: "grammar.rkt", sourceHash: createHash("sha256").update(source).digest("hex"),
    input, ...planned};
  const cleared = [], bridge = {listPendingStepperDrafts: async () => [pending],
    readPendingStepperDraft: async (_context, _folder, id) => id === pending.id ? pending : undefined,
    clearPendingStepperDraft: async (_context, _folder, id) => cleared.push(id)};
  const queries = [];
  const query = async (_engine, action, _file, args) => {
    queries.push({action, args});
    return action === "inspect" ? {relations: [], languages: [{name: "L", nonterminals: ["e"]}], existingCalls: []} : planned;
  };
  const setups = [];
  registerStepperWorkflow(context, vscode, bridge, query, (...args) => setups.push(args));
  t.after(() => context.subscriptions.forEach(x => x.dispose()));
  return {file, vscode, document, setups, actions, choices, terms, errors, panels, queries, notices, cleared, pending,
    run: (command,...args) => handlers.get(command)(...args)};
}

test("guided example previews before editing, and the run button targets the appended call", async t => {
  const f = await fixture(t);
  f.choices.push("Guided draft");
  f.terms.push("a","b");
  await f.run("reflex.createStepper", f.document.uri, {term: "a", language: "L", nonterminal: "e"});
  assert.deepEqual(f.queries.at(-1).args, input);
  assert.equal(f.document.getText(), source);
  assert.equal(f.panels[0].column, 2, "drafts opened from a Grammar Tree reuse its editor group");
  assert.match(f.panels[0].webview.html, /Add, Save and Open Reduction Stepper/);
  const originalEnd = f.document.positionAt(source.length);
  await f.panels[0].click("run");
  assert.equal(await fs.readFile(f.file, "utf8"), source + planned.snippet);
  assert.deepEqual(f.actions, [["reflex.openStepperCall", f.document.uri,
    {line: originalEnd.line + planned.callLine, character: 2, version: 2}]]);
  assert.deepEqual(f.errors, []);
});

test("MCP reviews regenerate the proposal and clear only an applied record", async t => {
  const f = await fixture(t);
  await f.run("reflex.reviewStepperDraft");
  await f.panels[0].click("cancel");
  assert.deepEqual(f.cleared, []);
  await f.run("reflex.reviewStepperDraft", f.vscode.workspace.workspaceFolders[0].uri, f.pending.id);
  await f.panels[1].click("insert");
  assert.deepEqual(f.cleared, ["draft"]);
  assert.equal(f.document.isDirty, true);
  assert.equal(await fs.readFile(f.file, "utf8"), source);
  assert.deepEqual(f.actions, []);
});

test("a changed model or mismatched queued snippet cannot be applied", async t => {
  const f = await fixture(t);
  f.pending.snippet += "\n(error 'wrong)";
  await f.run("reflex.reviewStepperDraft");
  assert.equal(f.panels.length, 0);
  f.pending.snippet = planned.snippet;
  await f.run("reflex.reviewStepperDraft");
  await fs.appendFile(f.file, ";; newer source\n");
  await f.panels[0].click("run");
  assert.match(f.errors.at(-1), /source changed/i);
  assert.equal(f.document.getText(), source);
  assert.deepEqual(f.cleared, []);
  assert.deepEqual(f.actions, []);
});

test("the chat path opens setup with a source-bound draft and waits before opening Chat", async t => {
  const f = await fixture(t);
  f.choices.push("Draft with MCP Chat");
  await f.run("reflex.createStepper", f.document.uri, {language:"L", nonterminal:"e", term:"a"});
  assert.deepEqual(f.actions, []);
  const [[folder, document, prompt]] = f.setups;
  assert.equal(folder, f.vscode.workspace.workspaceFolders[0]);
  assert.equal(document, f.document);
  for (const word of ["grammar.rkt","inspect_stepper_source","propose_stepper",'"term":"a"'])
    assert.ok(prompt.includes(word));
  assert.deepEqual(f.queries, []);
  assert.deepEqual(f.panels, []);
});
