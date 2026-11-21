"use strict";

const {test} = require("node:test");
const assert = require("node:assert/strict");
const {registerReflexStatus} = require("../reflex-status.cjs");

const tick = () => new Promise(resolve => setImmediate(resolve));
const first = {relation: "→", range: {start: {line: 3, character: 2}}};
const next = {relation: "⇒", range: {start: {line: 8, character: 2}}};
function editor(name = "model.rkt", text = "(stepper relation term)") {
  const document = {uri: {scheme: "file", fsPath: `/workspace/${name}`}, isDirty: false, version: 1, getText: () => text};
  return {document, call: first};
}

function fixture(t, {autoBuild = true, trusted = true, inFolder = true, demoFolder = true, active = editor(), discover, grammar} = {}) {
  const events = {}, jobs = [], opened = [], notices = [], demos = [];
  const disposable = {dispose() {}};
  const on = name => fn => { events[name] = fn; return disposable; };
  const item = {...disposable, show() { this.visible = true; }, hide() { this.visible = false; }};
  const window = {
    activeTextEditor: active, createStatusBarItem: () => item,
    onDidChangeActiveTextEditor: on("focus"), onDidChangeTextEditorSelection: on("cursor"),
    showInformationMessage: msg => notices.push(msg), showErrorMessage: msg => notices.push(msg)
  };
  const workspace = {
    isTrusted: trusted, getWorkspaceFolder: () => inFolder && {}, getConfiguration: () => ({get: () => autoBuild}),
    onDidChangeTextDocument: on("edit"), onDidSaveTextDocument: on("save"), onDidGrantWorkspaceTrust: on("trust"),
    onDidChangeConfiguration: on("setting"), onDidChangeWorkspaceFolders: on("folders")
  };
  const backend = {
    onDidInvalidate: on("invalidate"),
    prepare(source, {build, choose, signal, onBuilding}) {
      const call = source.call;
      if (!build) return discover ? discover(call) : Promise.resolve(call ? {status: "available", call} : {status: "choose"});
      onBuilding();
      return new Promise((resolve, reject) => jobs.push({source, choose, signal, reject,
        finish: () => resolve({status: "ready", call: call || next}), cancel: () => resolve({status: "cancelled"})}));
    },
    async openReady(source, result) { opened.push({source, result}); return true; }
  };
  const context = {subscriptions: []};
  registerReflexStatus(context, backend, source => demos.push(source), {
    workspace, window, StatusBarAlignment: {Right: 1},
    MarkdownString: class {
      appendText(value) { this.text = value; }
      appendMarkdown(value) { this.markdown = value; }
    },
    commands: {executeCommand: (...args) => opened.push(args), registerCommand(id, handler) {return on(id)(handler);}}
  }, async () => demoFolder, grammar);
  t.after(() => context.subscriptions.forEach(entry => entry.dispose()));
  return {active, jobs, opened, notices, demos, events, item, workspace, window, backend,
    click: events['reflex.status'], focus(source) { window.activeTextEditor = source; events.focus(source); },
    configure(value) { autoBuild = value; events.setting({affectsConfiguration: name => name === "reflex.autoBuild"}); }
  };
}

test("an automatic build spins without opening a panel, then the status opens that exact result", async t => {
  const f = fixture(t);
  await tick();
  assert.match(f.item.text, /~spin.*Reflex/);
  assert.equal(f.jobs.length, 1);
  assert.equal(f.jobs[0].choose, false);
  f.events.cursor({textEditor: f.active});
  await tick();
  assert.equal(f.jobs[0].signal.aborted, false);
  f.jobs[0].finish();
  await tick();
  assert.match(f.item.text, /Open Reduction Stepper/);
  assert.deepEqual(f.opened, []);
  await f.click();
  assert.equal(f.opened[0].result.call, first);
  assert.equal(f.jobs.length, 1);
});

test("clicking a busy build queues one reveal, even after further clicks", async t => {
  const f = fixture(t);
  await tick();
  const clicks = [f.click(), f.click()];
  await tick();
  assert.equal(f.jobs.length, 1);
  f.jobs[0].finish();
  await Promise.all(clicks);
  assert.equal(f.opened.length, 1);
});

test("clicking during cold discovery waits for the latest cursor target", async t => {
  const scans = [];
  const discover = call => new Promise(resolve => scans.push(() => resolve({status: "available", call})));
  const f = fixture(t, {discover});
  await new Promise(resolve => setTimeout(resolve, 220));
  assert.match(f.item.text, /~spin.*Finding Calls/);
  const clicked = f.click();
  f.active.call = next;
  f.events.cursor({textEditor: f.active});
  scans[0]();
  await tick();
  assert.equal(f.jobs.length, 0);
  scans[1]();
  await tick();
  assert.equal(f.jobs.length, 1);
  f.jobs[0].finish();
  await clicked;
  assert.equal(f.opened[0].result.call, next);
});

test("cursor target, file, edit and trust changes discard stale completions", async t => {
  const f = fixture(t);
  await tick();
  const click = f.click();
  await tick();
  f.active.call = next;
  f.events.cursor({textEditor: f.active});
  await tick();
  assert.ok(f.jobs[0].signal.aborted);
  f.jobs[0].finish();
  await click;
  const secondEditor = editor("other.rkt");
  f.focus(secondEditor);
  await tick();
  assert.ok(f.jobs[1].signal.aborted);
  f.jobs[1].finish();
  secondEditor.document.version++;
  secondEditor.document.isDirty = true;
  f.events.edit({document: secondEditor.document, contentChanges: [{}]});
  assert.match(f.item.text, /Save/);
  assert.ok(f.jobs[2].signal.aborted);
  f.jobs[2].finish();
  await tick();
  assert.match(f.item.text, /Save/);
  assert.deepEqual(f.opened, []);
  secondEditor.document.isDirty = false;
  f.events.save(secondEditor.document);
  await tick();
  assert.equal(f.jobs.length, 4);
  f.workspace.isTrusted = false;
  f.focus(secondEditor);
  assert.equal(f.jobs[3].signal.aborted, true);
  assert.equal(f.item.visible, false);
});

test("background builds obey the setting and workspace boundary; manual builds still open", async t => {
  for (const config of [{autoBuild: false}, {inFolder: false}]) {
    const f = fixture(t, config);
    await tick();
    assert.equal(f.jobs.length, 0);
    assert.equal(f.item.tooltip.text, "Build the reduction graph and open the Reduction Stepper beside the source.");
    assert.deepEqual(f.item.tooltip.isTrusted.enabledCommands, ["reflex.views", "workbench.action.openSettings"]);
    assert.match(decodeURIComponent(f.item.tooltip.markdown), /@id:reflex.autoBuild/);
    const clicked = f.click();
    await tick();
    assert.equal(f.jobs[0].choose, true);
    f.jobs[0].finish();
    await clicked;
    assert.equal(f.opened.length, 1);
  }
  const f = fixture(t, {autoBuild: false});
  f.configure(true);
  await tick();
  assert.equal(f.jobs.length, 1);
  f.configure(false);
  assert.ok(f.jobs[0].signal.aborted);
  f.jobs[0].finish();
  await tick();
  assert.equal(f.item.tooltip.text, "Build the reduction graph and open the Reduction Stepper beside the source.");
});

test("unresolved calls wait for the chooser and a cancelled choice leaves the action available", async t => {
  const active = editor();
  active.call = undefined;
  const f = fixture(t, {active});
  await tick();
  assert.match(f.item.text, /Choose Call/);
  assert.deepEqual(f.jobs, []);
  const pick = f.click();
  await tick();
  assert.equal(f.jobs[0].choose, true);
  f.jobs[0].cancel();
  await pick;
  assert.match(f.item.text, /Choose Call/);
  const chooseAgain = f.click();
  await tick();
  f.jobs[1].finish();
  await chooseAgain;
  assert.equal(f.opened[0].result.call, next);
});

test("a failed background build offers a quiet retry, then a successful manual build opens", async t => {
  const f = fixture(t);
  await tick();
  f.jobs[0].reject(new Error("missing racket"));
  await tick();
  assert.match(f.item.text, /Retry/);
  assert.match(f.item.tooltip.text, /missing racket/);
  assert.doesNotMatch(f.item.tooltip.markdown, /missing racket/);
  assert.deepEqual(f.notices, []);
  f.events.cursor({textEditor: f.active});
  await tick();
  assert.equal(f.jobs.length, 1);
  const retry = f.click();
  await tick();
  f.jobs[1].finish();
  await retry;
  assert.equal(f.opened.length, 1);
});

test("a Racket file with no grammar or stepper can open a runnable source", async t => {
  const source = editor("empty.rkt", "#lang racket");
  let scans = 0;
  const f = fixture(t, {active: source, discover(call) { scans++; return {status: "available", call}; }});
  assert.equal(f.item.visible, true);
  assert.match(f.item.text, /Reflex: No Stepper Call/);
  f.events.cursor({textEditor: source});
  assert.equal(scans, 0);
  assert.deepEqual(f.notices, []);
  assert.deepEqual(f.jobs, []);
  await f.click(); // Dismissing the message keeps the source open.
  assert.match(f.notices[0], /\(stepper relation term\)/);

  const runnable = editor("redex-if.rkt");
  f.window.showInformationMessage = (message, create, open) => {
    assert.equal(create, "Create Stepper…");
    assert.equal(open, "Open Racket File…");
    return create;
  };
  await f.click();
  assert.deepEqual(f.opened, [["reflex.createStepper", source.document.uri]]);
  f.window.showInformationMessage = (_message, _create, open) => open;
  f.window.showOpenDialog = options => {
    assert.deepEqual(options.filters.Racket, ["rkt"]);
    return [runnable.document.uri];
  };
  f.window.showTextDocument = uri => {
    assert.equal(uri, runnable.document.uri);
    f.focus(runnable);
  };
  await f.click();
  assert.equal(f.jobs.length, 1);
  assert.match(f.item.text, /Building/);
  f.jobs[0].finish();
  await tick();
  assert.match(f.item.text, /Open Reduction Stepper/);
});

test("a source grammar opens from the toolbar even when a comment mentions the stepper", async t => {
  const text = "#lang racket\n(require redex/reduction-semantics)\n(define-language Lambda (e variable))";
  for (const comment of ["", "\n;; no stepper here"]) {
    const source = editor("4-9.rkt", text + comment);
    let scans = 0;
    const opened = [];
    const grammar = {
      async discover(document) { assert.equal(document, source.document); scans++; return {languages: [{name: "Lambda"}]}; },
      open(editor) { opened.push(editor); }
    };
    const f = fixture(t, {active: source, discover: async () => ({status: "none"}), grammar});
    await f.click();
    assert.match(f.item.text, /Open Grammar/);
    assert.deepEqual(opened, [source]);
    f.events.cursor({textEditor: source});
    await tick();
    assert.equal(scans, 1);
    assert.deepEqual(f.jobs, []);
  }
});

test("leaving a file during grammar discovery preserves the new editor's status", async t => {
  const source = editor("old.rkt", "(define-language L (n number))");
  let finish;
  const grammar = {discover: () => new Promise(resolve => { finish = resolve; }), open: assert.fail};
  const f = fixture(t, {active: source, grammar});
  assert.match(f.item.text, /Finding Grammar/);
  const pending = f.click();
  f.focus(editor("new.rkt", "#lang racket"));
  finish({languages: [{name: "L"}]});
  await pending;
  assert.match(f.item.text, /No Stepper Call/);
  assert.deepEqual(f.jobs, []);
});

test("a stepper mentioned only in a comment keeps the button visible and rescans on save", async t => {
  const source = editor("example.rkt", "#lang racket\n;; Add a stepper here");
  let scans = 0, result = {status: "none"};
  const f = fixture(t, {active: source, discover() { scans++; return result; }});
  await tick();
  assert.match(f.item.text, /No Stepper Call/);
  assert.equal(f.item.visible, true);
  f.events.cursor({textEditor: source});
  await tick();
  assert.equal(scans, 1);
  assert.deepEqual(f.jobs, []);

  source.document.version++;
  source.document.isDirty = true;
  source.document.getText = () => "(stepper relation term)";
  f.events.edit({document: source.document, contentChanges: [{}]});
  assert.match(f.item.text, /Save to Open/);
  source.document.isDirty = false;
  result = {status: "available", call: first};
  f.events.save(source.document);
  await tick();
  assert.equal(f.jobs.length, 1);
  assert.match(f.item.text, /Building/);
  f.jobs[0].finish();
  await tick();
  assert.match(f.item.text, /Open Reduction Stepper/);
});

test("the demo term opens manually and ordinary editors leave no status item", async t => {
  const f = fixture(t, {active: editor("example.term")});
  await tick();
  assert.equal(f.item.text, "$(type-hierarchy) Reflex: Open Proof Tree");
  await f.click();
  assert.deepEqual(f.demos, [f.active]);
  for (const source of [editor("README.md"), undefined]) {
    f.focus(source);
    assert.equal(f.item.visible, false);
  }
  assert.deepEqual(f.jobs, []);
  const unrelated = fixture(t, {active: editor("other.term"), demoFolder: false});
  await tick();
  assert.equal(unrelated.item.visible, false);
  await unrelated.click();
  assert.deepEqual(unrelated.demos, []);
});
