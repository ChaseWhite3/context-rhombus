"use strict";

const {test} = require("node:test");
const assert = require("node:assert/strict");
const path = require("node:path");
const {registerSpaceCompletion} = require("../space-completion.cjs");

const extension = path.resolve(__dirname, "..");
const file = path.resolve(extension, "../../tutorials/2-reduction-languages/allegory/completion-test.rhm");
const source = `#lang rhombus
import:
  rhombus/meta open
  "allegory-space.rhm" open
relation.macro 'routes': 'R'
relation.macro '$left followed_by $right': '$left then $right'
def routes = 42
def chosen = allegory(R then S)
def checked :: RelationTerm = chosen
`;

// Exercise the registered provider on an unsaved buffer, with a path used
// only to resolve relative imports. No completion-test.rhm exists on disk.
function fixture(query) {
  let provider, text = "";
  const document = {
    uri: {fsPath: file}, version: 0, isDirty: true,
    getText: () => text, offsetAt: offset => offset,
    getWordRangeAtPosition(offset) {
      const start = offset - (text.slice(0, offset).match(/[\w]+$/u)?.[0].length || 0);
      const end = offset + (text.slice(offset).match(/^[\w]+/u)?.[0].length || 0);
      if (start !== end) return {start, end};
    }
  };
  const workspace = {isTrusted: true, getWorkspaceFolder: () => ({}),
    onDidCloseTextDocument() {}, onDidSaveTextDocument() {}};
  const api = {workspace,
    languages: {registerCompletionItemProvider(selector, value) {provider = value;}},
    CompletionItem: class { constructor(label) {this.label = label;} },
    SnippetString: class { constructor(value) {this.value = value;} },
    CompletionItemKind: {Variable: 1, Function: 2}, CompletionTriggerKind: {TriggerCharacter: 1}};
  registerSpaceCompletion({extensionUri: {fsPath: extension}, subscriptions: []}, api, query);
  return {
    workspace,
    complete(input) {
      const cursor = input.indexOf("▏");
      text = input.replace("▏", "");
      document.version++;
      return provider.provideCompletionItems(document, cursor, {}, {});
    }
  };
}

test("unfinished math, relation, and host operands use their compiler bindings", async () => {
  const f = fixture();
  const math = await f.complete(source + "math(▏");
  assert.deepEqual(math.map(i => i.label.label).sort(), ["allegory", "host"]);
  const relation = await f.complete(source + '// 🙂 )\r\nmath(allegory(R followed_by ro▏utes))');
  assert.deepEqual(relation.map(i => i.label.label).sort(), ["R", "S", "host", "routes"]);
  assert.equal(relation.find(i => i.label.label === "routes").detail, "relation operand");
  const call = relation.find(i => i.label.label === "host");
  assert.equal(call.label.description, "Expected a relation operand.");
  assert.equal(call.insertText.value, "host($0)");
  assert.equal(call.command.command, "editor.action.triggerSuggest");
  const host = await f.complete(source + "math(allegory(R followed_by host(▏");
  const item = name => host.find(i => i.label.label === name);
  assert.equal(item("chosen").label.description, "Expected a Rhombus expression producing a RelationTerm.");
  assert.equal(item("checked").detail, "expression · RelationTerm");
  assert.equal(item("chosen").detail, "expression · RelationTerm");
  assert.equal(item("routes").detail, "expression · expected RelationTerm");
  assert.ok(item("chosen").sortText < item("routes").sortText);
  assert.ok(!item("then"));
});

test("local bindings stay scoped and quoted text produces no completions", async () => {
  const f = fixture();
  const local = source + "block:\n  relation.macro 'inside': 'S'\n  allegory(R then ";
  assert.ok((await f.complete(local + "▏")).some(i => i.label.label === "inside"));
  assert.ok(!(await f.complete(local + "S)\nallegory(R then ▏")).some(i => i.label.label === "inside"));
  assert.equal(await f.complete(source + '// allegory(R then ▏'), undefined);
});

test("a separately authored Rhombus macro supplies its own operand hint", async () => {
  const f = fixture();
  const otherLanguage = `#lang rhombus
import:
  rhombus/meta open
  "../../../rhombus-redex/operand-completion.rhm" open
def morning = 9
expr.macro 'schedule($(name :: Identifier))':
  report_operand(name, "expression", "Choose a start time.",
                 ~accepts: fun (id): syntax_meta.equal_binding(id, 'morning'))
  name
`;
  const items = await f.complete(otherLanguage + "schedule(▏");
  assert.deepEqual(items.map(i => i.label), [{label: "morning", detail: "", description: "Choose a start time."}]);
});

test("an infix position stays empty and a locally shadowed host is a plain operand", async () => {
  const f = fixture();
  assert.equal(await f.complete(source + "allegory(R ▏)"), undefined);
  const scoped = source + "block:\n  relation.macro 'host': 'R'\n  allegory(R followed_by ▏)";
  const shadow = (await f.complete(scoped)).find(i => i.label.label === "host");
  assert.ok(shadow);
  assert.equal(shadow.insertText, undefined);
  assert.equal(shadow.command, undefined);
});

test("prefix edits share a query, stale responses and untrusted workspaces produce no items", async () => {
  let resolve, started, calls = 0;
  const running = new Promise(done => {started = done;});
  const f = fixture(() => {calls++; started(); return new Promise(done => {resolve = done;});});
  const pending = f.complete(source + "allegory(R then ▏)");
  const latest = f.complete(source + "allegory(R then r▏)");
  await running;
  assert.equal(calls, 1);
  resolve({space: "relation", items: [{name: "routes"}]});
  assert.equal(await pending, undefined);
  assert.equal((await latest)[0].label, "routes");
  f.workspace.isTrusted = false;
  assert.equal(await f.complete(source + "math(▏)"), undefined);
  assert.equal(calls, 1);
});

const dfam = '#lang rhombus\nimport:\n  "allegory-space.rhm" open\n  "dfam-pitch-cv.rhm" open\n';

test("DFAM next steps use inferred endpoints, including inside a saved composition", async () => {
  const f = fixture();
  const results = await f.complete(dfam + "allegory(active_knob then ▏)");
  const byName = new Map(results.map(i => [i.label.label, i]));
  assert.equal(byName.get("knob_setting").detail, "PitchKnob → KnobPosition");
  assert.equal(byName.get("knob_voltage").detail, "PitchKnob → PitchCV");
  assert.ok(!byName.has("pitch_cv"));
  assert.ok(byName.get("host").sortText > byName.get("knob_setting").sortText);

  const middle = await f.complete(dfam + "allegory(SequencerStep -> PitchCV, active_knob then ▏ then pitch_cv)");
  const ranked = middle.toSorted((a, b) => a.sortText.localeCompare(b.sortText));
  assert.equal(ranked[0].label.label, "knob_setting");
  const grouped = await f.complete(dfam + "math(allegory((active_knob then knob_setting) then ▏))");
  assert.equal(grouped.find(i => i.label.label === "pitch_cv").detail, "KnobPosition → PitchCV");
});

test("destination offers complete insertable paths and respects visible shortcuts", async () => {
  const f = fixture();
  const ranked = (await f.complete(dfam + "allegory(SequencerStep -> PitchCV, active_knob then ▏)"))
    .toSorted((a, b) => a.sortText.localeCompare(b.sortText));
  assert.equal(ranked[0].label.label, "knob_voltage");
  assert.equal(ranked[1].label.label, "knob_setting then pitch_cv");

  const primitives = dfam.replace('"dfam-pitch-cv.rhm" open', '"dfam-pitch-cv.rhm":\n    except: knob_voltage\n    open');
  const items = await f.complete(primitives + "allegory(SequencerStep -> PitchCV, ac▏)");
  const route = items.find(i => i.label.label === "active_knob then knob_setting then pitch_cv");
  assert.equal(route.detail, "SequencerStep → PitchKnob → KnobPosition → PitchCV");
  assert.deepEqual(route.range, {start: primitives.length + "allegory(SequencerStep -> PitchCV, ".length,
    end: primitives.length + "allegory(SequencerStep -> PitchCV, ac".length});
  assert.ok(!items.some(i => i.label.label.includes("knob_voltage")));

  const shadow = await f.complete(dfam + "block:\n  relation.macro 'knob_voltage': 'pitch_cv'\n  allegory(active_knob then ▏)");
  assert.ok(!shadow.some(i => i.label.label === "knob_voltage"));
});
