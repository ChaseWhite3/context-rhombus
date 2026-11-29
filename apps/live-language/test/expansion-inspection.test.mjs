import { after, test } from 'node:test';
import assert from 'node:assert/strict';
import { readFile } from 'node:fs/promises';
import { fileURLToPath } from 'node:url';
import { RacketService } from '../service.mjs';

const worker = new RacketService({ program: fileURLToPath(new URL('../expansion-inspection.rkt', import.meta.url)), label: 'Expansion inspector', timeoutMs: 10000 });
after(() => worker.close());
const uri = new URL('../examples/bindings.rhm', import.meta.url).href;
const inspect = (source, revision = 1, sourceUri = uri) => worker.analyze(source, revision, { uri: sourceUri });
const at = (r, line, character) => r.occurrences.some(o => o.location.range.start.line === line && o.location.range.start.character === character);

test('uses compiler registrations to distinguish expression and binding macros', async () => {
  const result = await inspect(`#lang rhombus
import rhombus/meta open
bind.macro 'AddNode($a, $b)':
  '[#'add, $a, $b]'
expr.macro 'AddNode($a, $b)':
  '[#'add, $a, $b]'
def AddNode(a, b) = AddNode(7, 10)
error("the runtime body must not run")
`);
  assert.equal(result.ok, true, result.message);
  const left = result.bindings.find(r => r.name === 'AddNode' && at(r, 6, 4));
  const right = result.bindings.find(r => r.name === 'AddNode' && at(r, 6, 20));
  assert.deepEqual([left.kind, left.space, left.phase, left.definition.range.start.line], ['transformer', 'rhombus/bind', 0, 2]);
  assert.deepEqual([right.kind, right.space, right.phase, right.definition.range.start.line], ['transformer', 'expression', 0, 4]);
  assert.notEqual(left.id, right.id);
  assert.ok(result.expansions.some(e => e.bindingId === right.id && e.code.includes('treelist')));
});

test('retains template literal origins without joining unrelated equal symbols', async () => {
  const sourceUri = new URL('../examples/symbols.rhm', import.meta.url).href;
  const result = await inspect(await readFile(new URL(sourceUri), 'utf8'), 2, sourceUri);
  assert.equal(result.ok, true, result.message);
  assert.equal(result.expansions.length, 1);
  assert.equal(result.expansions[0].name, 'MakeAdd');
  assert.equal(result.expansions[0].use.range.start.line, 24);
  assert.deepEqual(result.literalOrigins.map(o => o.location.range.start.line), [22]);
  assert.deepEqual(result.literalOrigins[0].expansionIds, [result.expansions[0].id]);
  const variable = result.bindings.find(r => r.name === 'add' && at(r, 6, 0));
  assert.ok(variable);
  assert.ok(variable.occurrences.every(o => o.location.range.start.line < 9));
});

test('preserves lexical shadowing and macro hygiene in binding identities', async () => {
  const source = await readFile(new URL(uri), 'utf8');
  const result = await inspect(source, 3);
  assert.equal(result.ok, true, result.message);
  const inner = result.bindings.find(r => r.name === 'reading' && at(r, 8, 2));
  const outer = result.bindings.find(r => r.name === 'reading' && at(r, 11, 0));
  assert.equal(inner.definition.range.start.line, 7);
  assert.equal(outer.definition.range.start.line, 5);
  assert.notEqual(inner.id, outer.id);
  const caller = result.bindings.find(r => r.name === 'result' && at(r, 20, 6));
  const introduced = result.bindings.find(r => r.name === 'result' && at(r, 17, 5));
  assert.equal(caller.definition.range.start.line, 19);
  assert.equal(introduced.definition.range.start.line, 16);
  assert.notEqual(caller.id, introduced.id);
  const twice = result.expansions.find(e => e.name === 'twice');
  assert.ok(twice.boundNames.some(b => b.name === 'result' && b.location.range.start.line === 16));
  assert.ok(twice.boundNames.every(b => b.location.range.start.line !== 19));
});

test('tracks compile-time phases, static-information registrations, and UTF-16 positions', async () => {
  const source = '#lang rhombus\r\nimport rhombus/meta open\r\nmeta:\r\n  def answer = 42\r\nexpr.macro \'Answer\':\r\n  def n = answer\r\n  \'42\'\r\ndef reading :: Int = 7\r\n["🌿",\treading, Answer]\r\n';
  const result = await inspect(source, 4);
  assert.equal(result.ok, true, result.message);
  const answer = result.bindings.find(r => r.name === 'answer' && at(r, 5, 10));
  assert.equal(answer.phase, 1);
  assert.equal(answer.definition.range.start.line, 3);
  const useColumn = source.split('\r\n')[8].indexOf('reading');
  const reading = result.bindings.find(r => r.name === 'reading' && at(r, 8, useColumn));
  assert.equal(reading.phase, 0);
  assert.ok(result.bindings.some(r => r.name === 'reading' && r.space === 'rhombus/statinfo'));
});

test('resolves relative imports from the edited file, reports errors, then recovers', async () => {
  const tutorialUri = new URL('../../../tutorials/1-toy-requirement/translate.rhm', import.meta.url).href;
  const imported = await inspect('#lang rhombus\nimport "binding.rhm" open\nAddNode(7, 10)\n', 5, tutorialUri);
  assert.equal(imported.ok, true, imported.message);
  assert.ok(imported.bindings.some(r => r.name === 'AddNode' && r.space === 'expression'));
  const broken = await inspect('#lang rhombus\nmissing_name\n', 6);
  assert.equal(broken.ok, false);
  assert.deepEqual(broken.bindings, []);
  const repaired = await inspect('#lang rhombus\ndef repaired = 7\nrepaired\n', 7);
  assert.equal(repaired.ok, true, repaired.message);
  assert.equal(repaired.revision, 7);
});
