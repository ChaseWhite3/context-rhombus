import { after, test } from 'node:test';
import assert from 'node:assert/strict';
import { readFile } from 'node:fs/promises';
import { fileURLToPath } from 'node:url';
import { RacketService } from '../service.mjs';

const source = await readFile(new URL('../examples/occurrence.rkt', import.meta.url), 'utf8');
const service = new RacketService({ program: fileURLToPath(new URL('../occurrence-inspection.rkt', import.meta.url)), timeoutMs: 10000 });
after(() => service.close());
const types = (result, branch) => result.model[branch].uses.map(u => u.type);

test('a macro-generated if has genuine occurrence types and source locations', async () => {
  const r = await service.analyze(source, 1, { action: 'check' });
  assert.equal(r.ok, true, r.message);
  assert.deepEqual(types(r, 'test'), ['(U Integer String)']);
  assert.deepEqual(types(r, 'yes'), ['Integer']);
  assert.deepEqual(types(r, 'no'), ['String']);
  assert.match(r.expanded, /if \(#%app integer\? value\)/);
  for (const branch of Object.values(r.model)) for (const use of branch.uses) {
    assert.equal(source.slice(use.range.start, use.range.end), 'value');
  }
  assert.equal(r.runtime, null);
});

test('negation swaps facts, while a failed conjunction still permits integers', async () => {
  const inverted = source.replace('(integer? value)', '(not (integer? value))')
    .replace('(+ value 1)\n    (string-length value)', '(string-length value)\n    (+ value 1)');
  const neg = await service.analyze(inverted, 2);
  assert.equal(neg.ok, true, neg.message);
  assert.deepEqual(types(neg, 'yes'), ['String']);
  assert.deepEqual(types(neg, 'no'), ['Integer']);
  const conjunction = source.replace('String) Integer)', 'String) (U Integer String))')
    .replace('(integer? value)', '(and (integer? value) (positive? value))')
    .replace('(string-length value)', 'value');
  const both = await service.analyze(conjunction, 3);
  assert.equal(both.ok, true, both.message);
  assert.deepEqual(types(both, 'test'), ['(U Integer String)', 'Integer']);
  assert.deepEqual(types(both, 'no'), ['(U Integer String)']);
  const broken = await service.analyze(conjunction.replace('    value))', '    (string-length value)))'), 4);
  assert.equal(broken.ok, false);
  assert.match(broken.message, /Type Checker/);
  assert.equal(broken.model, null);
});

test('disjunction retains a union in one branch and eliminates both alternatives in the other', async () => {
  const disjunction = source.replace('(U Integer String) Integer', '(U Integer String Boolean) (U Integer String)')
    .replace('(integer? value)', '(or (integer? value) (string? value))')
    .replace('(+ value 1)', '(ann value (U Integer String))')
    .replace('(string-length value)', '(if value "true" "false")');
  const r = await service.analyze(disjunction, 5);
  assert.equal(r.ok, true, r.message);
  assert.deepEqual(types(r, 'yes'), ['(U Integer String)']);
  assert.deepEqual(types(r, 'no'), ['Boolean']);
});

test('changing the macro changes the actual expanded branch order', async () => {
  const reversed = source.replace('(if test yes no)', '(if (not test) no yes)');
  const r = await service.analyze(reversed, 6);
  assert.equal(r.ok, true, r.message);
  assert.equal(r.model.test.code, '(not (integer? value))');
  assert.deepEqual(types(r, 'yes'), ['String']);
  assert.equal(r.model.yes.code, '(string-length value)');
  assert.deepEqual(types(r, 'no'), ['Integer']);
});

test('lexical identity excludes a shadowed variable and offsets handle UTF-16', async () => {
  const edited = source.replace(';; The macro', ';; 🌱 The macro')
    .replace('(+ value 1)', '(let ([value "shadow"]) (string-length value))');
  const r = await service.analyze(edited, 7);
  assert.equal(r.ok, true, r.message);
  assert.deepEqual(r.model.yes.uses, []);
  for (const use of [...r.model.test.uses, ...r.model.no.uses]) {
    assert.equal(edited.slice(use.range.start, use.range.end), 'value');
  }
});

test('checking does not run the body; explicit samples run checked code', async () => {
  const withError = source + '\n(error "runtime was reached")\n';
  const checked = await service.analyze(withError, 8, { action: 'check' });
  assert.equal(checked.ok, true, checked.message);
  const ran = await service.analyze(withError, 9, { action: 'run', sample: 7 });
  assert.equal(ran.ok, true);
  assert.equal(ran.runtime.ok, false);
  assert.match(ran.runtime.message, /runtime was reached/);
  for (const [sample, expected] of [[7, '8'], ['hello', '5']]) {
    const r = await service.analyze(source, 10, { action: 'run', sample });
    assert.equal(r.runtime.ok, true, r.runtime.message);
    assert.equal(r.runtime.result, expected);
  }
});

test('type errors and incomplete edits recover without stale types', async () => {
  const bad = await service.analyze(source.replace('(integer? value)', '(string? value)'), 11);
  assert.equal(bad.ok, false);
  assert.match(bad.message, /Type Checker/);
  assert.ok(bad.diagnostics.length);
  assert.equal(bad.model, null);
  const unfinished = await service.analyze(source + '(', 12);
  assert.equal(unfinished.ok, false);
  const fixed = await service.analyze(source, 13);
  assert.equal(fixed.ok, true, fixed.message);
  assert.equal(fixed.revision, 13);
  assert.deepEqual(types(fixed, 'yes'), ['Integer']);
  const untyped = await service.analyze(source.replace('typed/racket/base', 'racket/base'), 14);
  assert.equal(untyped.ok, false);
  assert.match(untyped.message, /#lang typed/);
});
