import { after, test } from 'node:test';
import assert from 'node:assert/strict';
import { fileURLToPath } from 'node:url';
import { RacketService } from '../service.mjs';
const service = new RacketService({ program: fileURLToPath(new URL('../inference-inspection.rkt', import.meta.url)), timeoutMs: 10000 });
after(() => service.close());
const check = (body, revision = 1) => service.analyze(`#lang rhombus\ndef subject = ${body}\n`, revision);
const macro = `#lang rhombus
import: rhombus/meta open
expr.macro 'twice($f, $x)':
  '$f($f($x))'
def subject = fun (f, x):
  twice(f, x)
`;

test('two calls constrain the same function and carry distinct result unknowns', async () => {
  const r = await check('fun (f, x): f(f(x))');
  assert.equal(r.ok, true, r.message);
  assert.equal(r.type, '(αf, αx) → β2');
  assert.deepEqual(r.constraints, ['αf <: (αx) → β1', 'αf <: (β1) → β2']);
  assert.equal(r.bounds.find(b => b.variable === 'αf').upper, '[(αx) → β1] ∧ [(β1) → β2]');
  assert.deepEqual(r.steps[0].context.map(b => [b.name, b.type]), [['f', 'αf'], ['x', 'αx']]);
  // Snapshots must not be updated in place by later constraints.
  assert.deepEqual(r.steps[0].constraints, []);
  assert.equal(r.steps[0].bounds[0].upper, '⊤');
});

test('actual macro expansion changes the inferred constraints', async () => {
  const twice = await service.analyze(macro, 2);
  assert.equal(twice.ok, true, twice.message);
  assert.match(twice.expanded, /#%app\s+f\s+\(#%app f x\)/);
  const once = await service.analyze(macro.replace("'$f($f($x))'", "'$f($x)'"), 3);
  assert.equal(once.ok, true, once.message);
  assert.equal(once.type, '(αf, αx) → β1');
  assert.deepEqual(once.constraints, ['αf <: (αx) → β1']);
});

test('a conditional joins branch results using lower bounds', async () => {
  const r = await check('fun (flag):\n  if flag\n  | 7\n  | "seven"');
  assert.equal(r.ok, true, r.message);
  assert.equal(r.bounds.find(b => b.variable === 'β1').lower, 'Int ∨ String');
  const same = await check('fun (flag):\n  if flag\n  | 7\n  | 10');
  assert.equal(same.bounds.find(b => b.variable === 'β1').lower, 'Int');
});

test('shadowed parameters keep distinct identities and function inputs reverse constraints', async () => {
  const r = await check('fun (x):\n  (fun (x): x)(7)');
  assert.equal(r.ok, true, r.message);
  const scope = r.steps.find(s => s.context.filter(b => b.name === 'x').length === 2).context;
  assert.equal(new Set(scope.map(b => b.binding)).size, 2);
  assert.deepEqual(scope.map(b => b.type), ['αx', 'αx·2']);
  assert.ok(r.constraints.includes('Int <: αx·2'));
  assert.ok(r.constraints.includes('Int <: β1'));
  assert.equal(r.bounds.find(b => b.variable === 'αx').lower, '⊥');
});

test('hygiene preserves the caller binding through a macro-introduced namesake', async () => {
  const r = await service.analyze(`#lang rhombus
import: rhombus/meta open
expr.macro 'with_local($body)':
  'block:
     def x = 42
     $body'
def subject = fun (x):
  with_local(x)
`, 5);
  assert.equal(r.ok, true, r.message);
  assert.equal(r.type, '(αx) → αx');
});

test('new lower evidence must satisfy previously stored upper requirements', async () => {
  const r = await check('fun ():\n  (fun (f): f(7))(3)');
  assert.equal(r.ok, false);
  assert.match(r.message, /Cannot satisfy Int <:/);
  assert.deepEqual(r.steps, []);
  assert.deepEqual(r.bounds, []);
  const joined = await check('fun (flag):\n  def callee = (if flag | (fun (x): x) | "bad")\n  callee(7)');
  assert.equal(joined.ok, false);
  assert.match(joined.message, /Cannot satisfy String <:/);
});

test('cyclic symbolic bounds terminate without promising a simplified type', async () => {
  const r = await check('fun (f): f(f)');
  assert.equal(r.ok, true, r.message);
  assert.deepEqual(r.constraints, ['αf <: (αf) → β1']);
  assert.ok(r.bounds.find(b => b.variable === 'αf').upper.includes('αf'));
});

test('source ranges are UTF-16 and checking never runs the module body', async () => {
  const source = '#lang rhombus\n// 🌱\ndef subject = fun (x): x\nerror("runtime reached")\n';
  const r = await service.analyze(source, 8);
  assert.equal(r.ok, true, r.message);
  for (const b of r.steps.flatMap(s => s.context)) assert.equal(source.slice(b.range.start, b.range.end), b.name);
  assert.equal(r.type, '(αx) → αx');
});

test('external helpers are inferred once and shared monomorphically', async () => {
  const r = await service.analyze(`#lang rhombus
def identity = fun (x): x
def subject = fun ():
  identity(7)
  identity("seven")
`, 9);
  assert.equal(r.ok, true, r.message);
  const params = r.bounds.filter(b => b.variable.startsWith('αx'));
  assert.equal(params.length, 1);
  assert.equal(params[0].lower, 'Int ∨ String');
});

test('unsupported code and incomplete edits fail clearly and recover', async () => {
  const unknown = await check('fun (x): println(x)');
  assert.equal(unknown.ok, false);
  assert.match(unknown.message, /Unsupported/);
  const bad = await check('fun (x): (', 10);
  assert.equal(bad.ok, false);
  assert.equal(bad.stage, 'expand');
  const fixed = await check('fun (x): x', 11);
  assert.equal(fixed.ok, true, fixed.message);
  assert.equal(fixed.revision, 11);
  assert.equal(fixed.type, '(αx) → αx');
});
