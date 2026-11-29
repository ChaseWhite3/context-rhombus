import { after, test } from 'node:test';
import assert from 'node:assert/strict';
import { RacketService } from '../service.mjs';

const service = new RacketService();
after(() => service.close());

test('subtraction pops right first and preserves the operand roles', async () => {
  const result = await service.analyze('10 - 3', 1);
  assert.equal(result.ok, true, result.message);
  assert.equal(result.result, '7');
  assert.deepEqual(result.stack, ['7']);
  assert.deepEqual(result.trace[2].before, ['3', '10']);
  assert.deepEqual(result.trace[2].after, ['7']);
  assert.equal(result.events[0].rule, 'subtract');
  assert.match(result.events[0].after, /#'subtract/);
});

test('nested expression is expanded by Rhombus and compiled in postorder', async () => {
  const result = await service.analyze('2 * (3 + 4)', 2);
  assert.equal(result.result, '14');
  assert.deepEqual(result.instructions, [['PUSH', '2'], ['PUSH', '3'], ['PUSH', '4'], ['ADD'], ['MULTIPLY']]);
  assert.deepEqual(result.events.map(e => e.rule), ['multiply', 'leaf', 'parentheses', 'add', 'leaf', 'leaf']);
  assert.equal(result.source.slice(result.events[3].range.start, result.events[3].range.end), '3 + 4');
  assert.deepEqual(result.trace[3].after, ['7', '2']);
});

test('an incomplete edit retains reached expansion events; the next edit recovers', async () => {
  const broken = await service.analyze('10 - (2 + )', 3);
  assert.equal(broken.ok, false);
  assert.equal(broken.stage, 'expand');
  assert.ok(broken.events.some(e => e.rule === 'subtract'));
  assert.equal(broken.result, undefined);
  const fixed = await service.analyze('10 - (2 + 3)', 4);
  assert.equal(fixed.result, '5');
  assert.equal(fixed.revision, 4);
});

test('unsupported grammar does not quietly evaluate an untransformed expression', async () => {
  const result = await service.analyze('2 + 3 * 4', 5);
  assert.equal(result.ok, false);
  assert.equal(result.stage, 'grammar');
  assert.match(result.message, /parentheses/);
});

test('numbers retain exactness beyond JavaScript integer precision', async () => {
  const result = await service.analyze('9007199254740993 + 1', 6);
  assert.equal(result.result, '9007199254740994');
  assert.deepEqual(result.stack, [result.result]);
});

test('multiple requests keep their own source, revision and result', async () => {
  const results = await Promise.all([
    service.analyze('3 - 10', 100),
    service.analyze('(8 - 3) * (2 + 4)', 101),
    service.analyze('42', 102),
  ]);
  assert.deepEqual(results.map(r => [r.revision, r.result]), [[100, '-7'], [101, '30'], [102, '42']]);
  for (const r of results) assert.deepEqual(r.stack, [r.result]);
});

test('the arithmetic input does not accept arbitrary program text', async () => {
  const result = await service.analyze('println("hello")', 7);
  assert.equal(result.ok, false);
  assert.equal(result.events.length, 0);
});
