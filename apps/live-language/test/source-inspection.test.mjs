import { after, test } from 'node:test';
import assert from 'node:assert/strict';
import { fileURLToPath } from 'node:url';
import { RacketService } from '../service.mjs';

const reader = new RacketService({ program: fileURLToPath(new URL('../source-inspection.rkt', import.meta.url)), label: 'Rhombus source reader' });
after(() => reader.close());
const inspect = (source, revision = 1) => reader.analyze(source, revision);

test('reads literal forms without executing code or resolving variable bindings', async () => {
  const result = await inspect(`#lang rhombus
import "file-that-does-not-exist.rhm"
def add = error("must not execute")
add
#'add
[#'#{hello-world}, #'~mode]
`);
  assert.equal(result.ok, true, result.message);
  assert.deepEqual(result.literals.map(l => [l.kind, l.name, l.spelling]), [
    ['symbol', 'add', "#'add"], ['symbol', 'hello-world', "#'#{hello-world}"], ['keyword', 'mode', "#'~mode"],
  ]);
  assert.ok(result.literals.every(l => l.quoted === false));
});

test('ignores strings and all shrubbery comment forms, including commented groups', async () => {
  const result = await inspect(`#lang rhombus
"#'string"
// #'line_comment
/* #'block_comment /* #'nested_comment */ */
#// #'group_comment
#'real
`);
  assert.equal(result.ok, true, result.message);
  assert.deepEqual(result.literals.map(l => l.name), ['real']);
});

test('distinguishes symbol forms inside quotations from ordinary source literals', async () => {
  const result = await inspect(`#lang rhombus
import rhombus/meta open
expr.macro 'MakeAdd($a, $b)':
  '[#'add, $a, $b]'
match [#'add, 1, 2]
| [#'add, a, b]: a + b
`);
  assert.equal(result.ok, true, result.message);
  assert.deepEqual(result.literals.map(l => [l.name, l.quoted]), [['add', true], ['add', false], ['add', false]]);
});

test('source ranges use UTF-16 columns with CRLF, tabs, Unicode, and escaped names', async () => {
  const source = '#lang rhombus\r\n["🌿",\t#\'#{|a b|}, #\'λ]\r\n';
  const result = await inspect(source);
  assert.equal(result.ok, true, result.message);
  const line = source.split('\r\n')[1];
  for (const literal of result.literals) {
    assert.equal(literal.range.start.line, 1);
    assert.equal(literal.range.end.line, 1);
    assert.equal(line.slice(literal.range.start.character, literal.range.end.character), literal.spelling);
  }
  assert.deepEqual(result.literals.map(l => l.name), ['a b', 'λ']);
});

test('incomplete source returns no guessed literals and the next revision recovers', async () => {
  const invalid = await inspect("#lang rhombus\n[#'add,\n", 20);
  assert.equal(invalid.ok, false);
  assert.deepEqual(invalid.literals, []);
  const valid = await inspect("#lang rhombus\n[#'banana]\n", 21);
  assert.equal(valid.ok, true, valid.message);
  assert.equal(valid.revision, 21);
  assert.deepEqual(valid.literals.map(l => l.name), ['banana']);
});
