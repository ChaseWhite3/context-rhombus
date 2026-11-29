import { after, test } from 'node:test';
import assert from 'node:assert/strict';
import { readFile } from 'node:fs/promises';
import { existsSync } from 'node:fs';
import path from 'node:path';
import { homedir } from 'node:os';
import { fileURLToPath } from 'node:url';
import { RacketService } from '../service.mjs';
import { EventReviewService } from '../event-review.mjs';
import { applySuggestion, commentStatus, isCurrent, makeComment } from '../src/event-review-state.ts';

const source = await readFile(new URL('../examples/event-review.rhm', import.meta.url), 'utf8');
const fixed = source.replace('silence[Subj:', 'silence[Acc:');
const service = new RacketService({ program: fileURLToPath(new URL('../event-review-inspection.rkt', import.meta.url)), timeoutMs: 10000 });
after(() => service.close());
const check = (text = source, simulator = 'simulator-1') => service.analyze(text, 1, { simulator });

test('role correction expands actual Rhombus and changes relational selection, commands and world', async () => {
  const before = await check();
  assert.equal(before.ok, true, before.message);
  assert.deepEqual(before.selectedPairs, []);
  assert.deepEqual(before.commands, []);
  assert.match(before.expanded, /#%app\s+event\s+'"silence"\s+'"Subj"/);
  const after = await check(fixed);
  assert.equal(after.ok, true, after.message);
  assert.deepEqual(after.selectedPairs, [['alarm-1', 'simulator-1']]);
  assert.deepEqual(after.commands, ['stop-alarm alarm-1 simulator-1']);
  assert.deepEqual(after.world.filter(w => w.state === 'silent'), [{ state: 'silent', alarm: 'alarm-1', simulator: 'simulator-1' }]);
  assert.ok(after.trace.some(t => t.rule === 'converse: reverse the edges'));
  assert.ok(after.trace.some(t => t.rule === 'CCG: forward application'));
  assert.ok(after.trace.some(t => t.phase === 'interpret'));
  assert.equal(after.trace.at(-1).phase, 'done');
  assert.match(after.macro.source, /expr.macro 'event/);
});

test('syntax ranges select the actual role tokens including UTF-16 comments and CRLF', async () => {
  const input = source.replace('// Review:', '// 🌱 Review:').replaceAll('\n', '\r\n');
  const r = await check(input);
  assert.equal(r.ok, true, r.message);
  for (const e of r.events) {
    for (const [field, expected] of Object.entries({ verb: e.verb, role: e.role, target: e.target.replace('-', '_'), on: e.on.replace('-', '_') })) {
      const range = e.ranges[field];
      assert.equal(r.source.slice(range.start, range.end), expected);
    }
  }
});

test('event witnesses stay separate and changing simulator changes execution focus', async () => {
  const split = fixed.replace('silence[Acc: alarm_1, on: simulator_1]', 'silence[Acc: alarm_1, on: simulator_2]').replace('event inspect[Acc:', 'event silence[Acc:');
  const r = await check(split);
  assert.deepEqual(r.selectedPairs, [['alarm-1', 'simulator-2'], ['alarm-2', 'simulator-1']]);
  assert.deepEqual(r.commands, ['stop-alarm alarm-2 simulator-1']);
  const other = await check(split, 'simulator-2');
  assert.deepEqual(other.commands, ['stop-alarm alarm-1 simulator-2']);
});

test('duplicate witnesses queue only one command and verb edits change the filter', async () => {
  const duplicate = fixed.replace('inspect[Acc: alarm_2', 'silence[Acc: alarm_1');
  assert.deepEqual((await check(duplicate)).commands, ['stop-alarm alarm-1 simulator-1']);
  assert.deepEqual((await check(fixed.replace('event silence', 'event inspect'))).commands, []);
});

test('unsupported or incomplete source is rejected and subsequent revisions recover', async () => {
  for (const bad of [source + '\nerror("must not run")\n', source.replace('Subj:', 'Dat:'), source.replace('alarm_1, on:', 'unknown, on:'), source + '\n(']) {
    const r = await check(bad); assert.equal(r.ok, false); assert.equal(r.trace, undefined);
  }
  assert.equal((await check(fixed)).ok, true);
});

test('review anchors preserve their baseline and refuse edits against stale analysis', async () => {
  const before = { ...await check(), sourceHash: 'before' };
  const focus = { eventId: 'event-1', field: 'role' };
  const comment = makeComment(before, focus, 'Use the object role.', 'Acc', 'review-1');
  assert.equal(comment.originalText, 'Subj');
  assert.equal(applySuggestion(source, 'simulator-1', before, focus, 'Acc'), fixed);
  assert.equal(applySuggestion(source + '// edit', 'simulator-1', before, focus, 'Acc'), null);
  assert.equal(applySuggestion(source, 'simulator-2', before, focus, 'Acc'), null);
  assert.equal(applySuggestion(source, 'simulator-1', before, focus, 'Dat'), null);
  assert.equal(isCurrent(before, source, 'simulator-2'), false);
  const after = { ...await check(fixed), sourceHash: 'after' };
  assert.deepEqual(comment.baseline.commands, []);
  assert.equal(commentStatus(comment, after), 'Open');
  const reviewed = { ...comment, reviewedHash: 'after', reviewedSimulator: 'simulator-1' };
  assert.equal(commentStatus(reviewed, after), 'Reviewed');
  assert.equal(commentStatus(reviewed, { ...after, sourceHash: 'next' }), 'Changed since review');
});

const closerRoot = process.env.CLOSER_ROOT || path.join(homedir(), 'Documents/gitStuff/anote-java-clojure');
test('edited events agree with the live Closer exporter', { skip: !existsSync(path.join(closerRoot, 'mojo/exports/event_bridge.py')) }, async () => {
  const live = new EventReviewService({ closerRoot });
  try {
    const r = await live.analyze(fixed, 42);
    assert.equal(r.ok, true, r.message);
    assert.equal(r.revision, 42);
    assert.equal(r.comparison.status, 'agrees', r.comparison.message);
    assert.equal(r.comparison.record.source.rhombus.hash, r.sourceHash);
    assert.equal(r.comparison.record.refinement.forward.result, 'implied');
    assert.equal(r.comparison.record.refinement.reverse.result, 'not implied');
  } finally { live.close(); }
});

test('unavailable Closer is explicit while retaining the Redex trace', async () => {
  const unavailable = new EventReviewService({ closerRoot: '/nonexistent-closer-fixture' });
  try {
    const r = await unavailable.analyze(fixed, 7);
    assert.equal(r.ok, true, r.message);
    assert.equal(r.comparison.status, 'unavailable');
    assert.deepEqual(r.commands, ['stop-alarm alarm-1 simulator-1']);
  } finally { unavailable.close(); }
});
