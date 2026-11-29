import test from 'node:test';
import assert from 'node:assert/strict';
import { writeFile, unlink } from 'node:fs/promises';
import { randomUUID } from 'node:crypto';
import { readDocument, saveDocument } from '../documents.mjs';

test('file saves reject stale versions and unlisted paths', async t => {
  const name = `zzz-test-${randomUUID()}.rhm`;
  const file = new URL(`../examples/${name}`, import.meta.url);
  const id = `apps/live-language/examples/${name}`;
  await writeFile(file, '#lang rhombus\n1\n');
  t.after(() => unlink(file));
  const opened = await readDocument(id);
  const results = await Promise.allSettled([
    saveDocument(id, '#lang rhombus\n2\n', opened.hash),
    saveDocument(id, '#lang rhombus\n3\n', opened.hash),
  ]);
  assert.equal(results[0].status, 'fulfilled');
  assert.equal(results[1].status, 'rejected');
  assert.equal(results[1].reason.status, 409);
  assert.equal((await readDocument(id)).source, '#lang rhombus\n2\n');
  await assert.rejects(readDocument('../../package.json'), { status: 404 });
  await assert.rejects(saveDocument('server.mjs', '', ''), { status: 404 });
});
