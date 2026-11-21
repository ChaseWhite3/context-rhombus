import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { randomUUID } from 'node:crypto';
import { mkdtemp, readFile, rm, writeFile } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { test } from 'node:test';
import { fileURLToPath } from 'node:url';
import { Client } from '@modelcontextprotocol/client';
import { StdioClientTransport } from '@modelcontextprotocol/client/stdio';

test('MCP tools follow panel selection and focus only the matching proof revision', async (t) => {
  const project = fileURLToPath(new URL('../', import.meta.url));
  const proof = JSON.parse(execFileSync('racket', ['main.rkt', '--json'], { cwd: project, encoding: 'utf8' }));
  const dir = await mkdtemp(join(tmpdir(), 'redex-mcp-'));
  t.after(() => rm(dir, { recursive: true, force: true }));
  const stateFile = join(dir, 'selection.json');
  const focusFile = join(dir, 'focus.json');
  const client = new Client({ name: 'redex-integration-test', version: '0.1.0' });
  t.after(() => client.close());
  await client.connect(new StdioClientTransport({
    command: process.execPath, args: [join(project, 'mcp', 'server.mjs'), '--state', stateFile]
  }));

  const names = (await client.listTools()).tools.map(tool => tool.name).sort();
  assert.deepEqual(names, ['focus_symbols', 'inspect_selection', 'proof_overview']);
  const call = (name, args = {}) => client.callTool({ name, arguments: args });
  assert.equal((await call('inspect_selection')).isError, true);

  const revision = randomUUID();
  const [left, right] = proof.root.premises;
  const leftBinder = left.tokens.find(token => token.kind === 'binder');
  const rightBar = right.tokens.find(token => token.kind === 'inference');
  const selectedIds = [leftBinder.id, rightBar.id];
  const save = ids => writeFile(stateFile, JSON.stringify({ version: 1, revision, selectedIds: ids, proof }));

  await save(selectedIds);
  const overview = (await call('proof_overview')).structuredContent;
  assert.equal(overview.root, proof.root.id);
  assert.equal(overview.revision, revision);
  const inspection = (await call('inspect_selection')).structuredContent;
  assert.deepEqual(inspection.symbols.map(symbol => symbol.id), selectedIds);
  assert.deepEqual(inspection.symbols[0].source, { file: proof.termFile, range: leftBinder.range });
  assert.deepEqual(inspection.symbols[1].source, { file: proof.ruleFile, range: rightBar.range });
  assert.deepEqual(inspection.steps[0].premises.map(p => p.id), left.premises.map(p => p.id));
  assert.equal(inspection.steps[0].premiseOf, proof.root.id);
  assert.equal(inspection.steps[0].redex, left.redex);
  assert.match(inspection.steps[0].ruleSource.text, /\(wf \(lambda/);
  assert.match(inspection.steps[0].redex, /^\(wf /);

  const membership = left.tokens.find(token => token.kind === 'judgment');
  const language = left.tokens.find(token => token.kind === 'language');
  const math = (await call('inspect_selection', { tokenIds: [membership.id, language.id] })).structuredContent;
  assert.deepEqual(math.symbols.map(symbol => symbol.text.trim()), ['∈', 'Λ']);
  assert.equal(math.steps[0].term, 'λx. x');
  assert.equal(math.steps[0].conclusion, '(λx. x) ∈ Λ');
  const grouping = overview.steps.find(step => step.id === left.id).symbols.filter(token => token.judgmentOnly);
  assert.deepEqual(grouping.map(token => token.text), ['(', ')']);
  const grouped = (await call('inspect_selection', { tokenIds: [grouping[0].id] })).structuredContent;
  assert.equal(grouped.symbols[0].judgmentOnly, true);
  assert.deepEqual(grouped.symbols[0].source, { file: proof.termFile, range: left.termRange });
  const ruleLines = (await readFile(proof.ruleFile, 'utf8')).split(/\r?\n/);
  const sourceNames = math.symbols.map(({ source }) => {
    assert.equal(source.file, proof.ruleFile);
    const { start, end } = source.range;
    assert.equal(start.line, end.line);
    return ruleLines[start.line].slice(start.character, end.character);
  });
  assert.deepEqual(sourceNames, ['wf', 'Lambda']);

  await save([]);
  assert.equal((await call('inspect_selection')).isError, true);
  const explicit = (await call('inspect_selection', { tokenIds: [rightBar.id] })).structuredContent;
  assert.equal(explicit.symbols[0].kind, 'inference');
  assert.equal((await call('inspect_selection', { tokenIds: ['unknown'] })).isError, true);
  const staleInspection = await call('inspect_selection', { revision: randomUUID(), tokenIds: [rightBar.id] });
  assert.equal(staleInspection.isError, true);
  assert.match(staleInspection.content[0].text, /proof has changed/);

  const focus = { revision, tokenIds: selectedIds, explanation: 'Compare the binder and the rule application.' };
  const result = await call('focus_symbols', focus);
  assert.equal(result.structuredContent.status, 'requested');
  const request = await readFile(focusFile, 'utf8');
  assert.deepEqual(JSON.parse(request), { version: 1, revision, ids: selectedIds, explanation: focus.explanation });
  assert.equal((await call('focus_symbols', { ...focus, revision: randomUUID() })).isError, true);
  assert.equal((await call('focus_symbols', { ...focus, tokenIds: ['missing'] })).isError, true);
  assert.equal(await readFile(focusFile, 'utf8'), request);
  assert.deepEqual(JSON.parse(await readFile(stateFile, 'utf8')).selectedIds, []);
});
