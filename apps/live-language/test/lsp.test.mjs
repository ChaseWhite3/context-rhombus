import test from 'node:test';
import assert from 'node:assert/strict';
import http from 'node:http';
import { once } from 'node:events';
import { readFile } from 'node:fs/promises';
import { WebSocket } from 'ws';
import { attachLanguageServer, applyChanges } from '../lsp-gateway.mjs';

test('incremental edits use UTF-16 offsets and apply sequentially', () => {
  const range = (line, start, end) => ({ start: { line, character: start }, end: { line, character: end } });
  assert.equal(applyChanges('🌿 reading\nreading', [
    { range: range(0, 3, 10), text: 'limit' }, { range: range(1, 0, 7), text: '42' },
  ]), '🌿 limit\n42');
});

test('real Rhombus LSP resolves lexical bindings and rejects stale analysis', { timeout: 45_000 }, async t => {
  const server = http.createServer();
  server.listen(0, '127.0.0.1'); await once(server, 'listening');
  const port = server.address().port;
  const gateway = attachLanguageServer(server, port);
  const ws = new WebSocket(`ws://127.0.0.1:${port}/lsp`, { origin: `http://127.0.0.1:${port}` });
  const opened = once(ws, 'open');
  t.after(() => { ws.close(); gateway.close(); server.close(); });
  const messages = [], listeners = new Set();
  ws.on('message', data => { const message = JSON.parse(data.toString()); messages.push(message); for (const listener of listeners) listener(); });
  function waitFor(predicate) {
    return new Promise((resolve, reject) => {
      const timeout = setTimeout(() => { listeners.delete(check); reject(new Error(`LSP timeout: ${JSON.stringify(messages.slice(-3))}`)); }, 25_000);
      const check = () => {
        const found = messages.find(predicate);
        if (found) { clearTimeout(timeout); listeners.delete(check); resolve(found); }
      };
      listeners.add(check); check();
    });
  }
  let sequence = 0;
  const notify = (method, params) => ws.send(JSON.stringify({ jsonrpc: '2.0', method, params }));
  const request = (method, params) => {
    const id = ++sequence;
    ws.send(JSON.stringify({ jsonrpc: '2.0', id, method, params }));
    return waitFor(message => message.id === id).then(message => {
      if (message.error) throw new Error(JSON.stringify(message.error));
      return message.result;
    });
  };
  const uri = new URL('../examples/bindings.rhm', import.meta.url).href;
  const source = await readFile(new URL(uri), 'utf8');
  const diagnostics = version => waitFor(m => m.method === 'closer/diagnostics' && m.params.version === version).then(m => m.params.diagnostics);
  const change = (version, text) => notify('textDocument/didChange', { textDocument: { uri, version }, contentChanges: [{ text }] });
  const definition = position => request('textDocument/definition', { textDocument: { uri }, position });
  await opened;
  await request('initialize', { processId: null, rootUri: new URL('../../..', import.meta.url).href, capabilities: {} });
  notify('initialized', {});
  notify('textDocument/didOpen', { textDocument: { uri, languageId: 'rhombus', version: 1, text: source } });
  assert.deepEqual(await diagnostics(1), []);
  const inner = await definition({ line: 8, character: 4 });
  const outer = await definition({ line: 11, character: 3 });
  assert.deepEqual(inner.range.start, { line: 7, character: 15 });
  assert.deepEqual(outer.range.start, { line: 5, character: 4 });
  const refs = await request('textDocument/references', { textDocument: { uri }, position: { line: 8, character: 4 }, context: { includeDeclaration: false } });
  assert.deepEqual(refs.map(r => r.range.start.line), [8]);

  change(2, source + '\nmissing_name\n');
  assert.equal((await request('closer/currentAnalysis', { uri, version: 1 })).current, false);
  assert.ok((await diagnostics(2)).some(d => d.severity === 1 && d.message.includes('missing_name')));
  assert.equal((await request('closer/currentAnalysis', { uri, version: 2 })).current, false);
  change(3, source + '\nstill_missing\n');
  change(4, source + '\n// repaired\n');
  assert.deepEqual(await diagnostics(4), []);
  assert.equal((await request('closer/currentAnalysis', { uri, version: 4 })).current, true);
  assert.equal((await request('closer/currentAnalysis', { uri, version: 3 })).current, false);
  assert.deepEqual((await definition({ line: 8, character: 4 })).range.start, inner.range.start);

  change(5, '#lang rhombus\ndef reading = 1\n["🌿", reading]\n');
  assert.deepEqual(await diagnostics(5), []);
  const unicodeRefs = await request('textDocument/references', { textDocument: { uri }, position: { line: 1, character: 6 }, context: { includeDeclaration: false } });
  assert.deepEqual(unicodeRefs[0].range, { start: { line: 2, character: 7 }, end: { line: 2, character: 14 } });

  const macros = '#lang rhombus\nimport rhombus/meta open\nbind.macro \'AddNode($a, $b)\':\n  \'[#\'add, $a, $b]\'\nexpr.macro \'AddNode($a, $b)\':\n  \'[#\'add, $a, $b]\'\ndef AddNode(a, b) = AddNode(7, 10)\n';
  change(6, macros);
  assert.ok((await diagnostics(6)).every(d => d.severity !== 1));
  assert.equal((await definition({ line: 6, character: 5 })).range.start.line, 2);
  assert.equal((await definition({ line: 6, character: 20 })).range.start.line, 4);
  const [registrations, repeated] = await Promise.all([
    request('closer/expansionDetails', { uri, version: 6 }),
    request('closer/expansionDetails', { uri, version: 6 }),
  ]);
  assert.equal(registrations.current, true);
  assert.equal(registrations.ok, true, registrations.message);
  assert.deepEqual(registrations, repeated);
  assert.ok(registrations.bindings.some(r => r.name === 'AddNode' && r.space === 'rhombus/bind' && r.phase === 0));
  assert.ok(registrations.expansions.some(e => e.space === 'expression'));

  const templateLiterals = await request('closer/sourceLiterals', { uri, version: 6 });
  assert.equal(templateLiterals.current, true);
  assert.equal(templateLiterals.ok, true, templateLiterals.message);
  assert.deepEqual(templateLiterals.literals.map(l => [l.name, l.quoted]), [['add', true], ['add', true]]);

  change(7, "#lang rhombus\ndef add = 99\n[add, #'add]\n");
  const oldExpansion = await request('closer/expansionDetails', { uri, version: 6 });
  assert.equal(oldExpansion.current, false);
  assert.deepEqual(oldExpansion.bindings, []);
  assert.deepEqual(await diagnostics(7), []);
  assert.equal(await definition({ line: 2, character: 8 }), null);
  assert.equal((await definition({ line: 2, character: 2 })).range.start.line, 1);
  const symbol = await request('closer/sourceLiterals', { uri, version: 7 });
  assert.equal(symbol.version, 7);
  assert.deepEqual(symbol.literals.map(l => l.spelling), ["#'add"]);
  change(8, "#lang rhombus\n#'banana\n");
  const stale = await request('closer/sourceLiterals', { uri, version: 7 });
  assert.equal(stale.current, false);
  assert.deepEqual(stale.literals, []);
  const current = await request('closer/sourceLiterals', { uri, version: 8 });
  assert.equal(current.current, true);
  assert.deepEqual(current.literals.map(l => l.name), ['banana']);

  change(9, '#lang rhombus\nimport:\n  rhombus/meta open\n  meta:\n    lib("racket/base.rkt") as rt\nmeta:\n  rt.sleep(0.3)\ndef old_name = 7\nold_name\n');
  assert.ok((await diagnostics(9)).every(d => d.severity !== 1));
  const lateExpansion = request('closer/expansionDetails', { uri, version: 9 });
  await new Promise(resolve => setTimeout(resolve, 100));
  change(10, '#lang rhombus\nmissing_name\n');
  const late = await lateExpansion;
  assert.equal(late.current, false);
  assert.deepEqual(late.bindings, []);
  assert.ok((await diagnostics(10)).some(d => d.severity === 1));
  const invalid = await request('closer/expansionDetails', { uri, version: 10 });
  assert.equal(invalid.current, false);
  change(11, '#lang rhombus\ndef new_name = 10\nnew_name\n');
  assert.deepEqual(await diagnostics(11), []);
  const repaired = await request('closer/expansionDetails', { uri, version: 11 });
  assert.equal(repaired.current, true);
  assert.equal(repaired.ok, true, repaired.message);
  assert.ok(repaired.bindings.some(r => r.name === 'new_name'));
  assert.ok(repaired.bindings.every(r => r.name !== 'old_name'));
});
