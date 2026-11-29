import { spawn } from 'node:child_process';
import { StreamMessageReader, StreamMessageWriter } from 'vscode-jsonrpc/node.js';
import { WebSocketServer, WebSocket } from 'ws';
import { workspaceRoot, listDocuments } from './documents.mjs';
import { RacketService } from './service.mjs';
import { fileURLToPath } from 'node:url';
import { requestPolicy } from './request-policy.mjs';

// LSP positions use UTF-16 offsets, the same indexing as JavaScript strings.
export function applyChanges(source, changes) {
  for (const change of changes) {
    if (!change.range) { source = change.text; continue; }
    const offset = position => {
      let start = 0;
      for (let line = 0; line < position.line; line++) {
        const next = source.indexOf('\n', start);
        if (next < 0) return source.length;
        start = next + 1;
      }
      return start + position.character;
    };
    const start = offset(change.range.start), end = offset(change.range.end);
    source = source.slice(0, start) + change.text + source.slice(end);
  }
  return source;
}

export function attachLanguageServer(server, port, acceptsRequest = requestPolicy(port)) {
  const sourceReader = new RacketService({ program: fileURLToPath(new URL('./source-inspection.rkt', import.meta.url)), label: 'Rhombus source reader' });
  const sockets = new WebSocketServer({ noServer: true, maxPayload: 1024 * 1024 });
  server.on('upgrade', (request, socket, head) => {
    if (request.url !== '/lsp') return;
    if (!acceptsRequest(request, true)) {
      socket.write('HTTP/1.1 403 Forbidden\r\n\r\n'); socket.destroy(); return;
    }
    sockets.handleUpgrade(request, socket, head, ws => sockets.emit('connection', ws));
  });
  sockets.on('connection', ws => {
    let expansionReader;
    const child = spawn(process.env.RACKET_BIN || 'racket', ['-l', 'racket-langserver'], {
      cwd: workspaceRoot, stdio: ['pipe', 'pipe', 'pipe'],
    });
    const reader = new StreamMessageReader(child.stdout);
    const writer = new StreamMessageWriter(child.stdin);
    const docs = new Map();
    let stderr = '', closed = false;
    const send = message => { if (ws.readyState === WebSocket.OPEN) ws.send(JSON.stringify(message)); };
    const write = message => writer.write(message).catch(error => fail(error.message));
    const fail = message => {
      if (closed) return;
      send({ jsonrpc: '2.0', method: 'closer/serverError', params: { message } });
      ws.close(1011, 'Language server unavailable');
    };
    const status = (uri, version, state) => send({ jsonrpc: '2.0', method: 'closer/analysisStatus', params: { uri, version, state } });
    const submit = (uri, doc, opening = false) => {
      doc.sent = doc.version;
      doc.busy = true;
      doc.timer = setTimeout(() => fail('Analysis timed out. Restart the language server to try again.'), 30_000);
      status(uri, doc.sent, 'analyzing');
      write({ jsonrpc: '2.0', method: opening ? 'textDocument/didOpen' : 'textDocument/didChange', params: opening
        ? { textDocument: { uri, languageId: 'rhombus', version: doc.sent, text: doc.text } }
        : { textDocument: { uri, version: doc.sent }, contentChanges: [{ text: doc.text }] } });
    };
    reader.listen(message => {
      // Disable secondary Resyntax publications. One diagnostic publication now
      // acknowledges one submitted snapshot; edits coalesce while it is in flight.
      // The upstream server does not attach versions to its diagnostics.
      if (message.method === 'workspace/configuration') {
        write({ jsonrpc: '2.0', id: message.id, result: message.params.items.map(() => ({ resyntax: { enable: false } })) });
        return;
      }
      if (message.method === 'textDocument/publishDiagnostics') {
        const doc = docs.get(message.params.uri);
        if (!doc || !doc.busy) return;
        clearTimeout(doc.timer);
        doc.busy = false;
        doc.valid = !message.params.diagnostics.some(d => d.severity === 1);
        message.params.version = doc.sent;
        send({ jsonrpc: '2.0', method: 'closer/diagnostics', params: message.params });
        if (doc.version === doc.sent) send(message);
        status(message.params.uri, doc.sent, doc.valid ? 'ready' : 'error');
        if (doc.version !== doc.sent) submit(message.params.uri, doc);
        return;
      }
      send(message);
    });
    ws.on('message', data => {
      try {
        const message = JSON.parse(data.toString());
        const { method, params } = message;
        if (method === 'initialize') {
          params.rootPath = workspaceRoot;
          params.capabilities.workspace = { ...params.capabilities.workspace, configuration: true };
        }
        if (method === 'workspace/didChangeConfiguration') return;
        if (method === 'textDocument/didOpen') {
          const d = params.textDocument;
          const old = docs.get(d.uri);
          if (old) clearTimeout(old.timer);
          const doc = { text: d.text, version: d.version, sent: null, busy: false, valid: false };
          docs.set(d.uri, doc); submit(d.uri, doc, true); return;
        }
        if (method === 'textDocument/didChange') {
          const doc = docs.get(params.textDocument.uri);
          if (!doc) return;
          doc.text = applyChanges(doc.text, params.contentChanges);
          doc.version = params.textDocument.version;
          doc.literals = undefined;
          doc.expansion = undefined;
          doc.valid = false;
          if (!doc.busy) submit(params.textDocument.uri, doc);
          else status(params.textDocument.uri, doc.version, 'queued');
          return;
        }
        if (method === 'textDocument/didClose') {
          const doc = docs.get(params.textDocument.uri);
          clearTimeout(doc?.timer); docs.delete(params.textDocument.uri);
        }
        // A standard editor can ask for approximate results while typing. The
        // diagram uses this barrier before issuing definition/reference requests.
        if (method === 'closer/currentAnalysis') {
          const doc = docs.get(params.uri);
          send({ jsonrpc: '2.0', id: message.id, result: { current: !!doc && !doc.busy && doc.valid && doc.sent === params.version && doc.version === params.version } });
          return;
        }
        if (method === 'closer/sourceLiterals') {
          const doc = docs.get(params.uri);
          const version = params.version;
          const stale = () => docs.get(params.uri) !== doc || doc?.version !== version;
          if (!doc || stale()) {
            send({ jsonrpc: '2.0', id: message.id, result: { uri: params.uri, version, current: false, literals: [] } });
            return;
          }
          // Cache parsing per editor revision, including concurrent selections.
          doc.literals ??= sourceReader.analyze(doc.text, version);
          doc.literals.then(result => {
            send({ jsonrpc: '2.0', id: message.id, result: { ...result, uri: params.uri, version,
              current: !stale(), literals: stale() ? [] : result.literals } });
          }).catch(error => {
            doc.literals = undefined;
            send({ jsonrpc: '2.0', id: message.id, error: { code: -32603, message: error.message } });
          });
          return;
        }
        if (method === 'closer/expansionDetails') {
          const doc = docs.get(params.uri), version = params.version;
          const stale = () => docs.get(params.uri) !== doc || doc?.version !== version || doc.busy || !doc.valid || doc.sent !== version;
          const empty = { uri: params.uri, version, current: false, bindings: [], expansions: [], literalOrigins: [] };
          if (!doc || stale()) { send({ jsonrpc: '2.0', id: message.id, result: empty }); return; }
          // Expand only a current, successfully analyzed, allowlisted document.
          // One lazy worker per editor isolates cancellation/restarts and caches
          // one snapshot. A fresh Racket namespace isolates each expansion.
          doc.expansion ??= listDocuments().then(entries => {
            if (!entries.some(entry => entry.uri === params.uri)) throw new Error('Choose a file from this workspace.');
            if (stale()) return empty;
            expansionReader ??= new RacketService({ program: fileURLToPath(new URL('./expansion-inspection.rkt', import.meta.url)),
              label: 'Rhombus expansion inspector', timeoutMs: 10_000 });
            return expansionReader.analyze(doc.text, version, { uri: params.uri });
          });
          const pending = doc.expansion;
          pending.then(result => {
            send({ jsonrpc: '2.0', id: message.id, result: stale() ? empty : { ...result, uri: params.uri, version, current: true } });
          }).catch(error => {
            if (doc.expansion === pending) doc.expansion = undefined;
            send({ jsonrpc: '2.0', id: message.id, error: { code: -32603, message: error.message } });
          });
          return;
        }
        write(message);
      } catch (error) { fail(`Invalid language client message: ${error.message}`); }
    });
    child.stderr.on('data', chunk => { stderr = (stderr + chunk).slice(-2000); });
    child.on('error', error => fail(`Cannot start racket-langserver: ${error.message}`));
    child.on('exit', code => fail(`racket-langserver stopped (${code}). ${stderr}`));
    child.stdin.on('error', error => fail(error.message));
    reader.onError(error => fail(error.message));
    writer.onError(([error]) => fail(error.message));
    ws.on('close', () => {
      closed = true;
      expansionReader?.close();
      for (const doc of docs.values()) clearTimeout(doc.timer);
      reader.dispose(); writer.dispose(); child.kill();
    });
  });
  return { close() { sourceReader.close(); for (const ws of sockets.clients) ws.close(); sockets.close(); } };
}
