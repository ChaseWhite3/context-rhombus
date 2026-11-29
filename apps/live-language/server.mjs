import http from 'node:http';
import { readFile, stat } from 'node:fs/promises';
import { watch } from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { RacketService } from './service.mjs';
import { listDocuments, readDocument, saveDocument, workspaceRoot } from './documents.mjs';
import { attachLanguageServer } from './lsp-gateway.mjs';
import { pathToFileURL } from 'node:url';
import { requestPolicy } from './request-policy.mjs';
import { EventReviewService } from './event-review.mjs';

const root = path.dirname(fileURLToPath(import.meta.url));
const tutorial = path.resolve(root, '../../tutorials/1-toy-requirement');
const production = process.argv.includes('--production');
const port = Number(process.env.PORT || 4317);
const acceptsRequest = requestPolicy(port, process.env.WORKBENCH_ORIGIN);
const service = new RacketService();
let occurrenceService;
let inferenceService;
let eventReviewService;
const clients = new Set();
let languageRevision = 0;
const vite = production ? null : await (await import('vite')).createServer({
  root, server: { middlewareMode: true, hmr: { port: port + 1, host: '127.0.0.1' } }, appType: 'spa',
});

function json(res, code, body) {
  res.writeHead(code, { 'Content-Type': 'application/json', 'Cache-Control': 'no-store' });
  res.end(JSON.stringify(body));
}

const server = http.createServer(async (req, res) => {
  try {
    // The backend stays on loopback; a private HTTPS proxy is opt-in.
    const allowedHost = `127.0.0.1:${port}`;
    if (!acceptsRequest(req)) return json(res, 403, { message: 'Host or origin not allowed.' });
    const url = new URL(req.url, `http://${allowedHost}`);
    if (url.pathname === '/api/health') return json(res, 200, { ready: service.ready, languageRevision });
    if (url.pathname === '/api/documents') return json(res, 200, { documents: await listDocuments(), workspaceUri: pathToFileURL(workspaceRoot).href });
    if (url.pathname === '/api/document' && req.method === 'GET') return json(res, 200, await readDocument(url.searchParams.get('id')));
    if (url.pathname === '/api/document' && req.method === 'PUT') {
      let data = '';
      for await (const chunk of req) {
        data += chunk;
        if (Buffer.byteLength(data) > 300_000) return json(res, 413, { message: 'File too large.' });
      }
      let body;
      try { body = JSON.parse(data); } catch { return json(res, 400, { message: 'Invalid JSON.' }); }
      return json(res, 200, await saveDocument(body.id, body.source, body.hash));
    }
    if (url.pathname === '/api/language') {
      return json(res, 200, { source: await readFile(path.join(tutorial, 'translate.rhm'), 'utf8'), languageRevision });
    }
    if (url.pathname === '/api/event-review' && req.method === 'POST') {
      let data = '';
      for await (const chunk of req) {
        data += chunk;
        if (Buffer.byteLength(data) > 48_000) return json(res, 413, { message: 'Keep this lesson under 12,000 characters.' });
      }
      let request;
      try { request = JSON.parse(data); } catch { return json(res, 400, { message: 'Invalid JSON.' }); }
      if (typeof request.source !== 'string' || request.source.length > 12_000 || !Number.isSafeInteger(request.revision) ||
          !['simulator-1', 'simulator-2'].includes(request.simulator)) {
        return json(res, 400, { message: 'Expected Rhombus event source, a revision and a simulator.' });
      }
      if (!eventReviewService || eventReviewService.racket.failure) {
        eventReviewService?.close(); eventReviewService = new EventReviewService();
      }
      return json(res, 200, await eventReviewService.analyze(request.source, request.revision, request.simulator));
    }
    if (url.pathname === '/api/changes') {
      res.writeHead(200, { 'Content-Type': 'text/event-stream', 'Cache-Control': 'no-cache', Connection: 'keep-alive' });
      clients.add(res);
      res.write(`data: ${languageRevision}\n\n`);
      req.on('close', () => clients.delete(res));
      return;
    }
    if (url.pathname === '/api/analyze' && req.method === 'POST') {
      let data = '';
      for await (const chunk of req) {
        data += chunk;
        if (data.length > 4096) return json(res, 413, { message: 'Expression too long.' });
      }
      let request;
      try { request = JSON.parse(data); } catch { return json(res, 400, { message: 'Invalid JSON.' }); }
      if (typeof request.source !== 'string' || request.source.length > 500 || !Number.isSafeInteger(request.revision)) {
        return json(res, 400, { message: 'Expected an expression of at most 500 characters and a revision number.' });
      }
      const version = languageRevision;
      const result = await service.analyze(request.source, request.revision);
      return json(res, 200, { ...result, languageRevision: version });
    }
    if (url.pathname === '/api/occurrence' && req.method === 'POST') {
      let data = '';
      for await (const chunk of req) {
        data += chunk;
        if (Buffer.byteLength(data) > 48_000) return json(res, 413, { message: 'Keep this lesson under 12,000 characters.' });
      }
      let request;
      try { request = JSON.parse(data); } catch { return json(res, 400, { message: 'Invalid JSON.' }); }
      if (typeof request.source !== 'string' || request.source.length > 12_000 ||
          !Number.isSafeInteger(request.revision) || !['check', 'run'].includes(request.action) ||
          (request.action === 'run' && ![7, -3, 'hello', true].includes(request.sample))) {
        return json(res, 400, { message: 'Expected Typed Racket source, a revision, and a lesson action.' });
      }
      if (!occurrenceService || occurrenceService.failure) {
        occurrenceService?.close();
        occurrenceService = new RacketService({ program: path.join(root, 'occurrence-inspection.rkt'),
          label: 'Typed Racket', timeoutMs: 10000 });
      }
      return json(res, 200, await occurrenceService.analyze(request.source, request.revision,
        { action: request.action, sample: request.sample }));
    }
    if (url.pathname === '/api/inference' && req.method === 'POST') {
      let data = '';
      for await (const chunk of req) {
        data += chunk;
        if (Buffer.byteLength(data) > 48_000) return json(res, 413, { message: 'Keep this lesson under 12,000 characters.' });
      }
      let request;
      try { request = JSON.parse(data); } catch { return json(res, 400, { message: 'Invalid JSON.' }); }
      if (typeof request.source !== 'string' || request.source.length > 12_000 || !Number.isSafeInteger(request.revision)) {
        return json(res, 400, { message: 'Expected Rhombus source and a revision number.' });
      }
      if (!inferenceService || inferenceService.failure) {
        inferenceService?.close();
        inferenceService = new RacketService({ program: path.join(root, 'inference-inspection.rkt'), label: 'Inference lesson', timeoutMs: 10000 });
      }
      return json(res, 200, await inferenceService.analyze(request.source, request.revision));
    }
    if (url.pathname.startsWith('/api/')) return json(res, 404, { message: 'Not found.' });
    if (vite) return vite.middlewares(req, res);
    const dist = path.join(root, 'dist');
    const requested = path.resolve(dist, '.' + decodeURIComponent(url.pathname));
    if (requested !== dist && !requested.startsWith(dist + path.sep)) return json(res, 403, { message: 'Invalid path.' });
    const file = await stat(requested).then(s => s.isFile() ? requested : path.join(dist, 'index.html')).catch(() => path.join(dist, 'index.html'));
    const contentTypes = { '.html': 'text/html', '.js': 'text/javascript', '.css': 'text/css', '.svg': 'image/svg+xml',
      '.json': 'application/json', '.wasm': 'application/wasm', '.ttf': 'font/ttf', '.woff2': 'font/woff2' };
    res.writeHead(200, { 'Content-Type': contentTypes[path.extname(file)] || 'application/octet-stream' });
    res.end(await readFile(file));
  } catch (error) {
    if (!res.headersSent) json(res, error.status || 503, { message: error.message });
    else res.end();
  }
});
const languageServer = attachLanguageServer(server, port, acceptsRequest);

let refreshTimer;
const watcher = watch(tutorial, (_, filename) => {
  if (!filename || !/\.(rhm|rkt)$/.test(filename)) return;
  clearTimeout(refreshTimer);
  refreshTimer = setTimeout(() => {
    languageRevision++;
    service.restart();
    for (const client of clients) client.write(`data: ${languageRevision}\n\n`);
  }, 180);
});

server.listen(port, '127.0.0.1', () => {
  console.log(`Local: http://127.0.0.1:${port}`);
  process.send?.({ ready: true, url: `http://127.0.0.1:${port}` });
});
server.on('error', error => { console.error(error.message); shutdown(); });

async function shutdown() {
  clearTimeout(refreshTimer);
  watcher.close();
  service.close();
  occurrenceService?.close();
  inferenceService?.close();
  eventReviewService?.close();
  languageServer.close();
  for (const client of clients) client.end();
  await vite?.close();
  server.close(() => process.exit(0));
}
process.on('SIGINT', shutdown);
process.on('SIGTERM', shutdown);
