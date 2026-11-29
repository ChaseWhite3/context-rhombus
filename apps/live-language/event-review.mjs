import { spawn } from 'node:child_process';
import { createHash } from 'node:crypto';
import { homedir } from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { RacketService } from './service.mjs';

const root = path.dirname(fileURLToPath(import.meta.url));
function runCloser(input, closerRoot, python) {
  return new Promise((resolve, reject) => {
    const child = spawn(python, [path.join(root, 'event-review-closer.py'), closerRoot], {
      env: { ...process.env, PYTHONDONTWRITEBYTECODE: '1' }, stdio: ['pipe', 'pipe', 'pipe'],
    });
    let output = '', stderr = '';
    const timer = setTimeout(() => { child.kill(); reject(new Error('Closer comparison exceeded 8 seconds.')); }, 8000);
    child.stdout.on('data', chunk => {
      output += chunk;
      if (output.length > 500_000) { child.kill(); reject(new Error('Closer returned too much data.')); }
    });
    child.stderr.on('data', chunk => { stderr = (stderr + chunk).slice(-3000); });
    child.on('error', error => { clearTimeout(timer); reject(error); });
    child.stdin.on('error', () => {});
    child.on('close', code => {
      clearTimeout(timer);
      if (code !== 0) return reject(new Error(stderr || `Closer exited with ${code}.`));
      try { resolve(JSON.parse(output)); } catch { reject(new Error('Closer returned invalid JSON.')); }
    });
    child.stdin.end(JSON.stringify(input));
  });
}

export class EventReviewService {
  constructor({ closerRoot = process.env.CLOSER_ROOT || path.join(homedir(), 'Documents/gitStuff/anote-java-clojure'),
    python = process.env.CLOSER_PYTHON || 'python3' } = {}) {
    this.closerRoot = closerRoot; this.python = python;
    this.racket = new RacketService({ program: path.join(root, 'event-review-inspection.rkt'), label: 'Event review', timeoutMs: 10000 });
  }
  close() { this.racket.close(); }
  async analyze(source, revision, simulator = 'simulator-1') {
    source = source.replace(/\r\n?/g, '\n');
    const sourceHash = createHash('sha256').update(source).digest('hex');
    const result = await this.racket.analyze(source, revision, { simulator });
    if (!result.ok) return { ...result, source, sourceHash };
    let comparison;
    try {
      const record = await runCloser({ events: result.events, sourceHash }, this.closerRoot, this.python);
      const pairs = new Set(result.selectedPairs.map(p => JSON.stringify(p)));
      const domain = ['alarm-1', 'alarm-2'].flatMap(a => ['simulator-1', 'simulator-2'].map(s => [a, s]));
      const answers = record.truth?.pairs ?? [];
      const covered = new Set(answers.map(p => JSON.stringify([p.alarm, p.simulator])));
      const agrees = record.schema === 'closer.event-bridge' && record.version === 1 &&
        record.source.revision === sourceHash && record.truth.status === 'complete' &&
        answers.length === 4 && covered.size === 4 && domain.every(p => covered.has(JSON.stringify(p))) &&
        answers.every(p => p.result === (pairs.has(JSON.stringify([p.alarm, p.simulator])) ? 'holds' : 'does not hold')) &&
        record.truth.selected.length === pairs.size &&
        new Set(record.truth.selected.map(p => JSON.stringify(p))).size === pairs.size &&
        record.truth.selected.every(p => pairs.has(JSON.stringify(p)));
      comparison = { status: agrees ? 'agrees' : 'mismatch', record };
    } catch (error) {
      comparison = { status: 'unavailable', message: `Closer comparison unavailable. Set CLOSER_ROOT and CLOSER_PYTHON if needed. ${error.message}` };
    }
    return { ...result, sourceHash, comparison };
  }
}
