import { spawn } from 'node:child_process';
import { createInterface } from 'node:readline';
import { fileURLToPath } from 'node:url';

const bridgePath = fileURLToPath(new URL('./bridge.rkt', import.meta.url));

export class RacketService {
  constructor({ program = bridgePath, label = 'Racket', timeoutMs = 4000 } = {}) {
    this.program = program;
    this.label = label;
    this.timeoutMs = timeoutMs;
    this.queue = [];
    this.active = null;
    this.sequence = 0;
    this.ready = false;
    this.closed = false;
    this.start();
  }

  start() {
    const child = spawn(process.env.RACKET_BIN || 'racket', [this.program], {
      stdio: ['pipe', 'pipe', 'pipe'],
    });
    this.child = child;
    this.ready = false;
    this.failure = null;
    this.startupTimer = setTimeout(() => {
      if (child !== this.child || this.ready) return;
      this.failure = `${this.label} did not finish loading within 8 seconds.`;
      this.rejectAll(this.failure);
      child.kill();
    }, 8000);
    let stderr = '';
    child.stderr.on('data', chunk => { stderr = (stderr + chunk).slice(-4000); });
    const lines = createInterface({ input: child.stdout });
    lines.on('line', line => {
      if (child !== this.child) return;
      let message;
      try { message = JSON.parse(line); } catch { return; }
      if (message.ready) {
        clearTimeout(this.startupTimer);
        this.ready = true;
        this.pump();
      } else if (this.active && message.revision === this.active.id) {
        clearTimeout(this.active.timer);
        this.active.resolve({ ...message, revision: this.active.revision });
        this.active = null;
        this.pump();
      }
    });
    const fail = message => {
      if (child !== this.child) return;
      clearTimeout(this.startupTimer);
      this.ready = false;
      this.failure = message;
      this.rejectAll(message);
    };
    child.on('error', error => fail(`Cannot start ${this.label}: ${error.message}`));
    child.on('exit', code => fail(`${this.label} stopped (${code}). ${stderr}`));
    child.stdin.on('error', error => fail(`${this.label} connection failed: ${error.message}`));
  }

  rejectAll(message) {
    if (this.active) {
      clearTimeout(this.active.timer);
      this.active.reject(new Error(message));
      this.active = null;
    }
    for (const job of this.queue) job.reject(new Error(message));
    this.queue = [];
  }

  analyze(source, revision, context = {}) {
    if (this.closed || this.failure) return Promise.reject(new Error(this.failure || 'Service closed.'));
    if (this.queue.length >= 8) return Promise.reject(new Error('Analysis busy. Try again in a moment.'));
    return new Promise((resolve, reject) => {
      this.queue.push({ source, revision, context, resolve, reject, id: ++this.sequence });
      this.pump();
    });
  }

  pump() {
    if (!this.ready || this.active || !this.queue.length) return;
    const job = this.active = this.queue.shift();
    job.timer = setTimeout(() => this.restart(`Analysis exceeded ${this.timeoutMs / 1000} seconds.`), this.timeoutMs);
    this.child.stdin.write(JSON.stringify({ ...job.context, source: job.source, revision: job.id }) + '\n');
  }

  restart(message = 'The tutorial changed. Refreshing the language process.') {
    clearTimeout(this.startupTimer);
    this.rejectAll(message);
    const previous = this.child;
    this.child = null;
    previous?.kill();
    if (!this.closed) this.start();
  }

  close() {
    clearTimeout(this.startupTimer);
    this.closed = true;
    this.rejectAll('Language service closed.');
    this.child?.kill();
  }
}
