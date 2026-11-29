import test from 'node:test';
import assert from 'node:assert/strict';
import { requestPolicy } from '../request-policy.mjs';
const req = (host, origin) => ({ headers: { host, origin } });
test('the default policy remains loopback-only for HTTP and WebSocket', () => {
  const allows = requestPolicy(4317);
  assert.equal(allows(req('127.0.0.1:4317')), true);
  assert.equal(allows(req('localhost:4317', 'http://localhost:4317'), true), true);
  assert.equal(allows(req('localhost:4317'), true), false);
  assert.equal(allows(req('device.example.ts.net', 'https://device.example.ts.net')), false);
  assert.equal(allows(req('localhost:4317', 'https://evil.example')), false);
});
test('proxy opt-in permits only the configured HTTPS origin', () => {
  const allows = requestPolicy(4319, 'https://device.example.ts.net');
  assert.equal(allows(req('device.example.ts.net', 'https://device.example.ts.net'), true), true);
  assert.equal(allows(req('127.0.0.1:4319', 'https://device.example.ts.net'), true), true);
  assert.equal(allows(req('device.example.ts.net', 'http://device.example.ts.net'), true), false);
  assert.equal(allows(req('device.example.ts.net', 'https://other.example.ts.net'), true), false);
  assert.equal(allows(req('evil.example', 'https://device.example.ts.net')), false);
  assert.equal(allows(req('device.example.ts.net', 'null')), false);
  assert.equal(allows(req('device.example.ts.net'), true), false);
  for (const origin of ['http://device.example.ts.net', 'https://device.example.ts.net/path', 'https://user:password@device.example.ts.net']) {
    assert.throws(() => requestPolicy(4319, origin));
  }
});
