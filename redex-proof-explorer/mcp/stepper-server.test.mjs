import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {mkdtemp, mkdir, readFile, readdir, rm, symlink, writeFile} from 'node:fs/promises';
import {tmpdir} from 'node:os';
import path from 'node:path';
import {test} from 'node:test';
import {fileURLToPath} from 'node:url';
import {Client} from '@modelcontextprotocol/client';
import {StdioClientTransport} from '@modelcontextprotocol/client/stdio';
import provider from '../vscode/stepper-mcp-provider.cjs';
import setup from '../vscode/chat-setup-server.cjs';
import {setTimeout as delay} from 'node:timers/promises';

const project = fileURLToPath(new URL('../vscode/', import.meta.url));
const uri = fsPath => ({fsPath, scheme: 'file', toString: () => 'file://' + fsPath});
const grammar = '#lang racket\n(require redex/reduction-semantics)\n(define-language Fruit [e ::= apple pear])\n';

test('installed MCP provider inspects a workspace and queues revision-bound stepper proposals', async t => {
  const sandbox = await mkdtemp(path.join(tmpdir(), 'reflex-draft-'));
  t.after(() => rm(sandbox, {recursive: true, force: true}));
  const root = path.join(sandbox, 'program');
  await mkdir(root);
  const filename = path.join(root, 'fruit.rkt');
  const source = grammar + '(define ripen (reduction-relation Fruit #:domain e (--> apple pear "ripen")))\n';
  await writeFile(filename, source);
  await writeFile(path.join(root, 'grammar.rkt'), grammar);
  await writeFile(path.join(sandbox, 'outside.rkt'), grammar);
  await symlink(path.join(sandbox, 'outside.rkt'), path.join(root, 'link.rkt'));
  const folder = {name: 'program', uri: uri(root)};
  let registered;
  const noop = () => ({dispose() {}});
  const vscode = {
    workspace: {workspaceFolders: [folder], isTrusted: false, onDidChangeWorkspaceFolders: noop, onDidGrantWorkspaceTrust: noop},
    lm: {registerMcpServerDefinitionProvider(id, value) {assert.equal(id, 'reflex.stepperDrafts'); registered = value; return noop();}},
    EventEmitter: class {event = noop; fire() {} dispose() {}},
    McpStdioServerDefinition: class {constructor(label, command, args, env) {Object.assign(this, {label, command, args, env});}}
  };
  const context = {globalStorageUri: uri(path.join(sandbox, 'storage')), extension: {packageJSON: {version: 'test'}},
    extensionUri: uri(project), subscriptions: []};
  provider.registerStepperMcpProvider(context, vscode);
  assert.deepEqual(registered.provideMcpServerDefinitions(), []);
  vscode.workspace.isTrusted = true;
  const [definition] = registered.provideMcpServerDefinitions();
  const server = await registered.resolveMcpServerDefinition(definition);
  t.after(() => context.subscriptions.forEach(item => item.dispose()));
  const state = () => setup.readServerState(context, vscode, folder).state;
  async function expectState(expected) {
    for (let i = 0; i < 150 && state() !== expected; i++) await delay(10);
    assert.equal(state(), expected);
  }
  assert.equal(state(), 'disconnected');
  assert.equal(definition.env.REFLEX_STATUS_TOKEN, undefined);
  const client = new Client({name: 'test-reflex-draft', version: '1'});
  t.after(() => client.close());
  const transport = new StdioClientTransport({
    command: server.command, args: server.args, cwd: server.cwd.fsPath, env: {...server.env, PATH: process.env.PATH}
  });
  await client.connect(transport);
  await expectState('running');
  // A second window that opens the same folder must see its own lifecycle.
  assert.equal(setup.readServerState({...context}, vscode, folder).state, 'disconnected');
  const call = (name, args) => client.callTool({name, arguments: args});
  assert.deepEqual((await client.listTools()).tools.map(tool => tool.name).sort(), ['inspect_stepper_source', 'propose_stepper']);
  for (const bad of ['../outside.rkt', 'link.rkt', filename]) {
    assert.equal((await call('inspect_stepper_source', {file: bad})).isError, true);
  }
  const found = await call('inspect_stepper_source', {file: 'fruit.rkt'});
  assert.ok(!found.isError, JSON.stringify(found));
  const {sourceHash, relations} = found.structuredContent;
  assert.equal(sourceHash, createHash('sha256').update(source).digest('hex'));
  assert.deepEqual(relations.map(item => item.name), ['ripen']);
  const args = {file: 'fruit.rkt', sourceHash, relation: 'ripen', term: 'apple'};
  assert.equal((await call('propose_stepper', {...args, sourceHash: '0'.repeat(64)})).isError, true);
  assert.equal(await provider.readPendingStepperDraft(context, folder), undefined);
  const response = await call('propose_stepper', args);
  assert.ok(!response.isError, JSON.stringify(response));
  const first = response.structuredContent;
  assert.equal(first.status, 'awaiting_review');
  assert.match(first.snippet, /stepper/);
  assert.equal(first.file, 'fruit.rkt');
  const pending = await provider.readPendingStepperDraft(context, folder);
  assert.equal(pending.id, first.id);
  assert.equal(pending.snippet, first.snippet);
  assert.deepEqual(pending.input, {relation: 'ripen', term: 'apple'});
  assert.equal(await readFile(filename, 'utf8'), source);

  const inspected = (await call('inspect_stepper_source', {file: 'grammar.rkt'})).structuredContent;
  const example = {file: 'grammar.rkt', sourceHash: inspected.sourceHash, language: 'Fruit', nonterminal: 'e', term: 'apple'};
  assert.equal((await call('propose_stepper', example)).isError, true);
  const second = await call('propose_stepper', {...example, before: 'apple', after: 'pear'});
  assert.ok(!second.isError, JSON.stringify(second));
  assert.equal(await readFile(path.join(root,'grammar.rkt'), 'utf8'), grammar);
  assert.deepEqual((await provider.listPendingStepperDrafts(context, folder)).map(record => record.id),
    [second.structuredContent.id, first.id]);
  await provider.clearPendingStepperDraft(context, folder, first.id);
  assert.equal((await provider.readPendingStepperDraft(context, folder)).id, second.structuredContent.id);
  await provider.clearPendingStepperDraft(context, folder, second.structuredContent.id);
  assert.equal(await provider.readPendingStepperDraft(context, folder), undefined);
  assert.deepEqual((await readdir(root)).sort(), ['fruit.rkt', 'grammar.rkt', 'link.rkt']);
  await client.close();
  await expectState('disconnected');
});
