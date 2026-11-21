"use strict";

const assert = require("node:assert/strict");
const {randomUUID} = require("node:crypto");
const {mkdtemp, mkdir, rm, writeFile} = require("node:fs/promises");
const os = require("node:os");
const path = require("node:path");
const {test} = require("node:test");
const {registerStepperMcpProvider} = require("../stepper-mcp-provider.cjs");

test("new MCP draft notifications deduplicate events and review the clicked record", async t => {
  const temp = await mkdtemp(path.join(os.tmpdir(), "reflex-notify-"));
  t.after(() => rm(temp, {recursive: true, force: true}));
  const uri = fsPath => ({scheme: "file", fsPath, toString: () => "file://" + fsPath});
  const folder = {name: "program", uri: uri(temp)};
  const hooks = {}, notices = [], commands = [];
  const disposable = {dispose() {}};
  const on = key => fn => { hooks[key] = fn; return disposable; };
  let provider, watcherDisposed = false, installed;
  const ready = new Promise(resolve => { installed = resolve; });
  const vscode = {
    workspace: {isTrusted: false, workspaceFolders: [folder], onDidGrantWorkspaceTrust: on("trust"),
      onDidChangeWorkspaceFolders: on("folders"), createFileSystemWatcher() {
        installed();
        return {onDidCreate: on("create"), onDidChange: on("change"), dispose() { watcherDisposed = true; }};
      }},
    Uri: {file: uri}, EventEmitter: class {event() {} fire() {} dispose() {}}, RelativePattern: class {},
    McpStdioServerDefinition: class {constructor(_label, _command, args) { this.args = args; }},
    lm: {registerMcpServerDefinitionProvider(_id, value) { provider = value; return disposable; }},
    window: {showInformationMessage: (message, action) => new Promise(resolve => notices.push({message, action, resolve}))},
    commands: {executeCommand: (...args) => commands.push(args)}
  };
  const context = {globalStorageUri: uri(path.join(temp, "extension-storage")), extensionUri: uri(temp),
    subscriptions: [], extension: {packageJSON: {version: "test"}}};
  registerStepperMcpProvider(context, vscode);
  t.after(() => context.subscriptions.forEach(entry => entry.dispose()));
  assert.deepEqual(provider.provideMcpServerDefinitions(), []);
  vscode.workspace.isTrusted = true;
  const directory = provider.provideMcpServerDefinitions()[0].args.at(-1);
  await mkdir(directory, {recursive: true});
  async function record(file) {
    const id = Date.now() + "-" + randomUUID();
    const entry = {version: 1, id, file, sourceHash: "0".repeat(64), input: {term: "a"}};
    const filename = path.join(directory, id + ".json");
    await writeFile(filename, JSON.stringify(entry));
    return {id, uri: uri(filename)};
  }
  const old = await record("old.rkt");
  hooks.trust();
  await ready;
  await hooks.create(old.uri);
  assert.equal(notices.length, 0);
  const first = await record("a.rkt");
  const firstNotice = hooks.create(first.uri);
  await hooks.change(first.uri);
  const second = await record("b.rkt");
  const secondNotice = hooks.change(second.uri);
  for (let i = 0; i < 100 && notices.length < 2; i++) await new Promise(resolve => setTimeout(resolve, 5));
  assert.equal(notices.length, 2);
  assert.deepEqual(commands, []);
  const a = notices.find(n => n.message.includes("a.rkt"));
  const b = notices.find(n => n.message.includes("b.rkt"));
  a.resolve(a.action);
  b.resolve(undefined);
  await Promise.all([firstNotice, secondNotice]);
  assert.deepEqual(commands, [["reflex.reviewStepperDraft", folder.uri, first.id]]);
  vscode.workspace.workspaceFolders = [];
  hooks.folders();
  assert.ok(watcherDisposed);
  await hooks.create((await record("later.rkt")).uri);
  assert.equal(notices.length, 2);
});
