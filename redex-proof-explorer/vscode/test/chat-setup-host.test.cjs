"use strict";

const {test} = require("node:test");
const assert = require("node:assert/strict");
const path = require("node:path");
const {createChatSetup} = require("../chat-setup.cjs");

function event() {
  const listeners = new Set();
  return {on(fn) { listeners.add(fn); return {dispose: () => listeners.delete(fn)}; },
    fire: (...args) => Promise.all([...listeners].map(fn => fn(...args)))};
}
const uri = fsPath => ({fsPath, toString: () => "file://" + fsPath});
const sonnet = {id: "opaque-claude-id", name: "Claude Sonnet", detail: "Anthropic"};
const firstState = {name: "Reflex Stepper Assistant · examples", label: "Disconnected", canStart: true, canManage: true};

async function setup(t, withClaude = false) {
  const panels = [], actions = [], drafts = [], notices = [], clipboard = [];
  const folder = {name: "examples", uri: uri("/tmp/source")};
  const document = {uri: uri("/tmp/source/4-9.rkt")};
  const changeModels = event();
  const context = {extensionUri: uri(path.resolve(__dirname, "..")), subscriptions: []};
  let catalog = [], status = firstState, failChat = false;
  const vscode = {Uri: {joinPath: (root, ...parts) => uri(path.join(root.fsPath, ...parts))},
    ViewColumn: {One: 1, Beside: -2}, workspace: {isTrusted: true, getWorkspaceFolder: () => folder},
    lm: {onDidChangeChatModels: changeModels.on}, env: {clipboard: {writeText: async t => clipboard.push(t)}},
    window: {visibleTextEditors: [{document, viewColumn: 1}],
      tabGroups: {all: [{viewColumn: 1}, {viewColumn: 2}]},
      showInformationMessage: async msg => notices.push(msg),
      showWarningMessage: async (_msg, action) => action,
      createWebviewPanel(type, title, column, options) {
        const receive = event(), dispose = event(), view = event(), states = [];
        const panel = {type, title, column, options, visible: true, active: true,
          webview: {cspSource: "panel.test", asWebviewUri: u => u, onDidReceiveMessage: receive.on,
            postMessage: async state => {states.push(state);return true;}},
          onDidDispose: dispose.on, onDidChangeViewState: view.on, dispose: () => dispose.fire(), changeView: view.fire,
          send: (type, fields) => receive.fire({type, ...fields}), state: () => states.at(-1)};
        panels.push(panel); return panel;
      }}
  };
  const server = {readServerState: async () => status,
    startServer: async (...args) => {actions.push(["start", ...args]); status = {...firstState, label: "Running", canStart: false};},
    manageServer: async (...args) => {actions.push(["manage", ...args]);}};
  const models = {readModels: async () => ({models: catalog, canConnectClaude: true, canManageModels: true}),
    connectClaude: async () => {actions.push(["claude"]); catalog = [sonnet]; return {message: "Configured"};},
    manageModels: async () => {actions.push(["models"]);},
    openChatDraft: async (_, prompt, chosen) => {
      if (failChat) throw new Error("Chat could not open.");
      drafts.push({prompt, chosen});return {message: "Choose Claude in Chat", modelApplied: false};
    }};
  const claudeCalls = [], settings = new Map();
  context.workspaceState = {get: key => settings.get(key), update: async (key, value) => settings.set(key, value)};
  vscode.extensions = {getExtension: id => withClaude && id === "anthropic.claude-code" ? {} : undefined};
  let registered = false;
  const claudeApi = {readClaudeCode: () => ({available: withClaude, detail: "Unavailable"}),
    openClaudeCodeDraft: async (_, prompt, folder) => {claudeCalls.push(["open", prompt, folder]);return {message: "Review your draft."};}};
  const tools = {readClaudeMcp: async () => ({
    configured: registered, canConnect: !registered, serverLabel: registered ? "Configured" : "Ready to connect", serverDetail: ""}),
    connectClaudeMcp: async (context, vscode, folder) => {
      claudeCalls.push(["connect", folder]); registered = true; return {name: "reflex-stepper-123", message: "Configured"};
    }};
  const open = createChatSetup(context, vscode, server, models, claudeApi, tools);
  t.after(() => context.subscriptions.forEach(s => s.dispose()));
  const prompt = "Inspect 4-9.rkt and start from (lambda (x) x).";
  await open(folder, document, prompt);
  const [panel] = panels;
  await panel.send("ready");
  return {panel, panels, folder, document, context, vscode, open, models, tools, settings, claudeCalls, prompt, actions, drafts, notices, clipboard,
    removeModels: async () => {catalog = []; await panel.send("refresh");},
    failChat: () => {failChat = true;}};
}

test("the setup starts the selected folder's server and keeps model setup separate from submitting a draft", async t => {
  const f = await setup(t), {panel} = f;
  assert.equal(panel.column, 2);
  assert.equal(panel.options.localResourceRoots.length, 1);
  assert.equal(panel.state().file, "4-9.rkt");
  assert.equal(panel.state().canContinue, true, "a user can choose the current model inside Chat");
  await panel.send("startServer");
  assert.deepEqual(f.actions[0], ["start", f.context, f.vscode, f.folder]);
  assert.equal(panel.state().server.label, "Running");
  await panel.send("startServer");
  assert.equal(f.actions.length, 1);
  await panel.send("manageServer");
  await panel.send("connectClaude");
  assert.deepEqual(panel.state().models, [sonnet]);
  assert.equal(panel.state().notice, "Configured");
  assert.deepEqual(f.drafts, []);
  await panel.send("selectModel", {id: sonnet.id});
  await panel.send("continue", {modelId: "invented"});
  assert.deepEqual(f.drafts, []);
  await panel.send("continue", {modelId: sonnet.id});
  assert.deepEqual(f.drafts, [{prompt: f.prompt, chosen: sonnet}]);
  assert.deepEqual(f.notices, ["Choose Claude in Chat"]);
  assert.equal(JSON.stringify(panel.state()).includes(f.prompt), false);
  await f.removeModels();
  assert.equal(panel.state().canContinue, false);
  assert.match(panel.state().error, /selected model is unavailable/i);
  await panel.send("continue", {modelId: ""});
  assert.equal(f.drafts.length, 1);
  await panel.send("selectModel", {id: ""});
  await panel.send("continue", {modelId: ""});
  assert.deepEqual(f.drafts[1], {prompt: f.prompt, chosen: undefined});
});

test("reopening setup retires its previous request and checks the trusted workspace on each action", async t => {
  const f = await setup(t);
  await f.open(f.folder, f.document, "A different term");
  await f.panel.send("continue", {modelId: ""});
  assert.deepEqual(f.drafts, []);
  const current = f.panels[1];
  await current.send("ready");
  f.vscode.workspace.getWorkspaceFolder = () => undefined;
  await current.send("continue", {modelId: ""});
  await current.send("connectClaude");
  assert.equal(current.state().canContinue, false);
  assert.deepEqual(f.actions, []);
  assert.deepEqual(f.drafts, []);
  assert.match(current.state().error, /trusted workspace/);
});

test("setup preserves the request when Chat cannot open", async t => {
  const f = await setup(t);
  f.failChat();
  await f.panel.send("continue", {modelId: ""});
  assert.match(f.panel.state().error, /Chat could not open/);
  assert.deepEqual(f.clipboard, [f.prompt]);
  assert.equal(f.panel.state().canContinue, true);
});

test("a late model refresh cannot replace a newer provider catalog", async t => {
  const f = await setup(t);
  let finish;
  f.models.readModels = () => new Promise(resolve => {finish = resolve;});
  const slow = f.panel.send("refresh");
  f.models.readModels = async () => ({models: [sonnet], canConnectClaude: true, canManageModels: true});
  await f.panel.send("refresh");
  finish({models: [], canConnectClaude: false, canManageModels: false});
  await slow;
  assert.deepEqual(f.panel.state().models, [sonnet]);
});

test("returning to the setup tab delivers changes made in VS Code's model manager", async t => {
  const f = await setup(t);
  f.models.connectClaude = async () => {
    f.panel.visible = false;
    f.panel.active = false;
    return {message: "Add Models → Anthropic"};
  };
  await f.panel.send("connectClaude");
  assert.deepEqual(f.notices, ["Add Models → Anthropic"]);
  f.panel.active = f.panel.visible = true;
  await f.panel.changeView();
  assert.equal(f.panel.state().notice, "Add Models → Anthropic");
  assert.equal(f.panel.state().busy, false);
});


test("Claude Code opens the folder-specific unsent draft with one click and uses its own tools", async t => {
  const f = await setup(t, true), {panel} = f;
  assert.equal(panel.state().selectedClient, "claudeCode");
  assert.equal(panel.state().claudeCode.canOpen, true);
  assert.deepEqual(f.claudeCalls, [], "merely opening setup does not register anything");
  await panel.send("connectClaude");
  await panel.send("startServer");
  await panel.send("continue", {modelId: ""});
  assert.deepEqual(f.actions, []);
  assert.deepEqual(f.drafts, []);
  await panel.send("openClaudeCode");
  const [connect, [open, request, folder]] = f.claudeCalls;
  assert.deepEqual(connect, ["connect", f.folder]);
  assert.equal(open, "open");
  assert.equal(folder, f.folder);
  assert.ok(request.startsWith(f.prompt + "\n"));
  assert.match(request, /mcp__reflex-stepper-123__propose_stepper/);
  assert.equal(panel.state().claudeCode.configured, true);
  assert.equal(panel.state().claudeCode.canOpen, true);
  await panel.send("selectClient", {client: "vscode"});
  assert.equal(f.settings.get("reflex.draftChatClient"), "vscode");
  await panel.send("openClaudeCode");
  assert.equal(f.claudeCalls.length, 2);
  await panel.send("continue", {modelId: ""});
  assert.deepEqual(f.drafts, [{prompt: f.prompt, chosen: undefined}]);
  await f.open(f.folder, f.document, f.prompt);
  await f.panels[1].send("ready");
  assert.equal(f.panels[1].state().selectedClient, "vscode");
});

test("registration errors stay in the Claude Code panel and can be retried", async t => {
  const f = await setup(t, true);
  const register = f.tools.connectClaudeMcp;
  f.tools.connectClaudeMcp = async () => {throw new Error("Project server name is already in use.");};
  await f.panel.send("openClaudeCode");
  assert.match(f.panel.state().error, /name is already in use/);
  assert.deepEqual(f.claudeCalls, []);
  assert.deepEqual(f.clipboard, []);
  f.tools.connectClaudeMcp = register;
  await f.panel.send("connectClaudeCodeServer");
  assert.deepEqual(f.claudeCalls, [["connect", f.folder]]);
  assert.equal(f.panel.state().error, "");
});

test("a closed or untrusted setup cannot open a chat after an in-flight registration", async t => {
  const f = await setup(t, true);
  let finish;
  f.tools.connectClaudeMcp = () => new Promise(resolve => {finish = resolve;});
  const pending = f.panel.send("openClaudeCode");
  f.vscode.workspace.isTrusted = false;
  finish({name: "reflex"});
  await pending;
  assert.deepEqual(f.claudeCalls, []);
  assert.match(f.panel.state().error, /trusted workspace/);
});
