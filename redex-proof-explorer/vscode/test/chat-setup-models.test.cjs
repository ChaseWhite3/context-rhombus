"use strict";

const {test} = require("node:test");
const assert = require("node:assert/strict");
const {readModels, connectClaude, manageModels, openChatDraft} = require("../chat-setup-models.cjs");

const chat = "workbench.action.chat.open";
const manager = "workbench.action.chat.manage";
const picker = "workbench.action.chat.openModelPicker";
const anthropic = {vendor: "anthropic", id: "claude", name: "Claude", family: "sonnet", version: "4.6"};
const copilot = {...anthropic, vendor: "copilot"};
const prompt = "Help me draft a stepper.";
const draft = {mode: "agent", query: prompt, isPartialQuery: true};

function host({version = "1.146.0", models = [anthropic, copilot], commands = [chat, manager, picker]} = {}) {
  const calls = [];
  const vscode = {version, commands: {getCommands: async () => commands,
    executeCommand: async (...args) => { calls.push(args); }}, lm: {selectChatModels: async () => models}};
  return {vscode, calls, models};
}

test("lists Claude from both providers without exposing the model APIs to the webview", async () => {
  const {vscode, calls} = host();
  const catalog = await readModels(vscode);
  assert.deepEqual(catalog.models.map(row => row.detail), ["Anthropic", "GitHub Copilot"]);
  const [first, second] = catalog.models;
  assert.deepEqual(Object.keys(first).sort(), ["detail", "id", "name"]);
  assert.notEqual(first.id, second.id);
  assert.equal((await readModels(vscode)).models[0].id, first.id);
  assert.ok(catalog.canManageModels && catalog.canConnectClaude);
  assert.match(catalog.modelHint, /tool calling/);
  assert.deepEqual(calls, []);
});

test("hands Chat the exact same-provider model selector and an unsent Agent draft", async () => {
  const {vscode, calls} = host({version: "1.104.0"});
  const {models} = await readModels(vscode);
  const result = await openChatDraft(vscode, prompt, models.find(model => model.detail === "Anthropic"));
  assert.deepEqual(calls, [[chat, {...draft, modelSelector: {vendor: "anthropic", id: "claude", family: "sonnet", version: "4.6"}}]]);
  assert.equal(result.modelApplied, true);
});

test("prefilling a draft with current Chat model leaves native selection to Chat", async () => {
  const {vscode, calls} = host();
  vscode.lm.selectChatModels = () => { throw new Error("discovery unavailable"); };
  const result = await openChatDraft(vscode, prompt, "");
  assert.deepEqual(calls, [[chat, draft]]);
  assert.equal(result.modelApplied, false);
});

test("old VS Code and duplicate provider groups use the native model picker before send", async () => {
  for (const options of [{version: "1.103.2"}, {models: [anthropic, {...anthropic}]}]) {
    const {vscode, calls} = host(options);
    const {models} = await readModels(vscode);
    const result = await openChatDraft(vscode, prompt, models[0].id);
    assert.deepEqual(calls, [[chat, draft], [picker]]);
    assert.match(result.message, /Claude \(Anthropic\).*before sending/);
    assert.equal(result.modelApplied, false);
  }
});

test("provider removal or native selector failure never retries with a different model", async () => {
  const {vscode, calls, models} = host();
  const {models: choices} = await readModels(vscode);
  models.shift();
  await assert.rejects(openChatDraft(vscode, prompt, choices[0]), /no longer available/);
  assert.deepEqual(calls, []);
  vscode.commands.executeCommand = async (...args) => { calls.push(args); throw new Error("selection rejected"); };
  await assert.rejects(openChatDraft(vscode, prompt, choices[1]), /Claude \(GitHub Copilot\)/);
  assert.equal(calls.length, 1);
  assert.equal(calls[0][1].modelSelector.vendor, "copilot");
});

test("Claude setup and model management use native credential and management UIs", async () => {
  const {vscode, calls} = host({models: []});
  const {message} = await connectClaude(vscode);
  assert.match(message, /Add Models → Anthropic/);
  await manageModels(vscode);
  assert.deepEqual(calls, [[manager], [manager]]);
  const oldCommand = "github.copilot.chat.manageBYOK";
  const old = host({commands: [oldCommand]});
  await connectClaude(old.vscode);
  assert.deepEqual(old.calls, [[oldCommand, "anthropic"]]);
  const olderCommand = "github.copilot.chat.manageModels";
  const older = host({commands: [olderCommand]});
  await connectClaude(older.vscode);
  assert.deepEqual(older.calls, [[olderCommand]]);
});

test("unavailable Chat offers recovery without starting a model request", async () => {
  const install = host({commands: ["workbench.extensions.search"]});
  const {message} = await connectClaude(install.vscode);
  assert.match(message, /Install or enable/);
  assert.deepEqual(install.calls, [["workbench.extensions.search", "@id:GitHub.copilot-chat"]]);
  const missing = host({commands: [], models: []});
  const status = await readModels(missing.vscode);
  assert.equal(status.canConnectClaude, false);
  assert.match(status.modelHint, /Enable chat/i);
  await assert.rejects(openChatDraft(missing.vscode, prompt), /Chat is unavailable/);
  await assert.rejects(manageModels(missing.vscode), /Model setup is unavailable/);
  assert.deepEqual(missing.calls, []);
});

test("a failing model provider leaves access to model setup available", async () => {
  const {vscode} = host();
  vscode.lm.selectChatModels = async () => { throw new Error("private provider details"); };
  const status = await readModels(vscode);
  assert.deepEqual(status.models, []);
  assert.ok(status.canConnectClaude && status.canManageModels);
  assert.match(status.modelHint, /could not list/);
  assert.doesNotMatch(status.modelHint, /private provider details/);
});
