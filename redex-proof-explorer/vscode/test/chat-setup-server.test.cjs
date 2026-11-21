"use strict";
const assert = require("node:assert/strict");
const {test} = require("node:test");
const {manageServer, readServerState, startServer} = require("../chat-setup-server.cjs");

function folder(fsPath) {
  return {name: "example", uri: {scheme: "file", fsPath, toString: () => "file://" + fsPath}};
}

test("MCP setup targets the advertised server for the chosen workspace root", async () => {
  const context = {extension: {id: "Local.Reflex"}};
  const first = folder("/first/example"), second = folder("/second/example");
  const invoked = [];
  let available = ["workbench.mcp.startServer", "workbench.mcp.serverOptions", "workbench.mcp.listServer"];
  const vscode = {workspace: {workspaceFolders: [first, second], isTrusted: true},
    lm: {registerMcpServerDefinitionProvider() {}},
    commands: {getCommands: async () => available, executeCommand: (...args) => invoked.push(args)}};
  assert.equal(readServerState(context, vscode, second).state, "disconnected");
  await startServer(context, vscode, second);
  await manageServer(context, vscode, second);
  const id = "local.reflex/Reflex Stepper Assistant · /second/example";
  assert.deepEqual(invoked, [[available[0], id], [available[1], id]]);
  assert.equal(readServerState(context, vscode, second).state, "disconnected");
  available = ["workbench.mcp.listServer"];
  await manageServer(context, vscode, second);
  assert.deepEqual(invoked.pop(), ["workbench.mcp.listServer"]);
  available = [];
  await assert.rejects(startServer(context, vscode, second), /unavailable/);
  vscode.workspace.getConfiguration = () => ({get: key => key === "mcp.access" ? "none" : undefined});
  assert.equal(readServerState(context, vscode, second).canStart, false);
  await manageServer(context, vscode, second);
  assert.deepEqual(invoked.pop(), ["workbench.action.openSettings", "@id:chat.mcp.access"]);
  vscode.workspace.isTrusted = false;
  assert.equal(readServerState(context, vscode, second).canStart, false);
  await assert.rejects(startServer(context, vscode, second), /Trust this workspace/);
  assert.equal(readServerState(context, vscode, folder("/removed")).canManage, false);
});
