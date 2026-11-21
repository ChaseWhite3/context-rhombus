"use strict";

const assert = require("node:assert/strict");
const {test} = require("node:test");
const {readClaudeCode, openClaudeCodeDraft} = require("../claude-code-chat.cjs");

const primary = "claude-vscode.primaryEditor.open";
const makeFolder = name => ({name, uri: {scheme: "file", toString: () => "file:///" + name}});
const folder = makeFolder("program");
const prompt = 'Inspect "nested & more/4-9.rkt".\nThe term is (λ (x) "a+b # %2F") &session=other.';

function host() {
  const calls = [], uris = [];
  const extension = {packageJSON: {version: "2.1.330"}};
  const vscode = {workspace: {workspaceFolders: [folder], isTrusted: true},
    extensions: {getExtension: id => {assert.equal(id, "anthropic.claude-code"); return extension;}},
    commands: {getCommands: async () => [primary], executeCommand: async (...args) => calls.push(args)},
    Uri: {from: fields => fields},
    env: {uriScheme: "vscode-insiders", openExternal: async uri => {uris.push(uri); return true;}}};
  return {vscode, calls, uris, extension};
}

test("hands the complete unsent request to the installed Claude Code editor in the source window", async () => {
  const {vscode, calls, uris} = host();
  assert.equal(readClaudeCode(vscode, folder).available, true);
  await openClaudeCodeDraft(vscode, prompt, folder);
  assert.deepEqual(calls, [[primary, undefined, prompt]]);
  assert.deepEqual(uris, []);
});

test("uses Anthropic's prefill-only URI if the native editor command is unavailable", async () => {
  const {vscode, calls, uris} = host();
  vscode.commands.getCommands = async () => [];
  await openClaudeCodeDraft(vscode, prompt, folder);
  const [uri] = uris;
  assert.equal(uri.scheme, "vscode-insiders");
  assert.equal(uri.authority, "anthropic.claude-code");
  assert.equal(uri.path, "/open");
  assert.deepEqual([...new URLSearchParams(uri.query)], [["prompt", prompt]]);
  assert.deepEqual(calls, []);
  vscode.env.openExternal = async () => false;
  await assert.rejects(openClaudeCodeDraft(vscode, prompt, folder), /could not open/);
});

test("explains missing or outdated Claude Code before opening a session", async () => {
  const {vscode, extension, calls, uris} = host();
  extension.packageJSON.version = "2.1.71";
  assert.match(readClaudeCode(vscode, folder).detail, /Update Claude Code/);
  await assert.rejects(openClaudeCodeDraft(vscode, prompt, folder), /2\.1\.72/);
  extension.packageJSON.version = "2.1.72";
  assert.ok(readClaudeCode(vscode, folder).available);
  vscode.extensions.getExtension = () => undefined;
  await assert.rejects(openClaudeCodeDraft(vscode, prompt, folder), /Install or enable/);
  assert.deepEqual(calls, []);
  assert.deepEqual(uris, []);
});

test("opens only for the project whose MCP registration Claude Code will load", async () => {
  const {vscode, calls} = host();
  const second = makeFolder("another-project");
  vscode.workspace.workspaceFolders.push(second);
  assert.equal(readClaudeCode(vscode, folder).available, true);
  assert.equal(readClaudeCode(vscode, second).available, false);
  await assert.rejects(openClaudeCodeDraft(vscode, prompt, second), /another-project/);
  vscode.workspace.isTrusted = false;
  await assert.rejects(openClaudeCodeDraft(vscode, prompt, folder), /trusted/);
  assert.deepEqual(calls, []);
});

test("a native open failure preserves the draft for retry without launching a duplicate tab", async () => {
  const {vscode, uris} = host();
  vscode.commands.executeCommand = async () => {throw new Error("Claude Code could not activate");};
  await assert.rejects(openClaudeCodeDraft(vscode, prompt, folder), /could not activate/);
  assert.deepEqual(uris, []);
});
