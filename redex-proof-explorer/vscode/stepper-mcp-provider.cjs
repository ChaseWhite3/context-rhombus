"use strict";

const {createHash} = require("node:crypto");
const {mkdir, readFile, readdir, rm} = require("node:fs/promises");
const path = require("node:path");
const {serverName, serverStatusEnv, pruneServerMonitors} = require("./chat-setup-server.cjs");

const recordId = /^\d{13}-[0-9a-f]{8}-[0-9a-f]{4}-4[0-9a-f]{3}-[89ab][0-9a-f]{3}-[0-9a-f]{12}$/;

function draftsDirectory(context, folder) {
  const key = createHash("sha256").update(folder.uri.toString()).digest("hex");
  return path.join(context.globalStorageUri.fsPath, "stepper-drafts", key);
}

async function* pendingStepperDrafts(context, folder, id) {
  const directory = draftsDirectory(context, folder);
  if (id !== undefined && !recordId.test(id)) throw new Error("Invalid stepper draft ID.");
  let ids;
  try {
    ids = id ? [id] : (await readdir(directory))
      .filter(name => name.endsWith(".json")).map(name => name.slice(0, -5)).filter(name => recordId.test(name)).sort().reverse();
  } catch (error) {
    if (error.code === "ENOENT") return;
    throw error;
  }
  for (const candidate of ids) {
    try {
      const draft = JSON.parse(await readFile(path.join(directory, candidate + ".json"), "utf8"));
      if (draft.version !== 1 || draft.id !== candidate || typeof draft.file !== "string" ||
          !/^[a-f0-9]{64}$/.test(draft.sourceHash) || typeof draft.input !== "object" || !draft.input) {
        throw new Error("The saved stepper draft is incomplete. Ask for a new proposal.");
      }
      yield draft;
    } catch (error) {
      if (error.code !== "ENOENT") throw error;
    }
  }
}

async function readPendingStepperDraft(context, folder, id) {
  for await (const draft of pendingStepperDrafts(context, folder, id)) return draft;
}

async function listPendingStepperDrafts(context, folder) {
  const drafts = [];
  for await (const draft of pendingStepperDrafts(context, folder)) drafts.push(draft);
  return drafts;
}

async function clearPendingStepperDraft(context, folder, id) {
  if (!recordId.test(id)) throw new Error("Invalid stepper draft ID.");
  await rm(path.join(draftsDirectory(context, folder), id + ".json"), {force: true});
}

function watchDrafts(context, vscode, folder) {
  const directory = draftsDirectory(context, folder);
  let watcher, closed = false;
  async function start() {
    await mkdir(directory, {recursive: true, mode: 0o700});
    const seen = new Set(await readdir(directory));
    if (closed) return;
    async function notify(name) {
      const id = name.endsWith(".json") && name.slice(0, -5);
      if (closed || !vscode.workspace.isTrusted || !recordId.test(id) || seen.has(name)) return;
      seen.add(name); // A rename may produce both create and change events.
      const draft = await readPendingStepperDraft(context, folder, id);
      if (!draft || closed || !vscode.workspace.isTrusted) return;
      const review = "Review Stepper Draft";
      const choice = await vscode.window.showInformationMessage("Stepper draft ready for " + draft.file + ".", review);
      if (choice === review && !closed && vscode.workspace.isTrusted)
        await vscode.commands.executeCommand("reflex.reviewStepperDraft", folder.uri, id);
    }
    const notice = name => notify(name).catch(error => console.warn("Reflex stepper draft notification:", error.message));
    watcher = vscode.workspace.createFileSystemWatcher(new vscode.RelativePattern(vscode.Uri.file(directory), "*.json"));
    watcher.onDidCreate(uri => notice(path.basename(uri.fsPath)));
    watcher.onDidChange(uri => notice(path.basename(uri.fsPath)));
    // Catch proposals published between taking the startup snapshot and registering the watcher.
    for (const name of await readdir(directory)) notice(name);
  }
  start().catch(error => console.warn("Reflex stepper draft watcher:", error.message));
  return {dispose() { closed = true; watcher?.dispose(); }};
}

function registerStepperMcpProvider(context, vscode = require("vscode")) {
  if (!vscode.lm?.registerMcpServerDefinitionProvider) return;
  const changed = new vscode.EventEmitter();
  const provider = {
    onDidChangeMcpServerDefinitions: changed.event,
    provideMcpServerDefinitions() {
      if (!vscode.workspace.isTrusted) return [];
      const folders = (vscode.workspace.workspaceFolders || []).filter(folder => folder.uri.scheme === "file");
      return folders.map(folder => {
        const server = new vscode.McpStdioServerDefinition(serverName(vscode, folder), process.execPath, [
          path.join(context.extensionUri.fsPath, "mcp", "stepper-server.mjs"),
          "--workspace", folder.uri.fsPath, "--drafts-dir", draftsDirectory(context, folder)
        ], {ELECTRON_RUN_AS_NODE: "1"}, context.extension.packageJSON.version);
        server.cwd = folder.uri;
        return server;
      });
    },
    async resolveMcpServerDefinition(server) {
      const folder = vscode.workspace.workspaceFolders?.find(f => f.uri.toString() === server.cwd.toString());
      if (!folder || !vscode.workspace.isTrusted) return;
      const env = await serverStatusEnv(context, folder);
      const resolved = new vscode.McpStdioServerDefinition(server.label, server.command, server.args,
        {...server.env, ...env}, server.version);
      resolved.cwd = folder.uri;
      return resolved;
    }
  };
  const watchers = new Map();
  function syncWatchers() {
    if (!vscode.window?.showInformationMessage || !vscode.workspace.createFileSystemWatcher) return;
    const folders = (vscode.workspace.isTrusted ? vscode.workspace.workspaceFolders || [] : [])
      .filter(folder => folder.uri.scheme === "file");
    const active = new Set(folders.map(folder => folder.uri.toString()));
    for (const [key, watcher] of watchers) {
      if (!active.has(key)) { watcher.dispose(); watchers.delete(key); }
    }
    for (const folder of folders) {
      const key = folder.uri.toString();
      if (!watchers.has(key)) watchers.set(key, watchDrafts(context, vscode, folder));
    }
  }
  const refresh = () => { pruneServerMonitors(context, vscode); syncWatchers(); changed.fire(); };
  syncWatchers();
  context.subscriptions.push(changed, vscode.workspace.onDidGrantWorkspaceTrust(refresh),
    vscode.workspace.onDidChangeWorkspaceFolders(refresh),
    {dispose() { for (const watcher of watchers.values()) watcher.dispose(); watchers.clear(); }},
    vscode.lm.registerMcpServerDefinitionProvider("reflex.stepperDrafts", provider));
}

module.exports = {draftsDirectory, registerStepperMcpProvider, readPendingStepperDraft, listPendingStepperDrafts, clearPendingStepperDraft};
