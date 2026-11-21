"use strict";

const {randomUUID} = require("node:crypto");
const {createServer} = require("node:net");

const monitors = new WeakMap();
const startCommand = "workbench.mcp.startServer";
const controlsCommand = "workbench.mcp.serverOptions";
const listCommand = "workbench.mcp.listServer";

function serverName(vscode, folder) {
  const duplicate = vscode.workspace.workspaceFolders?.some(other => other.uri.scheme === "file" &&
    other.uri.toString() !== folder.uri.toString() && other.name === folder.name);
  return "Reflex Stepper Assistant · " + (duplicate ? folder.uri.fsPath : folder.name);
}

// VS Code's stable provider API gives us a launch callback but no connection-state event.
// Only the resolved definition gets this window/folder endpoint. Its status connection
// lives exactly as long as the bundled server's MCP session, including abnormal exits.
function createMonitor() {
  const token = randomUUID();
  const sockets = new Set(), connected = new Set();
  let disposed = false;
  const listener = createServer(socket => {
    sockets.add(socket);
    socket.unref();
    socket.setTimeout(2000, () => socket.destroy());
    socket.on("error", () => socket.destroy());
    socket.on("close", () => { sockets.delete(socket); connected.delete(socket); });
    let received = "";
    socket.setEncoding("ascii");
    socket.on("data", part => {
      received += part;
      if (!token.startsWith(received) || connected.has(socket)) { socket.destroy(); return; }
      if (received === token) { socket.setTimeout(0); connected.add(socket); }
    });
  });
  const endpoint = new Promise((resolve, reject) => {
    listener.once("error", reject);
    listener.listen(0, "127.0.0.1", () => {
      if (disposed) { listener.close(); resolve({}); return; }
      listener.unref();
      resolve({REFLEX_STATUS_PORT: String(listener.address().port), REFLEX_STATUS_TOKEN: token});
    });
  });
  return {endpoint, connected, dispose() {
    disposed = true;
    if (listener.listening) listener.close();
    for (const socket of sockets) socket.destroy();
    connected.clear();
  }};
}

async function serverStatusEnv(context, folder) {
  let folders = monitors.get(context);
  if (!folders) {
    monitors.set(context, folders = new Map());
    context.subscriptions.push({dispose() { for (const monitor of folders.values()) monitor.dispose(); folders.clear(); }});
  }
  const key = folder.uri.toString();
  let monitor = folders.get(key);
  if (!monitor || monitor.failed) folders.set(key, monitor = createMonitor());
  try { return await monitor.endpoint; }
  catch {
    // Status is optional. The user's actual MCP tools still work when loopback is unavailable.
    monitor.failed = true;
    return {};
  }
}

function pruneServerMonitors(context, vscode) {
  const folders = monitors.get(context);
  if (!folders) return;
  const current = new Set(vscode.workspace.workspaceFolders?.map(folder => folder.uri.toString()));
  for (const [key, monitor] of folders) {
    if (!current.has(key)) { monitor.dispose(); folders.delete(key); }
  }
}

function readServerState(context, vscode, folder) {
  const inWorkspace = folder?.uri.scheme === "file" && vscode.workspace.workspaceFolders?.some(f => f.uri.toString() === folder.uri.toString());
  const name = inWorkspace ? serverName(vscode, folder) : "Reflex Stepper Assistant";
  const unavailable = detail => ({name, state: "unavailable", label: "Unavailable", detail, canStart: false, canManage: false});
  if (!inWorkspace) return unavailable("Open the Racket file in a local workspace folder.");
  if (!vscode.workspace.isTrusted) return unavailable("Trust this workspace to use its stepper tools.");
  if (!vscode.lm?.registerMcpServerDefinitionProvider) return unavailable("This VS Code host does not support MCP server providers.");
  const config = vscode.workspace.getConfiguration?.("chat", folder.uri);
  const access = config?.get("mcp.access");
  const setting = access === "none" ? "chat.mcp.access" :
    access === undefined && config?.get("mcp.enabled") === false ? "chat.mcp.enabled" : undefined;
  if (setting) return {name, state: "unavailable", label: "MCP disabled",
    detail: "Open server controls to review the MCP access setting in VS Code.", setting, canStart: false, canManage: true};
  const monitor = monitors.get(context)?.get(folder.uri.toString());
  if (monitor?.failed) return {name, state: "unavailable", label: "Status unavailable",
    detail: "Open server controls to see the connection in VS Code.", canStart: true, canManage: true};
  const running = !!monitor?.connected.size;
  return {name, state: running ? "running" : "disconnected", label: running ? "Running" : "Disconnected",
    detail: running ? "VS Code has a live MCP connection for this folder." : "Start the server to connect its stepper tools in this window.",
    canStart: !running, canManage: true};
}

async function runServerCommand(command, context, vscode, folder) {
  const state = readServerState(context, vscode, folder);
  if (!state.canManage || (command === startCommand && state.setting)) throw new Error(state.detail);
  if (state.setting) return vscode.commands.executeCommand("workbench.action.openSettings", "@id:" + state.setting);
  const available = await vscode.commands.getCommands(true);
  if (available.includes(command)) {
    // Both 1.102 and current VS Code key extension-provided definitions by extension ID and label.
    const serverId = context.extension.id.toLowerCase() + "/" + state.name;
    await vscode.commands.executeCommand(command, serverId);
    if (command === startCommand && readServerState(context, vscode, folder).state !== "running")
      return {message: "If the server stays disconnected, open server controls to check its status and output."};
    return;
  }
  if (available.includes(listCommand)) {
    await vscode.commands.executeCommand(listCommand);
    return {message: "Choose " + state.name + " in the server list."};
  }
  throw new Error("The MCP server controls are unavailable in this VS Code window. Check that MCP is enabled.");
}

module.exports = {serverName, serverStatusEnv, pruneServerMonitors, readServerState,
  startServer: (context, vscode, folder) => runServerCommand(startCommand, context, vscode, folder),
  manageServer: (context, vscode, folder) => runServerCommand(controlsCommand, context, vscode, folder)};
