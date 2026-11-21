"use strict";

const {execFile} = require("node:child_process");
const {createHash, randomUUID} = require("node:crypto");
const {constants} = require("node:fs");
const {access, mkdir, mkdtemp, readFile, realpath, rename, rm, stat, writeFile} = require("node:fs/promises");
const os = require("node:os");
const path = require("node:path");
const {promisify} = require("node:util");
const {draftsDirectory} = require("./stepper-mcp-provider.cjs");

const execute = promisify(execFile);
const files = ["mcp/stepper-server.mjs", "mcp/THIRD_PARTY_NOTICES.txt", "racket/stepper-draft.rkt",
  "racket/model-source.rkt", "racket/grammar.rkt", "racket/stepper-call.rkt"];

function registration(context, folder) {
  const drafts = draftsDirectory(context, folder);
  const runtime = path.join(context.globalStorageUri.fsPath, "claude-code");
  const name = "reflex-stepper-" + createHash("sha256").update(drafts).digest("hex").slice(0, 12);
  return {name, runtime, definition: {type: "stdio", command: process.execPath, env: {ELECTRON_RUN_AS_NODE: "1"},
    args: [path.join(runtime, "stepper.mjs"), "--workspace", folder.uri.fsPath, "--drafts-dir", drafts]}};
}

async function executable(vscode) {
  const extension = vscode.extensions?.getExtension("anthropic.claude-code");
  if (!extension) return;
  const filename = process.platform === "win32" ? "claude.exe" : "claude";
  const bundled = extension.extensionUri?.fsPath || extension.extensionPath;
  const candidates = [bundled && path.join(bundled, "resources", "native-binary", filename),
    ...((process.env.PATH || "").split(path.delimiter).filter(dir => path.isAbsolute(dir)).map(dir => path.join(dir, filename))),
    path.join(os.homedir(), ".local", "bin", filename)];
  for (const entry of candidates.filter(Boolean)) {
    try { await access(entry, constants.X_OK); return entry; } catch { /* Try the next installation. */ }
  }
}

function configDirectory(vscode, folder) {
  // Honor the extension's Claude profile override without forwarding model keys or provider settings.
  const variables = vscode.workspace.getConfiguration?.("claudeCode", folder.uri)?.get("environmentVariables");
  const configured = (Array.isArray(variables) && variables.find(v => v.name === "CLAUDE_CONFIG_DIR")?.value) ||
    process.env.CLAUDE_CONFIG_DIR;
  return configured && path.resolve(folder.uri.fsPath, configured);
}

async function localEntry(directory, folder, name) {
  // Claude's documented local scope is in its per-project MCP map. Read this one
  // entry without invoking 'mcp get', which health-checks (and can execute) it.
  const legacy = path.join(directory || path.join(os.homedir(), ".claude"), ".config.json");
  const current = path.join(directory || os.homedir(), ".claude.json");
  let projects;
  for (const filename of [legacy, current]) {
    try {
      const text = await readFile(filename, "utf8");
      if (!text.trim()) continue;
      projects = JSON.parse(text).projects || {};
      break;
    } catch (error) {
      if (error.code !== "ENOENT") throw new Error("Reflex could not verify Claude Code’s local MCP settings. Check your Claude Code profile and try again.");
    }
  }
  if (!projects) return;
  const entryAt = root => (projects[root] || projects[root.split(path.sep).join("/")])?.mcpServers?.[name];
  // Claude keys a Git project's settings by its primary checkout, including
  // when it was launched in a subdirectory or a linked worktree.
  const cwd = await realpath(folder.uri.fsPath);
  for (let root = cwd; ; root = path.dirname(root)) {
    const dotGit = path.join(root, ".git");
    try {
      if ((await stat(dotGit)).isDirectory()) return entryAt(root);
      const marker = (await readFile(dotGit, "utf8")).trim();
      if (marker.startsWith("gitdir: ")) {
        const gitDir = path.resolve(root, marker.slice(8));
        let common;
        try { common = (await readFile(path.join(gitDir, "commondir"), "utf8")).trim(); }
        catch (error) { if (error.code !== "ENOENT") throw error; }
        if (common) {
          const primaryGit = await realpath(path.resolve(gitDir, common));
          if (path.basename(primaryGit) === ".git") return entryAt(path.dirname(primaryGit));
        }
        return entryAt(root);
      }
    } catch (error) {
      if (!["ENOENT", "ENOTDIR"].includes(error.code)) throw error;
    }
    if (path.dirname(root) === root) return entryAt(cwd);
  }
}

function matches(entry, expected) {
  return entry && (entry.type || "stdio") === "stdio" && entry.command === expected.command &&
    JSON.stringify(entry.args) === JSON.stringify(expected.args) &&
    entry.env?.ELECTRON_RUN_AS_NODE === "1" && Object.keys(entry.env).length === 1;
}

function inWorkspace(vscode, folder) {
  return folder?.uri.scheme === "file" && vscode.workspace.isTrusted &&
    vscode.workspace.getWorkspaceFolder(folder.uri)?.uri.toString() === folder.uri.toString();
}

async function readClaudeMcp(context, vscode, folder) {
  const unavailable = serverDetail => ({serverLabel: "Unavailable", serverDetail, configured: false, canConnect: false});
  if (!inWorkspace(vscode, folder)) return unavailable("Open the source in a trusted local workspace folder.");
  if (!await executable(vscode)) return unavailable("Install or enable the Claude Code extension and its CLI on this extension host.");
  const {name, definition} = registration(context, folder);
  try {
    const entry = await localEntry(configDirectory(vscode, folder), folder, name);
    if (entry && !matches(entry, definition)) return {name, serverLabel: "Name already in use", configured: false, canConnect: false,
      serverDetail: "A different Claude Code server uses " + name + ". Review that entry in Claude Code’s /mcp before connecting Reflex."};
    const configured = Boolean(entry);
    return {name, configured, canConnect: !configured, serverLabel: configured ? "Configured for this folder" : "Ready to connect",
      serverDetail: configured ? "Open a new Claude Code conversation to load the tools. Use /mcp there for live status." :
        "Connecting adds the Reflex tools to your private Claude Code configuration for this project."};
  } catch (error) {
    return {name, ...unavailable(error.message)};
  }
}

// A VSIX install directory is versioned and can disappear on update. Publish a
// complete immutable runtime before switching the stable entry in Claude's config.
// Existing MCP sessions can still launch Racket helpers from their own runtime.
async function installRuntime(context, runtime) {
  const buffers = await Promise.all(files.map(file => readFile(path.join(context.extensionUri.fsPath, file))));
  const digest = createHash("sha256");
  for (const buffer of buffers) digest.update(createHash("sha256").update(buffer).digest());
  const release = digest.digest("hex");
  await mkdir(runtime, {recursive: true, mode: 0o700});
  const target = path.join(runtime, release);
  try { await access(target); }
  catch {
    const stage = await mkdtemp(path.join(runtime, ".install-"));
    try {
      await Promise.all(["mcp", "racket"].map(dir => mkdir(path.join(stage, dir))));
      await Promise.all(files.map((file, index) => writeFile(path.join(stage, file), buffers[index])));
      try { await rename(stage, target); }
      catch (error) { if (!["EEXIST", "ENOTEMPTY"].includes(error.code)) throw error; }
    } finally { await rm(stage, {recursive: true, force: true}); }
  }
  const launcher = 'import "./' + release + '/mcp/stepper-server.mjs";\n';
  const tmp = path.join(runtime, "." + randomUUID() + ".tmp");
  try {
    await writeFile(tmp, launcher, {mode: 0o600, flag: "wx"});
    await rename(tmp, path.join(runtime, "stepper.mjs"));
  } finally { await rm(tmp, {force: true}); }
}

async function connectClaudeMcp(context, vscode, folder) {
  if (!inWorkspace(vscode, folder)) throw new Error("Trust this workspace folder to connect its Reflex tools.");
  const cli = await executable(vscode);
  if (!cli) throw new Error("Claude Code’s CLI is unavailable. Enable the Claude Code extension or install the CLI on this extension host.");
  const {name, runtime, definition} = registration(context, folder);
  const directory = configDirectory(vscode, folder);
  const entry = await localEntry(directory, folder, name);
  const collision = "Claude Code already has a different server named " + name + ". Review the entry in /mcp before connecting Reflex.";
  if (entry && !matches(entry, definition)) throw new Error(collision);
  await installRuntime(context, runtime);
  if (!inWorkspace(vscode, folder)) throw new Error("The source folder is no longer in a trusted workspace.");

  // add-json makes Claude choose the project scope (including git worktrees),
  // handles its own file locks, and never replaces an existing local entry.
  const message = "Reflex tools are configured for new Claude Code conversations in this project.";
  if (entry) return {name, added: false, message};
  let added = true;
  try {
    await execute(cli, ["mcp", "add-json", "--scope", "local", name, JSON.stringify(definition)], {
      cwd: folder.uri.fsPath, env: {...process.env, ...(directory && {CLAUDE_CONFIG_DIR: directory})},
      shell: false, timeout: 20000, windowsHide: true, maxBuffer: 256 * 1024
    });
  } catch {
    const current = await localEntry(directory, folder, name);
    if (matches(current, definition)) added = false; // Another window registered it.
    else if (current) throw new Error(collision);
    else throw new Error("Claude Code could not add the local MCP server. Check your Claude Code installation and project’s MCP policy, then try again.");
  }
  return {name, added, message};
}

module.exports = {readClaudeMcp, connectClaudeMcp};
