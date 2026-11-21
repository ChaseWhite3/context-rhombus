"use strict";

const {test} = require("node:test");
const assert = require("node:assert/strict");
const fs = require("node:fs/promises");
const os = require("node:os");
const path = require("node:path");
const {readClaudeMcp, connectClaudeMcp} = require("../claude-code-mcp.cjs");
const {draftsDirectory} = require("../stepper-mcp-provider.cjs");

const uri = fsPath => ({scheme: "file", fsPath, toString: () => "file://" + fsPath});
async function fixture(t) {
  const tmp = await fs.realpath(await fs.mkdtemp(path.join(os.tmpdir(), "reflex-claude-mcp-")));
  t.after(() => fs.rm(tmp, {force: true, recursive: true}));
  const config = path.join(tmp, "profile");
  const extension = path.join(tmp, "claude code");
  const bin = path.join(extension, "resources", "native-binary", process.platform === "win32" ? "claude.exe" : "claude");
  const folder = {uri: uri(path.join(tmp, "my program $ (test)"))};
  await Promise.all([config, folder.uri.fsPath, path.dirname(bin)].map(dir => fs.mkdir(dir, {recursive: true})));
  const mockCli = `#!/usr/bin/env node
const fs = require("node:fs");
const path = require("node:path");
const profile = process.env.CLAUDE_CONFIG_DIR;
const [mcp, action, scope, local, name, json] = process.argv.slice(2);
if (mcp !== "mcp" || action !== "add-json" || scope !== "--scope" || local !== "local") process.exit(42);
const old = fs.existsSync(path.join(profile, ".config.json"));
const file = path.join(profile, old ? ".config.json" : ".claude.json");
const settings = fs.existsSync(file) ? JSON.parse(fs.readFileSync(file, "utf8")) : {};
const project = ((settings.projects ||= {})[process.cwd()] ||= {});
const servers = (project.mcpServers ||= {});
fs.appendFileSync(path.join(profile, "calls"), JSON.stringify(process.argv.slice(2, 6)) + "\\n");
if (Object.hasOwn(servers, name)) process.exit(1);
servers[name] = JSON.parse(json);
fs.writeFileSync(file, JSON.stringify(settings));
`;
  await fs.writeFile(bin, mockCli, {mode: 0o700});
  const context = {globalStorageUri: uri(path.join(tmp, "Reflex data")), extensionUri: uri(path.resolve(__dirname, ".."))};
  const vscode = {workspace: {isTrusted: true, getWorkspaceFolder: f => f.fsPath === folder.uri.fsPath ? folder : undefined,
    getConfiguration: () => ({get: () => [{name: "CLAUDE_CONFIG_DIR", value: config}]})},
    extensions: {getExtension: id => id === "anthropic.claude-code" ? {extensionUri: uri(extension)} : undefined}};
  const read = () => readClaudeMcp(context, vscode, folder);
  const connect = () => connectClaudeMcp(context, vscode, folder);
  return {tmp, config, folder, context, vscode, read, connect};
}

test("Claude registers one private folder's MCP server and reuses its stable runtime after extension updates",
  {skip: process.platform === "win32" && "The test CLI is a POSIX executable script."}, async t => {
  const f = await fixture(t);
  const before = await f.read();
  assert.ok(before.canConnect);
  assert.equal(before.configured, false);
  assert.deepEqual(await fs.readdir(f.config), []);
  const first = await f.connect();
  assert.equal(first.added, true);
  assert.equal(first.name, before.name);
  const native = JSON.parse(await fs.readFile(path.join(f.config, ".claude.json"), "utf8"));
  assert.deepEqual(Object.keys(native.projects), [f.folder.uri.fsPath]);
  const definition = native.projects[f.folder.uri.fsPath].mcpServers[first.name];
  assert.deepEqual(definition.args.slice(1), ["--workspace", f.folder.uri.fsPath, "--drafts-dir", draftsDirectory(f.context, f.folder)]);
  assert.deepEqual(definition.env, {ELECTRON_RUN_AS_NODE: "1"});
  assert.equal(definition.command, process.execPath);
  assert.ok(definition.args[0].startsWith(f.context.globalStorageUri.fsPath + path.sep));
  const launcher = await fs.readFile(definition.args[0], "utf8");
  const current = await f.read();
  assert.ok(current.configured);
  assert.equal(current.canConnect, false);
  assert.equal((await f.connect()).added, false);

  const updated = path.join(f.tmp, "new version");
  for (const dir of ["racket", "mcp"]) await fs.cp(path.join(f.context.extensionUri.fsPath, dir), path.join(updated, dir), {recursive: true});
  await fs.appendFile(path.join(updated, "mcp/stepper-server.mjs"), "\n// updated\n");
  f.context.extensionUri = uri(updated);
  assert.equal((await f.connect()).added, false);
  assert.notEqual(await fs.readFile(definition.args[0], "utf8"), launcher);
  assert.equal((await fs.readFile(path.join(f.config, "calls"), "utf8")).trim().split("\n").length, 1);
  assert.deepEqual(await fs.readdir(f.folder.uri.fsPath), []);
});

test("a different server under the same local name is reported without executing or overwriting its config", async t => {
  const f = await fixture(t);
  const {name} = await f.read();
  const settings = {projects: {[f.folder.uri.fsPath]: {mcpServers: {[name]: {command:"unrelated-tool",env:{EXAMPLE:"private-example"}}}}}};
  const data = JSON.stringify(settings);
  await fs.writeFile(path.join(f.config, ".claude.json"), data);
  const state = await f.read();
  assert.equal(state.canConnect, false);
  assert.equal(state.configured, false);
  assert.match(state.serverLabel, /in use/);
  assert.ok(!JSON.stringify(state).includes("private-example"));
  await assert.rejects(f.connect(), /different server/);
  assert.equal(await fs.readFile(path.join(f.config, ".claude.json"), "utf8"), data);
  assert.deepEqual(await fs.readdir(f.config), [".claude.json"]);
});

test("legacy Claude profiles and the primary project of a linked worktree resolve the same registration",
  {skip: process.platform === "win32" && "The test CLI is a POSIX executable script."}, async t => {
  const f = await fixture(t);
  const oldFile = path.join(f.config, ".config.json");
  await fs.writeFile(oldFile, "{}");
  const created = await f.connect();
  const primary = path.join(f.tmp, "main");
  const git = path.join(primary, ".git");
  const worktreeGit = path.join(git, "worktrees", "linked");
  await fs.mkdir(worktreeGit, {recursive: true});
  await fs.writeFile(path.join(worktreeGit, "commondir"), "../..\n");
  await fs.writeFile(path.join(f.folder.uri.fsPath, ".git"), "gitdir: " + worktreeGit + "\n");
  const profile = JSON.parse(await fs.readFile(oldFile, "utf8"));
  profile.projects[primary] = profile.projects[f.folder.uri.fsPath];
  delete profile.projects[f.folder.uri.fsPath];
  await fs.writeFile(oldFile, JSON.stringify(profile));
  assert.equal((await f.read()).configured, true);
  assert.deepEqual(await f.connect(), {...created, added: false});
  f.vscode.workspace.isTrusted = false;
  assert.equal((await f.read()).canConnect, false);
  await assert.rejects(f.connect(), /Trust this workspace/);
});

test("a registration in a former parent project cannot satisfy a nested independent project", async t => {
  const f = await fixture(t);
  const {name} = await f.read();
  const definition = {type: "stdio", command: process.execPath, env: {ELECTRON_RUN_AS_NODE: "1"},
    args: [path.join(f.context.globalStorageUri.fsPath, "claude-code", "stepper.mjs"),
      "--workspace", f.folder.uri.fsPath, "--drafts-dir", draftsDirectory(f.context, f.folder)]};
  const profile = {projects: {[f.tmp]: {mcpServers: {[name]: definition}}}};
  await fs.writeFile(path.join(f.config, ".claude.json"), JSON.stringify(profile));
  assert.equal((await f.read()).configured, false, "unversioned directories each have their own scope");
  await fs.mkdir(path.join(f.tmp, ".git"));
  assert.equal((await f.read()).configured, true, "one repository shares its primary root");
  await fs.mkdir(path.join(f.folder.uri.fsPath, ".git"));
  assert.equal((await f.read()).configured, false, "nested repo has a new root");
});
