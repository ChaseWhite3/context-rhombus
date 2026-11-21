"use strict";

const assert = require("node:assert/strict");
const {readFileSync} = require("node:fs");
const path = require("node:path");
const test = require("node:test");
const {chromium} = require("playwright-core");

test("MCP Chat Setup reflects host status and hands off the selected model in a narrow panel", async t => {
  const media = path.join(__dirname, "../media");
  const html = readFileSync(path.join(media, "chat-setup.html"), "utf8")
    .replaceAll("{{nonce}}", "setup-test").replace("{{source}}", "'self'")
    .replace("{{style}}", "chat-setup.css").replace("{{script}}", "chat-setup.js");
  const browser = await chromium.launch({headless: true});
  t.after(() => browser.close());
  const page = await browser.newPage({viewport: {width: 350, height: 560}});
  await page.route("http://panel.test/**", route => {
    const file = new URL(route.request().url()).pathname.slice(1);
    if (!file) return route.fulfill({contentType: "text/html", body: html});
    if (["chat-setup.css", "chat-setup.js"].includes(file)) return route.fulfill({path: path.join(media, file)});
    return route.abort();
  });
  await page.addInitScript(() => {
    window.messages = [];
    window.acquireVsCodeApi = () => ({postMessage: message => window.messages.push(message)});
  });
  await page.goto("http://panel.test/");
  const deliver = state => page.evaluate(data => window.dispatchEvent(new MessageEvent("message", {data})), state);
  const last = () => page.evaluate(() => window.messages.at(-1));
  const button = name => page.getByRole("button", {name, exact: true});
  const client = page.getByRole("combobox", {name: "Open request in"});
  const model = page.getByRole("combobox", {name: "Chat model"});
  const proceed = button("Continue to Chat");
  const refresh = button("Refresh");
  const connect = button("Add Anthropic API Key…");
  const manageModels = button("Manage Models…");
  assert.deepEqual(await last(), {type: "ready"});
  assert.ok(await client.isDisabled());
  assert.ok(await proceed.isHidden());

  const stopped = {
    type: "state", file: "4-9.rkt",
    selectedClient: "vscode", claudeCode: {installed: false},
    server: {name: "Reflex Stepper Assistant · tutorial", label: "Connection unconfirmed",
      detail: "Open the server in VS Code to start it.", canStart: true, canManage: true},
    models: [], selectedModelId: "", canContinue: false
  };
  await deliver(stopped);
  assert.equal(await client.inputValue(), "vscode");
  assert.ok(await client.locator("option[value='claudeCode']").isDisabled());
  assert.equal(await page.locator("#server-status").textContent(), stopped.server.label);
  assert.equal(await page.locator("#server-name").textContent(), stopped.server.name);
  assert.ok(await proceed.isDisabled());
  assert.equal(await model.locator("option:checked").textContent(), "Use current Chat model");
  for (const [control, type] of [[button("Start Server…"), "startServer"], [button("Manage Server…"), "manageServer"],
    [connect, "connectClaude"], [manageModels, "manageModels"], [refresh, "refresh"]]) {
    await control.focus();
    await control.press("Enter");
    assert.deepEqual(await last(), {type});
  }

  const ready = {...stopped,
    file: "a-very-long-workspace-file-name-that-otherwise-would-force-the-panel-to-scroll-horizontally.rkt",
    server: {...stopped.server, label: "Running", detail: "The workspace server is connected.", canStart: false},
    models: [{id: "anthropic/sonnet", name: "Claude Sonnet", detail: "Anthropic"},
      {id: "second", name: "Another model"}], canContinue: true,
    modelHint: "Use your connected provider or choose a model in VS Code Chat."
  };
  await deliver(ready);
  assert.ok(await button("Start Server…").isHidden());
  assert.equal(await page.locator("#server-status").textContent(), "Running");
  assert.equal(await page.locator("#model-hint").textContent(), ready.modelHint);
  await proceed.click();
  assert.deepEqual(await last(), {type: "continue", modelId: ""});
  await model.selectOption({label: "Claude Sonnet · Anthropic"});
  assert.deepEqual(await last(), {type: "selectModel", id: "anthropic/sonnet"});
  const selected = {...ready, selectedModelId: "anthropic/sonnet"};
  await model.focus();
  await model.evaluate(element => { window.selectedOption = element.selectedOptions[0]; });
  await deliver(selected);
  assert.ok(await model.evaluate(element => document.activeElement === element && element.selectedOptions[0] === window.selectedOption));
  await proceed.focus();
  await proceed.press("Enter");
  assert.deepEqual(await last(), {type: "continue", modelId: selected.selectedModelId});
  assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth));

  await deliver({...selected, busy: true});
  for (const control of [proceed, model, connect, manageModels, refresh]) assert.ok(await control.isDisabled());
  const error = "VS Code couldn't open the model manager.";
  await deliver({...selected, error, canManageModels: false, canConnectClaude: false});
  assert.equal(await page.getByRole("alert").textContent(), error);
  assert.ok(await connect.isDisabled());
  assert.ok(await manageModels.isDisabled());
  assert.ok(await refresh.isEnabled());
  const notice = "Choose Claude Sonnet in the Chat model picker.";
  await deliver({...selected, notice});
  assert.equal(await page.locator("#notice").textContent(), notice);
  assert.equal(await page.getByRole("alert").textContent(), "");
  await deliver({...selected, models: [], canContinue: false});
  assert.equal(await model.inputValue(), selected.selectedModelId);
  assert.equal(await model.locator("option:checked").textContent(), "Selected model unavailable");
  assert.ok(await proceed.isDisabled());
  await model.selectOption("");
  assert.deepEqual(await last(), {type: "selectModel", id: ""});
  assert.equal(await page.getByRole("textbox").count(), 0);

  const withClaude = {...selected, selectedClient: "claudeCode", claudeCode: {installed: true,
    serverLabel: "Setup needed", serverDetail: "Connect the stepper tools for the tutorial folder.",
    canOpen: true, canConnect: true}};
  await deliver(withClaude);
  assert.equal(await client.inputValue(), "claudeCode");
  assert.ok(await model.isHidden());
  assert.ok(await proceed.isHidden());
  assert.ok(await connect.isHidden());
  assert.ok(await button("Manage Server…").isHidden());
  assert.ok(await page.getByText("Running", {exact: true}).isHidden());
  assert.equal(await page.locator("#claude-server-status").textContent(), "Setup needed");
  assert.match(await page.locator("#claude-draft-hint").textContent(), /also connects.*folder/);
  assert.ok(await page.getByText(/uses your existing login/).isVisible());
  const tools = button("Connect Reflex Tools");
  const openClaude = button("Open in Claude Code");
  await tools.focus();
  await tools.press("Enter");
  assert.deepEqual(await last(), {type: "connectClaudeCodeServer"});
  await openClaude.click();
  assert.deepEqual(await last(), {type: "openClaudeCode"});
  await deliver({...withClaude, busy: true});
  for (const control of [client, tools, openClaude, refresh]) assert.ok(await control.isDisabled());
  await deliver({...withClaude, claudeCode: {...withClaude.claudeCode, serverLabel: "Configured", configured: true}});
  assert.equal(await page.locator("#claude-server-status").textContent(), "Configured");
  assert.ok(await tools.isHidden());
  assert.ok(await openClaude.isEnabled());
  assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth));
  await deliver({...withClaude, claudeCode: {...withClaude.claudeCode, canOpen: false}});
  assert.ok(await openClaude.isDisabled());

  await client.selectOption("vscode");
  assert.deepEqual(await last(), {type: "selectClient", client: "vscode"});
  await deliver({...withClaude, selectedClient: "vscode"});
  assert.ok(await openClaude.isHidden());
  assert.ok(await model.isVisible());
  assert.equal(await model.inputValue(), selected.selectedModelId);
  await client.selectOption("claudeCode");
  assert.deepEqual(await last(), {type: "selectClient", client: "claudeCode"});
});
