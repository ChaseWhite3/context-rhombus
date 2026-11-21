"use strict";

const vscode = acquireVsCodeApi();
const byId = id => document.getElementById(id);
const client = byId("client");
const model = byId("model");

// Polling a server can return the same snapshot. Preserve focus, native select
// interactions and screen-reader announcements when their contents didn't change.
function setText(id, value = "") {
  const element = byId(id);
  if (element.textContent !== value) element.textContent = value;
}

function renderModels(models, selectedModelId) {
  const options = [{id: "", name: "Use current Chat model"}, ...models];
  if (selectedModelId && !models.some(item => item.id === selectedModelId)) {
    options.push({id: selectedModelId, name: "Selected model unavailable", disabled: true});
  }
  const labels = options.map(item => item.detail ? item.name + " · " + item.detail : item.name);
  if (model.options.length !== options.length || options.some((item, index) =>
    model.options[index].value !== item.id || model.options[index].text !== labels[index])) {
    model.replaceChildren(...options.map((item, index) => {
      const option = new Option(labels[index], item.id);
      option.disabled = Boolean(item.disabled);
      return option;
    }));
  }
  const selected = selectedModelId || "";
  if (model.value !== selected) model.value = selected;
}

function render(state) {
  const server = state.server || {};
  const claude = state.claudeCode || {};
  const isClaude = state.selectedClient === "claudeCode";
  const needsConnection = claude.canConnect && !claude.configured;
  const busy = Boolean(state.busy);
  client.value = isClaude ? "claudeCode" : "vscode";
  client.disabled = busy;
  const claudeOption = client.querySelector('[value="claudeCode"]');
  claudeOption.disabled = !claude.installed;
  const optionTitle = claude.installed ? "Claude Code" : "Claude Code (extension unavailable)";
  if (claudeOption.text !== optionTitle) claudeOption.text = optionTitle;
  byId("vscode-server").hidden = isClaude;
  byId("vscode-model").hidden = isClaude;
  byId("vscode-draft").hidden = isClaude;
  byId("claude-setup").hidden = !isClaude;
  byId("claude-draft").hidden = !isClaude;
  setText("claude-server-status", claude.serverLabel || "Checking…");
  setText("claude-server-detail", claude.serverDetail);
  setText("connect-claude-server", claude.connectLabel || "Connect Reflex Tools");
  byId("connect-claude-server").hidden = !needsConnection;
  byId("connect-claude-server").disabled = busy || !needsConnection;
  setText("open-claude-code", claude.openLabel || "Open in Claude Code");
  byId("open-claude-code").disabled = busy || !claude.canOpen;
  setText("claude-draft-hint", claude.openHint || (needsConnection
    ? "Opening this draft also connects Reflex’s tools for this folder. Review the request in Claude Code before sending."
    : "Review the stepper request in Claude Code before sending."));
  byId("claude-draft-hint").hidden = Boolean(state.notice);
  setText("file", state.file);
  setText("server-name", server.name);
  setText("server-status", server.label || "Status unavailable");
  setText("server-detail", server.detail);
  setText("start-server", server.startLabel || "Start Server…");
  byId("start-server").hidden = !server.canStart;
  byId("manage-server").hidden = !server.canManage;
  renderModels(state.models || [], state.selectedModelId);
  setText("model-hint", state.modelHint);
  setText("error", state.error);
  setText("notice", busy ? "Working…" : state.notice);
  byId("start-server").disabled = busy;
  byId("manage-server").disabled = busy;
  byId("connect-claude").disabled = busy || state.canConnectClaude === false;
  byId("manage-models").disabled = busy || state.canManageModels === false;
  byId("continue").disabled = busy || !state.canContinue;
  model.disabled = busy;
  byId("refresh").disabled = busy;
}

window.addEventListener("message", ({data}) => {
  if (data?.type === "state") render(data);
});

// Model IDs are opaque identifiers supplied by the host, never names or keys.
for (const [id, type] of Object.entries({
  "refresh": "refresh",
  "connect-claude-server": "connectClaudeCodeServer",
  "open-claude-code": "openClaudeCode",
  "start-server": "startServer",
  "manage-server": "manageServer",
  "connect-claude": "connectClaude",
  "manage-models": "manageModels"
})) {
  byId(id).addEventListener("click", () => vscode.postMessage({type}));
}
client.addEventListener("change", () => vscode.postMessage({type: "selectClient", client: client.value}));
model.addEventListener("change", () => vscode.postMessage({type: "selectModel", id: model.value}));
byId("continue").addEventListener("click", () => vscode.postMessage({type: "continue", modelId: model.value}));
vscode.postMessage({type: "ready"});
