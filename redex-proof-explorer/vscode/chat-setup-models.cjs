"use strict";

const {createHash} = require("node:crypto");

const openChat = "workbench.action.chat.open";
const openPicker = "workbench.action.chat.openModelPicker";
const modelManager = "workbench.action.chat.manage";
const legacyManager = "github.copilot.chat.manageModels";
const legacyProviderSetup = "github.copilot.chat.manageBYOK";
const searchExtensions = "workbench.extensions.search";

async function commandIds(vscode) {
  return new Set(await vscode.commands.getCommands(true));
}

function modelKey(model) {
  // Vendor IDs may overlap, and provider-defined IDs can contain punctuation.
  const identity = [model.vendor, model.id, model.family, model.version];
  return createHash("sha256").update(JSON.stringify(identity)).digest("hex");
}

async function inventory(vscode) {
  return (await vscode.lm?.selectChatModels() || []).filter(model => model.vendor && model.id);
}

function providerName(vendor) {
  if (vendor === "copilot") return "GitHub Copilot";
  if (vendor === "anthropic") return "Anthropic";
  return vendor;
}

async function readModels(vscode) {
  const [ids, discovery] = await Promise.all([commandIds(vscode),
    inventory(vscode).then(models => ({models}), () => ({models: [], failed: true}))]);
  const rows = new Map();
  for (const model of discovery.models) {
    const id = modelKey(model);
    rows.set(id, {id, name: model.name || model.id, detail: providerName(model.vendor)});
  }
  const models = [...rows.values()].sort((a, b) => a.name.localeCompare(b.name) || a.detail.localeCompare(b.detail));
  const canManageModels = ids.has(modelManager) || ids.has(legacyManager) || ids.has(searchExtensions);
  const canConnectClaude = canManageModels || ids.has(legacyProviderSetup);
  let modelHint = "Select a model with tool calling to use the Reflex MCP tools in Chat.";
  if (discovery.failed) modelHint = "VS Code could not list its models. Open Manage Models, then refresh Reflex.";
  else if (!models.length) modelHint = "Connect a provider or sign in to Chat, then refresh to see your models.";
  if (!canConnectClaude && !models.length) modelHint = "Enable chat in VS Code and a chat model provider, then refresh.";
  return {models, modelHint, canManageModels, canConnectClaude};
}

async function configureModels(vscode, claude) {
  const ids = await commandIds(vscode);
  if (claude && ids.has(legacyProviderSetup)) {
    await vscode.commands.executeCommand(legacyProviderSetup, "anthropic");
    return {message: "Follow the Anthropic key prompt in VS Code. If it doesn’t appear, check your Chat sign-in and provider access, then refresh Reflex."};
  }
  if (ids.has(modelManager)) {
    await vscode.commands.executeCommand(modelManager);
    return {message: claude
      ? "In Language Models, choose Add Models → Anthropic, name the group, and enter your Anthropic API key in VS Code. If Anthropic is missing, check provider access. Return to Reflex and refresh."
      : "Add or configure your provider in Language Models. Return to Reflex and refresh to choose a model."};
  }
  if (ids.has(legacyManager)) {
    await vscode.commands.executeCommand(legacyManager);
    return {message: claude
      ? "Choose Anthropic in the provider picker and follow the key prompt. If Anthropic is missing, check your Chat sign-in and provider access. Return to Reflex and refresh."
      : "Configure a provider in the model picker, then return to Reflex and refresh."};
  }
  if (ids.has(searchExtensions)) {
    await vscode.commands.executeCommand(searchExtensions, "@id:GitHub.copilot-chat");
    return {message: "Install or enable GitHub Copilot Chat in Extensions to access the model setup. Open Chat, complete setup if prompted, then return to Reflex."};
  }
  throw new Error("Model setup is unavailable. Enable chat and a model provider in VS Code, then refresh Reflex.");
}

function connectClaude(vscode) { return configureModels(vscode, true); }
function manageModels(vscode) { return configureModels(vscode, false); }

function supportsModelSelector(version) {
  // chat.open gained modelSelector in VS Code 1.104; earlier versions ignore it.
  const match = /^(\d+)\.(\d+)/.exec(version || "");
  return !!match && (+match[1] > 1 || (+match[1] === 1 && +match[2] >= 104));
}

async function openChatDraft(vscode, prompt, chosenModel) {
  const ids = await commandIds(vscode);
  if (!ids.has(openChat)) throw new Error("VS Code Chat is unavailable. Enable chat or use Copy Request with your MCP client.");
  const args = {mode: "agent", query: prompt, isPartialQuery: true};
  const chosenId = typeof chosenModel === "string" ? chosenModel : chosenModel?.id;
  if (!chosenId) {
    await vscode.commands.executeCommand(openChat, args);
    return {message: "Review the request in Chat and send it when ready.", modelApplied: false};
  }

  // Validate again before opening Chat. A provider can disappear while the
  // panel is open, and the webview only supplies an opaque choice ID.
  const matches = (await inventory(vscode)).filter(model => modelKey(model) === chosenId);
  if (!matches.length) throw new Error("Your selected model is no longer available. Refresh Reflex and choose a model.");
  const {vendor, id, family, version, name} = matches[0];
  if (matches.length === 1 && supportsModelSelector(vscode.version)) {
    args.modelSelector = {vendor, id, family, version};
    try {
      await vscode.commands.executeCommand(openChat, args);
    } catch (cause) {
      throw new Error(`VS Code could not open the draft with ${name || id} (${providerName(vendor)}). Check model access in Chat, then refresh Reflex and choose an available tool-capable model.`, {cause});
    }
    return {message: "Review the request in Chat and send it when ready.", modelApplied: true};
  }

  // Identical selectors can come from multiple configured provider groups.
  // Only the native picker exposes those groups.
  await vscode.commands.executeCommand(openChat, args);
  if (ids.has(openPicker)) await vscode.commands.executeCommand(openPicker);
  return {message: `Choose ${name || id} (${providerName(vendor)}) in Chat’s model picker before sending the request.`, modelApplied: false};
}

module.exports = {readModels, connectClaude, manageModels, openChatDraft};
