"use strict";

const {randomUUID} = require("node:crypto");
const {readFile} = require("node:fs/promises");
const path = require("node:path");
const {besideSource} = require("./panel-column.cjs");
const servers = require("./chat-setup-server.cjs");
const chat = require("./chat-setup-models.cjs");
const claudeChat = require("./claude-code-chat.cjs");
const claudeMcp = require("./claude-code-mcp.cjs");

function createChatSetup(context, vscode, serverApi = servers, modelApi = chat, claudeApi = claudeChat, claudeTools = claudeMcp) {
  const {window, workspace, Uri} = vscode;
  let activePanel;
  context.subscriptions.push({dispose() { activePanel?.dispose(); }});

  return async function openSetup(folder, document, prompt) {
    const media = Uri.joinPath(context.extensionUri, "media");
    const template = await readFile(path.join(media.fsPath, "chat-setup.html"), "utf8");
    const file = path.relative(folder.uri.fsPath, document.uri.fsPath).split(path.sep).join("/");
    const editor = window.visibleTextEditors.find(item => item.document === document);
    const isTrustedSource = () => workspace.isTrusted &&
      workspace.getWorkspaceFolder(document.uri)?.uri.toString() === folder.uri.toString();
    if (!isTrustedSource()) throw new Error("Open the source in a trusted workspace folder to set up MCP Chat.");

    activePanel?.dispose();
    const panel = window.createWebviewPanel("reflexChatSetup", "Reflex · MCP Chat Setup",
      besideSource(vscode, editor?.viewColumn || vscode.ViewColumn.One),
      {enableScripts: true, retainContextWhenHidden: true, localResourceRoots: [media]});
    activePanel = panel;
    const {webview} = panel;
    const unknownServer = {name: "Reflex Stepper Assistant · " + folder.name, label: "Checking…",
      detail: "", canStart: false, canManage: false};
    const claudeInstalled = () => Boolean(vscode.extensions?.getExtension("anthropic.claude-code"));
    const savedClient = context.workspaceState?.get("reflex.draftChatClient");
    const initialClient = claudeInstalled() && savedClient !== "vscode" ? "claudeCode" : "vscode";
    const state = {type: "state", file, selectedClient: initialClient,
      claudeCode: {installed: claudeInstalled(), serverLabel: "Checking…", serverDetail: "", canConnect: false, canOpen: false},
      server: unknownServer, selectedModelId: "", models: [],
      canConnectClaude: false, canManageModels: false, canContinue: false, busy: false, notice: "", error: ""};
    const subscriptions = [];
    let ready = false, closed = false, checkingServer = false, modelsRevision = 0, claudeRevision = 0, lastSent;
    let modelListReady = false, serverProblem = "", modelsProblem = "", actionProblem = "";

    function publish() {
      if (closed || !ready) return;
      const vsChat = state.selectedClient === "vscode";
      const modelMissing = vsChat && modelListReady && state.selectedModelId &&
        !state.models.some(model => model.id === state.selectedModelId);
      state.canContinue = vsChat && !state.busy && modelListReady && isTrustedSource() && !modelMissing;
      const selectionProblem = modelMissing ? "The selected model is unavailable. Choose a model to continue." : "";
      const problems = vsChat ? [actionProblem, serverProblem, modelsProblem, selectionProblem] : [actionProblem];
      state.error = isTrustedSource() ? problems.filter(Boolean).join(" ") :
        "Reopen this source in a trusted workspace folder to continue.";
      const json = JSON.stringify(state);
      if (!panel.visible || json === lastSent) return;
      lastSent = json;
      void webview.postMessage({...state}).then(delivered => {
        if (!delivered && lastSent === json) lastSent = undefined;
      }, () => { if (lastSent === json) lastSent = undefined; });
    }

    async function refreshServer() {
      if (checkingServer || closed || !isTrustedSource()) return;
      checkingServer = true;
      try {
        state.server = await serverApi.readServerState(context, vscode, folder);
        serverProblem = "";
      } catch (error) {
        state.server = {...unknownServer, label: "Status unavailable"};
        serverProblem = error.message;
      } finally {
        checkingServer = false;
        publish();
      }
    }

    async function refreshModels() {
      if (closed || !isTrustedSource()) return;
      const revision = ++modelsRevision;
      try {
        const catalog = await modelApi.readModels(vscode);
        if (closed || revision !== modelsRevision) return;
        Object.assign(state, {models: catalog.models, modelHint: catalog.modelHint,
          canConnectClaude: catalog.canConnectClaude, canManageModels: catalog.canManageModels});
        modelsProblem = "";
      } catch (error) {
        if (closed || revision !== modelsRevision) return;
        modelsProblem = error.message;
      } finally {
        if (!closed && revision === modelsRevision) {
          modelListReady = true;
          publish();
        }
      }
    }

    async function refreshClaude() {
      if (closed || !isTrustedSource()) return;
      const revision = ++claudeRevision;
      const installed = claudeInstalled();
      const handoff = claudeApi.readClaudeCode(vscode, folder);
      let status = {serverLabel: "Unavailable", serverDetail: handoff.detail, configured: false, canConnect: false};
      if (handoff.available) {
        try { status = await claudeTools.readClaudeMcp(context, vscode, folder); }
        catch (error) { status.serverDetail = error.message; }
      }
      if (closed || revision !== claudeRevision) return;
      state.claudeCode = {installed, serverLabel: status.serverLabel, serverDetail: status.serverDetail,
        configured: status.configured, canConnect: handoff.available && status.canConnect,
        canOpen: handoff.available && (status.canConnect || status.configured)};
      publish();
    }

    function refreshAll() {
      state.claudeCode = {...state.claudeCode, installed: claudeInstalled()};
      publish();
      return state.selectedClient === "claudeCode" ? refreshClaude() : Promise.all([refreshServer(), refreshModels()]);
    }

    async function prepareClaude(openDraft) {
      const handoff = claudeApi.readClaudeCode(vscode, folder);
      if (!handoff.available) throw new Error(handoff.detail);
      const registration = await claudeTools.connectClaudeMcp(context, vscode, folder);
      if (closed || !isTrustedSource()) return;
      if (!openDraft) return registration;
      const name = registration.name;
      const request = prompt + "\nUse the Claude Code MCP server " + name + " for this file. Its tools are " +
        "mcp__" + name + "__inspect_stepper_source and mcp__" + name + "__propose_stepper.";
      return claudeApi.openClaudeCodeDraft(vscode, request, folder);
    }

    const handles = new Map([
      ["startServer", () => serverApi.startServer(context, vscode, folder)],
      ["manageServer", () => serverApi.manageServer(context, vscode, folder)],
      ["connectClaude", () => modelApi.connectClaude(vscode)],
      ["manageModels", () => modelApi.manageModels(vscode)]
    ]);

    async function onMessage(message) {
      if (closed || !message || typeof message.type !== "string") return;
      if (message.type === "ready") {
        ready = true;
        lastSent = undefined;
        return refreshAll();
      }
      if (!ready || state.busy || !isTrustedSource()) return publish();
      if (message.type === "selectClient") {
        if (!["vscode", "claudeCode"].includes(message.client) || message.client === state.selectedClient) return;
        if (message.client === "claudeCode" && !claudeInstalled()) return;
        state.selectedClient = message.client;
        state.notice = actionProblem = "";
        void context.workspaceState?.update("reflex.draftChatClient", message.client);
        return refreshAll();
      }
      const inClaude = state.selectedClient === "claudeCode";
      if (!inClaude && message.type === "selectModel") {
        if (message.id === "" || state.models.some(model => model.id === message.id)) {
          state.selectedModelId = message.id;
          actionProblem = "";
          state.notice = "";
          publish();
        }
        return;
      }
      if (message.type === "refresh") {
        actionProblem = "";
        state.notice = "";
        return refreshAll();
      }
      const proceed = message.type === "continue";
      const openClaude = message.type === "openClaudeCode";
      const available = inClaude ? {
        openClaudeCode: state.claudeCode.canOpen,
        connectClaudeCodeServer: state.claudeCode.canConnect
      } : {
        continue: state.canContinue, startServer: state.server.canStart, manageServer: state.server.canManage,
        connectClaude: state.canConnectClaude, manageModels: state.canManageModels
      };
      if (!Object.hasOwn(available, message.type) || !available[message.type]) return;
      if (proceed && message.modelId !== state.selectedModelId) return;
      state.busy = true;
      state.notice = "";
      actionProblem = "";
      publish();
      try {
        if (inClaude) {
          const result = await prepareClaude(openClaude);
          if (!closed && result) state.notice = result.message;
        } else if (proceed) {
          const chosen = state.models.find(model => model.id === message.modelId);
          const result = await modelApi.openChatDraft(vscode, prompt, chosen);
          if (closed) return;
          state.notice = result?.message || "Your request is ready in Chat.";
          if (chosen && result?.modelApplied === false) void window.showInformationMessage(state.notice);
        } else {
          const result = await handles.get(message.type)();
          if (closed) return;
          state.notice = result?.message || "";
          if (state.notice && !panel.active) {
            void window.showInformationMessage(state.notice, "Return to Reflex").then(choice => {
              if (!closed && choice === "Return to Reflex") panel.reveal();
            });
          }
        }
      } catch (error) {
        actionProblem = error.message;
        if (proceed && !closed) {
          const choice = await window.showWarningMessage(actionProblem, "Copy Request");
          if (choice === "Copy Request" && !closed && isTrustedSource()) await vscode.env.clipboard.writeText(prompt);
        }
      } finally {
        if (!closed) {
          state.busy = false;
          await refreshAll();
        }
      }
    }

    subscriptions.push(webview.onDidReceiveMessage(onMessage),
      panel.onDidChangeViewState(() => {
        if (!ready || !panel.visible) return;
        lastSent = undefined;
        return refreshAll();
      }));
    if (vscode.lm?.onDidChangeChatModels) {
      subscriptions.push(vscode.lm.onDidChangeChatModels(() => { if (ready && panel.visible && state.selectedClient === "vscode") void refreshModels(); }));
    }
    if (vscode.extensions?.onDidChange) {
      subscriptions.push(vscode.extensions.onDidChange(() => { if (ready && panel.visible) void refreshAll(); }));
    }
    const timer = setInterval(() => {
      if (ready && panel.visible && state.selectedClient === "vscode") void refreshServer();
    }, 2000);
    timer.unref?.();
    panel.onDidDispose(() => {
      closed = true;
      clearInterval(timer);
      for (const subscription of subscriptions) subscription.dispose();
      if (activePanel === panel) activePanel = undefined;
    });
    const fields = {nonce: randomUUID(), source: webview.cspSource,
      style: webview.asWebviewUri(Uri.joinPath(media, "chat-setup.css")).toString(),
      script: webview.asWebviewUri(Uri.joinPath(media, "chat-setup.js")).toString()};
    webview.html = template.replace(/\{\{(\w+)\}\}/g, (_, key) => fields[key]);
  };
}

module.exports = {createChatSetup};
