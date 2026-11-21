"use strict";

const {createChatSetup} = require("./chat-setup.cjs");
const {besideSource} = require("./panel-column.cjs");

const {createHash, randomUUID} = require("node:crypto");
const {readFile, realpath} = require("node:fs/promises");
const path = require("node:path");
const {runDraftHelper} = require("./stepper-draft-helper.cjs");
const {isRacketFile} = require("./rkt-stepper-host.cjs");

const stale = "The source changed since this draft was prepared. Create a fresh draft for the saved file.";
const normalize = text => text.replace(/^\uFEFF/, "").replace(/\r\n?/g, "\n");
const escapeHtml = text => text.replaceAll("&", "&amp;").replaceAll("<", "&lt;").replaceAll(">", "&gt;");

async function sourceStamp(document) {
  const raw = await readFile(document.uri.fsPath);
  if (document.isClosed || document.isDirty || normalize(document.getText()) !== normalize(raw.toString("utf8")))
    throw new Error(stale);
  return createHash("sha256").update(raw).digest("hex");
}

async function pendingUri(folder, record, vscode) {
  if (typeof record.file !== "string" || path.isAbsolute(record.file)) throw new Error("Invalid draft file.");
  const root = await realpath(folder.uri.fsPath);
  const target = await realpath(path.resolve(root, record.file));
  const relative = path.relative(root, target);
  if (!relative || relative === ".." || relative.startsWith(".." + path.sep) || path.isAbsolute(relative) || path.extname(target) !== ".rkt")
    throw new Error("The proposed Racket source must be inside its workspace folder.");
  return vscode.Uri.file(target);
}

function registerStepperWorkflow(context, vscode, bridge, query = runDraftHelper, openChatSetup = createChatSetup(context, vscode)) {
  const {window, workspace, commands} = vscode;
  const engine = path.join(context.extensionUri.fsPath, "racket", "stepper-draft.rkt");
  const panels = new Set();

  async function pick(title, items, prompt) {
    if (items.length === 1) return items[0];
    return window.showQuickPick(items, {title, placeHolder: prompt, ignoreFocusOut: true});
  }

  const askTerm = (title, prompt, value = "") => window.showInputBox({title, prompt, value,
    ignoreFocusOut: true, validateInput: text => text.trim() ? undefined : "Enter one Racket datum."});

  async function guidedInput(catalog, seed) {
    const choices = catalog.relations.map(rel => ({label: rel.name, description: "Existing reduction relation", relation: rel.name}));
    for (const language of catalog.languages.filter(lang => lang.supported !== false && lang.nonterminals.length)) {
      choices.push({label: language.name, description: "Define one example rewrite", language});
    }
    if (!choices.length) throw new Error("This file needs a local Redex reduction relation or a supported define-language grammar.");
    const selected = await pick("Choose the stepper semantics", choices, "Use an existing relation or supply a concrete before/after example");
    if (!selected) return;
    if (selected.relation) {
      const term = await askTerm("Starting term", "Enter the term to step with " + selected.relation, seed.term);
      if (term) return {relation: selected.relation, term};
      return;
    }
    const lang = selected.language;
    const names = lang.nonterminals.map(label => ({label}));
    const suggested = lang.name === seed.language && lang.nonterminals.includes(seed.nonterminal);
    const nt = suggested ? {label: seed.nonterminal} : await pick("Choose the start nonterminal", names, lang.name);
    if (!nt) return;
    const before = await askTerm("Example rewrite · Before", "Enter the whole starting term in " + nt.label, seed.term);
    if (!before) return;
    const after = await askTerm("Example rewrite · After", "What should that exact term become in one step?");
    if (after) return {language: lang.name, nonterminal: nt.label, term: before, before, after};
  }

  async function composeChat(folder, document, seed) {
    const file = path.relative(folder.uri.fsPath, document.uri.fsPath).split(path.sep).join("/");
    const lines = [
      "Help me create a Redex stepper in " + JSON.stringify(file) + " in workspace folder " + JSON.stringify(folder.name) + ".",
      "Use the Reflex Stepper Assistant MCP tools. Call inspect_stepper_source first and use its sourceHash when calling propose_stepper.",
      "Help me choose an existing reduction relation and starting term. If the file only defines a grammar, ask me what one concrete before/after step should be.",
      "Queue the proposal for review in Reflex and tell me how to open Review Stepper Draft. I'll apply the edit in VS Code."
    ];
    if (seed.term) lines.push("Current grammar-tree input: " + JSON.stringify({language: seed.language, nonterminal: seed.nonterminal, term: seed.term}));
    return openChatSetup(folder, document, lines.join("\n"));
  }

  async function review(document, hash, input, queued) {
    if (await sourceStamp(document) !== hash) throw new Error(stale);
    const version = document.version;
    const [draft, template] = await Promise.all([
      query(engine, "propose", document.uri.fsPath, input),
      readFile(path.join(context.extensionUri.fsPath, "media", "stepper-draft.html"), "utf8")
    ]);
    if (await sourceStamp(document) !== hash || document.version !== version) throw new Error(stale);
    if (queued && draft.snippet !== queued.record.snippet) throw new Error("This proposal has changed. Ask Reflex to prepare a fresh draft.");
    const sourceEditor = () => window.visibleTextEditors.find(editor => editor.document === document);
    const column = sourceEditor()?.viewColumn || vscode.ViewColumn.One;
    if (!sourceEditor()) await window.showTextDocument(document, {viewColumn: column, preview: false});
    const file = workspace.asRelativePath(document.uri);
    const panel = window.createWebviewPanel("reflexStepperDraft", "Review Stepper Draft · " + path.basename(file),
      besideSource(vscode, column), {enableScripts: true, localResourceRoots: []});
    panels.add(panel);
    let busy = false, closed = false, inserted = false;
    panel.onDidDispose(() => {closed = true; panels.delete(panel);});
    const code = value => "<code>" + escapeHtml(value) + "</code>";
    const terms = draft.mode === "relation" ? "Starting term " + code(input.term) :
      "Example reduction " + code(input.before) + " → " + code(input.after) +
        (input.term === input.before ? "" : "<br>Starting term " + code(input.term));
    const fields = {nonce: randomUUID(), file: escapeHtml(file), terms, summary: escapeHtml(draft.summary),
      snippet: escapeHtml(draft.snippet.trimStart())};
    panel.webview.html = template.replace(/\{\{(\w+)\}\}/g, (_, key) => fields[key]);
    panel.webview.onDidReceiveMessage(async message => {
      if (busy || closed || inserted) return;
      if (message?.action === "cancel") return panel.dispose();
      if (message?.action !== "insert" && message?.action !== "run") return;
      busy = true;
      try {
        if (!workspace.isTrusted) throw new Error("Trust this workspace before adding a stepper.");
        if (queued) {
          const pending = await bridge.readPendingStepperDraft(context, queued.folder, queued.record.id);
          if (!pending) throw new Error("This stepper draft is no longer waiting for review.");
          const target = await pendingUri(queued.folder, pending, vscode);
          if (target.fsPath !== await realpath(document.uri.fsPath) || pending.snippet !== draft.snippet || pending.sourceHash !== hash)
            throw new Error(stale);
        }
        const editor = sourceEditor() || await window.showTextDocument(document, {viewColumn: column, preview: false});
        if (await sourceStamp(document) !== hash || document.version !== version) throw new Error(stale);
        if (closed) return;
        const at = document.positionAt(document.getText().length);
        if (!await editor.edit(edit => edit.insert(at, draft.snippet))) throw new Error(stale);
        inserted = true;
        if (queued) {
          try { await bridge.clearPendingStepperDraft(context, queued.folder, queued.record.id); }
          catch { window.showWarningMessage("The edit was added. Reflex could not remove the completed draft from the review queue."); }
        }
        if (message.action === "insert") {
          await window.showTextDocument(document, {viewColumn: column, preview: false,
            selection: new vscode.Range(at, document.positionAt(document.getText().length))});
          return;
        }
        if (!await document.save()) return window.showWarningMessage("The stepper was added to the editor. Save the file to run it.");
        const target = {line: at.line + draft.callLine, character: draft.callCharacter + (draft.callLine ? 0 : at.character),
          version: document.version};
        await commands.executeCommand("reflex.openStepperCall", document.uri, target);
      } catch (error) {
        window.showErrorMessage("Reflex · " + error.message);
        if (!inserted && !closed) await panel.webview.postMessage({type: "retry"});
      } finally {
        busy = false;
        if (inserted && !closed) panel.dispose();
      }
    });
  }

  async function create(uri = window.activeTextEditor?.document.uri, seed = {}) {
    if (!workspace.isTrusted || !isRacketFile(uri)) throw new Error("Open a local Racket file in a trusted workspace to create its stepper.");
    const document = await workspace.openTextDocument(uri);
    if (document.isDirty) {
      if (await window.showWarningMessage("Save the Racket source to prepare a stepper draft.", "Save and Continue") !== "Save and Continue" || !await document.save()) return;
    }
    const folder = workspace.getWorkspaceFolder(uri);
    const methods = [{label: "Guided draft", description: "Choose terms here, then open Review Stepper Draft", mode: "guided"}];
    if (folder) methods.push({label: "Draft with MCP Chat", description: "Open a stepper request in Claude Code or VS Code Chat", mode: "chat"});
    const method = await pick("Create Stepper", methods);
    if (!method) return;
    if (method.mode === "chat") return composeChat(folder, document, seed);
    const hash = await sourceStamp(document);
    const catalog = await query(engine, "inspect", uri.fsPath);
    const input = await guidedInput(catalog, seed);
    if (input) return review(document, hash, input);
  }

  async function reviewPending(folderUri, id) {
    if (!workspace.isTrusted) throw new Error("Trust this workspace to review its stepper drafts.");
    const folders = (workspace.workspaceFolders || []).filter(folder => folder.uri.scheme === "file");
    let queued;
    if (id !== undefined) {
      const folder = folders.find(item => item.uri.toString() === folderUri?.toString());
      const record = folder && await bridge.readPendingStepperDraft(context, folder, id);
      if (!record) return window.showInformationMessage("This stepper draft is no longer waiting for review.");
      queued = {folder, record};
    } else {
      const results = await Promise.all(folders.map(async folder =>
        (await bridge.listPendingStepperDrafts(context, folder)).map(record => ({
          label: record.file, description: folder.name, detail: record.summary + "  ·  " + record.input.term, folder, record
        }))));
      const drafts = results.flat();
      if (!drafts.length) return window.showInformationMessage("No stepper draft is waiting. Use Create Stepper or ask MCP Chat to propose one.");
      queued = await pick("Review Stepper Draft", drafts);
    }
    if (!queued) return;
    const uri = await pendingUri(queued.folder, queued.record, vscode);
    const document = await workspace.openTextDocument(uri);
    if (!document.isDirty && await sourceStamp(document) !== queued.record.sourceHash) {
      const choice = await window.showWarningMessage(stale, "Discard Stale Draft");
      if (choice === "Discard Stale Draft") await bridge.clearPendingStepperDraft(context, queued.folder, queued.record.id);
      return;
    }
    return review(document, queued.record.sourceHash, queued.record.input, queued);
  }

  const register = (id, fn) => commands.registerCommand(id, (...args) => fn(...args).catch(error => window.showErrorMessage("Reflex · " + error.message)));
  context.subscriptions.push(register("reflex.createStepper", create), register("reflex.reviewStepperDraft", reviewPending),
    {dispose() { for (const panel of panels) panel.dispose(); }});
}

module.exports = {registerStepperWorkflow};
