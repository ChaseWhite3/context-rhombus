"use strict";

const {besideSource} = require("./panel-column.cjs");

const vscode = require("vscode");
const fs = require("node:fs/promises");
const path = require("node:path");
const { randomUUID } = require("node:crypto");
const execFile = require("node:util").promisify(require("node:child_process").execFile);
const {createStepperHost} = require("./stepper-host.cjs");
const {registerReflexStatus} = require("./reflex-status.cjs");
const {registerStepperWorkflow} = require("./stepper-workflow.cjs");
const draftBridge = require("./stepper-mcp-provider.cjs");
const {runDraftHelper} = require("./stepper-draft-helper.cjs");
const {registerSpaceCompletion} = require("./space-completion.cjs");
const {registerGrammarCursor} = require("./grammar-cursor.cjs");
const {registerGrammarExplorer} = require("./grammar-host.cjs");
const {registerRacketStepper, isRacketFile} = require("./rkt-stepper-host.cjs");
const {registerJudgmentExplorer} = require("./judgment-host.cjs");

function asRange({start, end}) {
  return new vscode.Range(start.line, start.character, end.line, end.character);
}

function normalizedSource(text) {
  return text.replace(/^\uFEFF/, "").replace(/\r\n?/g, "\n");
}

async function readSource(file) {
  try {
    return normalizedSource(await fs.readFile(file, "utf8"));
  } catch (error) {
    if (error.code === "ENOENT") return null;
    throw error;
  }
}

function indexTree(root) {
  const index = new Map();
  function visit(node) {
    for (const token of node.tokens) index.set(token.id, {token, node});
    node.premises.forEach(visit);
  }
  visit(root);
  return index;
}

function createExplorer(context, rootDir) {
  const fileAt = name => path.join(rootDir, name);
  const stateDir = fileAt(".redex-proof");
  const selectionFile = path.join(stateDir, "selection.json");
  const session = randomUUID();
  let panel, proof, revision, buildController, inputVersions, termFile = fileAt("example.term");
  let selectedIds = [], focusIds = [], explanation = "", index = new Map();
  let sourceColumn = vscode.ViewColumn.One;
  let status = "Building proof…", writes = Promise.resolve();
  const stepper = createStepperHost(context, rootDir, message => panel?.webview.postMessage(message), () => sourceColumn);

  const tokenDecoration = vscode.window.createTextEditorDecorationType({
    backgroundColor: new vscode.ThemeColor("editor.findMatchHighlightBackground"),
    border: "1px solid", borderColor: new vscode.ThemeColor("focusBorder")
  });
  const ruleDecoration = vscode.window.createTextEditorDecorationType({
    isWholeLine: true,
    backgroundColor: new vscode.ThemeColor("editor.rangeHighlightBackground")
  });
  const termDecoration = vscode.window.createTextEditorDecorationType({
    backgroundColor: new vscode.ThemeColor("editor.rangeHighlightBackground")
  });
  const focusDecoration = vscode.window.createTextEditorDecorationType({
    border: "2px dashed", borderColor: new vscode.ThemeColor("editorWarning.foreground")
  });
  context.subscriptions.push(tokenDecoration, ruleDecoration, termDecoration, focusDecoration);

  function showError(error) {
    vscode.window.showErrorMessage("Reflex · " + (error.message || error));
  }

  // Serialize state updates so a slow write for an earlier click cannot win.
  function enqueue(action) {
    const result = writes.then(action);
    writes = result.catch(showError);
    return result;
  }
  function storeSelection() {
    const snapshot = {version: 1, session, revision, proof, selectedIds: [...selectedIds]};
    return enqueue(async () => {
      await fs.mkdir(stateDir, {recursive: true});
      const temp = path.join(stateDir, randomUUID() + ".tmp");
      try {
        await fs.writeFile(temp, JSON.stringify(snapshot), {flag: "wx", mode: 0o600});
        await fs.rename(temp, selectionFile);
      } finally {
        await fs.rm(temp, {force: true});
      }
    });
  }
  function forgetSelection() {
    return enqueue(async () => {
      try {
        const snapshot = JSON.parse(await fs.readFile(selectionFile, "utf8"));
        if (snapshot.session === session) await fs.rm(selectionFile, {force: true});
      } catch (error) {
        if (error.code !== "ENOENT") throw error;
      }
    });
  }
  function sendView() {
    if (!panel) return;
    if (!proof) return panel.webview.postMessage({type: "status", message: status});
    panel.webview.postMessage({type: "proof", proof, revision, ids: selectedIds});
    if (focusIds.length) panel.webview.postMessage({type: "focus", revision, ids: focusIds, explanation});
  }
  function decorations() {
    for (const editor of vscode.window.visibleTextEditors) {
      const filename = editor.document.uri.fsPath;
      const ranges = (ids, role) => stepper.active ? [] : ids.flatMap(id => {
        const {token, node} = index.get(id);
        if (role === "rule") return filename === proof.ruleFile ? [asRange(node.ruleRange)] : [];
        if (role === "term")
          return token.source === "rule" && filename === proof.termFile ? [asRange(node.termRange)] : [];
        const tokenFile = token.source === "term" ? proof.termFile : proof.ruleFile;
        return filename === tokenFile ? [asRange(token.range)] : [];
      });
      editor.setDecorations(ruleDecoration, ranges(selectedIds, "rule"));
      editor.setDecorations(termDecoration, ranges(selectedIds, "term"));
      editor.setDecorations(tokenDecoration, ranges(selectedIds));
      editor.setDecorations(focusDecoration, ranges(focusIds));
      stepper.decorate(editor);
    }
  }
  async function reveal(ids, target) {
    if (!ids.length || stepper.active) return;
    const current = revision;
    const {token, node} = index.get(ids.at(-1));
    const source = target || token.source;
    const filename = source === "term" ? proof.termFile : proof.ruleFile;
    const range = target === "rule" ? node.ruleRange :
      source === token.source ? token.range : node.termRange;
    const doc = await vscode.workspace.openTextDocument(vscode.Uri.file(filename));
    if (current !== revision || !panel || stepper.active) return;
    const visible = vscode.window.visibleTextEditors.find(editor => editor.document === doc);
    const editor = visible || await vscode.window.showTextDocument(doc, {
      viewColumn: sourceColumn, preserveFocus: true, preview: false
    });
    if (current !== revision || !panel || stepper.active) return;
    editor.revealRange(asRange(range), vscode.TextEditorRevealType.InCenterIfOutsideViewport);
    decorations();
  }
  function invalidate(message) {
    buildController?.abort();
    buildController = undefined;
    inputVersions = undefined;
    stepper.invalidate();
    status = message;
    proof = revision = undefined;
    index.clear();
    selectedIds = []; focusIds = []; explanation = "";
    decorations();
    sendView();
    return forgetSelection();
  }
  function inputs() {
    return [termFile, fileAt("model.rkt"), fileAt("main.rkt"), fileAt("trace.rkt")];
  }
  async function build() {
    await invalidate("Building proof…");
    if (!panel) return;
    const files = inputs();
    if (vscode.workspace.textDocuments.some(doc => doc.isDirty && files.includes(doc.uri.fsPath))) {
      status = "Save your changes, then rebuild the proof.";
      return sendView();
    }
    buildController?.abort();
    const controller = new AbortController();
    buildController = controller;
    try {
      inputVersions = new Map(files.map(file => [file, readSource(file)]));
      await Promise.all(inputVersions.values());
      if (controller.signal.aborted || !panel) return;
      const { stdout } = await execFile("racket", [fileAt("main.rkt"), "--json", termFile], {
        cwd: rootDir, signal: controller.signal, timeout: 20000, killSignal: "SIGKILL", maxBuffer: 8 * 1024 * 1024
      });
      if (controller.signal.aborted || !panel) return;
      const result = JSON.parse(stdout);
      if (result.schemaVersion !== 1 || result.termFile !== termFile || result.ruleFile !== fileAt("model.rkt"))
        throw new Error("The exporter returned an unsupported proof or source path.");
      index = indexTree(result.root);
      proof = result;
      revision = randomUUID();
      await storeSelection();
      if (!controller.signal.aborted && panel) sendView();
    } catch (error) {
      if (!controller.signal.aborted) {
        const message = error.code === "ENOENT" ? "Racket is missing from the extension host's PATH." :
          error.stderr?.trim() || error.message;
        await invalidate(message);
      }
    }
  }

  function chatPrompt() {
    const rows = selectedIds.map(id => {
      const {token, node} = index.get(id);
      const file = token.source === "term" ? proof.termFile : proof.ruleFile;
      return JSON.stringify({id, symbol: token.text, role: token.kind, rule: node.rule,
        conclusion: node.conclusion, redex: node.redex, premises: node.premises.map(p => p.conclusion),
        file: path.basename(file), line: token.range.start.line + 1, column: token.range.start.character + 1});
    });
    return "Walk me through these selected occurrences in the Redex well-formedness derivation. " +
      "Call MCP inspect_selection with " + JSON.stringify({revision, tokenIds: selectedIds}) +
      ". Use its evidence only if its revision equals " + revision +
      ". If the proof changed, use the captured evidence below and identify it as an earlier snapshot. " +
      "Identify what follows from each named rule, then label any additional interpretation.\n\n" +
      rows.join("\n");
  }
  async function onMessage(message) {
    if (message?.type === "ready") return sendView();
    if (message?.type === "refresh") return build();
    if (!proof || message?.revision !== revision) return;
    if (message.type === "requestSteps") {
      const result = stepper.request(revision, termFile);
      decorations();
      return result;
    }
    if (message.type === "stepLocation") return stepper.navigate(message);
    if (message.type === "leaveSteps") {
      stepper.leave();
      decorations();
      return reveal(selectedIds.length ? selectedIds : focusIds);
    }
    if (message.type === "select" && Array.isArray(message.ids)) {
      selectedIds = [...new Set(message.ids)].filter(id => index.has(id));
      decorations();
      await Promise.all([storeSelection(), reveal(selectedIds)]);
      return;
    }
    if (message.type === "dismiss") { focusIds = []; explanation = ""; decorations(); return; }
    if (!selectedIds.length) return;
    if (message.type === "source-term" || message.type === "source-rule")
      return reveal(selectedIds, message.type === "source-term" ? "term" : "rule");
    if (message.type === "copy") return vscode.env.clipboard.writeText(chatPrompt());
    if (message.type === "ask") {
      const prompt = chatPrompt();
      await writes;
      try {
        await vscode.commands.executeCommand("workbench.action.chat.open", {query: prompt, isPartialQuery: true});
      } catch {
        await vscode.env.clipboard.writeText(prompt);
        vscode.window.showInformationMessage("Chat is unavailable. The prompt and proof evidence were copied.");
      }
    }
  }

  async function open(editor = vscode.window.activeTextEditor) {
    const active = editor?.document.uri;
    if (active?.scheme === "file" && path.extname(active.fsPath) === ".term") {
      const relative = path.relative(rootDir, active.fsPath);
      if (relative.startsWith(".." + path.sep) || path.isAbsolute(relative))
        return vscode.window.showWarningMessage("Open a .term file inside the Reflex example project.");
      termFile = active.fsPath;
    }
    if (panel) {
      panel.reveal(panel.viewColumn, true);
      await panel.webview.postMessage({type: "showProofTree"});
      return build();
    }
    const doc = await vscode.workspace.openTextDocument(vscode.Uri.file(termFile));
    const termEditor = await vscode.window.showTextDocument(doc, {preview: false});
    sourceColumn = termEditor.viewColumn || vscode.ViewColumn.One;
    const media = vscode.Uri.joinPath(context.extensionUri, "media");
    const currentPanel = vscode.window.createWebviewPanel("redexProof", "Reflex · Proof Tree & Reduction Stepper",
      besideSource(vscode, sourceColumn), {enableScripts: true, localResourceRoots: [media], retainContextWhenHidden: true});
    panel = currentPanel;
    currentPanel.onDidDispose(() => {
      if (panel === currentPanel) { panel = undefined; invalidate(""); }
    });
    currentPanel.webview.onDidReceiveMessage(message => onMessage(message).catch(showError));
    const template = await fs.readFile(path.join(media.fsPath, "panel.html"), "utf8");
    if (panel !== currentPanel) return;
    const local = file => currentPanel.webview.asWebviewUri(vscode.Uri.joinPath(media, file)).toString();
    currentPanel.webview.html = template.replaceAll("{{nonce}}", randomUUID())
      .replace("{{source}}", currentPanel.webview.cspSource).replace("{{script}}", local("panel.js"))
      .replace("{{style}}", local("panel.css")).replace("{{stepper}}", local("stepper.js"));
    return build();
  }
  async function readFocus() {
    if (!proof || !panel) return;
    let focus;
    try { focus = JSON.parse(await fs.readFile(path.join(stateDir, "focus.json"), "utf8")); }
    catch (error) { if (error.code === "ENOENT") return; throw error; }
    if (!proof || !panel || focus.version !== 1 || focus.revision !== revision ||
        !Array.isArray(focus.ids) || !focus.ids.every(id => index.has(id))) return;
    focusIds = [...new Set(focus.ids)];
    explanation = typeof focus.explanation === "string" ? focus.explanation : "";
    await panel.webview.postMessage({type: "focus", revision, ids: focusIds, explanation});
    decorations();
    await reveal(focusIds);
  }
  const watch = pattern => vscode.workspace.createFileSystemWatcher(new vscode.RelativePattern(vscode.Uri.file(rootDir), pattern));
  const focusWatcher = watch(".redex-proof/focus.json");
  const refreshFocus = () => readFocus().catch(showError);
  focusWatcher.onDidCreate(refreshFocus);
  focusWatcher.onDidChange(refreshFocus);
  const inputWatcher = watch("**/{*.term,model.rkt,main.rkt,trace.rkt}");
  const changed = () => invalidate("Source changed. Save your changes and rebuild the proof.");
  const checkSource = (uri, readCurrent) => {
    const versions = inputVersions;
    if (!versions?.has(uri.fsPath)) return;
    // Compare contents: buffer events can precede the dirty flag, and delayed
    // disk notifications can describe the version that we just built.
    Promise.all([versions.get(uri.fsPath), readCurrent()]).then(([built, now]) => {
      if (panel && versions === inputVersions && built !== now) return changed();
    }).catch(showError);
  };
  const diskChanged = uri => checkSource(uri, () => readSource(uri.fsPath));
  inputWatcher.onDidChange(diskChanged);
  inputWatcher.onDidCreate(diskChanged);
  inputWatcher.onDidDelete(diskChanged);
  context.subscriptions.push(focusWatcher, inputWatcher,
    vscode.window.onDidChangeVisibleTextEditors(decorations),
    vscode.workspace.onDidChangeTextDocument(event => {
      if (event.contentChanges.length) checkSource(event.document.uri, () => normalizedSource(event.document.getText()));
    })
  );
  return {open, close() { buildController?.abort(); stepper.invalidate(); return forgetSelection(); }};
}

async function isDemoFolder(folder) {
  if (folder?.uri.scheme !== "file") return false;
  try {
    const required = await Promise.all(["main.rkt", "model.rkt", "example.term"]
      .map(name => fs.stat(path.join(folder.uri.fsPath, name))));
    return required.every(stat => stat.isFile());
  } catch { return false; }
}

const explorers = new Map();
function activate(context) {
  registerSpaceCompletion(context, vscode);
  const grammar = registerGrammarExplorer(context);
  const sourceStepper = registerRacketStepper(context, vscode, undefined, grammar);
  const judgments = registerJudgmentExplorer(context);
  registerGrammarCursor(context, vscode, grammar, sourceStepper);
  draftBridge.registerStepperMcpProvider(context, vscode);
  registerStepperWorkflow(context, vscode, draftBridge);
  async function openDemo(editor = vscode.window.activeTextEditor) {
    if (!vscode.workspace.isTrusted)
      return vscode.window.showWarningMessage("Trust this project to run its Redex model.");
    const folders = vscode.workspace.workspaceFolders || [];
    const active = editor?.document.uri;
    let folder = active && vscode.workspace.getWorkspaceFolder(active);
    if (!folder && folders.length === 1) folder = folders[0];
    if (!folder && folders.length > 1) {
      folder = await vscode.window.showWorkspaceFolderPick({placeHolder: "Choose the Reflex example project"});
      if (!folder) return;
    }
    if (!await isDemoFolder(folder))
      return vscode.window.showErrorMessage("Open the Reflex example folder containing main.rkt, model.rkt and example.term in VS Code.");
    const project = folder.uri.fsPath;
    if (!explorers.has(project)) explorers.set(project, createExplorer(context, project));
    try { await explorers.get(project).open(editor); }
    catch (error) { vscode.window.showErrorMessage("Reflex · " + error.message); }
  }
  async function chooseView() {
    if (!vscode.workspace.isTrusted) return vscode.window.showInformationMessage("Trust this workspace to open Reflex views.");
    const supportedEditor = editor => editor?.document.uri.scheme === "file" &&
      [".rkt", ".term"].includes(path.extname(editor.document.uri.fsPath));
    let editor = vscode.window.activeTextEditor;
    if (!supportedEditor(editor)) {
      const visible = vscode.window.visibleTextEditors.filter(supportedEditor);
      if (visible.length === 1) editor = visible[0];
      else if (visible.length) {
        const picked = await vscode.window.showQuickPick(visible.map(item => ({
          label: vscode.workspace.asRelativePath(item.document.uri), editor: item
        })), {title: "Choose a Reflex source file"});
        if (!picked) return;
        editor = picked.editor;
      } else return vscode.window.showInformationMessage("Open a Racket source or a Reflex example term. You can also run Reflex: Review Stepper Draft from the Command Palette.");
    }
    const {document} = editor;
    const folder = vscode.workspace.getWorkspaceFolder(document.uri);
    const choices = [];
    if (isRacketFile(document.uri)) {
      // This query only reads syntax. Choosing a destination must never execute the model.
      const catalog = document.isDirty ? undefined : await runDraftHelper(
        path.join(context.extensionUri.fsPath, "racket", "stepper-draft.rkt"), "inspect", document.uri.fsPath);
      if (catalog ? catalog.languages.length : document.getText().includes("language")) choices.push({
        label: "Grammar Tree", detail: "Explore a BNF alternative at the cursor or build a tree for your own term.", run: () => grammar.open(editor)
      });
      if (catalog ? catalog.existingCalls.some(call => call.supported) : document.getText().includes("stepper")) choices.push({
        label: "Reduction Stepper", detail: "Follow a stepper call through its successive terms.",
        run: async () => {
          await vscode.window.showTextDocument(document, {viewColumn: editor.viewColumn, preview: false});
          return vscode.commands.executeCommand("reflex.status");
        }
      });
      // Listing judgment forms reads syntax. The model runs when a proof is built.
      const proofs = document.isDirty || !judgments.hasJudgmentForm(document.getText()) ? undefined :
        await judgments.discover(document).catch(() => undefined);
      if (proofs?.forms.some(form => form.supported !== false)) choices.push({
        label: "Proof Tree", detail: "Build the derivation of a judgment from this file’s judgment forms.", run: () => judgments.open(editor)
      });
      choices.push({label: "Create Stepper…", detail: "Prepare a draft here or in MCP Chat, then review the code.",
        run: () => vscode.commands.executeCommand("reflex.createStepper", document.uri)});
    } else if (await isDemoFolder(folder)) {
      choices.push({label: "Proof Tree", detail: "Inspect the example term’s judgments, premises and symbols.",
        run: () => openDemo(editor)});
    }
    if (folder && await draftBridge.readPendingStepperDraft(context, folder)) choices.push({
      label: "Review Stepper Draft", detail: "Preview a proposal queued by MCP Chat.",
      run: () => vscode.commands.executeCommand("reflex.reviewStepperDraft")
    });
    if (!choices.length) return vscode.window.showInformationMessage("Open a .term from the Reflex example project to see its proof tree.");
    const picked = await vscode.window.showQuickPick(choices, {
      title: "Reflex views · " + path.basename(document.uri.fsPath), placeHolder: "Choose what you want to inspect"
    });
    if (picked) await picked.run();
  }
  const openExplorer = () => {
    const editor = vscode.window.activeTextEditor;
    if (!isRacketFile(editor?.document.uri)) return openDemo();
    return vscode.commands.executeCommand("reflex.status");
  };
  context.subscriptions.push(vscode.commands.registerCommand("reflex.open", openExplorer),
    vscode.commands.registerCommand("redexProof.open", openExplorer),
    vscode.commands.registerCommand("reflex.openGrammar", () => grammar.open(vscode.window.activeTextEditor)),
    vscode.commands.registerCommand("reflex.views", () => chooseView().catch(error => vscode.window.showErrorMessage("Reflex · " + error.message))));
  registerReflexStatus(context, sourceStepper, openDemo, vscode, isDemoFolder, grammar);
}
function deactivate() { return Promise.all([...explorers.values()].map(explorer => explorer.close())); }
module.exports = {activate, deactivate};
