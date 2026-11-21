"use strict";

const path = require("node:path");
const viewsId = "reflex.views";
const command = "reflex.status";
const settingsId = "workbench.action.openSettings";
const settingsArgs = encodeURIComponent(JSON.stringify(["@id:reflex.autoBuild"]));
const labels = {
  none: ["$(info) Reflex: No Stepper Call", "Create a stepper for this file or open another Racket file."],
  proof: ["$(type-hierarchy) Reflex: Open Proof Tree", "Open the Proof Tree beside the source to inspect its judgments and premises."],
  checkingGrammar: ["$(loading~spin) Reflex: Finding Grammar…", "Looking for a language definition for the Grammar Tree."],
  grammar: ["$(type-hierarchy) Reflex: Open Grammar Tree", "Explore the BNF alternative at the cursor or enter a term to build its formation tree."],
  grammarError: ["$(warning) Reflex: Retry Grammar Tree", "Retry reading the source for the Grammar Tree."],
  checking: ["$(loading~spin) Reflex: Finding Calls…", "Finding calls for the Reduction Stepper. Click to open it when ready."],
  available: ["$(play) Reflex: Build Reduction Stepper", "Build the reduction graph and open the Reduction Stepper beside the source."],
  choose: ["$(list-selection) Reflex: Choose Call", "Choose which call to open in the Reduction Stepper."],
  dirty: ["$(save) Reflex: Save to Open", "Save this file to open its Reflex view."],
  building: ["$(loading~spin) Reflex: Building Stepper…", "Building the reduction graph. Click to open the Reduction Stepper when ready."],
  ready: ["$(graph) Reflex: Open Reduction Stepper", "Open the Reduction Stepper beside the source and follow the next reduction."],
  error: ["$(warning) Reflex: Retry Build", "Retry building the graph for the Reduction Stepper."],
  unsupported: ["$(info) Reflex: Unsupported Call", "Show why this call cannot open in the Reduction Stepper."]
};

function sameCall(a, b) {
  const x = a?.range.start, y = b?.range.start;
  return x && y && x.line === y.line && x.character === y.character;
}

function registerReflexStatus(context, backend, openDemo, vscode, isDemoFolder, grammar) {
  const {window, workspace} = vscode;
  const item = window.createStatusBarItem("reflex.explorer", vscode.StatusBarAlignment.Right, 10);
  item.name = "Reflex Explorer";
  item.command = command;
  let current;

  function display(state, result) {
    state.result = result;
    if (state.shown === result.status && state.message === result.message) return;
    state.shown = result.status;
    state.message = result.message;
    const label = labels[result.status];
    if (!label) return item.hide();
    const [text, hint] = label;
    const description = [hint, result.message].filter(Boolean).join("\n");
    item.text = text;
    const tooltip = new vscode.MarkdownString();
    const isRacketSource = state.ext === ".rkt";
    tooltip.isTrusted = {enabledCommands: isRacketSource ? [viewsId, settingsId] : [viewsId]};
    tooltip.appendText(description);
    tooltip.appendMarkdown(`\n\n[Choose a Reflex view…](command:${viewsId})` +
      (isRacketSource ? ` · [Automatic build settings](command:${settingsId}?${settingsArgs})` : ""));
    item.tooltip = tooltip;
    item.accessibilityInformation = {label: `Reflex. ${description}`};
    item.show();
  }

  function discard() {
    clearTimeout(current?.discoveryTimer);
    current?.inspection?.abort();
    current?.task?.controller.abort();
    current = undefined;
    item.hide();
  }

  async function reveal(state, result) {
    if (!await backend.openReady(state.editor, result) && state === current) refresh(true);
  }

  async function waitForSelection(state) {
    let inspected;
    do {
      inspected = state.inspected;
      await inspected;
    } while (current === state && inspected !== state.inspected);
  }

  function build(state, open) {
    if (state.task) {
      if (open) state.task.open = true;
      return state.task.promise;
    }
    const previous = state.result;
    const task = {controller: new AbortController(), call: previous.call, open};
    state.task = task;
    const active = () => current === state && state.task === task;
    task.promise = (async () => {
      try {
        const result = await backend.prepare(state.editor, {
          build: true, choose: open, signal: task.controller.signal,
          onBuilding() { if (active()) display(state, {status: "building", call: task.call}); }
        });
        // Cursor movement may have selected a different call while this build finished.
        await waitForSelection(state);
        if (!active()) return;
        if (result.status !== "cancelled") state.discoveryFailed = false;
        display(state, result.status === "cancelled" ? previous : result);
        if (task.open && result.status === "ready") await reveal(state, result);
      } catch (error) {
        if (!active()) return;
        display(state, {status: "error", message: error.message, call: task.call});
        if (task.open) window.showErrorMessage(`Reflex · ${error.message}`);
      } finally {
        if (active()) state.task = undefined;
      }
    })();
    return task.promise;
  }

  async function inspectGrammar(state) {
    display(state, {status: "checkingGrammar"});
    try {
      const {languages} = await grammar.discover(state.editor.document);
      if (current === state) display(state, {status: languages.length ? "grammar" : "none"});
    } catch (error) {
      if (current === state) display(state, {status: "grammarError", message: error.message});
    }
  }

  function inspect(state) {
    state.inspection?.abort();
    const inspection = new AbortController();
    state.inspection = inspection;
    state.inspected = (async () => {
      try {
        const result = await backend.prepare(state.editor, {build: false, signal: inspection.signal});
        if (inspection.signal.aborted || result.status === "cancelled") return;
        const task = state.task;
        if (task && (sameCall(task.call, result.call) || (!task.call && result.status === "choose"))) return;
        if (task) {
          state.task = undefined;
          task.controller.abort();
        }
        // Keep a failed graph available for an explicit retry while the cursor stays in its call.
        if (state.result.status === "error" && sameCall(state.result.call, result.call) && result.status === "available") return;
        if (result.status === "none") {
          state.checkStepper = false;
          if (state.mayHaveGrammar) return inspectGrammar(state);
        }
        display(state, result);
        if (result.status === "available" && workspace.getWorkspaceFolder(state.editor.document.uri) &&
            workspace.getConfiguration("reflex", state.editor.document.uri).get("autoBuild", true)) build(state, false);
      } catch (error) {
        if (!inspection.signal.aborted) {
          state.discoveryFailed = true;
          display(state, {status: "error", message: error.message});
        }
      }
    })();
  }

  function refresh(reset = false) {
    const editor = window.activeTextEditor, document = editor?.document;
    const ext = document?.uri.scheme === "file" && path.extname(document.uri.fsPath);
    if (!workspace.isTrusted || (ext !== ".rkt" && !(ext === ".term" && workspace.getWorkspaceFolder(document.uri)))) {
      return discard();
    }
    if (!reset && current?.editor === editor && current.version === document.version && current.dirty === document.isDirty) {
      if (current.checkStepper && !document.isDirty && !current.discoveryFailed) inspect(current);
      return;
    }
    discard();
    const state = {editor, ext, version: document.version, dirty: document.isDirty, result: {status: "none"}};
    current = state;
    if (ext === ".term") {
      state.inspected = isDemoFolder(workspace.getWorkspaceFolder(document.uri)).then(matches => {
        if (matches && current === state) display(state, {status: "proof"});
      });
      return;
    }
    // A renamed native import still contains the original stepper identifier in its require.
    const text = document.getText();
    state.checkStepper = text.includes("stepper");
    state.mayHaveGrammar = /define-(?:(?:extended|union)-)?language/.test(text);
    if (!state.checkStepper && !state.mayHaveGrammar) return display(state, {status: "none"});
    if (document.isDirty) return display(state, {status: "dirty"});
    if (!state.checkStepper) {
      state.inspected = inspectGrammar(state);
      return;
    }
    state.result = {status: "checking"};
    state.discoveryTimer = setTimeout(() => {
      if (current === state && state.result.status === "checking") display(state, state.result);
    }, 200);
    inspect(state);
  }

  async function runAction() {
    const state = current;
    if (!state) return window.showInformationMessage("Open a Redex file in a trusted workspace to use Reflex.");
    if (state.result.status === "dirty") {
      if (!await state.editor.document.save() || window.activeTextEditor !== state.editor) return;
      if (current === state) refresh(true);
      if (!current || current.dirty) return;
      return runAction();
    }
    await waitForSelection(state);
    if (state !== current) return;
    if (state.task) return build(state, true);
    const result = state.result;
    if (state.ext === ".term") {
      if (result.status === "proof") return openDemo(state.editor);
      return window.showInformationMessage("Open a .term in the Reflex example project.");
    }
    if (result.status === "ready") return reveal(state, result);
    if (result.status === "grammar" || result.status === "grammarError") return grammar.open(state.editor);
    if (result.status === "none") {
      const openFile = "Open Racket File…";
      const create = "Create Stepper…";
      const choice = await window.showInformationMessage(
        "The Reduction Stepper follows a (stepper relation term) call. Create one for this file or choose a file that already contains one.",
        create, openFile);
      if (choice === create) return vscode.commands.executeCommand("reflex.createStepper", state.editor.document.uri);
      if (choice !== openFile) return;
      const files = await window.showOpenDialog({
        title: "Open a Racket file with a Redex stepper call",
        defaultUri: workspace.getWorkspaceFolder(state.editor.document.uri)?.uri,
        filters: {Racket: ["rkt"]}, canSelectMany: false
      });
      if (files?.length) await window.showTextDocument(files[0]);
      return;
    }
    if (result.status === "unsupported") return window.showInformationMessage(result.message || labels.unsupported[1]);
    return build(state, true);
  }

  context.subscriptions.push(
    item, {dispose: discard},
    vscode.commands.registerCommand(command, () => runAction().catch(error => window.showErrorMessage(`Reflex · ${error.message}`))),
    window.onDidChangeActiveTextEditor(() => refresh()),
    window.onDidChangeTextEditorSelection(({textEditor}) => { if (textEditor === window.activeTextEditor) refresh(); }),
    workspace.onDidChangeTextDocument(({document, contentChanges}) => {
      if (document === window.activeTextEditor?.document && contentChanges.length &&
          (current?.version !== document.version || current.dirty !== document.isDirty)) refresh();
    }),
    workspace.onDidSaveTextDocument(document => { if (document === window.activeTextEditor?.document) refresh(true); }),
    backend.onDidInvalidate(document => { if (document === window.activeTextEditor?.document) refresh(true); }),
    workspace.onDidGrantWorkspaceTrust(() => refresh(true)),
    workspace.onDidChangeWorkspaceFolders(() => refresh(true)),
    workspace.onDidChangeConfiguration(event => {
      if (event.affectsConfiguration("reflex.autoBuild", window.activeTextEditor?.document.uri)) refresh(true);
    })
  );
  refresh();
}
module.exports = {registerReflexStatus};
