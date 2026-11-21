"use strict";

const {besideSource} = require("./panel-column.cjs");

const {execFile} = require("node:child_process");
const {randomUUID} = require("node:crypto");
const {readFile} = require("node:fs/promises");
const path = require("node:path");
const {isRacketFile} = require("./rkt-stepper-host.cjs");

const normalized = text => text.replace(/^\uFEFF/, "").replace(/\r\n?/g, "\n");
const compare = (a, b) => a.line - b.line || a.character - b.character;

function runGrammar(engine, action, file, input, signal) {
  const args = [engine, action, file];
  if (input) args.push(input.language, input.nonterminal);
  if (input?.productionStart) args.push(String(input.productionStart.line), String(input.productionStart.character));
  return new Promise((resolve, reject) => {
    const child = execFile("racket", args, {
      cwd: path.dirname(file), signal, timeout: 20000, killSignal: "SIGKILL",
      windowsHide: true, maxBuffer: 8 * 1024 * 1024
    }, (error, stdout, stderr) => {
      if (error) {
        let detail = stderr.trim() || error.message;
        if (error.code === "ENOENT") detail = "VS Code could not find racket on PATH.";
        else if (error.killed && !signal.aborted) detail = "Racket did not finish within 20 seconds.";
        reject(new Error(detail));
      } else {
        try { resolve(JSON.parse(stdout)); } catch (error) { reject(error); }
      }
    });
    child.stdin.on("error", () => {}); // The callback reports an early exit, including a missing Racket.
    child.stdin.end(input?.term || "");
  });
}

function registerGrammarExplorer(context, vscode = require("vscode"), query = runGrammar) {
  const {workspace, window} = vscode;
  const engine = path.join(context.extensionUri.fsPath, "racket", "grammar.rkt");
  const media = vscode.Uri.joinPath(context.extensionUri, "media");
  const cache = new Map();
  const opened = new Set(), closed = new Set(), cursorBuildRequested = new Set();
  function subscribe(listeners, listener) {
    listeners.add(listener);
    return {dispose() { listeners.delete(listener); }};
  }
  let panel, session, opening = 0, usedDecoration, selectedDecoration, hoverDecoration;

  function discover(document) {
    if (!workspace.isTrusted || !isRacketFile(document?.uri) || document.isDirty) return Promise.resolve({languages: []});
    const previous = cache.get(document);
    if (previous?.version === document.version) return previous.promise;
    previous?.controller.abort();
    const entry = {version: document.version, controller: new AbortController()};
    cache.set(document, entry);
    entry.promise = query(engine, "list", document.uri.fsPath, undefined, entry.controller.signal)
      .catch(error => {
        if (cache.get(document) === entry) cache.delete(document);
        throw error;
      });
    return entry.promise;
  }

  function decorate(current) {
    if (!usedDecoration) return;
    for (const editor of window.visibleTextEditors) {
      if (editor.document !== current.document) continue;
      editor.setDecorations(usedDecoration, current.used);
      editor.setDecorations(selectedDecoration, current.selected ? [current.selected] : []);
      editor.setDecorations(hoverDecoration, current.hover ? [current.hover.range] : []);
    }
  }

  function setHover(current, hover) {
    if (current.hover) {
      clearTimeout(current.hover.timer);
      current.hover.cancel?.dispose();
    }
    current.hover = hover;
    for (const editor of window.visibleTextEditors) {
      if (editor.document === current.document)
        editor.setDecorations(hoverDecoration, hover ? [hover.range] : []);
    }
  }

  function postHover(current, occurrence) {
    if (panel && session === current && current.ready)
      return panel.webview.postMessage({type: "hoverOccurrence", sourceId: current.sourceId,
        cursorId: current.cursor.cursorId, revision: current.output.revision, occurrence});
  }

  function clearHover(current, notify = true) {
    if (!current?.hover) return;
    const previous = current.hover;
    setHover(current, undefined);
    if (notify && previous.fromEditor) postHover(current, null);
  }

  function indexOccurrences(current) {
    const output = current.output;
    const cursor = current.cursor;
    const production = cursorProduction(current, cursor?.cursorId);
    current.occurrences = [];
    if (!production?.occurrences || production.file || output?.tree?.file || !output?.tree || output.type !== "result" ||
        (output.cursorId !== undefined && output.cursorId !== cursor.cursorId) ||
        output.language !== cursor.value.language || output.nonterminal !== production.nonterminal ||
        compare(output.tree.range.start, production.range.start) || compare(output.tree.range.end, production.range.end)) return;
    const byPath = new Map();
    current.occurrences = production.occurrences.map(({range, patternPath, nonterminal}) => {
      const {start, end} = range;
      const link = {range: new vscode.Range(start.line, start.character, end.line, end.character), nonterminal, terms: []};
      byPath.set(JSON.stringify(patternPath), link);
      return link;
    });
    for (const child of output.tree.children) byPath.get(JSON.stringify(child.patternPath))?.terms.push(child.term);
  }

  function provideHover(document, position, token) {
    const current = session;
    if (token.isCancellationRequested) return;
    // VS Code requests semantic hovers for editor positions. Restrict this to
    // occurrences that have actual branches in the currently displayed tree.
    const links = isOpenFor(document) ? current.occurrences : [];
    const index = links?.findIndex(({range, terms}) => terms.length &&
      compare(position, range.start) >= 0 && compare(position, range.end) < 0);
    const link = links?.[index];
    if (!link) {
      if (current?.hover?.fromEditor) clearHover(current);
      return;
    }
    const hover = {range: link.range, fromEditor: true};
    setHover(current, hover);
    postHover(current, index);
    const finish = () => { if (current.hover === hover) clearHover(current); };
    // The hover token covers the API request, not the lifetime of a rendered
    // tooltip. Bound the preview if the pointer leaves via the gutter or chrome.
    hover.timer = setTimeout(finish, 3000);
    hover.cancel = token.onCancellationRequested(finish);
    const text = link.terms.length === 1 ? link.terms[0] : link.terms.length + " matching subterms";
    const summary = text.length <= 100 ? text : text.slice(0, 99) + "…";
    return new vscode.Hover(new vscode.MarkdownString().appendText("Grammar Tree · " + link.nonterminal + " matches " + summary), link.range);
  }

  function clear(current) {
    clearHover(current);
    current.occurrences = [];
    current.controller?.abort();
    current.controller = undefined;
    current.output = undefined;
    current.ranges = new Map();
    current.inherited = new Map();
    current.used = [];
    current.selected = undefined;
    current.revealRequest = undefined;
    decorate(current);
  }

  function send(current, message) {
    if (session !== current) return;
    current.output = {...message, sourceId: current.sourceId};
    if (message.type === "result") indexOccurrences(current);
    return panel.webview.postMessage(current.output);
  }

  function valid(current) {
    return session === current && !current.stale && workspace.isTrusted && !current.document.isDirty &&
      current.document.version === current.version;
  }

  function isOpenFor(document) {
    return Boolean(panel && session?.document === document && panel.visible !== false && valid(session));
  }

  function showCursor(document, value, target) {
    if (!isOpenFor(document)) return;
    const current = session;
    const key = JSON.stringify(value);
    if (current.cursorKey === key && current.cursorTarget === target) return;
    clearHover(current);
    current.cursorKey = key;
    current.cursorTarget = target;
    current.cursor = {type: "cursor", sourceId: current.sourceId, cursorId: randomUUID(), value};
    indexOccurrences(current);
    if (current.ready) return panel.webview.postMessage(current.cursor);
  }

  function notifyOpen(editor, prefill) {
    if (prefill?.term === undefined) for (const listener of opened) listener(editor, prefill);
  }

  function invalidate(document) {
    const entry = cache.get(document);
    entry?.controller.abort();
    cache.delete(document);
    if (session?.document !== document || session.stale) return;
    session.stale = true;
    clear(session);
    send(session, {type: "stale", message: "The grammar source changed. Save the file and open its grammar again."});
  }

  // A delayed disk notification can refer to a save we already loaded.
  async function diskMatches(current) {
    const text = await readFile(current.document.uri.fsPath, "utf8").catch(() => undefined);
    return text !== undefined && normalized(text) === normalized(current.document.getText());
  }

  function watch(current) {
    const {uri} = current.document;
    const watcher = workspace.createFileSystemWatcher(new vscode.RelativePattern(vscode.Uri.file(path.dirname(uri.fsPath)), "*.rkt"));
    const changed = async file => {
      if (file.toString() !== uri.toString() || session !== current) return;
      if (!await diskMatches(current) && session === current) invalidate(current.document);
    };
    watcher.onDidChange(changed);
    watcher.onDidDelete(changed);
    watcher.onDidCreate(changed);
    return watcher;
  }

  function indexTree(current, tree) {
    const ranges = new Map(), unique = new Map(), inherited = new Map();
    function visit(node, id) {
      const {start, end} = node.range;
      const range = new vscode.Range(start.line, start.character, end.line, end.character);
      // A production inherited from a base language addresses that module's text.
      if (node.file) inherited.set(id, {file: node.file, range});
      else {
        // Reject a tree if even one RHS no longer addresses the text the user sees.
        if (normalized(current.document.getText(range)) !== node.production)
          throw new Error("A production changed while building the tree. Save the grammar and open it again.");
        ranges.set(id, range);
        unique.set(JSON.stringify(node.range), range);
      }
      return {...node, id, children: node.children.map((child, index) => visit(child, id + "." + index))};
    }
    const root = visit(tree, "0");
    current.ranges = ranges;
    current.inherited = inherited;
    current.used = [...unique.values()];
    decorate(current);
    return root;
  }

  function cursorProduction(current, cursorId) {
    const {cursor, cursorTarget} = current;
    if (cursor?.value?.kind !== "production" || cursor.cursorId !== cursorId) return;
    const language = current.catalog.languages.find(lang => lang.name === cursor.value.language);
    if (language?.alternatives?.includes(cursorTarget)) return cursorTarget;
  }

  async function derive(current, message) {
    const {language, nonterminal, term, requestId} = message;
    const choice = current.catalog.languages.find(item => item.name === language);
    if (!choice?.nonterminals.includes(nonterminal) || typeof term !== "string") return;
    let production;
    if (message.cursorId !== undefined) {
      production = cursorProduction(current, message.cursorId);
      if (!production || current.cursor.value.language !== language || production.nonterminal !== nonterminal ||
          production.example !== term) return;
    }
    clear(current);
    const input = {language, nonterminal, term, requestId};
    if (choice.supported === false)
      return send(current, {type: "error", ...input, message: choice.reason || "This grammar is unsupported."});
    const controller = new AbortController();
    current.controller = controller;
    const live = () => valid(current) && current.controller === controller &&
      (!production || current.cursor?.cursorId === message.cursorId);
    send(current, {type: "building", ...input});
    try {
      const queryInput = production ? {...input, productionStart: production.range.start} : input;
      const result = await query(engine, "derive", current.document.uri.fsPath, queryInput, controller.signal);
      if (!live()) return;
      const matches = await diskMatches(current);
      if (!live()) return;
      if (!matches) return invalidate(current.document);
      const tree = result.matched ? indexTree(current, result.tree) : undefined;
      return send(current, {type: "result", ...input, ...result, tree, revision: randomUUID(),
        ...(production ? {cursorId: message.cursorId} : {})});
    } catch (error) {
      if (live()) return send(current, {type: "error", ...input, message: error.message});
    } finally {
      if (current.controller === controller) current.controller = undefined;
    }
  }

  async function reveal(current, range, stillSelected, checkDisk = false) {
    const request = Symbol();
    current.revealRequest = request;
    const live = () => valid(current) && current.revealRequest === request && stillSelected();
    if (checkDisk) {
      const matches = await diskMatches(current);
      if (!live()) return;
      if (!matches) return invalidate(current.document);
    }
    const visible = window.visibleTextEditors.filter(editor => editor.document === current.document);
    const editor = visible.find(editor => editor.viewColumn === current.column) || visible[0] ||
      await window.showTextDocument(current.document, {viewColumn: current.column, preserveFocus: true, preview: false});
    if (!live()) return;
    current.selected = range;
    decorate(current);
    editor.revealRange(range, vscode.TextEditorRevealType.InCenterIfOutsideViewport);
  }

  async function revealInherited(current, target, revision) {
    if (!target) return;
    const document = await workspace.openTextDocument(vscode.Uri.file(target.file));
    if (!valid(current) || current.output?.revision !== revision) return;
    const editor = await window.showTextDocument(document, {viewColumn: current.column, preserveFocus: true, preview: true});
    editor.selection = new vscode.Selection(target.range.start, target.range.end);
    editor.revealRange(target.range, vscode.TextEditorRevealType.InCenterIfOutsideViewport);
  }

  async function handle(current, message) {
    if (message?.type === "ready") {
      current.ready = true;
      await panel.webview.postMessage(current.catalog);
      if (valid(current) && current.cursor) await panel.webview.postMessage(current.cursor);
      if (session === current && current.output) await panel.webview.postMessage(current.output);
      return;
    }
    if (!valid(current)) return;
    if (message.type === "select") {
      if (current.output?.revision !== message.revision) return;
      const range = current.ranges.get(message.id);
      if (!range) return revealInherited(current, current.inherited?.get(message.id), message.revision);
      return reveal(current, range, () => current.output?.revision === message.revision);
    }
    if (message.sourceId !== current.sourceId) return;
    if (message.type === "hoverOccurrence") {
      if (!isOpenFor(current.document) || message.revision !== current.output?.revision ||
          message.cursorId !== current.cursor?.cursorId || !current.occurrences?.length) return;
      const index = message.occurrence;
      if (index === null) return clearHover(current, false);
      const link = Number.isInteger(index) && current.occurrences[index];
      if (!link?.terms.length) return;
      setHover(current, {range: link.range, fromEditor: false});
      return;
    }
    if (message.type === "selectRule" || message.type === "selectProduction") {
      const {cursor, cursorTarget} = current;
      if (!cursorTarget || cursor?.cursorId !== message.cursorId) return;
      if (message.type === "selectProduction") {
        if (!cursorProduction(current, message.cursorId)) return;
      } else if (typeof cursor.value?.before !== "string" || cursor.value.rule !== cursorTarget.name ||
          !current.catalog.rules?.includes(cursorTarget)) return;
      const {start, end} = cursorTarget.range;
      if (cursorTarget.file) return;
      return reveal(current, new vscode.Range(start.line, start.character, end.line, end.character),
        () => current.cursor === cursor, true);
    }
    if (message.type === "buildCursor" && current.cursor?.value?.canBuild && current.cursor.cursorId === message.cursorId) {
      for (const listener of cursorBuildRequested) listener(current.document);
      return;
    }
    if (message.type === "createStepper") {
      const {language, nonterminal, term} = message;
      const entry = current.catalog.languages.find(item => item.name === language);
      if (entry?.nonterminals.includes(nonterminal) && typeof term === "string")
        return vscode.commands.executeCommand("reflex.createStepper", current.document.uri, {language, nonterminal, term});
    }
    if (message.type === "clear") clear(current);
    if (message.type === "derive") await derive(current, message);
  }

  function release() {
    if (!session) return;
    clear(session);
    session.watcher.dispose();
    const document = session.document;
    session = undefined;
    for (const listener of closed) listener(document);
  }

  async function open(editor = window.activeTextEditor, prefill) {
    const request = ++opening;
    const document = editor?.document;
    if (!workspace.isTrusted) return window.showWarningMessage("Trust this workspace to explore its grammar.");
    if (!isRacketFile(document?.uri)) return window.showInformationMessage("Open a Racket file with a define-language grammar.");
    if (document.isDirty) {
      const action = await window.showWarningMessage("Save this Racket file to explore its grammar.", "Save and Explore");
      if (request !== opening || action !== "Save and Explore" || !await document.save()) return;
    }
    if (!prefill && session?.document === document && valid(session)) {
      session.column = editor.viewColumn || session.column;
      panel.reveal(panel.viewColumn);
      notifyOpen(editor);
      return;
    }
    const version = document.version;
    try {
      const [catalog, template] = await Promise.all([
        discover(document), panel ? undefined : readFile(path.join(media.fsPath, "grammar.html"), "utf8")
      ]);
      if (request !== opening || version !== document.version || document.isDirty || document.isClosed || !workspace.isTrusted) return;
      if (!catalog.languages.length) return window.showInformationMessage("No local define-language grammar was found in this file.");
      release();
      const sourceId = randomUUID();
      const file = path.basename(document.uri.fsPath);
      const current = {document, column: editor.viewColumn || vscode.ViewColumn.One, version, sourceId, ranges: new Map(), used: [],
        catalog: {type: "catalog", ...catalog, file, fileUri: document.uri.toString(), sourceId, prefill}};
      current.watcher = watch(current);
      session = current;
      if (panel) {
        panel.title = "Reflex Grammar Tree · " + file;
        panel.reveal(panel.viewColumn);
        current.ready = true;
        await panel.webview.postMessage(current.catalog);
        if (valid(current)) notifyOpen(editor, prefill);
        return;
      }
      if (!usedDecoration) {
        usedDecoration = window.createTextEditorDecorationType({
          backgroundColor: new vscode.ThemeColor("editor.rangeHighlightBackground"),
          borderStyle: "solid", borderWidth: "0 0 1px", borderColor: new vscode.ThemeColor("editorInfo.foreground")
        });
        selectedDecoration = window.createTextEditorDecorationType({
          borderStyle: "solid", borderWidth: "2px", borderColor: new vscode.ThemeColor("focusBorder"),
          backgroundColor: new vscode.ThemeColor("editor.findMatchHighlightBackground")
        });
        hoverDecoration = window.createTextEditorDecorationType({
          borderStyle: "solid", borderWidth: "1px", borderColor: new vscode.ThemeColor("editor.wordHighlightBorder"),
          backgroundColor: new vscode.ThemeColor("editor.wordHighlightStrongBackground")
        });
        context.subscriptions.push(usedDecoration, selectedDecoration, hoverDecoration);
      }
      const view = window.createWebviewPanel("reflexGrammar", "Reflex Grammar Tree · " + file, besideSource(vscode, current.column), {
        enableScripts: true, localResourceRoots: [media], retainContextWhenHidden: true
      });
      panel = view;
      view.onDidDispose(() => { if (panel === view) { opening++; release(); panel = undefined; } });
      let visible = true;
      view.onDidChangeViewState?.(() => {
        const justShown = !visible && view.visible;
        visible = view.visible;
        if (!visible) clearHover(session);
        if (justShown && session && valid(session)) {
          const source = window.visibleTextEditors.find(item => item.document === session.document);
          if (source) notifyOpen(source);
        }
      });
      view.webview.onDidReceiveMessage(message => {
        if (view === panel && session) return handle(session, message).catch(error => window.showErrorMessage("Reflex · " + error.message));
      });
      const uri = name => view.webview.asWebviewUri(vscode.Uri.joinPath(media, name)).toString();
      view.webview.html = template.replaceAll("{{nonce}}", randomUUID()).replace("{{source}}", view.webview.cspSource)
        .replace("{{mathStyle}}", uri("math.css")).replace("{{mathScript}}", uri("math.js"))
        .replace("{{style}}", uri("grammar.css")).replace("{{script}}", uri("grammar.js"));
      notifyOpen(editor, prefill);
    } catch (error) {
      if (request === opening && version === document.version && !document.isDirty && !document.isClosed)
        return window.showErrorMessage("Reflex · " + error.message);
    }
  }

  context.subscriptions.push(
    vscode.languages.registerHoverProvider({scheme: "file", pattern: "**/*.rkt"}, {provideHover}),
    workspace.onDidChangeTextDocument(({document, contentChanges}) => { if (contentChanges.length) invalidate(document); }),
    workspace.onDidCloseTextDocument(invalidate),
    window.onDidChangeVisibleTextEditors(() => { if (session) { clearHover(session); decorate(session); } }),
    window.onDidChangeWindowState(state => { if (!state.focused) clearHover(session); }),
    window.onDidChangeActiveTextEditor(() => { if (session?.hover?.fromEditor) clearHover(session); }),
    window.onDidChangeTextEditorSelection(({textEditor}) => {
      if (session?.document === textEditor.document) clearHover(session);
    }),
    window.onDidChangeTextEditorVisibleRanges(({textEditor}) => {
      if (session?.hover?.fromEditor && session.document === textEditor.document) clearHover(session);
    }),
    {dispose() {
      opening++;
      panel?.dispose();
      for (const entry of cache.values()) entry.controller.abort();
      cache.clear();
      opened.clear();
      closed.clear();
      cursorBuildRequested.clear();
    }}
  );
  return {discover, open, isOpenFor, showCursor, onOpen: listener => subscribe(opened, listener),
    onClose: listener => subscribe(closed, listener),
    onRequestCursorBuild: listener => subscribe(cursorBuildRequested, listener)};
}
module.exports = {registerGrammarExplorer};
