"use strict";

const path = require("node:path");
const {isRacketFile, runHelper} = require("./rkt-stepper-host.cjs");

const compare = (a, b) => a.line - b.line || a.character - b.character;
const contains = (range, position) => compare(range.start, position) <= 0 && compare(position, range.end) < 0;

function selectedRule(rules, cursor) {
  // Prefer the form starting at a shared boundary. Accept a caret immediately after a closing delimiter.
  const rule = rules.find(item => contains(item.range, cursor)) || rules.find(item => !compare(item.range.end, cursor));
  if (!rule) return;
  const rhs = rule.rhsRange;
  const rhsLine = cursor.line >= rhs.start.line && cursor.line <= rhs.end.line && cursor.line > rule.lhsRange.end.line;
  const side = contains(rhs, cursor) || !compare(rhs.end, cursor) || rhsLine ? "after" : "before";
  return {rule, side};
}

function selectedProduction(languages, position, preferredLanguage, useDefault) {
  const choices = languages.filter(lang => lang.supported !== false && lang.alternatives?.length &&
    (!preferredLanguage || lang.name === preferredLanguage));
  for (const lang of choices) {
    if (!position) break;
    // Ranges of alternatives inherited from a base language address another file.
    const local = lang.alternatives.filter(alt => !alt.file);
    const alternative = local.find(alt => contains(alt.range, position)) ||
      local.find(alt => !compare(alt.range.end, position)) ||
      lang.alternatives.find(alt => alt.headRange && !alt.headFile &&
        (contains(alt.headRange, position) || !compare(alt.headRange.end, position)));
    if (alternative) return {lang, alternative, atCursor: true};
  }
  if (useDefault && choices.length) {
    const lang = choices.find(item => position && item.range && contains(item.range, position)) || choices[0];
    return {lang, alternative: lang.alternatives.find(alt => !alt.file) || lang.alternatives[0], atCursor: false};
  }
}

function registerGrammarCursor(context, vscode, grammar, stepper, query = runHelper) {
  const {window, workspace} = vscode;
  const engine = path.join(context.extensionUri.fsPath, "racket", "stepper-call.rkt");
  // The grammar reader returns the same rule objects until the document is invalidated.
  const examples = new WeakMap();
  let latest = 0, timer, pending, lastEditor;

  function stopSearch() {
    pending?.controller.abort();
    pending = undefined;
  }

  async function inspect(editor, position, request, {manual, opening, preferredLanguage}) {
    const document = editor.document;
    const version = document.version;
    const live = () => latest === request && document.version === version && !document.isDirty &&
      workspace.isTrusted && grammar.isOpenFor(document);
    if (!live()) return;
    let rule;
    try {
      const catalog = await grammar.discover(document);
      if (!live()) return;
      const selected = position && selectedRule(catalog.rules || [], position);
      if (!preferredLanguage || selected?.rule.language === preferredLanguage) rule = selected?.rule;
      if (pending && pending.rule !== rule) stopSearch();
      if (!rule) {
        const useDefault = opening && (preferredLanguage || !catalog.rules?.length);
        const choice = selectedProduction(catalog.languages, position, preferredLanguage, useDefault);
        if (!choice) return grammar.showCursor(document, null);
        const {lang, alternative, atCursor} = choice;
        return grammar.showCursor(document, {kind: "production", language: lang.name,
          ...alternative, term: alternative.example, atCursor}, alternative);
      }
      const show = value => grammar.showCursor(document, {rule: rule.name, ...value}, rule);
      const language = catalog.languages.find(lang => lang.name === rule.language && lang.supported !== false);
      if (!language?.nonterminals.includes(rule.nonterminal)) {
        return show({message: "Choose the language and nonterminal below to build a tree for a concrete term. Reflex could not identify a local grammar domain for this rule."});
      }

      let example = examples.get(rule);
      if (!example?.found) example = stepper?.cachedRuleExample(document, rule) || example;
      if (!example) {
        const auto = workspace.getWorkspaceFolder(document.uri) &&
          workspace.getConfiguration("reflex", document.uri).get("autoBuild", true);
        if (!manual && !auto && !pending?.manual) {
          stopSearch();
          return show({message: "Build an example to see the term before and after this rule. This runs the saved Redex model.", canBuild: true});
        }
        if (!pending) {
          const controller = new AbortController();
          const promise = query(engine, "witness", document.uri.fsPath, rule.range.start, controller.signal).then(result => {
            if (result.found && result.rule !== rule.name) throw new Error("The rule changed. Reopen the grammar from the saved source.");
            if (!controller.signal.aborted && document.version === version && grammar.isOpenFor(document)) examples.set(rule, result);
            return result;
          });
          pending = {rule, controller, manual, promise};
        }
        const job = pending;
        show({message: "Finding an example in the saved model…"});
        try { example = await job.promise; }
        finally { if (pending === job) pending = undefined; }
        if (!live() || job.controller.signal.aborted) return;
      }
      examples.set(rule, example);
      if (!example.found) return show({message: example.message || "No example in the bounded search used this rule. Enter a concrete term below to build its grammar tree."});
      const {found, rule: appliedRule, ...witness} = example;
      return show({...witness, language: rule.language, nonterminal: rule.nonterminal, side: selected.side});
    } catch (error) {
      if (live()) return grammar.showCursor(document, {rule: rule?.name || "", message: error.message, canBuild: Boolean(rule)});
    }
  }

  function schedule(editor, options = {}) {
    if (!editor || !isRacketFile(editor.document.uri) || !grammar.isOpenFor(editor.document)) return;
    lastEditor = editor;
    clearTimeout(timer);
    const request = ++latest;
    const position = editor.selection?.active;
    if ((!position && !options.opening) || !workspace.isTrusted || editor.document.isDirty) { stopSearch(); return; }
    const run = () => inspect(editor, position, request, options);
    if (options.immediate) return run();
    timer = setTimeout(run, 150);
  }

  function invalidate(document) {
    if (lastEditor?.document !== document) return;
    clearTimeout(timer);
    latest++;
    stopSearch();
    lastEditor = undefined;
  }

  context.subscriptions.push(
    grammar.onOpen((editor, prefill) => {
      const source = window.visibleTextEditors.find(item => item.document === editor.document && item.viewColumn === editor.viewColumn);
      return schedule(source || editor, {immediate: true, opening: true, preferredLanguage: prefill?.language});
    }),
    grammar.onClose(invalidate),
    grammar.onRequestCursorBuild(document => {
      if (lastEditor?.document === document) return schedule(lastEditor, {immediate: true, manual: true});
    }),
    window.onDidChangeActiveTextEditor(editor => { if (editor) schedule(editor); }),
    window.onDidChangeTextEditorSelection(({textEditor}) => {
      if (!window.activeTextEditor || textEditor === window.activeTextEditor) schedule(textEditor);
    }),
    workspace.onDidChangeTextDocument(({document, contentChanges}) => { if (contentChanges.length) invalidate(document); }),
    workspace.onDidCloseTextDocument(invalidate),
    workspace.onDidChangeConfiguration(event => {
      if (lastEditor && event.affectsConfiguration("reflex.autoBuild", lastEditor.document.uri)) schedule(lastEditor);
    }),
    {dispose() { clearTimeout(timer); latest++; stopSearch(); }}
  );
}

module.exports = {registerGrammarCursor, selectedProduction};
