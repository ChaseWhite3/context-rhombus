"use strict";

const vscode = acquireVsCodeApi();
const get = id => document.getElementById(id);
const language = get("language"), nonterminal = get("nonterminal"), term = get("term");
let catalog, sourceId, fileKey, activeRequest, revision;
let sequence = 0, busy = false, stale = true;
let presentation = "math";
let cursor, cursorId, cursorSide, origin = "empty", cursorRequest;
let displayedResult, correspondence, activeOccurrence = null, hoverOwner;
let pointerOccurrence = null, focusOccurrence = null;
const termMirror = get("term-mirror");

function markOccurrence(occurrence, owner) {
  if (!correspondence || (occurrence !== null && !correspondence.slots.has(occurrence))) return;
  if (occurrence === null && owner === "editor" && hoverOwner !== "editor") return;
  if (activeOccurrence === occurrence && (occurrence === null || hoverOwner === owner)) return;
  for (const element of correspondence.slots.get(activeOccurrence) || []) element.classList.remove("occurrence-match");
  activeOccurrence = occurrence;
  hoverOwner = owner;
  for (const element of correspondence.slots.get(occurrence) || []) element.classList.add("occurrence-match");
  if (owner === "panel") vscode.postMessage({type: "hoverOccurrence", ...correspondence.key, occurrence});
}

function slotOf(target) {
  const part = target?.closest?.("[data-occurrence]");
  return part ? Number(part.dataset.occurrence) : null;
}

function handlePointer(event) {
  if (!correspondence) return;
  pointerOccurrence = slotOf(event.target);
  // The mirror is transparent to input. Its text fragments have the same
  // geometry as the textarea, including when a subterm wraps or scrolls.
  if (event.target === term) {
    const {clientX: x, clientY: y} = event;
    for (const part of termMirror.children) {
      if ([...part.getClientRects()].some(r => x >= r.left && x < r.right && y >= r.top && y < r.bottom)) {
        pointerOccurrence = slotOf(part);
        break;
      }
    }
  }
  markOccurrence(pointerOccurrence ?? focusOccurrence, "panel");
}
document.addEventListener("pointermove", handlePointer);
document.addEventListener("pointerover", handlePointer);
document.addEventListener("pointerout", event => {
  if (!event.relatedTarget) {
    pointerOccurrence = null;
    markOccurrence(focusOccurrence, "panel");
  }
});
document.addEventListener("focusin", event => {
  focusOccurrence = slotOf(event.target);
  markOccurrence(focusOccurrence, "panel");
});
document.addEventListener("focusout", event => {
  focusOccurrence = slotOf(event.relatedTarget);
  markOccurrence(focusOccurrence ?? pointerOccurrence, "panel");
});
function syncTermScroll() {
  termMirror.scrollTop = term.scrollTop;
  termMirror.scrollLeft = term.scrollLeft;
}
term.addEventListener("scroll", syncTermScroll);

function resetCorrespondence() {
  if (correspondence) {
    markOccurrence(null, "panel");
    for (const group of correspondence.slots.values()) {
      for (const element of group) {
        delete element.dataset.occurrence;
        if (element.classList.contains("rule-slot")) element.removeAttribute("tabindex");
      }
    }
  }
  pointerOccurrence = focusOccurrence = activeOccurrence = null;
  correspondence = undefined;
  updateTreeHelp();
  termMirror.replaceChildren();
  termMirror.hidden = true;
}

// Offsets refer to the original source/input, so duplicate identifiers,
// comments and whitespace retain their distinct locations.
function markedText(text, spans, rule) {
  const fragment = document.createDocumentFragment();
  let offset = 0;
  for (const {start, end, occurrence} of spans) {
    fragment.append(text.slice(offset, start));
    const part = element("span", rule ? "rule-slot" : "term-slot", text.slice(start, end));
    part.dataset.slot = String(occurrence);
    fragment.append(part);
    offset = end;
  }
  fragment.append(text.slice(offset));
  return fragment;
}

function productionText() {
  return markedText(cursor.production, (cursor.occurrences || []).map((o, occurrence) =>
    ({start: o.startOffset, end: o.endOffset, occurrence})), true);
}

// A production inherited from a base language is located in that module.
function sourceLine(node, prefix) {
  const line = node.range.start.line + 1;
  return node.file ? node.file.split(/[\\/]/).pop() + ":" + line : prefix + line;
}

function sameRange(a, b) {
  return a && b && ["start", "end"].every(side => a[side].line === b[side].line &&
    a[side].character === b[side].character);
}

function refreshCorrespondence() {
  resetCorrespondence();
  const data = displayedResult;
  if (!data || stale || cursor?.kind !== "production" || !cursor.occurrences?.length ||
      data.sourceId !== sourceId || (data.cursorId !== undefined && data.cursorId !== cursorId) ||
      data.term !== term.value || data.language !== cursor.language ||
      data.nonterminal !== cursor.nonterminal || !sameRange(data.tree.range, cursor.range)) return;
  const slots = new Map(cursor.occurrences.map((_, index) => [index, []]));
  correspondence = {slots, key: {sourceId, cursorId, revision}};
  function link(node, occurrence) {
    node.dataset.occurrence = String(occurrence);
    slots.get(occurrence).push(node);
    if (node.classList.contains("rule-slot")) node.tabIndex = 0;
  }
  const byPattern = new Map(cursor.occurrences.map((o, i) => [o.patternPath.join("."), i]));
  const byTerm = new Map(), branches = new Map(), spans = [];
  data.tree.children.forEach((child, index) => {
    const occurrence = byPattern.get(child.patternPath?.join("."));
    if (occurrence === undefined) return;
    branches.set(String(index), occurrence);
    byTerm.set(child.termPath.join("."), occurrence);
    if (Number.isInteger(child.termStart) && Number.isInteger(child.termEnd))
      spans.push({start: child.termStart, end: child.termEnd, occurrence});
  });
  if (spans.length) {
    termMirror.replaceChildren(markedText(term.value, spans.sort((a, b) => a.start - b.start), false));
    termMirror.hidden = false;
    syncTermScroll();
  }
  for (const node of document.querySelectorAll("[data-slot]")) {
    const occurrence = Number(node.dataset.slot);
    if (slots.has(occurrence)) link(node, occurrence);
  }
  for (const node of document.querySelectorAll("[data-branch], [data-term-path]")) {
    const occurrence = node.hasAttribute("data-branch") ? branches.get(node.dataset.branch) : byTerm.get(node.dataset.termPath);
    if (occurrence !== undefined) link(node, occurrence);
  }
  updateTreeHelp();
}

const legend = [
  ["x", "Variable", "variable", "Variable_(computer_science)"],
  ["t₁", "Metavariable", "metavariable", "Metavariable"],
  ["if", "Constructor", "constructor", "Terminal_and_nonterminal_symbols"],
  ["7", "Literal", "literal", "Literal_(computer_programming)"],
  ["∈", "Membership", "judgment", "Element_(mathematics)", "#math-tree .kind-judgment, #production-rule .kind-judgment"],
  ["→", "Reduction", "judgment", "Rewriting", "#rule-reduction .kind-judgment"],
  ["e", "Grammar name", "language", "Formal_grammar"],
  ["―", "Inference bar", "inference", "Rule_of_inference"],
  ["R", "Rule name", "rule", "Rule_of_inference"]
].map(([sample, name, kind, article, selector = ".kind-" + kind]) => {
  const item = document.createElement("li");
  const button = document.createElement("button");
  button.type = "button";
  button.setAttribute("aria-pressed", "false");
  button.setAttribute("aria-controls", "math-tree rule-reduction production-rule");
  const symbol = element("b", "kind-" + kind, sample);
  symbol.setAttribute("aria-hidden", "true");
  button.append(symbol, " " + name);
  const link = document.createElement("a");
  link.href = "https://en.wikipedia.org/wiki/" + article;
  link.textContent = "↗";
  link.title = name + " on Wikipedia";
  link.setAttribute("aria-label", link.title);
  item.append(button, link);
  get("legend-types").append(item);
  button.addEventListener("click", () => {
    activeType = activeType === button ? undefined : button;
    updateLegend();
  });
  return {name, selector, button};
});
let activeType, selectedSymbol;
let legendMatches = [];

function updateLegend() {
  const roots = [];
  if (!stale && !get("formation").hidden && !get("math-tree").hidden) roots.push(get("math-tree"));
  if (!stale && !get("production-rule").hidden) roots.push(get("production-rule"));
  if (!stale && !get("rule-reduction").hidden) {
    roots.push(get("reduction-proof"));
    if (get("reduction-context").open) roots.push(get("reduction-terms"));
  }
  get("math-legend").hidden = roots.length === 0;
  if (!roots.some(root => root.contains(selectedSymbol))) selectedSymbol = undefined;
  for (const node of legendMatches) node.classList.remove("legend-match");
  legendMatches = [];
  let status = "";
  for (const {name, selector, button} of legend) {
    const selected = Boolean(selectedSymbol?.matches(selector));
    button.classList.toggle("in-selection", selected);
    if (selected) button.setAttribute("aria-description", "Selected symbol type");
    else button.removeAttribute("aria-description");
    button.setAttribute("aria-pressed", String(button === activeType));
    if (button === activeType) {
      legendMatches = roots.flatMap(root => Array.from(root.querySelectorAll(selector)));
      for (const node of legendMatches) node.classList.add("legend-match");
      status = name + " · " + legendMatches.length + (legendMatches.length === 1 ? " match" : " matches");
    }
  }
  get("legend-status").textContent = status;
}

function selectSymbol(target) {
  selectedSymbol = target.closest("[class*='kind-']");
  updateLegend();
}

get("reduction-context").addEventListener("toggle", updateLegend);
get("rule-reduction").addEventListener("click", event => {
  if (event.target.closest(".reduction-proof, #reduction-terms")) selectSymbol(event.target);
});
for (const id of ["rule-reduction", "production-rule"]) {
  get(id).addEventListener("keydown", event => {
    if (event.target.closest("math") && ["Enter", " "].includes(event.key)) {
      event.preventDefault();
      event.target.dispatchEvent(new MouseEvent("click", {bubbles: true}));
    }
  });
}

function labelMathTokens(root, action) {
  for (const token of root.querySelectorAll("math [class*='kind-']")) {
    token.setAttribute("tabindex", "0");
    token.setAttribute("role", "button");
    token.setAttribute("aria-label", token.textContent + ", " + action);
  }
}

function selectedLanguage() {
  return catalog?.find(entry => entry.name === language.value);
}

function updateButton() {
  const entry = selectedLanguage();
  get("create-stepper").disabled = stale || !entry || !nonterminal.value;
  get("derive").disabled = stale || busy || !entry || entry.supported === false ||
    !nonterminal.value || !term.value.trim();
}

function notice(message = "", error = false) {
  get("notice").textContent = message;
  get("notice").classList.toggle("error", error);
}

function saveDraft() {
  vscode.setState({fileKey, sourceId, language: language.value, nonterminal: nonterminal.value,
    term: term.value, sequence, activeRequest, cursorId, cursorSide, origin, cursorRequest, presentation});
}

function removeTree() {
  resetCorrespondence();
  displayedResult = undefined;
  revision = undefined;
  get("formation").hidden = true;
  get("tree").replaceChildren();
  get("math-tree").replaceChildren();
  updateLegend();
}

function abandonTree() {
  if (!stale && (activeRequest !== undefined || revision !== undefined)) vscode.postMessage({type: "clear", sourceId});
  busy = false;
  activeRequest = undefined;
  cursorRequest = undefined;
  removeTree();
}

function edited() {
  abandonTree();
  origin = "manual";
  renderCursor();
  if (!stale) notice(selectedLanguage()?.reason || emptyHint());
  updateButton();
  saveDraft();
}

function options(control, values, preferred) {
  control.replaceChildren(...values.map(value => new Option(value, value)));
  if (values.includes(preferred)) control.value = preferred;
}

function showBNF() {
  const entry = selectedLanguage();
  const alternatives = entry?.productions?.[nonterminal.value];
  const visible = Array.isArray(alternatives) && alternatives.length > 0;
  const bnf = get("bnf");
  bnf.replaceChildren();
  bnf.hidden = !visible;
  if (!visible) return;
  const positions = entry.alternatives?.filter(alt => alt.nonterminal === nonterminal.value);
  bnf.append(nonterminal.value + " ::= ");
  alternatives.forEach((text, index) => {
    if (index) bnf.append(" | ");
    const selected = cursor?.kind === "production" && entry.name === cursor.language &&
      nonterminal.value === cursor.nonterminal && positions?.[index]?.file === cursor.file &&
      sameRange(positions?.[index]?.range, cursor.range);
    bnf.append(selected ? productionText() : text);
  });
}

language.addEventListener("change", () => {
  options(nonterminal, selectedLanguage()?.nonterminals || []);
  showBNF();
  edited();
});
nonterminal.addEventListener("change", () => {
  showBNF();
  edited();
});
term.addEventListener("input", edited);
term.addEventListener("keydown", event => {
  if (event.key === "Enter" && (event.ctrlKey || event.metaKey) && !get("derive").disabled) {
    event.preventDefault();
    get("entry").requestSubmit();
  }
});
get("create-stepper").addEventListener("click", () => {
  if (get("create-stepper").disabled) return;
  vscode.postMessage({type: "createStepper", sourceId, language: language.value, nonterminal: nonterminal.value, term: term.value});
});
function buildTerm(fromCursor = false) {
  if (get("derive").disabled) return;
  activeRequest = ++sequence;
  cursorRequest = fromCursor ? activeRequest : undefined;
  busy = true;
  removeTree();
  notice("Building tree…");
  updateButton();
  saveDraft();
  vscode.postMessage({type: "derive", sourceId, requestId: activeRequest,
    ...(origin === "cursor" && cursor?.kind === "production" ? {cursorId} : {}),
    language: language.value, nonterminal: nonterminal.value, term: term.value});
}
get("entry").addEventListener("submit", event => {
  event.preventDefault();
  buildTerm();
});

function hasWitness() {
  return typeof cursor?.before === "string" && typeof cursor?.after === "string";
}

function showProduction() {
  const area = get("production-rule");
  area.replaceChildren();
  area.hidden = stale || cursor?.kind !== "production";
  if (area.hidden) return;
  const {nonterminal, production, patternMath, range} = cursor;
  const entry = catalog.find(item => item.name === cursor.language);
  const names = new Set(entry.nonterminals);
  const terminals = new Set(entry.terminals);
  const request = {type: "selectProduction", sourceId, cursorId};
  const reveal = () => {
    if (!stale && cursorId === request.cursorId) vscode.postMessage(request);
  };
  const line = range.start.line + 1;
  const label = "Show " + nonterminal + " ::= " + production + " on line " + line;
  const math = ReflexMath.element;
  function termVariable(index) {
    const symbol = math("msub", undefined, "metavariable");
    symbol.dataset.slot = String(index - 1);
    symbol.append(math("mi", "t"), math("mn", String(index)));
    return symbol;
  }
  function judgment(value, category) {
    const formula = math("math");
    formula.append(value, math("mo", "∈", "judgment"), math("mi", category, "language"));
    return formula;
  }
  // Only turn ordinary term patterns into judgments. Ellipses and Redex
  // pattern classes retain their source spelling and constraints.
  const ordinary = value => value.kind === "list" ? value.items.every(ordinary) :
    value.kind === "literal" || value.text === "hole" || names.has(value.text) || terminals.has(value.text);
  let position = 0;
  function pattern(value) {
    if (value.kind === "symbol" && names.has(value.text)) return termVariable(++position);
    return ReflexMath.expression(value, {child: pattern, terminals});
  }
  if (!patternMath || cursor.repetition || !ordinary(patternMath)) {
    const source = element("button", "source-link", "Show production on line " + line);
    source.type = "button";
    source.addEventListener("click", reveal);
    area.append(source);
    return;
  }
  const conclusion = judgment(pattern(patternMath), nonterminal);
  const proof = element("div", "math-proof");
  const hypotheses = element("div", "math-premises");
  hypotheses.append(...cursor.premises.map((name, i) => {
    const premise = judgment(termVariable(i + 1), name);
    premise.dataset.slot = String(i);
    return premise;
  }));
  const bar = element("button", "math-bar kind-inference");
  bar.type = "button";
  bar.title = label;
  bar.setAttribute("aria-label", label);
  const result = element("div", "math-conclusion");
  result.append(conclusion);
  proof.append(hypotheses, bar, result);
  labelMathTokens(proof, label);
  proof.addEventListener("click", event => {
    if (event.target.closest("math, button")) {
      selectSymbol(event.target);
      reveal();
    }
  });
  const scroll = element("div", "reduction-scroll");
  scroll.append(proof);
  area.append(scroll, element("p", "hint", cursor.premises.length
    ? "Each numbered t stands for a subterm. The premises give its required grammar. Select the bar to show the production."
    : "This alternative has no premises. Select the bar to show the production."));
}

function showReduction() {
  const visible = !stale && hasWitness() && Boolean(cursor.rule);
  get("rule-reduction").hidden = !visible;
  const proof = get("reduction-proof");
  const context = get("reduction-context");
  context.open = false;
  proof.replaceChildren();
  get("reduction-terms").replaceChildren();
  if (!visible) return updateLegend();
  const before = cursor.beforeMath ?? cursor.before;
  const after = cursor.afterMath ?? cursor.after;
  const local = cursor.redexMath && cursor.contractumMath;
  const terminals = catalog.find(lang => lang.name === cursor.language)?.terminals;
  const ruleSelection = {type: "selectRule", sourceId, cursorId};
  const bar = ReflexMath.ruleBar(cursor.rule, () => {
    if (!stale && ruleSelection.cursorId === cursorId) vscode.postMessage(ruleSelection);
  });
  proof.append(bar, ReflexMath.reduction(local ? cursor.redexMath : before, local ? cursor.contractumMath : after, terminals));
  context.hidden = !local || (cursor.redexMath.text === (before.text ?? before) &&
    cursor.contractumMath.text === (after.text ?? after));
  if (!context.hidden) get("reduction-terms").append(ReflexMath.reduction(before, after, terminals));
  labelMathTokens(get("rule-reduction"), "show symbol type in key");
  updateLegend();
}

function renderCursor() {
  get("cursor").hidden = !cursor || stale;
  const production = cursor?.kind === "production";
  const following = origin === "cursor";
  get("example-origin").hidden = stale || !production || !following || typeof cursor.term !== "string";
  if (!cursor || stale) return;
  get("cursor-title").textContent = production ? (cursor.atCursor === false ? "Example production" : "Production at cursor") :
    cursor.rule ? "Rule at cursor · " + cursor.rule : "Term at cursor";
  const source = get("cursor-source");
  if (production) source.replaceChildren(cursor.nonterminal + " ::= ", productionText());
  else source.textContent = cursor.example ? "From " + cursor.example : "";
  get("cursor-message").textContent = cursor.message ||
    (production && typeof cursor.term !== "string" ? "Enter a term to build a concrete example." :
    origin === "manual" && (hasWitness() || typeof cursor.term === "string") ? "Your current input is preserved." : "");
  get("cursor-sides").hidden = !hasWitness() || !following;
  for (const side of ["before", "after"]) {
    get("cursor-" + side).setAttribute("aria-pressed", String(following && cursorSide === side));
  }
  get("use-cursor").hidden = following || (!hasWitness() && typeof cursor.term !== "string");
  get("use-cursor").textContent = production ? "Use example " + (cursor.term || "") : "Use cursor term";
  get("build-cursor").hidden = !cursor.canBuild;
}

function useCursor(side) {
  const datum = hasWitness() ? cursor[side] : cursor?.term;
  if (stale || (typeof datum !== "string" && cursor?.kind !== "production")) return;
  abandonTree();
  origin = "cursor";
  cursorSide = side;
  const entry = catalog.find(item => item.name === cursor.language);
  if (entry) {
    language.value = entry.name;
    options(nonterminal, entry.nonterminals, cursor.nonterminal);
  }
  term.value = datum ?? "";
  showBNF();
  renderCursor();
  updateButton();
  saveDraft();
  if (!term.value) notice();
  else if (entry?.supported !== false && entry?.nonterminals.includes(cursor.nonterminal)) buildTerm(true);
  else notice(entry?.reason || "Choose a language and nonterminal to build the cursor term.");
}

function showCursor(data) {
  if (stale || data.sourceId !== sourceId) return;
  const restored = cursorId === data.cursorId;
  cursor = data.value;
  cursorId = data.cursorId;
  showProduction();
  showReduction();
  renderCursor();
  showBNF();
  refreshCorrespondence();
  if (restored) return;
  if (hasWitness() || typeof cursor?.term === "string" || cursor?.kind === "production") {
    if (origin !== "manual" || (cursor?.kind === "production" && !term.value.trim()))
      useCursor(cursor.side === "after" ? "after" : "before");
  } else if (origin === "cursor") {
    abandonTree();
    origin = "empty";
    term.value = "";
    notice(emptyHint());
    updateButton();
    renderCursor();
  }
  saveDraft();
}
for (const side of ["before", "after"]) {
  get("cursor-" + side).addEventListener("click", () => { if (side !== cursorSide) useCursor(side); });
}
get("use-cursor").addEventListener("click", () => useCursor(cursor?.side === "after" ? "after" : "before"));
get("build-cursor").addEventListener("click", () => {
  if (cursor?.canBuild && !stale) vscode.postMessage({type: "buildCursor", sourceId, cursorId});
});

function showCatalog(data) {
  activeType = selectedSymbol = undefined;
  const saved = vscode.getState();
  fileKey = data.fileUri || data.file;
  const draft = saved?.fileKey === fileKey ? saved : undefined;
  catalog = data.languages;
  presentation = draft?.presentation || "math";
  setPresentation();
  sourceId = data.sourceId;
  stale = busy = false;
  const restoring = draft?.sourceId === sourceId;
  activeRequest = restoring ? draft.activeRequest : undefined;
  cursor = undefined;
  showProduction();
  showReduction();
  cursorId = restoring ? draft.cursorId : undefined;
  cursorSide = restoring ? draft.cursorSide : undefined;
  cursorRequest = restoring ? draft.cursorRequest : undefined;
  sequence = draft?.sequence || 0;
  removeTree();
  get("file").textContent = data.file;
  get("entry").hidden = !catalog.length;
  const firstSupported = catalog.find(entry => entry.supported !== false);
  const prefill = draft?.sourceId === sourceId ? undefined : data.prefill;
  options(language, catalog.map(entry => entry.name), prefill?.language || draft?.language || firstSupported?.name);
  const entry = selectedLanguage();
  const hasDomain = prefill?.language === language.value && entry?.supported !== false &&
    entry?.nonterminals.includes(prefill?.nonterminal);
  const savedNonterminal = draft?.language === language.value ? draft.nonterminal : undefined;
  options(nonterminal, entry?.nonterminals || [], hasDomain ? prefill.nonterminal : savedNonterminal);
  showBNF();
  const savedTerm = restoring || draft?.origin !== "cursor" ? draft?.term : undefined;
  term.value = prefill?.term ?? savedTerm ?? "";
  origin = prefill?.term !== undefined ? "manual" : restoring ? draft.origin :
    (savedTerm || draft?.origin === "manual" ? "manual" : "empty");
  renderCursor();
  for (const control of [language, nonterminal, term]) control.disabled = false;
  const hint = prefill?.term && !hasDomain ? "Choose a nonterminal and build the tree for this reduction’s term." : "";
  notice(catalog.length ? selectedLanguage()?.reason || hint || emptyHint() : "No Redex language definition was found in this file.");
  updateButton();
  saveDraft();
  if (hasDomain && prefill.term && !get("derive").disabled) get("entry").requestSubmit();
}

function element(tag, className, text) {
  const node = document.createElement(tag);
  node.className = className;
  node.textContent = text;
  return node;
}

function emptyHint() {
  if (!term.value.trim() && selectedLanguage()?.alternatives?.length)
    return "Place the cursor on a BNF alternative in the editor to see its formation rule, or enter a term here.";
  return "";
}

function updateTreeHelp() {
  const help = presentation === "math"
    ? "Each bar derives membership in the grammar. Select a symbol or bar to reveal its BNF alternative."
    : "Select a node to reveal its BNF alternative in the editor.";
  get("tree-help").textContent = correspondence
    ? "Hover or focus a rule symbol or branch to highlight its subterm. " +
      (presentation === "math" ? "Select a symbol or bar to reveal its BNF alternative." : help)
    : help;
}

function setPresentation() {
  const math = presentation === "math";
  get("math-view").setAttribute("aria-pressed", String(math));
  get("outline-view").setAttribute("aria-pressed", String(!math));
  get("math-tree").hidden = !math;
  updateLegend();
  get("tree").hidden = math;
  updateTreeHelp();
}
for (const mode of ["math", "outline"]) {
  get(mode + "-view").addEventListener("click", () => {
    presentation = mode;
    setPresentation();
    saveDraft();
  });
}

function showMathTree(root) {
  const math = ReflexMath.element;
  const literals = selectedLanguage()?.terminals;
  const terminals = literals && new Set(literals);
  function target(node, id, title) {
    node.dataset.node = id;
    node.setAttribute("role", "button");
    node.setAttribute("tabindex", "0");
    node.setAttribute("aria-pressed", "false");
    node.setAttribute("aria-label", title);
    node.setAttribute("title", title);
    return node;
  }
  function branch(node, id) {
    const proof = element("div", "math-proof");
    const premises = element("div", "math-premises");
    node.children.forEach((child, index) => {
      const subtree = branch(child, id + "." + index);
      if (node === root) subtree.dataset.branch = String(index);
      premises.append(subtree);
    });
    const source = node.nonterminal + " ::= " + node.production + ", " + sourceLine(node, "line ");
    const bar = target(element("button", "math-bar kind-inference"), id, "Inference bar for " + source);
    bar.type = "button";
    const sources = new Map();
    function indexSources(current, owner, path) {
      sources.set(path.join("."), {current, owner});
      current.children.forEach((child, i) => {
        if (child.termPath) indexSources(child, owner + "." + i, path.concat(child.termPath));
      });
    }
    indexSources(node, id, []);
    function expression(value, path = [], parent = sources.get("")) {
      const key = path.join(".");
      const source = sources.get(key) || parent;
      const label = value.text + ", " + source.current.nonterminal + " ::= " + source.current.production;
      const result = ReflexMath.expression(value, {
        terminals,
        token: (tag, text, kind) => target(math(tag, text, kind), source.owner, label),
        child: (item, i) => expression(item, [...path, i], source)
      });
      if (node === root) result.dataset.termPath = key;
      return result;
    }
    const conclusion = element("div", "math-conclusion");
    const formula = math("math");
    formula.setAttribute("aria-label", node.term + " belongs to " + node.nonterminal + " in " + language.value);
    formula.append(expression(node.math || {kind: "symbol", text: node.term}),
      target(math("mo", "∈", "judgment"), id, "Grammar membership using " + source),
      target(math("mi", node.nonterminal, "language"), id, "Nonterminal using " + source));
    conclusion.append(formula, target(element("span", "math-language kind-language", "(" + language.value + ")"),
      id, "Language of this BNF alternative, " + language.value));
    proof.append(premises, bar, conclusion);
    return proof;
  }
  get("math-tree").replaceChildren(branch(root, root.id || "0"));
}

function selectMath(event) {
  const token = event.target.closest("[data-node]");
  if (!token || revision === undefined) return;
  selectSymbol(token);
  get("math-tree").querySelectorAll('[aria-pressed="true"]').forEach(item => item.setAttribute("aria-pressed", "false"));
  token.setAttribute("aria-pressed", "true");
  vscode.postMessage({type: "select", sourceId, revision, id: token.dataset.node});
}
get("math-tree").addEventListener("click", selectMath);
get("math-tree").addEventListener("keydown", event => {
  if (event.target.tagName.toLowerCase() !== "button" && ["Enter", " "].includes(event.key)) {
    event.preventDefault();
    selectMath(event);
  }
});

function showTree(root) {
  const used = new Set();
  function branch(node, path) {
    const row = document.createElement("li");
    const button = document.createElement("button");
    button.type = "button";
    button.className = "node";
    button.dataset.node = node.id ?? path;
    button.setAttribute("aria-pressed", "false");
    const rule = node.nonterminal + " ::= " + node.production;
    button.title = "Show this BNF alternative on " + sourceLine(node, "line ");
    button.setAttribute("aria-label", node.term + ", " + rule + ", show source " + sourceLine(node, "line "));
    button.append(element("code", "subterm", node.term),
      element("span", "location", sourceLine(node, "L")), element("code", "production", rule));
    row.append(button);
    used.add(JSON.stringify([node.file, node.range]));
    if (node.children?.length) {
      const children = document.createElement("ul");
      for (const [i, child] of node.children.entries()) {
        const subtree = branch(child, path + "." + i);
        if (node === root) subtree.dataset.branch = String(i);
        children.append(subtree);
      }
      row.append(children);
    }
    return row;
  }
  const list = document.createElement("ul");
  list.append(branch(root, "0"));
  get("tree").replaceChildren(list);
  get("count").textContent = used.size + (used.size === 1 ? " alternative used" : " alternatives used");
  showMathTree(root);
  get("formation").hidden = false;
  setPresentation();
}

get("tree").addEventListener("click", event => {
  const button = event.target.closest("button[data-node]");
  if (!button || revision === undefined) return;
  get("tree").querySelector('[aria-pressed="true"]')?.setAttribute("aria-pressed", "false");
  button.setAttribute("aria-pressed", "true");
  vscode.postMessage({type: "select", sourceId, revision, id: button.dataset.node});
});

window.addEventListener("message", ({data}) => {
  if (data.type === "catalog") return showCatalog(data);
  if (sourceId !== undefined && data.sourceId !== undefined && data.sourceId !== sourceId) return;
  if (data.type === "hoverOccurrence") {
    if (correspondence && data.sourceId === sourceId && data.cursorId === cursorId && data.revision === revision)
      markOccurrence(data.occurrence, "editor");
    return;
  }
  if (data.type === "cursor") return showCursor(data);
  if (data.type === "stale") {
    stale = true;
    activeType = selectedSymbol = undefined;
    showProduction();
    showReduction();
    renderCursor();
    busy = false;
    activeRequest = undefined;
    removeTree();
    for (const control of [language, nonterminal, term]) control.disabled = true;
    updateButton();
    notice(data.message || "The grammar changed. Save the file to refresh it.");
    return;
  }
  if (data.requestId !== undefined && (stale || data.requestId !== activeRequest)) return;
  if (data.type === "building") {
    busy = true;
    notice("Building tree…");
  } else if (data.type === "result") {
    if (stale) return;
    const revealTree = busy && cursorRequest !== activeRequest && document.hasFocus() && (get("entry").contains(document.activeElement) || document.activeElement === document.body);
    busy = false;
    removeTree();
    if (data.matched) {
      revision = data.revision;
      displayedResult = data;
      showTree(data.tree);
      refreshCorrespondence();
      notice(data.message);
      if (revealTree) {
        const heading = get("tree-heading");
        heading.focus({preventScroll: true});
        heading.scrollIntoView({block: "nearest"});
      }
    } else {
      notice(data.message || "This term does not match " + nonterminal.value + ".", true);
    }
  } else if (data.type === "error") {
    busy = false;
    removeTree();
    notice(data.message, true);
  } else return;
  updateButton();
});

vscode.postMessage({type: "ready"});
