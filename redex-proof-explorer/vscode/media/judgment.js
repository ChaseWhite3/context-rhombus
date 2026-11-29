"use strict";

const vscode = acquireVsCodeApi();
const get = id => document.getElementById(id);
const form = get("form"), judgment = get("judgment"), entry = get("entry");
let catalog, sourceId, request = 0, pending, output, shown = 0, busy = false, selected;

function element(tag, className, text) {
  const node = document.createElement(tag);
  if (className) node.className = className;
  if (text !== undefined) node.textContent = text;
  return node;
}
function notice(text, error = false) {
  const node = get("notice");
  node.textContent = text || "";
  node.hidden = !text;
  node.classList.toggle("error", error);
}
const selectedForm = () => catalog?.forms.find(item => item.name === form.value);

function describeForm() {
  const item = selectedForm();
  const signature = get("signature"), examples = get("examples");
  signature.replaceChildren();
  examples.replaceChildren();
  examples.hidden = true;
  get("derive").disabled = busy || !item || item.supported === false;
  if (!item) return;
  if (item.supported === false) return notice(item.reason);
  if (item.mode) {
    const positions = item.mode.map(mode => mode === "I" ? "input" : "output").join(", ");
    signature.append("Positions: " + positions + ". Write inputs as terms. An output can be a pattern such as a nonterminal.");
  }
  if (item.contract) signature.append(" Contract ", element("code", "", item.contract), ".");
  for (const text of item.examples) {
    const button = element("button", "", text);
    button.type = "button";
    button.title = "Use this judgment from the file";
    button.addEventListener("click", () => { judgment.value = text; submit(); });
    examples.append(button);
  }
  examples.hidden = !item.examples.length;
}

// Start from a judgment the file already states, or from small terms of the
// contract's grammar. The contract itself is a pattern, not a judgment.
function starter(item) {
  return item.examples[0] || item.starter || "(" + item.name + " )";
}

function showCatalog(message) {
  const previous = message.keepInput ? {form: form.value, judgment: judgment.value} : undefined;
  catalog = message;
  sourceId = message.sourceId;
  get("file").textContent = message.file;
  form.replaceChildren(...message.forms.map(item => {
    const option = element("option", "", item.supported === false ? item.name + " (unsupported)" : item.name);
    option.value = item.name;
    return option;
  }));
  const wanted = previous?.form || message.prefill?.form;
  const first = message.forms.find(item => item.name === wanted) || message.forms.find(item => item.supported !== false) || message.forms[0];
  form.value = first.name;
  entry.hidden = false;
  if (previous) {
    judgment.value = previous.judgment;
    describeForm();
    return;
  }
  output = undefined;
  render();
  judgment.value = starter(first);
  notice(first.examples.length ? "" : first.starter
    ? "This starting judgment uses small terms from the grammar. Replace its inputs with your own terms, then build. Building runs the saved model."
    : "Enter a judgment and build its proof. Building runs the saved model.");
  describeForm();
  if (message.autoBuild && first.supported !== false && first.examples.length) submit();
}

function submit() {
  const item = selectedForm();
  if (busy || !item || item.supported === false) return;
  if (!judgment.value.trim()) return notice("Enter a judgment to build its proof tree.", true);
  pending = ++request;
  vscode.postMessage({type: "derive", sourceId, requestId: pending, judgment: judgment.value});
}

function branch(node, terminals) {
  const proof = element("div", "proof");
  const premises = element("div", "premises");
  for (const premise of node.premises) premises.append(branch(premise, terminals));
  const line = element("div", "rule-line");
  const label = node.rule || (node.hasSource ? "rule" : "");
  if (node.hasSource) {
    const name = element("button", "rule-name", label);
    name.type = "button";
    name.dataset.node = node.id;
    name.title = "Show this rule on line " + node.line;
    name.setAttribute("aria-label", "Rule " + label + " concluding " + node.term + ", show source line " + node.line);
    name.setAttribute("aria-pressed", String(selected === node.id));
    line.append(name);
  } else if (label) {
    const name = element("span", "rule-name", label);
    name.title = "This rule is not defined by a uniquely named clause in this file";
    line.append(name);
  }
  const conclusion = element("div", "conclusion");
  const formula = ReflexMath.element("math");
  formula.setAttribute("aria-label", node.term);
  formula.append(ReflexMath.expression(node.math, {terminals}));
  conclusion.append(formula);
  proof.append(premises, line, conclusion);
  return proof;
}

function render() {
  const result = get("result"), tree = get("tree");
  tree.replaceChildren();
  result.hidden = !output?.derivations.length;
  if (result.hidden) return;
  shown = Math.min(shown, output.derivations.length - 1);
  tree.append(branch(output.derivations[shown], new Set(output.terminals)));
  const several = output.derivations.length > 1;
  get("pager").hidden = !several;
  get("position").textContent = (shown + 1) + " of " + output.derivations.length;
  get("previous").disabled = shown === 0;
  get("next").disabled = shown === output.derivations.length - 1;
}

function showResult(message) {
  output = message;
  shown = 0;
  selected = undefined;
  render();
  if (!message.count) return notice("No derivation. Redex found no way to establish " + message.judgment + " with this judgment form’s rules.");
  if (message.count > message.derivations.length)
    return notice("Redex found " + message.count + " derivations. The first " + message.derivations.length + " are shown.");
  notice(message.count > 1 ? "Redex found " + message.count + " derivations of this judgment." : "");
}

function setBusy(value) {
  busy = value;
  get("derive").textContent = value ? "Building…" : "Build proof";
  describeForm();
}

window.addEventListener("message", ({data}) => {
  if (data.type === "catalog") return showCatalog(data);
  if (data.type === "stale") {
    output = undefined;
    setBusy(false);
    render();
    return notice(data.message);
  }
  if (data.requestId !== pending) return;
  if (data.type === "building") {
    setBusy(true);
    return notice("Running the saved model and building the proof…");
  }
  setBusy(false);
  if (data.type === "error") {
    output = undefined;
    render();
    return notice(data.message, true);
  }
  if (data.type === "result") showResult(data);
});

entry.addEventListener("submit", event => { event.preventDefault(); submit(); });
judgment.addEventListener("keydown", event => {
  if (event.key === "Enter" && (event.metaKey || event.ctrlKey)) { event.preventDefault(); submit(); }
});
form.addEventListener("change", () => {
  const item = selectedForm();
  output = undefined;
  render();
  notice("");
  if (item) judgment.value = starter(item);
  describeForm();
});
get("previous").addEventListener("click", () => { shown--; selected = undefined; render(); });
get("next").addEventListener("click", () => { shown++; selected = undefined; render(); });
get("tree").addEventListener("click", event => {
  const target = event.target.closest("button[data-node]");
  if (!target || !output) return;
  selected = target.dataset.node;
  for (const button of get("tree").querySelectorAll("button[data-node]"))
    button.setAttribute("aria-pressed", String(button === target));
  vscode.postMessage({type: "rule", sourceId, revision: output.revision, id: selected});
});
get("shortcut").textContent = (navigator.platform.includes("Mac") ? "⌘" : "Ctrl") + "+Enter";
vscode.postMessage({type: "ready"});
