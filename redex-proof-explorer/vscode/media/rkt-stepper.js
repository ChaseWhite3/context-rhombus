"use strict";

const vscode = acquireVsCodeApi();
const get = id => document.getElementById(id);
const backButton = get("back"), nextButton = get("next");
let state, choice, waiting = false;

function send(type, fields = {}) {
  vscode.postMessage({type, revision: state.revision, ...fields});
}

function move(type) {
  if (!state || waiting) return;
  waiting = true;
  send(type, type === "next" ? {choice} : {});
}

backButton.onclick = () => move("back");
nextButton.onclick = () => move("next");
get("source").onclick = () => send("source");
get("open-grammar").onclick = () => send("openGrammar");

function termElement(text, className) {
  const code = document.createElement("code");
  code.className = className;
  code.textContent = text;
  return code;
}

function ruleName(rule) {
  return rule === null || rule === undefined || rule === false ? "Unnamed rule" : String(rule);
}

function renderOutcomes() {
  const list = get("options");
  list.replaceChildren();
  const branching = state.options.length > 1;
  if (branching) list.setAttribute("role", "radiogroup");
  else list.removeAttribute("role");
  const heading = get("outcomes-heading");
  if (!state.options.length) {
    heading.textContent = state.limited ? "Trace limit reached" : "No further reductions";
    return;
  }
  heading.textContent = branching ? "Choose a reduction" : "Next reduction";

  for (const [index, option] of state.options.entries()) {
    const row = document.createElement("div");
    row.className = "outcome";
    const name = ruleName(option.rule);
    const content = document.createElement("div");
    content.className = "outcome-body";
    const scroll = document.createElement("div");
    scroll.className = "reduction-scroll";
    const proof = document.createElement("div");
    proof.className = "reduction-proof";
    const sourceRequest = {type: "rule", revision: state.revision, choice: index};
    const bar = ReflexMath.ruleBar(name, option.hasSource ? () => vscode.postMessage(sourceRequest) : undefined);
    const local = option.redexMath && option.contractumMath;
    const formula = ReflexMath.reduction(local ? option.redexMath : (state.math || state.term),
      local ? option.contractumMath : (option.math || option.term), state.terminals);
    proof.append(bar);
    if (branching) {
      const radio = document.createElement("input");
      radio.type = "radio";
      radio.name = "reduction";
      radio.id = "reduction-" + index;
      radio.value = String(index);
      radio.checked = choice === index;
      radio.setAttribute("aria-label", name + " " + option.term);
      radio.onchange = () => {
        choice = index;
        nextButton.disabled = false;
      };
      const label = document.createElement("label");
      label.htmlFor = radio.id;
      label.append(formula);
      proof.append(label);
      row.append(radio);
    } else proof.append(formula);
    scroll.append(proof);
    content.append(scroll);
    if (local && (option.redexMath.text !== (state.math?.text ?? state.term) ||
        option.contractumMath.text !== (option.math?.text ?? option.term))) {
      const details = document.createElement("details");
      const summary = document.createElement("summary");
      summary.textContent = "Result in context";
      details.append(summary, termElement(option.term, "outcome-term"));
      content.append(details);
    }
    row.append(content);
    list.append(row);
  }
}

function renderHistory() {
  const list = get("trail");
  list.replaceChildren();
  get("history").hidden = state.history.length === 0;
  for (const [i, previous] of state.history.entries()) {
    const step = state.index - state.history.length + i;
    const row = document.createElement("li");
    const heading = document.createElement("span");
    heading.className = "past-heading";
    const when = step === 0 ? "Initial" : "After " + step;
    heading.textContent = when + " · " + ruleName(previous.rule);
    row.append(heading, termElement(previous.term, "past-term"));
    list.append(row);
  }
}

function render(nextState) {
  state = nextState;
  waiting = false;
  choice = state.options.length === 1 ? 0 : undefined;
  get("notice").hidden = true;
  document.querySelector("main").hidden = false;
  const source = get("source");
  const location = state.file + ":" + state.line;
  source.textContent = location + " ↗";
  source.hidden = false;
  source.title = "Show stepper call in the editor";
  source.setAttribute("aria-label", "Show stepper call at " + location);
  get("open-grammar").hidden = !state.hasGrammar;
  get("relation").textContent = state.relation;
  get("current").textContent = state.term;
  get("current").scrollTop = 0;
  get("position").textContent = state.index === 0 ? "Initial term" :
    "After " + state.index + (state.index === 1 ? " reduction" : " reductions");
  backButton.disabled = state.index === 0;
  nextButton.disabled = choice === undefined;
  renderOutcomes();
  renderHistory();
}

window.addEventListener("message", ({data}) => {
  if (data.type === "state") {
    render(data);
  } else if (data.type === "grammarAvailable" && state?.revision === data.revision) {
    get("open-grammar").hidden = false;
    if (data.terminals?.length) {
      state.terminals = data.terminals;
      renderOutcomes();
    }
  } else if (data.type === "loading" || data.type === "error") {
    state = undefined;
    waiting = false;
    document.querySelector("main").hidden = true;
    get("source").hidden = true;
    const notice = get("notice");
    notice.hidden = false;
    notice.textContent = data.message || "Loading the stepper call…";
  }
});

vscode.postMessage({type: "ready"});
