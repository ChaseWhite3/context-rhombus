"use strict";

function createReductionStepper(send) {
  const get = id => document.getElementById(id);
  const proofTab = get("tab-proof"), stepTab = get("tab-stepper");
  const source = get("step-source"), rows = new Map();
  const outcomeNames = {value: "Value", stuck: "Stuck term", cycle: "Cycle detected", limit: "Trace limit reached"};
  let active = false, revision, trace, loading = false;
  let index = 0, stop = 0, history = [], explaining = false;
  let hovered = null, focused = null;
  const treeLabels = new Map();
  const currentSlices = [];

  function notice(message) {
    get("step-content").hidden = true;
    get("step-status").textContent = message;
    get("step-status").hidden = false;
  }

  function request() {
    if (!revision || !active || loading) return;
    loading = true;
    if (!trace) notice("Loading Redex reductions…");
    send("requestSteps");
  }

  function switchView(useStepper) {
    if (active === useStepper) return;
    active = useStepper;
    for (const [tab, chosen] of [[proofTab, !active], [stepTab, active]]) {
      tab.setAttribute("aria-selected", String(chosen));
      tab.tabIndex = chosen ? 0 : -1;
    }
    get("view-title").textContent = active ? "Reflex Reduction Stepper" : "Reflex Proof Tree";
    get("proof-view").hidden = active;
    get("step-view").hidden = !active;
    if (active) request();
    else {
      loading = false;
      clearInteraction();
      if (trace) paintInteraction(null);
      send("leaveSteps");
    }
  }
  proofTab.onclick = () => switchView(false);
  stepTab.onclick = () => switchView(true);
  proofTab.parentElement.addEventListener("keydown", event => {
    let next;
    if (event.key === "ArrowLeft" || event.key === "ArrowRight") next = !active;
    else if (event.key === "Home") next = false;
    else if (event.key === "End") next = true;
    else return;
    event.preventDefault();
    switchView(next);
    (next ? stepTab : proofTab).focus();
  });

  function endLine(range) {
    return range.end.character === 0 && range.end.line > range.start.line ? range.end.line - 1 : range.end.line;
  }

  function buildListing(text) {
    const lines = text.split(/\r\n?|\n/);
    const used = new Set();
    function include({range}) {
      for (let i = Math.max(0, range.start.line - 1); i <= Math.min(lines.length - 1, endLine(range) + 1); i++) used.add(i);
    }
    for (const step of trace.steps) step.stops.forEach(include);
    include(trace.terminalStop);
    rows.clear();
    const fragment = document.createDocumentFragment();
    let previous = -1;
    for (const i of [...used].sort((a,b) => a - b)) {
      if (previous >= 0 && i > previous + 1) {
        const gap = document.createElement("div");
        gap.className = "source-gap";
        gap.textContent = "⋯";
        fragment.append(gap);
      }
      previous = i;
      const row = document.createElement("div");
      row.className = "source-line";
      row.dataset.line = i + 1;
      const number = document.createElement("span");
      number.className = "source-number";
      number.textContent = i + 1;
      const code = document.createElement("code");
      code.textContent = lines[i];
      row.append(number, code);
      rows.set(i, {row, code, text: lines[i]});
      fragment.append(row);
    }
    get("step-rows").replaceChildren(fragment);
  }

  function sameRange(a,b) {
    return a.start.line === b.start.line && a.start.character === b.start.character &&
           a.end.line === b.end.line && a.end.character === b.end.character;
  }

  // Split at exact source boundaries so two BNF alternatives on the same line
  // can have independent highlights. The newest visit wins where they overlap.
  function paintSource(location, reset) {
    const range = location.range;
    history = reset ? [range] : [range, ...history.filter(r => !sameRange(r,range))].slice(0,3);
    const ages = ["current", "recent", "older"];
    for (const [line, {row, code, text}] of rows) {
      const slices = [];
      for (const [age, r] of history.entries()) {
        if (line < r.start.line || line > endLine(r)) continue;
        slices.push({age, start: line === r.start.line ? r.start.character : 0,
          end: line === r.end.line ? r.end.character : text.length});
      }
      row.className = slices.length ? "source-line " + ages[slices[0].age] : "source-line";
      if (line === range.start.line) row.setAttribute("aria-current","step");
      else row.removeAttribute("aria-current");
      if (!slices.length) {
        if (code.childElementCount) code.textContent = text;
        continue;
      }
      const boundaries = [...new Set([0, text.length, ...slices.flatMap(s => [s.start,s.end])])].sort((a,b) => a-b);
      const fragments = [];
      for (let i = 1; i < boundaries.length; i++) {
        const start = boundaries[i-1], end = boundaries[i];
        const span = slices.find(s => s.start <= start && end <= s.end);
        const segment = text.slice(start,end);
        if (span) {
          const mark = document.createElement("mark");
          mark.className = ages[span.age];
          mark.textContent = segment;
          fragments.push(mark);
        } else fragments.push(segment);
      }
      code.replaceChildren(...fragments);
    }
    get("step-trail").classList.toggle("animated", !reset);
    for (const [age,id] of ["step-head","step-ghost-1","step-ghost-2"].entries()) {
      const arrow = get(id), target = history[age];
      arrow.hidden = !target;
      if (target) arrow.style.transform = "translateY(" + rows.get(target.start.line).row.offsetTop + "px)";
    }
    const row = rows.get(range.start.line).row;
    if (row.offsetTop < source.scrollTop || row.offsetTop + row.offsetHeight > source.scrollTop + source.clientHeight)
      source.scrollTop = Math.max(0, row.offsetTop - source.clientHeight / 2 + row.offsetHeight / 2);
    get("step-source-location").textContent = "model.rkt · line " + (range.start.line + 1);
  }

  function spanKey(span) { return span.start + ":" + span.end; }

  function revealInside(box, item) {
    if (!item || (box.scrollHeight <= box.clientHeight && box.scrollWidth <= box.clientWidth)) return;
    const rect = item.getBoundingClientRect(), area = box.getBoundingClientRect();
    if (rect.left < area.left || rect.right > area.right)
      box.scrollLeft += rect.left - area.left - Math.max(0, (area.width - rect.width) / 2);
    if (rect.top < area.top || rect.bottom > area.bottom)
      box.scrollTop += rect.top - area.top - Math.max(0, (area.height - rect.height) / 2);
  }

  function roleButton(role, text) {
    const button = document.createElement("button");
    button.type = "button";
    button.className = "step-role";
    button.dataset.role = role;
    button.textContent = text;
    button.setAttribute("aria-controls", "step-before step-proof");
    return button;
  }

  function previewText(text, span) {
    const mark = document.createElement("mark");
    mark.className = "replacement-mark";
    mark.textContent = text.slice(span.start, span.end);
    const box = get("step-after");
    box.replaceChildren(text.slice(0, span.start), mark, text.slice(span.end));
    revealInside(box, mark);
  }

  // The result of one reduction can contain, overlap, or sit inside the
  // following redex. Keep its UTF-16 spans and the clickable redex independent.
  function markedSlice(text, start, end, spans, wrapSpan) {
    const part = document.createDocumentFragment();
    let cursor = start;
    for (const span of spans) {
      const left = Math.max(start, span.start), right = Math.min(end, span.end);
      if (left >= right) continue;
      part.append(text.slice(cursor, left), wrapSpan(text.slice(left, right)));
      cursor = right;
    }
    part.append(text.slice(cursor, end));
    return part;
  }
  function markedTerm(text, redex, wrapRedex, spans, wrapSpan) {
    const slice = (start, end) => markedSlice(text, start, end, spans, wrapSpan);
    const term = document.createDocumentFragment();
    term.append(slice(0, redex.start), wrapRedex(slice(redex.start, redex.end)), slice(redex.end, text.length));
    return term;
  }

  function renderTermHistory() {
    const section = get("step-history");
    const list = get("step-history-terms");
    section.hidden = trace.steps.length === 0;
    section.dataset.capacity = String(Math.min(2, trace.steps.length));
    const previous = trace.steps.slice(Math.max(0, index - 2), index);
    section.classList.toggle("empty", previous.length === 0);
    list.replaceChildren();
    if (!previous.length) {
      const empty = document.createElement("li");
      empty.className = "history-empty";
      empty.textContent = "At the initial term.";
      list.append(empty);
      return;
    }
    for (const [i, edge] of previous.entries()) {
      const state = index - previous.length + i;
      const row = document.createElement("li");
      const label = document.createElement("span");
      label.className = "history-state";
      label.textContent = state === 0 ? "Initial" : "After " + state;
      const term = document.createElement("code");
      term.id = "history-term-" + state;
      const nextTerm = state + 1 === index ? "step-before" : "history-term-" + (state + 1);
      const reduced = document.createElement("button");
      reduced.type = "button";
      reduced.className = "history-redex";
      reduced.id = "history-redex-" + state;
      reduced.dataset.step = state;
      reduced.setAttribute("aria-label", "Revisit reduction " + (state + 1) + ", " + edge.redex);
      reduced.setAttribute("aria-description", "Reduces to " + edge.contractum + " by " + edge.rule + ".");
      reduced.setAttribute("aria-controls", nextTerm + " step-proof");
      reduced.onclick = () => {
        go(state);
        (get("step-proof").querySelector(".redex-node") || get("step-before")).focus();
      };
      const incoming = i > 0 ? [trace.steps[state - 1].contractumSpan] : [];
      term.append(markedTerm(edge.before, edge.redexSpan, part => {
        const mark = document.createElement("mark");
        reduced.append(part);
        mark.append(reduced);
        return mark;
      }, incoming, text => {
        const span = document.createElement("span");
        span.className = "history-contractum";
        span.textContent = text;
        return span;
      }));
      row.append(label, term);
      list.append(row);
      revealInside(term, reduced);
    }
  }

  function describeOrigin(element, previous) {
    element.setAttribute("aria-details", "history-redex-" + (index - 1));
    element.setAttribute("aria-description", "Produced by " + previous.redex + " in reduction " + index + ".");
  }

  function renderCurrentTerm(text, redex, previous) {
    const fragment = document.createDocumentFragment();
    const marks = [];
    if (redex) {
      const element = document.createElement("mark");
      element.className = "redex-mark";
      marks.push({element, ...redex});
    }
    if (previous) {
      const element = document.createElement("span");
      element.className = "current-replacement";
      element.tabIndex = 0;
      element.setAttribute("role", "group");
      element.setAttribute("aria-label", "Last replacement, " + previous.contractum);
      describeOrigin(element, previous);
      marks.push({element, ...previous.contractumSpan});
    }
    // Both ranges denote AST nodes, so they are nested, equal or disjoint.
    // Build each wrapper once; role highlights only change its text children.
    marks.sort((a, b) => a.start - b.start || b.end - a.end);
    const cuts = [...new Set([0, text.length, ...marks.flatMap(m => [m.start, m.end])])].sort((a,b) => a-b);
    currentSlices.length = 0;
    for (let i = 1; i < cuts.length; i++) {
      const start = cuts[i - 1], end = cuts[i];
      let parent = fragment;
      for (const mark of marks) {
        if (start < mark.start || end > mark.end) continue;
        if (!mark.element.parentNode) parent.append(mark.element);
        parent = mark.element;
      }
      const element = document.createElement("span");
      element.textContent = text.slice(start, end);
      parent.append(element);
      currentSlices.push({element, start, end});
    }
    get("step-before").replaceChildren(fragment);
  }

  function paintInteraction(target) {
    const edge = trace.steps[index];
    const role = target?.dataset.role;
    const reverse = index > 0 && Boolean(target?.matches(".current-replacement, .result-node"));
    const sourceState = reverse ? index - 1 : Number(target?.dataset.step);
    const past = trace.steps[sourceState];
    const currentResult = Boolean(past && sourceState + 1 === index);
    const historyTarget = past && !currentResult ? get("history-term-" + (sourceState + 1)) : null;
    const box = get("step-before");
    let spans = [];
    if (role && edge?.roles) spans = edge.roles[role] || [];
    else if (!reverse && target?.dataset.rule) spans = [{start: Number(target.dataset.start), end: Number(target.dataset.end)}];
    for (const {element, start, end} of currentSlices) {
      if (!spans.length && !element.firstElementChild) continue;
      element.replaceChildren(markedSlice(edge ? edge.before : trace.final, start, end, spans, text => {
        const mark = document.createElement("span");
        mark.className = "linked-span";
        mark.dataset.roleMark = role || "tree";
        mark.textContent = text;
        return mark;
      }));
    }
    const replacement = box.querySelector(".current-replacement");
    replacement?.classList.toggle("history-result", currentResult && !reverse);
    replacement?.classList.toggle("tracing-origin", reverse);
    if (currentResult && target !== replacement) revealInside(box, replacement);
    if (spans.length) revealInside(box, box.querySelector(".linked-span"));
    const list = get("step-history-terms");
    for (const part of list.querySelectorAll(".history-contractum"))
      part.classList.toggle("history-result", historyTarget?.contains(part) === true);
    const origin = past && get("history-redex-" + sourceState);
    for (const button of list.querySelectorAll(".history-redex"))
      button.classList.toggle("history-origin", button === origin);
    if (reverse && origin) revealInside(origin.closest("code"), origin);
    if (historyTarget) revealInside(historyTarget, historyTarget.querySelector(".history-result"));
    const cue = get("history-cue");
    cue.classList.toggle("showing-result", Boolean(past && !reverse));
    cue.classList.toggle("showing-origin", reverse);
    cue.textContent = reverse ? "From " + past.redex : past ? "→ " + past.contractum : "Hover for result · Click to revisit";
    const keys = new Set(spans.map(spanKey));
    for (const [key, button] of treeLabels) {
      button.classList.toggle("linked-node", keys.has(key));
      button.classList.toggle("tracing-origin", reverse && button.classList.contains("result-node"));
    }
    for (const button of get("step-view").querySelectorAll(".step-role"))
      button.classList.toggle("linked-role", Boolean(role && button.dataset.role === role));
  }
  function clearInteraction() {
    hovered = focused = null;
  }
  const interactive = target => target?.closest?.(".step-role, .formation-label, .history-redex, .current-replacement") || null;
  const content = get("step-content");
  // A jump can put a different button under a stationary pointer. Only a
  // pointer movement should start a new preview over the newly focused tree.
  content.addEventListener("pointermove", e => {
    const next = interactive(e.target);
    if (next !== hovered && trace) { hovered = next; paintInteraction(hovered || focused); }
  });
  content.addEventListener("pointerout", e => {
    if (hovered && !hovered.contains(e.relatedTarget) && trace) {
      hovered = null;
      paintInteraction(focused);
    }
  });
  content.addEventListener("focusin", e => {
    focused = interactive(e.target);
    hovered = null;
    if (trace) paintInteraction(focused);
  });
  content.addEventListener("focusout", e => {
    if (focused && trace) {
      focused = interactive(e.relatedTarget);
      paintInteraction(hovered || focused);
    }
  });

  function formationTree(root, text, redex, replacement) {
    const box = get("step-proof");
    treeLabels.clear();
    if (!root) { box.textContent = "Formation tree unavailable for this state."; get("step-proof-key").replaceChildren(); return; }
    function branch(node) {
      const el = document.createElement("div");
      el.className = "formation-node";
      const children = document.createElement("div");
      children.className = "formation-premises";
      for (const child of node.premises) children.append(branch(child));
      const rule = document.createElement("span");
      rule.className = "formation-rule";
      rule.textContent = node.rule;
      const label = document.createElement("button");
      label.type = "button";
      label.className = "formation-label";
      label.dataset.rule = node.rule;
      label.dataset.start = node.span.start;
      label.dataset.end = node.span.end;
      label.textContent = text.slice(node.span.start, node.span.end);
      const key = spanKey(node.span);
      treeLabels.set(key, label);
      const next = redex && key === spanKey(redex);
      const last = replacement && key === spanKey(replacement);
      label.classList.toggle("redex-node", Boolean(next));
      label.classList.toggle("result-node", Boolean(last));
      label.title = node.rule + " · " + label.textContent +
        (next ? " · next redex" : "") + (last ? " · last replacement" : "");
      label.setAttribute("aria-label", label.title);
      if (last) describeOrigin(label, trace.steps[index - 1]);
      el.append(children, rule, label);
      return el;
    }
    box.replaceChildren(branch(root));
    const key = get("step-proof-key");
    key.replaceChildren();
    for (const [span, text, kind] of [[redex, "Next redex", "redex-key"], [replacement, "Last replacement", "result-key"]]) {
      if (!span || !treeLabels.has(spanKey(span))) continue;
      const item = document.createElement("span");
      item.className = kind;
      item.textContent = text;
      key.append(item);
    }
    // Keep the active subtree in its own viewport without scrolling the whole panel.
    const activeLabel = redex && treeLabels.get(spanKey(redex));
    revealInside(box, activeLabel);
  }

  function substitution(edge) {
    function math(role) {
      const {start, end} = edge.roles[role][0];
      const span = document.createElement("span");
      span.className = "role-term";
      const term = edge.before.slice(start, end);
      const chars = Array.from(term);
      span.textContent = chars.length <= 42 ? term : chars.slice(0, 41).join("") + "…";
      return span;
    }
    if (!edge.roles) {
      get("step-substitution").textContent = "Substitution details are unavailable in this trace.";
      return;
    }
    const n = edge.roles.occurrence.length;
    const sentence = get("step-substitution");
    sentence.replaceChildren("The ", roleButton("parameter", "parameter"), " ", math("parameter"));
    if (n === 0) sentence.append(" has no ", roleButton("occurrence", "occurrences"),
      " in its body that refer to it. The ", roleButton("argument", "argument"), " ", math("argument"), " is unused.");
    else sentence.append(" has " + n + " bound ", roleButton("occurrence", n === 1 ? "occurrence" : "occurrences"),
      " in its body. Substitute the ", roleButton("argument", "argument"), " ", math("argument"),
      n === 1 ? " there." : " at each one.");
  }

  function sourceStop(reset) {
    const edge = trace.steps[index];
    const terminal = !edge;
    const walk = explaining && !terminal;
    const which = terminal ? 0 : walk ? stop : edge.stops.findIndex(s => s.kind === "reduction" || s.label === "βv reduction");
    get("step-source-section").hidden = !walk && !terminal;
    get("step-source-walk").hidden = !walk;
    if (which < 0) return;
    const location = terminal ? trace.terminalStop : edge.stops[which];
    if (walk) {
      get("step-stop-position").textContent = "Source stop " + (stop + 1) + " of " + edge.stops.length;
      get("step-stop-next").disabled = stop === edge.stops.length - 1;
      get("step-stop-back").disabled = stop === 0;
      get("step-title").textContent = location.label;
      const parts = location.explanationParts || [location.explanation];
      get("step-explanation").replaceChildren(...parts.map(p => typeof p === "string" ? p : roleButton(p.role, p.text)));
    }
    if (walk || terminal) paintSource(location, reset);
    send("stepLocation", {index, stop: which, reset});
  }

  function render(stateChanged = true) {
    clearInteraction();
    const edge = trace.steps[index];
    const terminal = !edge;
    const showExplanation = explaining && !terminal;
    const outcome = outcomeNames[trace.status] || trace.status;
    const text = terminal ? trace.final : edge.before;
    get("step-status").hidden = true;
    get("step-content").hidden = false;
    get("step-position").textContent = index + " of " + trace.steps.length +
      (trace.steps.length === 1 ? " reduction" : " reductions");
    get("step-reset").disabled = index === 0 && !explaining;
    get("step-back").disabled = index === 0;
    get("step-next").disabled = terminal;
    get("step-jump").value = String(index);
    get("step-before-label").textContent = terminal ? outcome : "Current term";
    get("step-explain").disabled = terminal;
    get("step-explain").setAttribute("aria-expanded", String(showExplanation));
    get("step-explanation-panel").hidden = get("step-after-box").hidden = !showExplanation;
    get("step-reason").hidden = !terminal;
    get("step-reason").textContent = terminal ? trace.reason : "";
    if (showExplanation) {
      get("step-after-label").textContent = "Preview after " + edge.rule;
      previewText(edge.after, edge.contractumSpan);
      substitution(edge);
    }
    if (stateChanged) {
      renderCurrentTerm(text, edge?.redexSpan, trace.steps[index - 1]);
      renderTermHistory();
      formationTree(terminal ? trace.finalProof : edge.proof, text, edge?.redexSpan, trace.steps[index - 1]?.contractumSpan);
    }
    paintInteraction(null);
    if (stateChanged) {
      const box = get("step-before");
      box.scrollTop = 0;
      revealInside(box, box.querySelector(".redex-mark"));
    }
    sourceStop(true);
  }

  function go(next) {
    if (!trace || next < 0 || next > trace.steps.length) return;
    index = next;
    stop = 0;
    render();
  }
  get("step-next").onclick = () => go(index + 1);
  get("step-back").onclick = () => go(index - 1);
  get("step-reset").onclick = () => {
    explaining = false;
    go(0);
  };
  get("step-jump").onchange = event => go(Number(event.target.value));
  get("step-explain").onclick = () => {
    explaining = !explaining;
    stop = 0;
    render(false);
  };
  function goStop(next) {
    if (next < 0 || next >= trace.steps[index].stops.length) return;
    stop = next;
    clearInteraction();
    paintInteraction(null);
    sourceStop(false);
  }
  get("step-stop-next").onclick = () => goStop(stop + 1);
  get("step-stop-back").onclick = () => goStop(stop - 1);

  function install(data) {
    trace = data.trace;
    const jump = get("step-jump");
    jump.replaceChildren();
    for (let i = 0; i < trace.steps.length; i++) {
      const label = i === 0 ? "Initial term" : "After " + i + (i === 1 ? " reduction" : " reductions");
      jump.add(new Option(label, String(i)));
    }
    jump.add(new Option(outcomeNames[trace.status], String(trace.steps.length)));
    get("step-jump-label").hidden = trace.steps.length < 2;
    // Size the two viewports for the whole trace. Browsers rewrap these hidden
    // measuring spans when the editor split or the user's font size changes.
    const terms = [...trace.steps.map(edge => edge.before), trace.final];
    get("step-term-measure").replaceChildren(...terms.map(term => {
      const span = document.createElement("span");
      span.textContent = term;
      return span;
    }));
    function depth(node) {
      return node ? 1 + Math.max(0, ...node.premises.map(depth)) : 0;
    }
    const maxDepth = Math.max(1, depth(trace.finalProof), ...trace.steps.map(edge => depth(edge.proof)));
    get("step-proof").style.setProperty("--formation-depth", String(maxDepth));
    buildListing(data.sources["model.rkt"]);
    index = stop = 0;
    explaining = false;
    if (active) render();
  }
  function invalidate() {
    trace = revision = undefined;
    explaining = false;
    clearInteraction();
    treeLabels.clear();
    currentSlices.length = 0;
    get("step-proof-key").replaceChildren();
    history = [];
    loading = false;
    notice("Loading Redex reductions…");
  }
  return {
    invalidate,
    onProof(next) {
      if (revision === next) return;
      invalidate();
      revision = next;
      request();
    },
    onMessage(data) {
      if (!active || !revision || data.revision !== revision) return;
      if (data.type === "steps") {
        loading = false;
        if (!trace) install(data);
        else if (active) render(false);
      }
      else if (data.type === "stepsError") { loading = false; notice(data.message); }
    }
  };
}
