"use strict";

// Both webviews use the datum read by Racket, including its original printed form for assistive technology.
const ReflexMath = (() => {
  function element(tag, text, kind) {
    const node = document.createElementNS("http://www.w3.org/1998/Math/MathML", tag);
    if (text !== undefined) node.textContent = text;
    if (kind) node.classList.add("kind-" + kind);
    return node;
  }

  function expression(value, {token = element, child, terminals} = {}) {
    if (typeof value === "string") return token("mtext", value);
    if (value.kind !== "list") {
      const raw = value.text;
      if (value.kind === "literal") {
        if (raw === "#t" || raw === "#f") {
          const boolean = token("mo", raw === "#t" ? "⊤" : "⊥", "literal");
          if (!boolean.hasAttribute("title")) boolean.setAttribute("title", raw);
          return boolean;
        }
        if (raw === "hole") return token("mo", "□", "constructor");
        const tag = /^[+-]?(?:\d|\.\d)/.test(raw) ? "mn" : "mtext";
        return token(tag, raw, "literal");
      }
      if (raw === "hole") return token("mo", "□", "constructor");
      const kind = terminals?.has(raw) ? "constructor" : (terminals ? "variable" : undefined);
      return token("mi", raw, kind);
    }
    const row = element("mrow");
    const renderChild = child || (item => expression(item, {terminals}));
    const items = value.items;
    const op = items[0]?.text;
    row.append(token("mo", "("));
    if (items.length === 3 && terminals?.has(op) && ["+", "-", "*", "/"].includes(op)) {
      if (op === "/") {
        const fraction = element("mfrac");
        fraction.append(renderChild(items[1], 1), renderChild(items[2], 2));
        row.append(fraction);
      } else {
        row.append(renderChild(items[1], 1), token("mo", op === "*" ? "×" : op, "constructor"), renderChild(items[2], 2));
      }
    } else {
      items.forEach((item, index) => {
        if (index) {
          const space = element("mspace");
          space.setAttribute("width", ".3em");
          row.append(space);
        }
        row.append(renderChild(item, index));
      });
    }
    row.append(token("mo", ")"));
    return row;
  }

  function reduction(before, after, terminals) {
    const raw = datum => typeof datum === "string" ? datum : datum.text;
    if (Array.isArray(terminals)) terminals = new Set(terminals);
    const formula = element("math");
    formula.setAttribute("aria-label", raw(before) + " reduces to " + raw(after));
    const arrow = element("mo", "→", "judgment");
    arrow.setAttribute("title", "One reduction step");
    formula.append(expression(before, {terminals}), arrow, expression(after, {terminals}));
    return formula;
  }

  function ruleBar(name, onSelect) {
    const bar = document.createElement("button");
    bar.type = "button";
    bar.className = "reduction-bar kind-inference";
    const label = document.createElement("span");
    label.className = "kind-rule";
    label.textContent = name;
    bar.append(label);
    if (onSelect) {
      bar.title = "Show the " + name + " rule in the editor";
      bar.setAttribute("aria-label", "Show " + name + " rule in source");
      bar.addEventListener("click", onSelect);
    } else {
      bar.disabled = true;
      bar.setAttribute("aria-label", "Reduction by " + name);
    }
    return bar;
  }

  return {element, expression, reduction, ruleBar};
})();
