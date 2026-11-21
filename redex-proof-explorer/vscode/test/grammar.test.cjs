"use strict";

const assert = require("node:assert/strict");
const test = require("node:test");
const {readFileSync} = require("node:fs");
const path = require("node:path");
const {chromium} = require("playwright-core");

async function grammarWebview(t) {
  const media = path.join(__dirname, "../media");
  const html = readFileSync(path.join(media, "grammar.html"), "utf8")
    .replaceAll("{{nonce}}", "test").replace("{{source}}", "'self'")
    .replace("{{style}}", "grammar.css").replace("{{script}}", "grammar.js")
    .replace("{{mathStyle}}", "math.css").replace("{{mathScript}}", "math.js");
  const browser = await chromium.launch({headless: true});
  t.after(() => browser.close());
  const page = await browser.newPage({viewport: {width: 355, height: 560}});
  await page.route("http://panel.test/**", route => {
    const filename = new URL(route.request().url()).pathname.slice(1);
    if (!filename) return route.fulfill({contentType: "text/html", body: html});
    if (["grammar.css", "grammar.js", "math.css", "math.js"].includes(filename)) return route.fulfill({path: path.join(media, filename)});
    return route.abort();
  });
  await page.addInitScript(() => {
    let draft;
    window.messages = [];
    window.acquireVsCodeApi = () => ({
      postMessage: msg => window.messages.push(msg), getState: () => draft, setState: value => { draft = value; }
    });
  });
  await page.goto("http://panel.test/");
  const deliver = data => page.evaluate(value => window.dispatchEvent(new MessageEvent("message", {data: value})), data);
  const last = () => page.evaluate(() => window.messages.at(-1));
  const term = page.getByRole("textbox", {name: "Term", exact: true});
  const derive = page.getByRole("button", {name: "Build tree"});
  return {page, deliver, last, term, derive};
}

test("grammar inputs produce a source-linked formation tree and discard outdated results", async t => {
  const {page, deliver, last, term, derive} = await grammarWebview(t);
  assert.deepEqual(await last(), {type: "ready"});
  const catalog = {
    type: "catalog", file: "4-9.rkt", fileUri: "file:///tutorials/4-9.rkt", sourceId: "v1",
    languages: [
      {name: "Foreign", nonterminals: ["nt"], supported: false, reason: "Unsupported pattern in Foreign."},
      {name: "Lambda", nonterminals: ["e", "x"], productions: {e: ["x", "(e e)"], x: ["variable-not-otherwise-mentioned"]}}
    ]
  };
  await deliver(catalog);
  assert.equal(await page.locator("#language").inputValue(), "Lambda");
  assert.equal(await page.locator("#bnf").textContent(), "e ::= x | (e e)");
  await page.locator("#nonterminal").selectOption("x");
  assert.equal(await page.locator("#bnf").textContent(), "x ::= variable-not-otherwise-mentioned");
  await page.locator("#nonterminal").selectOption("e");
  assert.ok(await derive.isDisabled());
  await term.fill("(a a)");
  await page.getByRole("button", {name: "Create Stepper…"}).click();
  assert.deepEqual(await last(), {type: "createStepper", sourceId: "v1", nonterminal: "e", language: "Lambda", term: "(a a)"});
  await term.press("Control+Enter");
  const query = await last();
  assert.deepEqual(query, {type: "derive", sourceId: "v1", requestId: 1, nonterminal: "e", language: "Lambda", term: "(a a)"});
  assert.ok(await derive.isDisabled());
  const range = line => ({start: {line, character: 5}, end: {line, character: 11}});
  const variable = {nonterminal: "x", production: "variable-not-otherwise-mentioned", term: "a", range: range(9), children: []};
  const alias = {nonterminal: "e", production: "x", term: "a", range: range(5), children: [variable]};
  const result = {type: "result", requestId: query.requestId, sourceId: "v1", revision: "proof",
    matched: true, message: "Showing one formation tree.", tree: {
      nonterminal: "e", production: "(e e)", term: "(a a)", range: range(7), children: [alias, alias]
    }};
  await deliver(result);
  assert.equal(await page.locator("#count").textContent(), "3 alternatives used");
  assert.equal(await page.locator("#tree button").count(), 5);
  assert.equal(await page.locator("#notice").textContent(), result.message);
  assert.ok(await page.locator("#math-tree").isVisible());
  assert.equal(await page.locator("#math-tree .math-bar").count(), 5);
  await page.locator('#math-tree [data-node="0.1.0"]').first().click();
  assert.deepEqual(await last(), {type: "select", sourceId: "v1", revision: "proof", id: "0.1.0"});
  await page.getByRole("button", {name: "Outline", exact: true}).click();
  const node = page.locator('#tree [data-node="0.1.0"]');
  await node.focus();
  await node.press("Enter");
  assert.deepEqual(await last(), {type: "select", sourceId: "v1", revision: "proof", id: "0.1.0"});
  assert.equal(await node.getAttribute("aria-pressed"), "true");
  assert.equal(await node.locator(".location").textContent(), "L10");
  assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth));

  await term.fill("42");
  assert.deepEqual(await last(), {type: "clear", sourceId: "v1"});
  assert.equal(await page.locator("#formation").isVisible(), false);
  await deliver(result);
  assert.equal(await page.locator("#tree button").count(), 0);
  await derive.click();
  await deliver({type: "result", requestId: 2, sourceId: "v1", matched: false, message: "42 does not belong to e."});
  assert.equal(await term.inputValue(), "42");
  assert.ok(await derive.isEnabled());
  assert.equal(await page.locator("#notice").textContent(), "42 does not belong to e.");
  await page.locator("#language").selectOption("Foreign");
  assert.ok(await derive.isDisabled());
  assert.equal(await page.locator("#notice").textContent(), catalog.languages[0].reason);
  assert.equal(await page.locator("#bnf").isVisible(), false);

  await page.locator("#language").selectOption("Lambda");
  await deliver({type: "stale", message: "Save the file and reopen its grammar."});
  assert.ok(await derive.isDisabled());
  await deliver({...catalog, sourceId: "v2"});
  assert.equal(await term.inputValue(), "42");
  await deliver({type: "stale", sourceId: "v1", message: "Earlier source version."});
  assert.ok(await derive.isEnabled());
  await deliver({...catalog, fileUri: "file:///other/4-9.rkt", sourceId: "another"});
  assert.equal(await term.inputValue(), "");
  await deliver({...catalog, sourceId: "from-stepper", prefill: {term: "(a a)"}});
  assert.equal(await term.inputValue(), "(a a)");
  assert.ok(await derive.isEnabled());
  assert.match(await page.locator("#notice").textContent(), /nonterminal/);

  const withDomain = {...catalog, sourceId: "known-domain", prefill: {language: "Lambda", nonterminal: "x", term: "a"}};
  await deliver(withDomain);
  assert.equal(await page.locator("#nonterminal").inputValue(), "x");
  const built = await last();
  assert.deepEqual(built, {type: "derive", sourceId: "known-domain", language: "Lambda", nonterminal: "x", term: "a", requestId: built.requestId});
  const countBefore = await page.evaluate(() => window.messages.length);
  await deliver(withDomain);
  assert.equal(await page.evaluate(() => window.messages.length), countBefore); // Restoring a panel does not submit twice.
  await deliver({...catalog, sourceId: "missing-domain", prefill: {language: "Lambda", nonterminal: "missing", term: "a"}});
  assert.match(await page.locator("#notice").textContent(), /nonterminal/);
  assert.equal(await page.evaluate(() => window.messages.length), countBefore);
  const other = {...catalog, fileUri: "file:///cursor.rkt", sourceId: "cursor-source"};
  await deliver(other);
  const cursor = {type: "cursor", sourceId: other.sourceId, cursorId: "rhs",
    value: {rule: "rewrite", example: "example", language: "Lambda", nonterminal: "e", before: "(a a)", after: "a", side: "after"}};
  await deliver(cursor);
  let request = await last();
  assert.equal(request.type, "derive");
  assert.equal(request.term, "a");
  assert.equal(await page.locator("#cursor-title").textContent(), "Rule at cursor · rewrite");
  assert.equal(await page.locator("#cursor-source").textContent(), "From example");
  assert.equal(await page.locator("#cursor-after").getAttribute("aria-pressed"), "true");
  await term.focus();
  await deliver({...result, sourceId: other.sourceId, requestId: request.requestId});
  assert.ok(await term.evaluate(node => node === document.activeElement), "automatic builds preserve input focus");

  const countAuto = await page.evaluate(() => window.messages.length);
  await deliver(other);
  await deliver(cursor);
  assert.equal(await page.evaluate(() => window.messages.length), countAuto, "webview restoration does not derive the same term twice");
  await page.getByRole("button", {name: "Before step"}).click();
  request = await last();
  assert.equal(request.type, "derive");
  assert.equal(request.term, "(a a)");
  assert.equal(await page.locator("#cursor-before").getAttribute("aria-pressed"), "true");

  await term.fill("my draft");
  const lhs = {...cursor, cursorId: "lhs", value: {...cursor.value, side: "before"}};
  await deliver(lhs);
  assert.equal(await term.inputValue(), "my draft");
  assert.ok(await page.getByRole("button", {name: "Use cursor term"}).isVisible());
  await deliver({...cursor, cursorId: "uncaptured", value: {rule: "missing", message: "No example fired this rule.", canBuild: true}});
  assert.equal(await term.inputValue(), "my draft");
  assert.match(await page.locator("#cursor-message").textContent(), /No example/);
  await page.getByRole("button", {name: "Build rule example"}).click();
  assert.deepEqual(await last(), {type: "buildCursor", sourceId: other.sourceId, cursorId: "uncaptured"});

  await deliver(lhs);
  await page.getByRole("button", {name: "Use cursor term"}).click();
  assert.equal(await term.inputValue(), "(a a)");
  await deliver({...cursor, cursorId: "exit", value: null});
  assert.ok(await page.locator("#cursor").isHidden());
  assert.equal(await term.inputValue(), "");
  assert.equal(await page.locator("#tree button").count(), 0);
  await deliver({...cursor, cursorId: "literal", value: {term: "atom", language: "Lambda", nonterminal: "x"}});
  assert.equal((await last()).term, "atom");
  assert.equal((await last()).nonterminal, "x");

  await deliver({...other, sourceId: "stepper-source", prefill: {term: "stepper-choice", language: "Lambda", nonterminal: "e"}});
  await deliver({...cursor, sourceId: "stepper-source"});
  assert.equal(await term.inputValue(), "stepper-choice");
  assert.ok(await page.getByRole("button", {name: "Use cursor term"}).isVisible());

});

test("a BNF cursor shows the formation schema and builds a checked example without overwriting typed input", async t => {
  const {page, deliver, last, term, derive} = await grammarWebview(t);
  const range = {start: {line: 19, character: 9}, end: {line: 19, character: 14}};
  const alternative = {nonterminal: "C", production: "(C e)", range, premises: ["C", "e"],
    patternMath: {kind: "list", text: "(C e)", items: ["C", "e"].map(text => ({kind: "symbol", text}))},
    example: "(hole x)"};
  const sourceId = "bnf";
  const catalog = {type: "catalog", file: "4-9.rkt", sourceId, languages: [{name: "Lambda", nonterminals: ["e", "x", "C"],
    productions: {C: ["hole", "(C e)", "(e C)"]}, terminals: ["lambda"], alternatives: [alternative]}]};
  const cursor = {type: "cursor", sourceId, cursorId: "left-context", value: {...alternative,
    kind: "production", language: "Lambda", term: alternative.example}};
  await deliver(catalog);
  assert.match(await page.locator("#notice").textContent(), /BNF alternative/);
  await page.locator("#nonterminal").selectOption("x"); // An empty input in manual mode can follow the caret.
  await deliver(cursor);
  assert.equal(await page.locator("#nonterminal").inputValue(), "C");
  assert.equal(await term.inputValue(), "(hole x)");
  assert.equal(await page.locator("#cursor-source").textContent(), "C ::= (C e)");
  assert.ok(await page.locator("#rule-reduction").isHidden());
  const proof = page.locator("#production-rule");
  assert.deepEqual(await proof.locator(".math-premises math").allTextContents(), ["t1∈C", "t2∈e"]);
  assert.equal(await proof.locator(".math-conclusion math").textContent(), "(t1t2)∈C");
  assert.ok(await page.locator("#example-origin").isVisible());
  const request = await last();
  assert.deepEqual(request, {type: "derive", sourceId, cursorId: "left-context", requestId: 1,
    language: "Lambda", nonterminal: "C", term: "(hole x)"});
  await proof.getByRole("button", {name: "Show C ::= (C e) on line 20", exact: true}).press("Enter");
  assert.deepEqual(await last(), {type: "selectProduction", cursorId: "left-context", sourceId});
  const key = page.getByRole("button", {name: "Metavariable", exact: true});
  await proof.locator(".kind-metavariable").first().press("Space");
  assert.equal(await key.getAttribute("aria-description"), "Selected symbol type");
  await key.click();
  assert.equal(await proof.locator(".kind-metavariable.legend-match").count(), 4);
  assert.equal(await proof.locator(".kind-variable").count(), 0);
  assert.equal(await page.getByRole("link", {name: "Metavariable on Wikipedia"}).getAttribute("href"),
    "https://en.wikipedia.org/wiki/Metavariable");
  await term.fill("my draft");
  await deliver({...cursor, cursorId: "moved"});
  assert.equal(await term.inputValue(), "my draft");
  assert.ok(await page.locator("#example-origin").isHidden());
  await derive.click();
  assert.equal((await last()).cursorId, undefined, "typed terms use the ordinary grammar matcher");
  await page.getByRole("button", {name: "Use example (hole x)"}).click();
  assert.equal((await last()).cursorId, "moved");
  await deliver({...cursor, cursorId: "exit", value: null});
  assert.ok(await proof.isHidden());
  assert.ok(await page.locator("#formation").isHidden());
  await deliver({type: "result", sourceId, requestId: 1, matched: true, tree: {}});
  assert.ok(await page.locator("#formation").isHidden());
  const atom = {kind: "symbol", text: "variable-not-otherwise-mentioned"};
  await deliver({...cursor, cursorId: "atom", value: {...cursor.value, atCursor: false, nonterminal: "x",
    production: atom.text, patternMath: atom, term: undefined, example: undefined}});
  assert.equal(await page.locator("#cursor-title").textContent(), "Example production");
  assert.equal(await proof.locator("math").count(), 0);
  await proof.getByRole("button", {name: /Show production/}).click();
  assert.equal((await last()).cursorId, "atom");
  assert.ok(await derive.isDisabled());
  assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth));
});

test("occurrence hover follows structural branches and preserves the editable term", async t => {
  const {page, deliver, last, term, derive} = await grammarWebview(t);
  const sourceId = "4-9", cursorId = "application", revision = "model-1", language = "Lambda", nonterminal = "e";
  // The two occurrences have the same source name and match equal concrete
  // terms. A text search would highlight the wrong sibling.
  const range = {start: {line: 7, character: 9}, end: {line: 7, character: 14}};
  const occurrences = [0, 1].map(i => ({
    nonterminal, patternPath: [i], range: {start: {line: 7, character: 10 + 2 * i}, end: {line: 7, character: 11 + 2 * i}},
    startOffset: 1 + 2 * i, endOffset: 2 + 2 * i
  }));
  const atom = text => ({kind: "symbol", text});
  const list = (text, ...items) => ({kind: "list", text, items});
  const alternative = {nonterminal, range, occurrences, production: "(e e)", example: "(x x)", premises: ["e", "e"],
    patternMath: list("(e e)", atom("e"), atom("e"))};
  const cursor = {type: "cursor", sourceId, cursorId, value: {...alternative, kind: "production", language, term: "(x x)"}};
  await deliver({type: "catalog", sourceId, file: "4-9.rkt", languages: [{name: language, nonterminals: ["e", "x"],
    alternatives: [alternative], terminals: [], productions: {e: ["(e e)"]}}]});
  await deliver(cursor);
  const request = await last();
  const child = i => ({term: "x", nonterminal, production: "x", range, math: atom("x"),
    patternPath: [i], termPath: [i], termStart: 1 + 2 * i, termEnd: 2 + 2 * i,
    children: [{term: "x", nonterminal: "x", production: "variable", range,
      math: atom("x"), patternPath: [], termPath: [], children: []}]});
  const tree = {id: "0", nonterminal, term: "(x x)", production: "(e e)", range,
    math: list("(x x)", atom("x"), atom("x")), children: [child(0), child(1)]};
  const result = {type: "result", sourceId, cursorId, revision, language, nonterminal, term: tree.term,
    requestId: request.requestId, matched: true, tree};
  await deliver(result);
  const raw = page.locator("#cursor-source [data-occurrence]");
  const bnf = page.locator("#bnf [data-occurrence]");
  const parts = page.locator("#term-mirror [data-occurrence]");
  const mathBranches = page.locator("#math-tree .math-proof[data-occurrence]");
  const outlineBranches = page.locator("#tree li[data-occurrence]");
  const matched = node => node.evaluate(el => el.classList.contains("occurrence-match"));
  async function check(i) {
    for (const group of [raw, bnf, parts, mathBranches, outlineBranches]) {
      assert.equal(await matched(group.nth(i)), true);
      assert.equal(await matched(group.nth(1-i)), false);
    }
    assert.ok(await page.locator('#production-rule [data-occurrence="' + i + '"].occurrence-match').count() >= 2);
  }
  assert.deepEqual(await parts.allTextContents(), ["x", "x"]);
  await raw.nth(1).hover();
  await check(1);
  assert.deepEqual(await last(), {type:"hoverOccurrence", sourceId, cursorId, revision, occurrence:1});
  await bnf.nth(0).hover();
  await check(0);
  await mathBranches.nth(1).locator(".math-bar").last().hover();
  await check(1);
  await page.locator("header").hover();
  assert.equal(await page.locator(".occurrence-match").count(), 0);
  await raw.nth(0).focus();
  await check(0);
  const messageCount = () => page.evaluate(() => window.messages.length);
  const beforeExternal = await messageCount();
  await deliver({type: "hoverOccurrence", sourceId, cursorId, revision, occurrence: 1});
  await check(1);
  await deliver({type: "hoverOccurrence", sourceId, cursorId: "old", revision, occurrence: 0});
  await check(1);
  assert.equal(await messageCount(), beforeExternal, "editor hovers are painted without echoing");
  await page.getByRole("button", {name: "Outline", exact: true}).click();
  await outlineBranches.nth(0).locator("button").last().hover();
  await check(0);
  await deliver({type: "hoverOccurrence", sourceId, cursorId, revision, occurrence: null});
  await check(0); // A delayed editor clear must not clear panel hover.
  await term.scrollIntoViewIfNeeded();
  const point = await parts.nth(1).boundingBox();
  await page.mouse.move(point.x + point.width/2, point.y + point.height/2);
  await check(1);
  await term.fill("(x  x)");
  assert.equal(await page.locator(".occurrence-match").count(), 0);
  assert.equal(await raw.count(), 0);
  await derive.click();
  const manual = await last();
  await deliver({...result, cursorId: undefined, requestId: manual.requestId, revision: "manual", term: "(x  x)",
    tree: {...tree, children: [child(0), {...child(1), termStart: 4, termEnd: 5}]}});
  await raw.nth(0).hover();
  await check(0);
  assert.equal(await page.locator("#term-mirror").textContent(), "(x  x)");
  await deliver({...cursor, cursorId: "another", value: {...cursor.value, range: occurrences[0].range}});
  assert.ok(await page.locator("#term-mirror").isHidden());
  assert.equal(await raw.count(), 0);
  await deliver({...cursor, cursorId: "returned"});
  await bnf.nth(1).hover();
  await check(1);
  await deliver({type: "stale", sourceId});
  assert.ok(await page.locator("#term-mirror").isHidden());
  assert.equal(await page.locator(".occurrence-match").count(), 0);
});
