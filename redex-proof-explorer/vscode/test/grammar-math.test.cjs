"use strict";

const {test} = require("node:test");
const assert = require("node:assert/strict");
const {readFile, mkdtemp, writeFile, rm} = require("node:fs/promises");
const os = require("node:os");
const path = require("node:path");
const {execFile} = require("node:child_process");
const {promisify} = require("node:util");
const {chromium} = require("playwright-core");

test("Tiny formation and concrete reduction math link to their respective grammar and rule sources", async t => {
  const extension = process.env.REFLEX_INSTALL || path.resolve(__dirname, "..");
  const directory = await mkdtemp(path.join(os.tmpdir(), "reflex-math-"));
  t.after(() => rm(directory, {recursive: true, force: true}));
  const model = path.join(directory, "redex-if.rkt");
  await writeFile(model, "#lang racket\n(require redex/reduction-semantics)\n" +
    "(define-language Tiny [n number] [v n #t #f] [e v (integer? e) (+ e e) (/ e e) (if e e e)] [E hole (if E e e)])\n" +
    "(define step (reduction-relation Tiny #:domain e (--> (in-hole E (integer? v)) (in-hole E ,(integer? (term v))) \"test integer\")))\n" +
    "(define example (term (if (integer? 7) (+ 7 1) (/ 1 0))))\n");
  const engine = path.join(extension, "racket/grammar.rkt");
  const {stdout} = await promisify(execFile)("racket", [engine, "list", model]);
  const catalog = JSON.parse(stdout);
  const {line, character} = catalog.rules[0].range.start;
  const witnessEngine = path.join(extension, "racket/stepper-call.rkt");
  const witness = JSON.parse((await promisify(execFile)("racket",
    [witnessEngine, "witness", model, String(line), String(character)])).stdout);
  assert.equal(witness.found, true);
  const result = await new Promise((resolve, reject) => {
    const child = execFile("racket", [engine, "derive", model, "Tiny", "e"], (error, out) =>
      error ? reject(error) : resolve(JSON.parse(out)));
    child.stdin.end("(if #t (+ 7 1) (/ 1 0))");
  });
  const media = path.join(extension, "media");
  const html = (await readFile(path.join(media, "grammar.html"), "utf8"))
    .replaceAll("{{nonce}}", "test").replace("{{source}}", "'self'")
    .replace("{{style}}", "grammar.css").replace("{{script}}", "grammar.js")
    .replace("{{mathStyle}}", "math.css").replace("{{mathScript}}", "math.js");
  const browser = await chromium.launch({headless: true});
  t.after(() => browser.close());
  const page = await browser.newPage({viewport: {width: 355, height: 650}});
  await page.route("http://math.test/**", route => {
    const name = new URL(route.request().url()).pathname.slice(1);
    return name ? route.fulfill({path: path.join(media, name)}) : route.fulfill({contentType: "text/html", body: html});
  });
  await page.addInitScript(() => {
    let state;
    window.messages = [];
    window.acquireVsCodeApi = () => ({getState: () => state, setState: s => {state = s;},
      postMessage: m => window.messages.push(m)});
  });
  await page.goto("http://math.test/");
  const deliver = data => page.evaluate(data => window.dispatchEvent(new MessageEvent("message", {data})), data);
  await deliver({type: "catalog", ...catalog, file: "redex-if.rkt", sourceId: "tiny"});
  await page.locator("#nonterminal").selectOption("e");
  await page.locator("#term").fill("(if #t (+ 7 1) (/ 1 0))");
  await page.locator("#derive").click();
  const request = await page.evaluate(() => window.messages.at(-1));
  const indexed = new Map();
  function index(node, id = "0") {
    indexed.set(id, node);
    return {...node, id, children: node.children.map((child, i) => index(child, id + "." + i))};
  }
  await deliver({...result, tree: index(result.tree), type: "result", sourceId: "tiny", revision: "r1",
    requestId: request.requestId});
  const math = page.locator("#math-tree");
  await math.waitFor();
  assert.equal(await math.locator(".math-bar").count(), indexed.size);
  assert.ok(await math.locator("mfrac").count() >= 1);
  assert.ok((await math.innerText()).includes("⊤"));
  const roleColors = node => ["constructor", "literal", "judgment"].map(role =>
    getComputedStyle(node.querySelector(".kind-" + role)).color);
  for (const colorScheme of ["light", "dark"]) {
    await page.emulateMedia({colorScheme});
    const colors = await math.evaluate(roleColors);
    assert.equal(new Set(colors).size, 3);
    assert.deepEqual(await page.locator("#math-legend").evaluate(roleColors), colors);
  }
  const plus = math.locator('mo').filter({hasText: /^\+$/}).first();
  await plus.click();
  let selected = await page.evaluate(() => window.messages.at(-1));
  assert.equal(indexed.get(selected.id).production, "(+ e e)");
  const seven = math.locator("mn").filter({hasText: /^7$/}).last();
  await seven.click();
  selected = await page.evaluate(() => window.messages.at(-1));
  assert.equal(indexed.get(selected.id).production, "number");
  assert.equal(selected.revision, "r1");
  assert.equal(await seven.getAttribute("class"), "kind-literal");
  assert.equal(await plus.getAttribute("class"), "kind-constructor");
  assert.ok(await math.locator("mo.kind-judgment").count() > 0);
  const key = page.getByRole("region", {name: "Symbol key"});
  const literalKey = key.getByRole("button", {name: "Literal", exact: true});
  assert.equal(await literalKey.getAttribute("aria-description"), "Selected symbol type");
  const links = await key.getByRole("link").evaluateAll(items => items.map(a => a.href));
  assert.equal(links.length, await key.getByRole("button").count());
  assert.ok(links.every(url => url.startsWith("https://en.wikipedia.org/wiki/")));
  const value = {...witness, language: "Tiny", nonterminal: "e", side: "after"};
  const showRule = (id, value) => deliver({type: "cursor", sourceId: "tiny", cursorId: id, value});
  await showRule("test-integer", value);
  const proof = page.locator("#reduction-proof");
  const formula = proof.locator("math");
  await proof.waitFor();
  assert.equal(await formula.getAttribute("aria-label"), "(integer? 7) reduces to #t");
  assert.equal(await formula.locator(".kind-constructor").textContent(), "integer?");
  assert.equal(await formula.locator(".kind-judgment").textContent(), "→");
  assert.equal(await formula.locator("mo.kind-literal").textContent(), "⊤");
  await literalKey.press("Space");
  assert.equal(await literalKey.getAttribute("aria-pressed"), "true");
  assert.equal(await math.locator(".legend-match").count(), await math.locator(".kind-literal").count());
  assert.equal(await proof.locator(".legend-match").count(), 2);
  assert.equal(await page.locator("#reduction-terms .legend-match").count(), 0);
  await page.getByText("Full step", {exact: true}).click();
  const full = page.locator("#reduction-terms math");
  assert.equal(await full.getAttribute("aria-label"), witness.before + " reduces to " + witness.after);
  assert.equal(await full.locator("mfrac").count(), 2);
  await full.locator(".legend-match").first().waitFor();
  assert.equal(await full.locator(".legend-match").count(), await full.locator(".kind-literal").count());
  await literalKey.press("Enter");
  assert.equal(await page.locator(".legend-match").count(), 0);
  await formula.locator(".kind-judgment").press("Enter");
  const reductionKey = key.getByRole("button", {name: "Reduction", exact: true});
  assert.equal(await reductionKey.getAttribute("aria-description"), "Selected symbol type");
  await reductionKey.click();
  assert.equal(await math.locator(".legend-match").count(), 0, "the membership symbol has its own key entry");
  assert.equal(await formula.locator(".kind-judgment.legend-match").count(), 1);
  const bar = proof.getByRole("button", {name: "Show test integer rule in source"});
  await bar.focus();
  await bar.press("Enter");
  assert.deepEqual(await page.evaluate(() => window.messages.at(-1)),
    {type: "selectRule", sourceId: "tiny", cursorId: "test-integer"});
  assert.equal(await key.getByRole("button", {name: "Inference bar"}).getAttribute("aria-description"),
    "Selected symbol type");
  assert.ok(await math.isVisible(), "the formation tree stays available beside the concrete reduction");
  const {redexMath, contractumMath, ...wholeStep} = value;
  await showRule("whole", wholeStep);
  assert.equal(await formula.getAttribute("aria-label"), witness.before + " reduces to " + witness.after);
  assert.ok(await page.locator("#reduction-context").isHidden());
  await showRule("no-witness", {rule: "test integer", message: "No example fired this rule."});
  assert.ok(await page.locator("#rule-reduction").isHidden());
  assert.equal(await page.locator("#legend-status").textContent(), "Reduction · 0 matches");
  assert.equal(await bar.count(), 0);
  assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth));
  await deliver({type: "stale", sourceId: "tiny"});
  await key.waitFor({state: "hidden"});
  assert.equal(await page.locator(".legend-match, #math-legend .in-selection").count(), 0);
  assert.equal(await page.locator('#math-legend [aria-pressed="true"]').count(), 0);
});
