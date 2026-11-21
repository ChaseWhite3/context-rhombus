"use strict";

const assert = require("node:assert/strict");
const test = require("node:test");
const {readFileSync} = require("node:fs");
const path = require("node:path");
const {chromium} = require("playwright-core");

test("a stepper call displays its own relation, branches and chosen path", async t => {
  const media = path.join(__dirname, "../media");
  const html = readFileSync(path.join(media, "rkt-stepper.html"), "utf8")
    .replaceAll("{{nonce}}", "test").replace("{{source}}", "'self'")
    .replace("{{mathStyle}}", "math.css").replace("{{mathScript}}", "math.js")
    .replace("{{style}}", "rkt-stepper.css").replace("{{script}}", "rkt-stepper.js");
  const browser = await chromium.launch({headless: true});
  t.after(() => browser.close());
  const page = await browser.newPage({viewport: {width: 355, height: 480}});
  await page.route("http://panel.test/**", route => {
    const name = new URL(route.request().url()).pathname.slice(1);
    if (!name) return route.fulfill({contentType: "text/html", body: html});
    if (["rkt-stepper.css", "rkt-stepper.js", "math.css", "math.js"].includes(name)) return route.fulfill({path: path.join(media, name)});
    return route.abort();
  });
  await page.addInitScript(() => {
    window.messages = [];
    window.acquireVsCodeApi = () => ({postMessage: message => window.messages.push(message)});
  });
  await page.goto("http://panel.test/");
  const lastMessage = () => page.evaluate(() => window.messages.at(-1));
  assert.deepEqual(await lastMessage(), {type: "ready"});
  const deliver = data => page.evaluate(data => window.dispatchEvent(new MessageEvent("message", {data})), data);
  const start = {
    type: "state", revision: 1, file: "choices.rkt", line: 71, relation: "pick",
    index: 0, term: "(choice 1 2)", history: [],
    options: [{rule: "left", term: "1"}, {rule: "right", term: "2", hasSource: true}]
  };
  const next = page.locator("#next");
  await deliver(start);
  assert.equal(await page.locator("#open-grammar").isVisible(), false);
  await deliver({type: "grammarAvailable", revision: 0});
  assert.equal(await page.locator("#open-grammar").isVisible(), false);
  await deliver({type: "grammarAvailable", revision: 1});
  await page.getByRole("button", {name: /Inspect term in Grammar Tree/}).click();
  assert.deepEqual(await lastMessage(), {type: "openGrammar", revision: 1});
  assert.equal(await page.locator("#relation").textContent(), "pick");
  assert.equal(await page.locator("#current").textContent(), start.term);
  assert.deepEqual(await page.locator(".outcome math").evaluateAll(nodes => nodes.map(node => node.getAttribute("aria-label"))),
    ["(choice 1 2) reduces to 1", "(choice 1 2) reduces to 2"]);
  assert.equal(await next.isDisabled(), true);
  await page.getByRole("button", {name: "Show right rule in source"}).click();
  assert.deepEqual(await lastMessage(), {type: "rule", choice: 1, revision: 1});
  await page.getByRole("radio", {name: "right 2"}).check();
  await next.click();
  assert.deepEqual(await lastMessage(), {type: "next", choice: 1, revision: 1});
  const end = {...start, revision: 2, index: 1, term: "2", options: [], history: [{rule: "right", term: start.term}]};
  await deliver(end);
  assert.equal(await page.locator("#outcomes-heading").textContent(), "No further reductions");
  assert.equal(await next.isDisabled(), true);
  assert.deepEqual(await page.locator("#trail .past-term").allTextContents(), [start.term]);
  await page.getByRole("button", {name: "Show stepper call at choices.rkt:71"}).click();
  assert.deepEqual(await lastMessage(), {type: "source", revision: 2});
  await page.getByRole("button", {name: "Previous reduction"}).click();
  assert.deepEqual(await lastMessage(), {type: "back", revision: 2});
  await deliver({...start, options: [{rule: null, term: "(+ 1 1)"}]});
  assert.equal(await next.isEnabled(), true);
  assert.equal(await page.getByRole("button", {name: "Reduction by Unnamed rule"}).isDisabled(), true);
  await deliver({...start, term: "(if (integer? 7) a b)", terminals: ["integer?", "if"], options: [
    {rule: "test integer", term: "(if #t a b)", hasSource: true,
      redexMath: {kind: "list", text: "(integer? 7)", items: [{kind: "symbol", text: "integer?"}, {kind: "literal", text: "7"}]},
      contractumMath: {kind: "literal", text: "#t"}}
  ]});
  assert.equal(await page.locator(".outcome math").getAttribute("aria-label"), "(integer? 7) reduces to #t");
  assert.match(await page.locator(".outcome math").textContent(), /→⊤/);
  await page.locator(".outcome summary").click();
  assert.equal(await page.locator(".outcome-term").innerText(), "(if #t a b)");
  await page.getByRole("button", {name: "Show test integer rule in source"}).press("Enter");
  assert.deepEqual(await lastMessage(), {type: "rule", choice: 0, revision: 1});
  await deliver({...end, limited: true});
  assert.equal(await page.locator("#outcomes-heading").textContent(), "Trace limit reached");
  await deliver({type: "error", message: "Source changed. Select the call again."});
  assert.equal(await page.locator("#notice").textContent(), "Source changed. Select the call again.");
  assert.equal(await page.locator("main").isVisible(), false);
});
