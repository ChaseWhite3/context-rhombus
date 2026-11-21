"use strict";

const assert = require("node:assert/strict");
const {mkdtemp, rm, writeFile} = require("node:fs/promises");
const {tmpdir} = require("node:os");
const path = require("node:path");
const test = require("node:test");
const {chromium} = require("playwright-core");
const {openStepper, readTrace} = require("./panel.cjs");

async function checkHistory(page, trace, index) {
  const previous = trace.steps.slice(Math.max(0, index - 2), index);
  const terms = page.locator("#step-history-terms li code");
  assert.deepEqual(await terms.allTextContents(), previous.map(edge => edge.before));
  // Equal-looking subterms can appear in different places. Check offsets as well as text.
  assert.deepEqual(await terms.evaluateAll(nodes => nodes.map(node => {
    const mark = node.querySelector("button.history-redex");
    const before = document.createRange();
    before.selectNodeContents(node);
    before.setEndBefore(mark);
    return {start: before.toString().length, text: mark.textContent};
  })), previous.map(edge => ({start: edge.redexSpan.start, text: edge.redex})));
}

async function layout(page) {
  return page.evaluate(() => {
    const rect = id => document.getElementById(id).getBoundingClientRect();
    return {next: rect("step-next").top, term: rect("step-before").top,
      tree: rect("step-proof").top, treeHeight: rect("step-proof").height};
  });
}

async function checkLayout(page, initial) {
  const current = await layout(page);
  for (const key of Object.keys(current)) {
    assert.ok(Math.abs(current[key] - initial[key]) <= 1,
      `${key} moved from ${initial[key]} to ${current[key]} CSS pixels`);
  }
  assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= document.documentElement.clientWidth));
}

test("the tree stays in place and the term trail follows reductions", async t => {
  const browser = await chromium.launch({headless: true});
  t.after(() => browser.close());
  const data = readTrace("nested.term");
  for (const [width, height] of [[380, 520], [680, 820]]) {
    await t.test(`${width}px panel`, async t => {
      const page = await openStepper(browser, data, {width, height});
      t.after(() => page.close());
      const initial = await layout(page);
      await checkHistory(page, data.trace, 0);
      await page.locator("#step-explain").click();
      await checkLayout(page, initial);
      await page.locator("#step-substitution [data-role=argument]").hover();
      const argument = page.locator("#step-before [data-role-mark=argument]");
      const bounds = await argument.boundingBox();
      assert.ok(bounds && bounds.y >= 0 && bounds.y + bounds.height <= height, "linked argument is in view");
      await page.evaluate(() => window.scrollTo(0, 0));
      for (let index = 1; index <= data.trace.steps.length; index++) {
        await page.locator("#step-next").click();
        assert.equal(await page.locator("#step-before").textContent(), data.trace.steps[index - 1].after);
        await checkLayout(page, initial);
        await checkHistory(page, data.trace, index);
        if (index < data.trace.steps.length) {
          assert.equal(await page.locator("#step-explanation-panel").isVisible(), true);
          await page.locator("#step-stop-next").click();
          await checkHistory(page, data.trace, index);
          // A source control can be below the fold in a split editor. Return to the evaluation controls.
          await page.evaluate(() => window.scrollTo(0, 0));
        }
      }
      await page.locator("#step-back").click();
      await checkHistory(page, data.trace, data.trace.steps.length - 1);
      await page.locator("#step-jump").selectOption("1");
      await checkHistory(page, data.trace, 1);
      await page.locator("#tab-proof").click();
      const cachedStateVisible = await page.evaluate(() => {
        document.getElementById("tab-stepper").click();
        // Sample before the asynchronous host reply to catch a transient loading screen.
        return !document.getElementById("step-content").hidden;
      });
      assert.equal(cachedStateVisible, true);
      await checkHistory(page, data.trace, 1);
      await page.locator("#step-reset").click();
      await checkHistory(page, data.trace, 0);
      assert.equal(await page.locator("#step-explanation-panel").isVisible(), false);
    });
  }
});

async function checkReplacement(page, displayedTerm, edge) {
  assert.equal(await displayedTerm.textContent(), edge.after);
  const pieces = await displayedTerm.locator(".history-result").evaluateAll(marks => marks.map(mark => {
    const preceding = document.createRange();
    preceding.selectNodeContents(mark.closest("code"));
    preceding.setEndBefore(mark);
    return {start: preceding.toString().length, text: mark.textContent};
  }));
  assert.ok(pieces.length > 0, "the immediate successor contains the highlighted replacement");
  assert.equal(await page.locator(".history-result").count(), pieces.length, "only that successor has a highlight");
  let offset = edge.contractumSpan.start;
  for (const piece of pieces) {
    assert.equal(piece.start, offset);
    offset += piece.text.length;
  }
  assert.equal(offset, edge.contractumSpan.end);
  assert.equal(pieces.map(piece => piece.text).join(""), edge.contractum);
}

async function checkHistoryJump(page, trace, index) {
  const edge = trace.steps[index];
  assert.equal(await page.locator("#step-jump").inputValue(), String(index));
  assert.equal(await page.locator("#step-before").textContent(), edge.before);
  const focusedNode = page.locator("#step-proof .redex-node:focus");
  assert.equal(await focusedNode.count(), 1, "focus moves to the restored redex in the tree");
  assert.equal(await focusedNode.textContent(), edge.redex);
  assert.equal(await focusedNode.getAttribute("data-start"), String(edge.redexSpan.start));
  assert.equal(await focusedNode.getAttribute("data-end"), String(edge.redexSpan.end));
  assert.equal(await page.locator(".history-result").count(), 0);
  await checkHistory(page, trace, index);
}

async function readRepeatedTrace(t) {
  const dir = await mkdtemp(path.join(tmpdir(), "redex-history-"));
  t.after(() => rm(dir, {recursive: true, force: true}));
  const file = path.join(dir, "repeated.term");
  await writeFile(file, "((lambda (z) ((z z) (z z))) (lambda (𝑥) 𝑥))\n");
  return readTrace(file);
}

test("historical applications link to their immediate replacements and original tree nodes", async t => {
  const data = await readRepeatedTrace(t);
  const {trace} = data;
  assert.equal(trace.steps.length, 4);
  const [duplicate, reduceLeft, reduceRight, finish] = trace.steps;
  assert.ok(reduceRight.after.indexOf(reduceRight.contractum) < reduceRight.contractumSpan.start,
    "reducing the right-hand application produces the second of two identical subterms");
  const browser = await chromium.launch({headless: true});
  t.after(() => browser.close());
  const page = await openStepper(browser, data, {width: 380, height: 520});
  const currentTerm = page.locator("#step-before");
  const historyRows = page.locator("#step-history-terms li code");
  const jump = page.locator("#step-jump");
  const historicalRedex = index => page.locator(`button.history-redex[data-step="${index}"]`);

  // The first result spans the whole successor, including a new redex inside it.
  await jump.selectOption("1");
  await historicalRedex(0).hover();
  await checkReplacement(page, currentTerm, duplicate);
  await jump.selectOption("2");
  await historicalRedex(0).hover();
  await checkReplacement(page, historyRows.nth(1), duplicate);

  await jump.selectOption("3");
  await historicalRedex(1).hover();
  await checkReplacement(page, historyRows.nth(1), reduceLeft);
  assert.equal(await currentTerm.textContent(), reduceRight.after, "hover leaves the selected reduction unchanged");
  await historicalRedex(2).hover();
  await checkReplacement(page, currentTerm, reduceRight);
  await page.mouse.move(0, 0);
  assert.equal(await page.locator(".history-result").count(), 0);
  await historicalRedex(1).click();
  await checkHistoryJump(page, trace, 1);

  await page.mouse.move(0, 0);
  await jump.selectOption("4");
  await historicalRedex(2).focus();
  // The target sits inside the other row's actionable underline.
  await checkReplacement(page, historyRows.nth(1), reduceRight);
  await page.keyboard.press("Enter");
  await checkHistoryJump(page, trace, 2);
  await jump.selectOption("4");
  const lastButton = historicalRedex(3);
  const bounds = await lastButton.boundingBox();
  await lastButton.hover({position: {x: bounds.width - 3, y: bounds.height / 2}});
  await lastButton.focus();
  await checkReplacement(page, currentTerm, finish);
  // Leave the pointer over the row as keyboard navigation replaces it.
  await page.keyboard.press("Space");
  await page.evaluate(() => new Promise(done => requestAnimationFrame(() => requestAnimationFrame(done))));
  await checkHistoryJump(page, trace, 3);
});

test("the current replacement and its formation node identify the previous redex", async t => {
  const data = await readRepeatedTrace(t);
  const {trace} = data;
  const browser = await chromium.launch({headless: true});
  t.after(() => browser.close());
  const page = await openStepper(browser, data, {width: 380, height: 520});
  const jump = page.locator("#step-jump");
  const replacement = page.locator("#step-before .current-replacement");
  const resultNode = page.locator("#step-proof .formation-label.result-node");
  const origin = page.locator("#step-history-terms .history-redex.history-origin");

  async function checkOrigin(index) {
    assert.equal(await jump.inputValue(), String(index), "inspecting a replacement preserves the current state");
    assert.deepEqual(await origin.evaluateAll(buttons => buttons.map(b => Number(b.dataset.step))), [index - 1]);
    await checkHistory(page, trace, index);
  }

  assert.equal(await replacement.count(), 0);
  assert.equal(await resultNode.count(), 0);
  await jump.selectOption("1");
  // This replacement contains the whole term, including the next application to reduce.
  await page.locator("#step-before .redex-mark").first().hover();
  await checkOrigin(1);

  await jump.selectOption("3");
  const last = trace.steps[2];
  assert.equal(await replacement.textContent(), last.contractum);
  assert.equal(await replacement.evaluate(mark => {
    const before = document.createRange();
    before.selectNodeContents(mark.closest("code"));
    before.setEndBefore(mark);
    return before.toString().length;
  }), last.contractumSpan.start);
  await replacement.hover();
  await checkOrigin(3);
  await page.mouse.move(0, 0);
  assert.equal(await origin.count(), 0);

  await page.locator("#step-before").focus();
  await page.keyboard.press("Tab");
  assert.ok(await replacement.evaluate(el => el === document.activeElement));
  await checkOrigin(3);
  const unchangedTwin = page.locator('#step-proof .formation-label[data-start="0"][data-rule="lambda"]');
  assert.equal(await unchangedTwin.textContent(), last.contractum);
  await unchangedTwin.hover();
  assert.equal(await origin.count(), 0, "the identical left-hand lambda has no link to the last step");
  await page.mouse.move(0, 0);
  await checkOrigin(3);
  assert.ok(await replacement.evaluate(el => el === document.activeElement), "pointer inspection preserves keyboard focus");

  await page.locator("#step-before").focus();
  assert.equal(await origin.count(), 0);
  await resultNode.hover();
  await checkOrigin(3);
  await page.mouse.move(0, 0);
  assert.equal(await origin.count(), 0);
  await resultNode.focus();
  await checkOrigin(3);
  await page.locator('.history-redex[data-step="1"]').hover();
  await checkReplacement(page, page.locator("#history-term-2"), trace.steps[1]);
  await page.locator('.history-redex[data-step="1"]').click();
  await checkHistoryJump(page, trace, 1);

  await jump.selectOption("4");
  await replacement.hover();
  await checkOrigin(4);
  await resultNode.focus();
  await checkOrigin(4);
  await page.locator("#step-reset").click();
  assert.equal(await origin.count(), 0);
  assert.equal(await replacement.count(), 0);
  assert.equal(await resultNode.count(), 0);
});
