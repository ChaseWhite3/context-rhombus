"use strict";

// The real Racket engine, extension host and webview, joined by a stand-in for VS Code's message bridge.
const assert = require("node:assert/strict");
const test = require("node:test");
const {readFileSync} = require("node:fs");
const path = require("node:path");
const {chromium} = require("playwright-core");
const {registerJudgmentExplorer} = require("../judgment-host.cjs");

const model = path.resolve(__dirname, "../../stlc.rkt");
const uri = fsPath => ({scheme: "file", fsPath, toString: () => "file://" + fsPath});
class Range {
  constructor(line, character, endLine, endCharacter) {
    this.start = {line, character}; this.end = {line: endLine, character: endCharacter};
  }
}

async function fixture(t, {autoBuild = true} = {}) {
  const media = path.join(__dirname, "../media");
  const html = readFileSync(path.join(media, "judgment.html"), "utf8")
    .replaceAll("{{nonce}}", "test").replace("{{source}}", "'self'")
    .replace("{{style}}", "judgment.css").replace("{{script}}", "judgment.js")
    .replace("{{mathStyle}}", "math.css").replace("{{mathScript}}", "math.js");
  const browser = await chromium.launch({headless: true});
  t.after(() => browser.close());
  const page = await browser.newPage({viewport: {width: 680, height: 620}});
  await page.route("http://panel.test/**", route => {
    const filename = new URL(route.request().url()).pathname.slice(1);
    if (!filename) return route.fulfill({contentType: "text/html", body: html});
    if (["judgment.css", "judgment.js", "math.css", "math.js"].includes(filename)) return route.fulfill({path: path.join(media, filename)});
    return route.abort();
  });
  const events = {}, sent = [], received = [], commands = {}, lenses = [], notifications = [], decorations = [];
  const subscription = {dispose() {}};
  const on = type => handler => { events[type] = handler; return subscription; };
  const text = readFileSync(model, "utf8");
  const document = {uri: uri(model), version: 1, isDirty: false, getText: () => text};
  const editor = {document, viewColumn: 1, revealRange: t.mock.fn(), setDecorations: (_type, ranges) => decorations.push(ranges)};
  await page.exposeFunction("toHost", message => { received.push(message); return events.message(message); });
  await page.addInitScript(() => {
    window.acquireVsCodeApi = () => ({postMessage: message => window.toHost(message), getState() {}, setState() {}});
  });
  const api = {
    Range, ThemeColor: class {}, TextEditorRevealType: {InCenterIfOutsideViewport: 2}, ViewColumn: {One: 1, Beside: 2},
    CodeLens: class {constructor(range, command) { Object.assign(this, {range, command}); }},
    EventEmitter: class {constructor() { this.event = () => subscription; } fire() {}},
    Uri: {file: uri, joinPath: (base, name) => uri(path.join(base.fsPath, name))},
    commands: {registerCommand: (name, handler) => { commands[name] = handler; return subscription; }},
    languages: {registerCodeLensProvider: (_selector, provider) => { lenses.push(provider); return subscription; }},
    workspace: {isTrusted: true, getWorkspaceFolder: () => ({}), getConfiguration: () => ({get: () => autoBuild}),
      openTextDocument: async () => document, onDidGrantWorkspaceTrust: on("trust"), onDidSaveTextDocument: on("save"),
      onDidChangeTextDocument: on("change"), onDidCloseTextDocument: on("close")},
    window: {activeTextEditor: editor, visibleTextEditors: [editor], onDidChangeVisibleTextEditors: on("visible"),
      showInformationMessage: message => notifications.push(message), showWarningMessage: message => notifications.push(message),
      showErrorMessage: message => notifications.push(message), showTextDocument: async () => editor,
      createTextEditorDecorationType: () => ({...subscription}),
      createWebviewPanel: () => ({viewColumn: 2, reveal() {}, onDidDispose: on("dispose"), dispose() {},
        webview: {asWebviewUri: input => input, cspSource: "test", onDidReceiveMessage: on("message"),
          postMessage: message => {
            sent.push(message);
            return page.evaluate(value => window.dispatchEvent(new MessageEvent("message", {data: value})), message).then(() => true);
          }}})}
  };
  const context = {extensionUri: uri(path.resolve(__dirname, "..")), subscriptions: []};
  const host = registerJudgmentExplorer(context, api);
  t.after(() => context.subscriptions.forEach(item => item.dispose?.()));
  const waitFor = async type => {
    for (let i = 0; i < 400; i++) {
      const message = sent.findLast(item => item.type === type);
      if (message && sent.at(-1) === message) return message;
      await new Promise(resolve => setTimeout(resolve, 50));
    }
    throw new Error("No " + type + " message. Last: " + JSON.stringify(sent.at(-1)));
  };
  const open = async prefill => {
    await host.open(editor, prefill);
    await page.goto("http://panel.test/");
  };
  return {page, host, api, editor, document, events, sent, received, commands, lenses, notifications, decorations, waitFor, open, text};
}

test("a CodeLens opens the form, its example builds automatically and a rule name reveals its clause", async t => {
  const f = await fixture(t);
  const found = await f.lenses[0].provideCodeLenses(f.document, {isCancellationRequested: false});
  assert.deepEqual(found.map(lens => lens.command.arguments[1]), ["lookup", "types"]);
  assert.equal(found[1].command.command, "reflex.openProofTree");
  await f.open({form: "types"});
  const result = await f.waitFor("result");
  assert.equal(result.count, 1);
  assert.equal(await f.page.locator("#form").inputValue(), "types");
  assert.equal(await f.page.locator("#judgment").inputValue(),
    "(types · ((λ (f (num -> num)) (f 2)) (λ (x num) (+ x 1))) num)");
  const rules = await f.page.locator("#tree .rule-name").allTextContents();
  assert.deepEqual(rules.toSorted(), ["abs", "abs", "add", "app", "app", "here", "here", "num", "num", "var", "var"]);
  assert.equal(await f.page.locator("#tree > .proof > .conclusion math").getAttribute("aria-label"),
    "(types · ((λ (f (num -> num)) (f 2)) (λ (x num) (+ x 1))) num)");
  // Premises are laid out above their conclusion.
  const root = await f.page.locator("#tree > .proof > .conclusion").boundingBox();
  const premise = await f.page.locator("#tree > .proof > .premises > .proof > .conclusion").first().boundingBox();
  assert.ok(premise.y + premise.height <= root.y);
  assert.equal(await f.page.locator("#tree .kind-constructor", {hasText: "λ"}).count() > 0, true);
  await f.page.locator("#tree > .proof > .rule-line > button").click();
  for (let i = 0; i < 100 && !f.editor.revealRange.mock.callCount(); i++) await new Promise(resolve => setTimeout(resolve, 20));
  const range = f.editor.revealRange.mock.calls[0].arguments[0];
  const lines = f.text.split("\n");
  assert.match(lines[range.start.line], /^\s*\[\(types Γ e_1 \(t_2 -> t\)\) \(types Γ e_2 t_2\)$/);
  assert.match(lines[range.end.line], /\(types Γ \(e_1 e_2\) t\)\]\)?$/);
  assert.deepEqual(f.decorations.at(-1), [range]);
  assert.equal(await f.page.locator("#tree > .proof > .rule-line > button").getAttribute("aria-pressed"), "true");
});

test("typed judgments report no derivation, model errors and unevaluated input; manual mode waits for the button", async t => {
  const f = await fixture(t, {autoBuild: false});
  await f.open({form: "types"});
  await f.waitFor("catalog");
  await f.page.locator("#judgment").waitFor();
  assert.equal(f.received.some(message => message.type === "derive"), false);
  const build = async text => {
    await f.page.locator("#judgment").fill(text);
    await f.page.locator("#judgment").press("Control+Enter");
    for (let i = 0; i < 400; i++) {
      const last = f.sent.at(-1);
      if (last.requestId === f.received.at(-1).requestId && last.type !== "building") return last;
      await new Promise(resolve => setTimeout(resolve, 50));
    }
    throw new Error("No answer for " + text);
  };
  assert.equal((await build("(types · (1 2) t)")).count, 0);
  assert.match(await f.page.locator("#notice").textContent(), /^No derivation\./);
  assert.equal(await f.page.locator("#result").isHidden(), true);
  assert.equal((await build("(types · ,(exit 3) t)")).type, "error");
  assert.match(await f.page.locator("#notice").textContent(), /not evaluated/);
  assert.equal((await build("(types oops 1 t)")).type, "error");
  const open = await build("(types (y num ·) (λ (x num) (+ x y)) t)");
  assert.equal(open.derivations[0].term, "(types (y num ·) (λ (x num) (+ x y)) (num -> num))");
  assert.deepEqual(await f.page.locator("#tree .rule-name").allTextContents().then(names => names.toSorted()),
    ["abs", "add", "here", "here", "there", "var", "var"]);
  // An edit makes the displayed proof stale and a dirty file is never run.
  f.document.version = 2; f.document.isDirty = true;
  f.events.change({document: f.document, contentChanges: [{}]});
  await f.waitFor("stale");
  assert.equal(await f.page.locator("#result").isHidden(), true);
  assert.equal((await build("(types · 1 t)")).type, "error");
  assert.match(await f.page.locator("#notice").textContent(), /^Save the file/);
});
