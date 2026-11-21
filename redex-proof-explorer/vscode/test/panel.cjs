"use strict";

const {execFileSync} = require("node:child_process");
const {readFileSync} = require("node:fs");
const path = require("node:path");

const project = path.resolve(__dirname, "../..");
const media = path.join(project, "vscode/media");

function readTrace(term) {
  const exportFromRedex = flag => JSON.parse(execFileSync("racket", ["main.rkt", flag, term], {
    cwd: project, encoding: "utf8", maxBuffer: 8 * 1024 * 1024
  }));
  return {proof: exportFromRedex("--json"), trace: exportFromRedex("--steps"),
    sources: {"model.rkt": readFileSync(path.join(project, "model.rkt"), "utf8")}};
}

// Load the extension's real panel and substitute only the VS Code message bridge.
async function openStepper(browser, data, viewport) {
  const page = await browser.newPage({viewport, reducedMotion: "reduce"});
  const html = readFileSync(path.join(media, "panel.html"), "utf8")
    .replaceAll("{{nonce}}", "panel-test").replace("{{source}}", "'self'")
    .replace("{{style}}", "panel.css").replace("{{script}}", "panel.js").replace("{{stepper}}", "stepper.js");
  await page.route("http://panel.test/**", route => {
    const name = new URL(route.request().url()).pathname.slice(1);
    if (!name) return route.fulfill({contentType: "text/html", body: html});
    if (["panel.css", "panel.js", "stepper.js"].includes(name)) return route.fulfill({path: path.join(media, name)});
    return route.abort();
  });
  await page.addInitScript(({proof, trace, sources}) => {
    window.acquireVsCodeApi = () => ({postMessage(request) {
      let data;
      if (request.type === "ready") data = {type: "proof", revision: "test", proof, ids: []};
      if (request.type === "requestSteps") data = {type: "steps", revision: request.revision, trace, sources};
      if (data) window.postMessage(data, location.origin);
    }});
  }, data);
  await page.goto("http://panel.test/");
  await page.locator("#tab-stepper").click();
  await page.locator("#step-before").waitFor();
  return page;
}

module.exports = {readTrace, openStepper};
