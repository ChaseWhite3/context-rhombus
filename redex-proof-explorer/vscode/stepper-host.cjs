"use strict";

const vscode = require("vscode");
const {readFile} = require("node:fs/promises");
const path = require("node:path");
const execFile = require("node:util").promisify(require("node:child_process").execFile);

function gutterArrow(color, opacity) {
  const svg = `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 16 16"><path fill="${color}" opacity="${opacity}" d="M1 6.5h8V3l6 5-6 5V9.5H1z"/></svg>`;
  return vscode.Uri.parse("data:image/svg+xml;base64," + Buffer.from(svg).toString("base64"));
}

function createStepperHost(context, rootDir, send, sourceColumn) {
  const modelFile = path.join(rootDir, "model.rkt");
  const markers = [1, 0.55, 0.3].map(opacity => vscode.window.createTextEditorDecorationType({
    light: {gutterIconPath: gutterArrow("#006880", opacity)},
    dark: {gutterIconPath: gutterArrow("#64d9eb", opacity)},
    gutterIconSize: "contain"
  }));
  const sourceMark = vscode.window.createTextEditorDecorationType({
    borderWidth: "0 0 2px 0", borderStyle: "solid",
    borderColor: new vscode.ThemeColor("editorInfo.foreground"),
    backgroundColor: new vscode.ThemeColor("editor.rangeHighlightBackground")
  });
  context.subscriptions.push(...markers, sourceMark);
  let active = false, pending, cached, visited = [];

  function decorate(editor) {
    if (editor.document.uri.fsPath !== modelFile) return;
    for (const [i, marker] of markers.entries()) {
      editor.setDecorations(marker, visited[i] ? [new vscode.Range(visited[i].start, visited[i].start)] : []);
    }
    editor.setDecorations(sourceMark, visited.slice(0, 1));
  }
  function leave() {
    active = false;
    pending?.abort();
    pending = undefined;
    visited = [];
    vscode.window.visibleTextEditors.forEach(decorate);
  }
  function invalidate() {
    leave();
    cached = undefined;
  }

  async function request(revision, termFile) {
    active = true;
    if (cached?.revision === revision) return send(cached);
    if (pending) return;
    const controller = new AbortController();
    pending = controller;
    try {
      const [{stdout}, source] = await Promise.all([
        execFile("racket", [path.join(rootDir, "main.rkt"), "--steps", termFile], {
          cwd: rootDir, signal: controller.signal, timeout: 20000, killSignal: "SIGKILL", maxBuffer: 8 * 1024 * 1024
        }),
        readFile(modelFile, "utf8")
      ]);
      if (controller.signal.aborted) return;
      const trace = JSON.parse(stdout);
      if (trace.schemaVersion !== 1 || trace.termFile !== termFile || trace.ruleFile !== modelFile ||
          !Array.isArray(trace.steps) || !trace.terminalStop) throw new Error("Unsupported reduction trace.");
      cached = {type: "steps", revision, trace, sources: {"model.rkt": source}};
      await send(cached);
    } catch (error) {
      if (!controller.signal.aborted) {
        const message = error.stderr?.trim() || error.message;
        await send({type: "stepsError", revision, message});
      }
    } finally {
      if (pending === controller) pending = undefined;
    }
  }

  async function navigate({revision, index, stop, reset}) {
    if (!active || cached?.revision !== revision || !Number.isInteger(index) || !Number.isInteger(stop)) return;
    const {trace} = cached;
    const target = index === trace.steps.length && stop === 0 ? trace.terminalStop : trace.steps[index]?.stops[stop];
    if (!target) return;
    const {start, end} = target.range;
    const range = new vscode.Range(start.line, start.character, end.line, end.character);
    // A line gets one gutter arrow even when several stops refer to different
    // parts of the same production. Underline the exact current source span.
    const trail = reset ? [] : visited.filter(old => old.start.line !== start.line);
    visited = [range, ...trail.slice(0, markers.length - 1)];
    const visible = vscode.window.visibleTextEditors.filter(editor => editor.document.uri.fsPath === modelFile);
    let editor = visible.find(candidate => candidate.viewColumn === sourceColumn()) || visible[0];
    if (editor) {
      visible.forEach(decorate);
    } else {
      const doc = await vscode.workspace.openTextDocument(vscode.Uri.file(modelFile));
      if (visited[0] !== range) return;
      editor = await vscode.window.showTextDocument(doc, {
        viewColumn: sourceColumn(), preserveFocus: true, preview: false
      });
      if (visited[0] !== range) return;
      decorate(editor);
    }
    if (!editor.visibleRanges.some(visibleRange => visibleRange.contains(range))) {
      editor.revealRange(range, vscode.TextEditorRevealType.Default);
    }
  }
  return {get active() { return active; }, request, navigate, leave, invalidate, decorate};
}

module.exports = {createStepperHost};
