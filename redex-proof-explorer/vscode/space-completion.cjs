"use strict";

const {execFile} = require("node:child_process");
const path = require("node:path");
const {setTimeout: delay} = require("node:timers/promises");

function queryCompiler(engine, file, source, signal) {
  return new Promise((resolve, reject) => {
    const process = execFile("racket", [engine, file], {
      cwd: path.dirname(file), signal, timeout: 10000, killSignal: "SIGKILL", windowsHide: true
    }, (error, output) => {
      if (error) return reject(error);
      try { resolve(JSON.parse(output)); } catch (err) { reject(err); }
    });
    process.stdin.on("error", () => {}); // Startup errors also reach the execFile callback.
    process.stdin.end(JSON.stringify(source));
  });
}

// The parser supplies endpoints for the bindings visible at this particular
// cursor. Keep untyped operands available as fallbacks, including host(…).
function routeItems({items, source, goal, join}) {
  if (!source) return items;
  const outgoing = new Map();
  const incoming = new Map();
  const choices = [];
  for (const item of items) {
    if (!item.endpoints) {
      choices.push({...item, rank: "3"});
      continue;
    }
    const [from, to] = item.endpoints;
    if (!outgoing.has(from)) outgoing.set(from, []);
    if (!incoming.has(to)) incoming.set(to, []);
    outgoing.get(from).push(item);
    incoming.get(to).push(from);
    if (from === source) {
      choices.push({...item, description: from + " → " + to, rank: to === goal ? "0" : "2"});
    }
  }
  if (!goal || !join) return choices;

  // Distance to the requested endpoint prunes dead ends and finds a shortest
  // route first. A branch can visit each domain once. Bound work on dense
  // graphs while keeping all valid single-step completions above.
  const distance = new Map([[goal, 0]]);
  const queue = [goal];
  for (let i = 0; i < queue.length; i++) {
    for (const from of incoming.get(queue[i]) || []) {
      if (distance.has(from)) continue;
      distance.set(from, distance.get(queue[i]) + 1);
      queue.push(from);
    }
  }
  if (!distance.has(source)) return choices;
  for (const edges of outgoing.values()) {
    edges.sort((a, b) => (distance.get(a.endpoints[1]) ?? Infinity) - (distance.get(b.endpoints[1]) ?? Infinity)
      || a.name.localeCompare(b.name));
  }
  const pending = [{domain: source, names: [], domains: [source]}];
  let routes = 0;
  for (let work = 0; pending.length && routes < 32 && work < 2048; work++) {
    const {domain, names, domains} = pending.pop();
    if (names.length && domain === goal) {
      if (names.length > 1) {
        choices.push({name: names.join(" " + join + " "), description: domains.join(" → "),
          rank: "1" + String(names.length).padStart(4, "0")});
        routes++;
      }
      continue;
    }
    const edges = outgoing.get(domain) || [];
    for (let i = edges.length - 1; i >= 0; i--) {
      const edge = edges[i], next = edge.endpoints[1];
      if (!distance.has(next) || (next !== goal && domains.includes(next))) continue;
      pending.push({domain: next, names: [...names, edge.name], domains: [...domains, next]});
    }
  }
  return choices;
}

function registerSpaceCompletion(context, vscode, query = queryCompiler) {
  const {workspace, languages} = vscode;
  const engine = path.join(context.extensionUri.fsPath, "racket", "space-completion.rkt");
  const jobs = new Map();

  function forget(document) {
    jobs.get(document)?.controller.abort();
    jobs.delete(document);
  }

  async function provideCompletionItems(document, position, token) {
    if (!workspace.isTrusted || !workspace.getWorkspaceFolder(document.uri)) return;
    const text = document.getText();
    if (!/^#lang +rhombus(?:\/|\s)/u.test(text)) return;
    // VS Code offsets are UTF-16. Send slices so Racket can count the cursor in
    // its own character units, including after an emoji or a CRLF.
    const version = document.version;
    const offset = document.offsetAt(position);
    const word = document.getWordRangeAtPosition(position, /[\p{L}_][\p{L}\p{N}_]*/u);
    const start = word ? document.offsetAt(word.start) : offset;
    const end = word ? document.offsetAt(word.end) : offset;
    const before = text.slice(0, start);
    const after = text.slice(end);
    let job = jobs.get(document);
    if (!job || job.before !== before || job.after !== after) {
      forget(document);
      const controller = new AbortController();
      const {signal} = controller;
      // Coalesce keystrokes even in spaces without completion support. A new
      // operand cancels the timer or the compiler process for the previous one.
      const result = delay(160, undefined, {signal}).then(() =>
        query(engine, document.uri.fsPath, {before, after}, signal));
      job = {before, after, controller, result};
      jobs.set(document, job);
    }
    let result;
    try { result = await job.result; } catch {
      if (jobs.get(document) === job) forget(document);
      return;
    }
    if (!result || token.isCancellationRequested || document.version !== version || jobs.get(document) !== job) return;
    return routeItems(result).map(({name, preferred, call, description, rank}) => {
      const host = result.space === "expression";
      const label = result.hint ? {label: name, detail: call ? "(…)" : "", description: description || result.hint} : name;
      const item = new vscode.CompletionItem(label, host ? vscode.CompletionItemKind.Variable : vscode.CompletionItemKind.Function);
      item.detail = result.expected ? result.space + " · " + (preferred ? "" : "expected ") + result.expected : result.space + " operand";
      if (description) item.detail = description;
      item.sortText = (rank ?? (preferred ? "0" : "1")) + name;
      if (call && !/^\s*\(/u.test(after)) {
        item.insertText = new vscode.SnippetString(name + "($0)");
        item.command = {command: "editor.action.triggerSuggest", title: "Suggest an argument"};
      }
      if (word) item.range = word;
      return item;
    });
  }

  // A saved import can change which operators are visible even if the buffer
  // at the cursor stays identical. Drop cached compiler answers on that save.
  function invalidate() { for (const document of jobs.keys()) forget(document); }
  context.subscriptions.push(
    languages.registerCompletionItemProvider({scheme: "file", pattern: "**/*.rhm"}, {provideCompletionItems}, "(", " "),
    workspace.onDidCloseTextDocument(forget),
    workspace.onDidSaveTextDocument(document => { if (/\.(?:rhm|rkt)$/.test(document.uri.fsPath)) invalidate(); }),
    {dispose: invalidate}
  );
}

module.exports = {registerSpaceCompletion};
