"use strict";

const {execFile} = require("node:child_process");
const path = require("node:path");

function runDraftHelper(engineFile, action, sourceFile, input) {
  return new Promise((resolve, reject) => {
    const child = execFile("racket", [engineFile, action, sourceFile], {
      cwd: path.dirname(sourceFile), timeout: 20000, killSignal: "SIGKILL",
      windowsHide: true, maxBuffer: 4 * 1024 * 1024
    }, (error, stdout, stderr) => {
      if (error) {
        const detail = error.code === "ENOENT" ? "Racket was not found on PATH." :
          error.killed ? "Racket did not finish preparing the draft within 20 seconds." : stderr.trim() || error.message;
        return reject(new Error(detail));
      }
      try { resolve(JSON.parse(stdout)); } catch { reject(new Error("Racket returned an unreadable draft response.")); }
    });
    child.stdin.on("error", () => {}); // execFile reports startup failures and early exits.
    child.stdin.end(input === undefined ? "" : JSON.stringify(input));
  });
}

module.exports = {runDraftHelper};
