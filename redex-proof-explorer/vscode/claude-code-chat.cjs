"use strict";

const extensionId = "anthropic.claude-code";
const openCommand = "claude-vscode.primaryEditor.open";

function supportsDrafts(version) {
  // Claude Code 2.1.72 introduced the documented /open?prompt= handler.
  const match = /^(\d+)\.(\d+)\.(\d+)/.exec(version || "");
  if (!match) return false;
  const [major, minor, patch] = match.slice(1).map(Number);
  return major > 2 || (major === 2 && (minor > 1 || (minor === 1 && patch >= 72)));
}

function readClaudeCode(vscode, folder) {
  const extension = vscode.extensions?.getExtension(extensionId);
  if (!extension) return {available: false, detail: "Install or enable Anthropic’s Claude Code extension in this VS Code window."};
  if (!supportsDrafts(extension.packageJSON.version))
    return {available: false, detail: "Update Claude Code to version 2.1.72 or newer to open a prefilled request."};
  if (!vscode.workspace.isTrusted || folder?.uri.scheme !== "file")
    return {available: false, detail: "Open the Racket file in a trusted local workspace folder."};

  // The Claude Code tab starts in workspaceFolders[0]. The public /open route
  // accepts a session and prompt, and has no argument for its working directory.
  const firstFolder = vscode.workspace.workspaceFolders?.[0];
  if (firstFolder?.uri.toString() !== folder.uri.toString())
    return {available: false, detail: "Open “" + folder.name + "” as the first folder in a VS Code window so Claude Code uses its Reflex tools."};
  return {available: true, detail: "Opens a new Claude Code tab with your existing Claude Code sign-in."};
}

async function openClaudeCodeDraft(vscode, prompt, folder) {
  const state = readClaudeCode(vscode, folder);
  if (!state.available) throw new Error(state.detail);
  const commands = await vscode.commands.getCommands(true);
  if (commands.includes(openCommand)) {
    // This is the native command used by Claude Code's /open handler. Calling
    // it in this window also preserves arbitrary-length and multiline terms.
    await vscode.commands.executeCommand(openCommand, undefined, prompt);
  } else {
    // Keep the inner query string encoded. Claude Code decodes it with
    // URLSearchParams after VS Code has parsed the outer URI.
    const uri = vscode.Uri.from({scheme: vscode.env.uriScheme, authority: extensionId,
      path: "/open", query: new URLSearchParams({prompt}).toString()});
    if (!await vscode.env.openExternal(uri))
      throw new Error("VS Code could not open the draft in Claude Code. Check that the extension is enabled and try again.");
  }
  return {message: "Review and send the stepper request in the new Claude Code tab."};
}

module.exports = {readClaudeCode, openClaudeCodeDraft};
