"use strict";

// ViewColumn.Beside is relative to the active group, which can itself be a
// Reflex panel. Anchor navigation to the source and reuse an adjacent group.
function besideSource(vscode, sourceColumn) {
  const groups = vscode.window.tabGroups?.all || [];
  const index = groups.findIndex(group => group.viewColumn === sourceColumn);
  if (index >= 0) {
    const adjacent = groups[index + 1] || groups[index - 1];
    if (adjacent) return adjacent.viewColumn;
  }
  return vscode.ViewColumn.Beside;
}

module.exports = {besideSource};
