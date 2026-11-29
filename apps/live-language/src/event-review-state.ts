export type Field = 'verb' | 'role' | 'target' | 'on';
export type Range = { start: number; end: number };
export type ReviewEvent = { id: string; binding: string; verb: string; role: string; target: string; on: string;
  ranges: Record<Field | 'declaration', Range> };
export type Impact = { source: string; sourceHash: string; simulator: string; selectedPairs: string[][];
  commands: string[]; world: { state: string; alarm: string; simulator: string }[] };
export type Analysis = Impact & { ok: boolean; revision: number; message?: string; events: ReviewEvent[];
  facts: string[][]; relation: string; expanded: string; trace: { rule: string; phase: string; term: string }[];
  macro: { path: string; source: string };
  comparison: { status: 'agrees' | 'mismatch' | 'unavailable'; message?: string; record?: {
    truth: { pairs: { alarm: string; simulator: string; result: string }[] };
    refinement: { forward: { result: string }; reverse: { result: string; world?: unknown } };
    expanded: unknown; occurrences: unknown; source: unknown;
  } } };
export type Focus = { eventId: string; field: Field };
export type ReviewComment = { id: string; author: 'You' | 'Example feedback'; text: string; focus: Focus;
  originalText: string; originalRange: Range; proposed: string; baseline: Impact; createdAt: string;
  reviewedHash?: string; reviewedSimulator?: string };

export function isCurrent(analysis: Analysis | null, source: string, simulator: string) {
  return !!analysis?.ok && analysis.source === source && analysis.simulator === simulator;
}
export function focusRange(analysis: Analysis, focus: Focus) {
  return analysis.events.find(e => e.id === focus.eventId)?.ranges[focus.field];
}
export function snapshot(analysis: Analysis): Impact {
  return { source: analysis.source, sourceHash: analysis.sourceHash, simulator: analysis.simulator,
    selectedPairs: analysis.selectedPairs, commands: analysis.commands, world: analysis.world };
}
export const choices: Record<Field, string[]> = {
  role: ['Acc', 'Subj'], verb: ['silence', 'inspect', 'sound'],
  target: ['alarm_1', 'alarm_2'], on: ['simulator_1', 'simulator_2'],
};
export function applySuggestion(source: string, simulator: string, analysis: Analysis, focus: Focus, value: string) {
  if (!isCurrent(analysis, source, simulator) || !choices[focus.field].includes(value)) return null;
  const range = focusRange(analysis, focus);
  if (!range || range.start < 0 || range.end > source.length) return null;
  return source.slice(0, range.start) + value + source.slice(range.end);
}
export function makeComment(analysis: Analysis, focus: Focus, text: string, proposed: string,
  id: string, author: ReviewComment['author'] = 'You'): ReviewComment {
  const range = focusRange(analysis, focus);
  if (!range || !text.trim()) throw new Error('Choose an occurrence and enter a comment.');
  return { id, author, focus, text: text.trim(), proposed, originalRange: range,
    originalText: analysis.source.slice(range.start, range.end), baseline: snapshot(analysis), createdAt: new Date().toISOString() };
}
export function commentStatus(comment: ReviewComment, analysis: Analysis | null) {
  if (!analysis?.ok) return 'Awaiting analysis';
  if (comment.reviewedHash === analysis.sourceHash && comment.reviewedSimulator === analysis.simulator) return 'Reviewed';
  if (comment.reviewedHash) return 'Changed since review';
  return 'Open';
}
