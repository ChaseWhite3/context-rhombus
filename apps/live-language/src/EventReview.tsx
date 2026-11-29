import { useEffect, useMemo, useRef, useState } from 'react';
import { Background, Controls, MarkerType, Position, ReactFlow, type Edge, type Node } from '@xyflow/react';
import { motion, MotionConfig } from 'motion/react';
import { applySuggestion, choices, commentStatus, focusRange, isCurrent, makeComment,
  type Analysis, type Field, type Focus, type Impact, type ReviewComment } from './event-review-state';
import './event-review.css';

const documentId = 'apps/live-language/examples/event-review.rhm';
const draftKey = 'closer-event-review-draft-v1';
const commentsKey = 'closer-event-review-comments-v1';
function load<T,>(key: string, fallback: T): T {
  try { return JSON.parse(localStorage.getItem(key) ?? 'null') ?? fallback; } catch { return fallback; }
}
function ImpactCard({ impact, label }: { impact: Impact; label: string }) {
  return <div className="review-impact-card"><span className="section-kicker">{label}</span>
    <p className="review-revision">Source {impact.sourceHash.slice(0, 8)} · execute on {impact.simulator}</p>
    <h3>Selected pairs</h3><ul>{impact.selectedPairs.length ? impact.selectedPairs.map(p => <li key={p.join(':')}><code>{p.join(' → ')}</code></li>) : <li>No objects selected</li>}</ul>
    <h3>Commands</h3><ul>{impact.commands.length ? impact.commands.map(c => <li key={c}><code>{c}</code></li>) : <li>No commands</li>}</ul>
    <h3>Simulated world</h3><ul>{impact.world.filter(w => w.simulator === impact.simulator).map(w =>
      <li key={`${w.alarm}/${w.simulator}`}><span className={`review-state ${w.state}`}>{w.state}</span> {w.alarm}</li>)}</ul>
  </div>;
}

export default function EventReview() {
  const [source, setSource] = useState('');
  const [diskSource, setDiskSource] = useState('');
  const [hash, setHash] = useState('');
  const [loaded, setLoaded] = useState(false);
  const [pending, setPending] = useState(true);
  const [problem, setProblem] = useState('');
  const [fileMessage, setFileMessage] = useState('');
  const [saving, setSaving] = useState(false);
  const [analysis, setAnalysis] = useState<Analysis | null>(null);
  const [simulator, setSimulator] = useState('simulator-1');
  const [retry, setRetry] = useState(0);
  const [focus, setFocus] = useState<Focus>({ eventId: 'event-1', field: 'role' });
  const [comments, setComments] = useState<ReviewComment[]>(() => load(commentsKey, []));
  const [selectedComment, setSelectedComment] = useState<string | null>(null);
  const [text, setText] = useState('');
  const [proposed, setProposed] = useState('Acc');
  const [step, setStep] = useState(0);
  const [playing, setPlaying] = useState(false);
  const editor = useRef<HTMLTextAreaElement>(null);
  const revision = useRef(0);
  const seeded = useRef(false);
  const current = !pending && !problem && isCurrent(analysis, source, simulator) ? analysis : null;
  const selected = comments.find(c => c.id === selectedComment);
  const focusedEvent = current?.events.find(e => e.id === focus.eventId);
  const range = current ? focusRange(current, focus) : undefined;
  const focusedText = range ? source.slice(range.start, range.end) : '';
  const error = problem || (!pending && analysis?.source === source && !analysis.ok ? analysis.message : '');

  async function readDisk(useDraft = false) {
    try {
      const response = await fetch(`/api/document?id=${encodeURIComponent(documentId)}`);
      const doc = await response.json(); if (!response.ok) throw new Error(doc.message);
      const draft = useDraft ? load<{ source: string; hash: string } | null>(draftKey, null) : null;
      setSource(draft?.source ?? doc.source); setDiskSource(doc.source); setHash(draft?.hash ?? doc.hash);
      setFileMessage(draft && draft.hash !== doc.hash ? 'Disk changed since this draft. Reload before saving.' : '');
      setLoaded(true); setRetry(n => n + 1);
    } catch (e) { setFileMessage((e as Error).message); }
  }
  useEffect(() => { void readDisk(true); }, []);
  useEffect(() => {
    try { localStorage.setItem(commentsKey, JSON.stringify(comments)); }
    catch { setFileMessage('Browser storage is full. Download the review to keep your comments.'); }
  }, [comments]);
  useEffect(() => {
    if (!loaded) return;
    try { localStorage.setItem(draftKey, JSON.stringify({ source, hash })); }
    catch { setFileMessage('Browser storage is full. Save the file to keep your source edits.'); }
  }, [source, hash, loaded]);
  useEffect(() => {
    if (!loaded) return;
    const id = ++revision.current;
    const controller = new AbortController();
    setPending(true); setProblem(''); setStep(0); setPlaying(false);
    const timer = setTimeout(async () => {
      try {
        const response = await fetch('/api/event-review', { method: 'POST', headers: { 'Content-Type': 'application/json' },
          body: JSON.stringify({ source, simulator, revision: id }), signal: controller.signal });
        const result = await response.json();
        if (!response.ok) throw new Error(result.message || 'Event analysis is unavailable.');
        if (!controller.signal.aborted && id === revision.current && result.revision === id) {
          setAnalysis(result); setPending(false);
        }
      } catch (e) { if (!controller.signal.aborted && id === revision.current) { setProblem((e as Error).message); setPending(false); } }
    }, 400);
    return () => { clearTimeout(timer); controller.abort(); };
  }, [source, simulator, loaded, retry]);
  useEffect(() => {
    if (!current || seeded.current || comments.length) return;
    seeded.current = true;
    if (current.events[0]?.role !== 'Subj') return;
    const example = makeComment(current, { eventId: 'event-1', field: 'role' },
      'This alarm should be the object of the silencing event. Should this role be Acc?', 'Acc', 'example-role-review', 'Example feedback');
    setComments([example]); setSelectedComment(example.id);
  }, [current, comments.length]);
  useEffect(() => {
    if (!playing || !current) return;
    const timer = setInterval(() => setStep(n => {
      if (n >= current.trace.length - 1) { setPlaying(false); return n; } return n + 1;
    }), 850);
    return () => clearInterval(timer);
  }, [playing, current]);

  function jump(next = focus) {
    if (!current) return;
    const r = focusRange(current, next); if (!r || !editor.current) return;
    editor.current.focus(); editor.current.setSelectionRange(r.start, r.end);
    editor.current.scrollTop = Math.max(0, (source.slice(0, r.start).split('\n').length - 5) * 23);
  }
  function choose(next: Focus) {
    setFocus(next); setSelectedComment(null); setProposed(choices[next.field][0]); jump(next);
  }
  function openComment(comment: ReviewComment) {
    setSelectedComment(comment.id); setFocus(comment.focus); setProposed(comment.proposed || choices[comment.focus.field][0]); jump(comment.focus);
  }
  function apply(value: string, target = focus) {
    if (!current) return;
    const next = applySuggestion(source, simulator, current, target, value);
    if (next !== null) { setSource(next); setPlaying(false); }
  }
  async function save() {
    setSaving(true); setFileMessage('');
    const sent = source;
    try {
      const response = await fetch('/api/document', { method: 'PUT', headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify({ id: documentId, source: sent, hash }) });
      const doc = await response.json(); if (!response.ok) throw new Error(doc.message);
      setHash(doc.hash); setDiskSource(sent); setFileMessage('Saved to event-review.rhm.');
    } catch (e) { setFileMessage((e as Error).message); } finally { setSaving(false); }
  }
  function exportReview() {
    const blob = new Blob([JSON.stringify({ schema: 'closer.event-review', version: 1, document: documentId,
      comments, current: current ?? { source, simulator, status: 'unverified draft' } }, null, 2)], { type: 'application/json' });
    const url = URL.createObjectURL(blob); const a = document.createElement('a');
    a.href = url; a.download = 'event-review.json'; a.click(); setTimeout(() => URL.revokeObjectURL(url), 1000);
  }
  const { nodes, edges } = useMemo(() => {
    const nodes: Node[] = [], edges: Edge[] = [];
    current?.events.forEach((e, i) => {
      const y = i * 190;
      const eventChosen = focus.eventId === e.id;
      nodes.push({ id: `${e.id}:verb`, position: { x: 0, y: y + 28 }, sourcePosition: Position.Right,
        data: { label: <><small>{e.binding} · {e.id}</small><strong>{e.verb}</strong></> },
        className: `review-event-node ${eventChosen && focus.field === 'verb' ? 'focused' : ''}` });
      for (const [field, value, dy] of [['target', e.target, 0], ['on', e.on, 95]] as const) {
        nodes.push({ id: `${e.id}:${field}`, position: { x: 285, y: y + dy }, targetPosition: Position.Left,
          data: { label: value }, className: `review-object-node ${eventChosen && focus.field === field ? 'focused' : ''}` });
        const fieldId = field === 'target' ? 'role' : 'on';
        const active = eventChosen && focus.field === fieldId;
        edges.push({ id: `${e.id}:${fieldId}`, source: `${e.id}:verb`, target: `${e.id}:${field}`,
          label: field === 'target' ? e.role : 'on', type: 'smoothstep',
          style: { stroke: active ? '#ac6726' : '#809d8b', strokeWidth: active ? 3 : 1.5 },
          labelStyle: { fill: active ? '#8b4b1e' : '#375b48', fontSize: 13, fontWeight: 600 },
          labelBgStyle: { fill: active ? '#f9ecd8' : '#f8faf5' },
          markerEnd: { type: MarkerType.ArrowClosed, color: active ? '#ac6726' : '#809d8b' } });
      }
    });
    return { nodes, edges };
  }, [current, focus]);

  const trace = current?.trace[Math.min(step, current.trace.length - 1)];
  return <MotionConfig reducedMotion="user"><div className="event-review-workspace">
    <div className="workspace-intro"><div><span className="section-kicker">EVENT REVIEW · SOURCE TO CONSEQUENCE</span>
      <h1>Follow a correction through the program.</h1><p>Choose a role, leave a comment, and see what an edit changes.</p></div>
      <div className={`live-status ${!current || current.comparison.status !== 'agrees' ? 'warning' : ''}`} role="status"><span className={pending ? 'pulse' : ''} />
        {pending ? 'Checking the revision…' : current?.comparison.status === 'agrees' ? 'Redex and Closer agree' : current ? 'Redex trace ready' : 'Needs attention'}</div></div>
    <div className="review-grid">
      <section className="review-source" aria-label="Event source editor">
        <div className="review-toolbar"><strong>event-review.rhm</strong><span>{source === diskSource ? 'Saved' : 'Browser draft'}</span>
          <button disabled={!loaded || saving || source === diskSource} onClick={() => void save()}>Save file</button></div>
        <p className="review-help">Edit the verb, Acc/Subj role, alarm or simulator in either declaration. Imports and exports stay fixed in this lesson.</p>
        <textarea ref={editor} aria-label="Rhombus event source" value={source} disabled={!loaded} spellCheck={false}
          autoCapitalize="off" autoCorrect="off" maxLength={12000} onChange={e => setSource(e.target.value.replace(/\r\n?/g, '\n'))}
          onKeyDown={e => { if ((e.metaKey || e.ctrlKey) && e.key === 's') { e.preventDefault(); if (!saving && loaded) void save(); } }} />
        <div className="review-toolbar review-source-footer"><button onClick={() => void readDisk()}>Reload from disk</button>
          <button onClick={() => setRetry(n => n + 1)}>Recheck</button><span>Drafts stay in this browser until saved.</span></div>
        {fileMessage && <p className="review-notice" role="status">{fileMessage}</p>}
        {error && <p className="review-error" role="alert">{error}</p>}
        {current && <div className="review-source-details"><details><summary>Actual macro expansion</summary><pre>{current.expanded}</pre></details>
          <details><summary>Macro definition responsible for these events</summary><p><code>{current.macro.path}</code></p><pre>{current.macro.source}</pre></details></div>}
      </section>
      <section className="review-inspector" aria-label="Event graph and review">
        <div className="review-toolbar"><strong>Event relationships</strong><span>Click an event or connection</span></div>
        {current ? <><div className="review-graph"><ReactFlow nodes={nodes} edges={edges} fitView fitViewOptions={{ padding: .2 }}
          nodesDraggable={false} nodesConnectable={false} onNodeClick={(_, n) => { const [eventId, field] = n.id.split(':'); choose({ eventId, field: field as Field }); }}
          onEdgeClick={(_, e) => { const [eventId, field] = e.id.split(':'); choose({ eventId, field: field as Field }); }}>
          <Background gap={20} color="#e1e8dd" /><Controls showInteractive={false} /></ReactFlow></div>
          <div className="review-focus"><span className="section-kicker">SOURCE OCCURRENCE</span>
            <div className="review-focus-controls"><label>Event<select aria-label="Focused event" value={focus.eventId}
              onChange={e => choose({ ...focus, eventId: e.target.value })}>{current.events.map(e => <option key={e.id} value={e.id}>{e.binding} · {e.verb}</option>)}</select></label>
              <label>Occurrence<select aria-label="Focused occurrence" value={focus.field} onChange={e => choose({ ...focus, field: e.target.value as Field })}>
                <option value="role">Acc / Subj role</option><option value="verb">Event verb</option><option value="target">Alarm</option><option value="on">On simulator</option></select></label>
              <button onClick={() => jump()}>Go to <code>{focusedText}</code></button></div>
            <p>{focusedEvent?.binding} · {focus.field} · revision {current.sourceHash.slice(0, 8)}. This is a semantic role or value; the <code>event</code> macro is in expression space.</p>
          </div></> : <div className="review-await">{pending ? 'Reading syntax, expanding Rhombus and replaying Redex…' : 'Repair the source to restore the current graph. Comments below retain their original revision.'}</div>}
        <div className="review-comments">
          <div className="review-toolbar"><strong>Review comments</strong><button onClick={exportReview}>Download review</button></div>
          {comments.map(comment => <button key={comment.id} className={`review-comment ${selected?.id === comment.id ? 'chosen' : ''}`}
            onClick={() => openComment(comment)}><span>{comment.author} · {comment.focus.eventId}/{comment.focus.field}<em>{commentStatus(comment, current)}</em></span>
            <p>{comment.text}</p><small>Attached to <code>{comment.originalText}</code> · source {comment.baseline.sourceHash.slice(0, 8)}</small></button>)}
          {selected && <div className="review-comment-actions"><p>Original: <code>{selected.originalText}</code>{current && <> → current: <code>{focusedText}</code></>}. The comment records intent; a successful check does not resolve it.</p>
            {selected.proposed && <button disabled={!current || focusedText === selected.proposed} onClick={() => apply(selected.proposed, selected.focus)}>Apply suggestion: {selected.proposed}</button>}
            <button disabled={!current || commentStatus(selected, current) === 'Reviewed'} onClick={() => current && setComments(cs => cs.map(c => c.id === selected.id ? { ...c, reviewedHash: current.sourceHash, reviewedSimulator: simulator } : c))}>Mark reviewed for this revision</button>
          </div>}
          <form className="review-comment-form" onSubmit={e => { e.preventDefault(); if (!current || !text.trim() || comments.length >= 30) return;
            const comment = makeComment(current, focus, text, proposed, crypto.randomUUID());
            setComments(cs => [...cs, comment]); setSelectedComment(comment.id); setText(''); }}>
            <label htmlFor="event-comment">Add feedback on {focusedEvent?.binding ?? focus.eventId} / {focus.field}</label>
            <textarea id="event-comment" value={text} maxLength={2000} placeholder="What should this event or participant mean?" onChange={e => setText(e.target.value)} />
            <div><label>Suggested source edit<select aria-label="Suggested source edit" value={proposed} onChange={e => setProposed(e.target.value)}>
              <option value="">Comment only</option>{choices[focus.field].map(c => <option key={c}>{c}</option>)}</select></label>
              <button disabled={!current || !text.trim() || comments.length >= 30}>Attach comment</button></div>
          </form>
        </div>
      </section>
    </div>
    <section className="review-results" aria-label="Edit consequences">
      <div className="review-results-heading"><div><span className="section-kicker">FOLLOW THE EFFECT</span><h2>What changed?</h2></div>
        <label>Execute on<select aria-label="Execution simulator" value={simulator} onChange={e => setSimulator(e.target.value)}><option>simulator-1</option><option>simulator-2</option></select></label></div>
      <p className="review-help">Both alarms start sounding on each simulator. These are simulated effects. The selected comment keeps the before-edit result.</p>
      <div className="review-impact-grid">{selected ? <ImpactCard impact={selected.baseline} label="WHEN THE COMMENT WAS MADE" /> : <div className="review-await">Select a comment to compare its saved baseline.</div>}
        {current ? <motion.div key={current.sourceHash + simulator} initial={{ opacity: .6 }} animate={{ opacity: 1 }}><ImpactCard impact={current} label="CURRENT CHECKED REVISION" /></motion.div>
          : <div className="review-await">Current results are hidden until this revision is checked.</div>}</div>
      {current && <><div className={`review-comparison ${current.comparison.status}`}>
        <strong>{current.comparison.status === 'agrees' ? '4 pair checks agree with Closer' : current.comparison.status === 'mismatch' ? 'Redex and Closer disagree — investigate before accepting the edit' : 'Closer is not connected'}</strong>
        {current.comparison.message && <p>{current.comparison.message}</p>}
        {current.comparison.record && <><p>Refinement across hypothetical worlds: SilenceTarget ⇒ AnyEventTarget: <b>{current.comparison.record.refinement.forward.result}</b>. Reverse: <b>{current.comparison.record.refinement.reverse.result}</b>.</p>
          <details><summary>Formula, occurrence paths and reverse counterexample</summary><pre>{JSON.stringify({ expanded: current.comparison.record.expanded, occurrences: current.comparison.record.occurrences, reverse: current.comparison.record.refinement.reverse }, null, 2)}</pre></details></>}
      </div>
        <div className="review-trace"><div className="review-toolbar"><strong>Replay the actual Redex trace</strong>
          <button onClick={() => { setStep(0); setPlaying(false); }}>Start</button><button onClick={() => { if (step >= current.trace.length - 1) setStep(0); setPlaying(p => !p); }}>{playing ? 'Pause' : 'Play'}</button>
          <button disabled={step === 0} onClick={() => { setPlaying(false); setStep(n => n - 1); }}>Previous</button>
          <button disabled={step >= current.trace.length - 1} onClick={() => { setPlaying(false); setStep(n => n + 1); }}>Next</button></div>
          <label className="review-scrubber">Step {step + 1} / {current.trace.length}<input aria-label="Redex step" type="range" min={0} max={current.trace.length - 1} value={step}
            onChange={e => { setPlaying(false); setStep(Number(e.target.value)); }} /></label>
          <h3>{trace?.rule}</h3><pre>{trace?.term}</pre>
        </div></>}
    </section>
    <p className="review-footer">Comments are local review records, not training labels. Source anchors use the two fixed declaration identities in this lesson. General macros and cross-file graph review need richer provenance.</p>
  </div></MotionConfig>;
}
