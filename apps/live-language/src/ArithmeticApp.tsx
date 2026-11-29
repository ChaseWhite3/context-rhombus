import { memo, useEffect, useMemo, useRef, useState } from 'react';
import { Background, Controls, Handle, Position, ReactFlow, ReactFlowProvider,
  useReactFlow, type Edge, type Node, type NodeProps } from '@xyflow/react';
import { AnimatePresence, motion, MotionConfig } from 'motion/react';
import '@xyflow/react/dist/style.css';
import './style.css';

type Tree = { id: string; kind: 'number' | 'operation'; label: string; value: string; children: Tree[] };
type Expansion = { rule: string; before: string; after: string; range: { start: number; end: number } };
type Step = { index: number; nodeId: string; instruction: string[]; before: string[]; after: string[] };
type Analysis = { ok: boolean; revision: number; source: string; events: Expansion[]; elapsedMs: number;
  root: Tree; tree: unknown; trace: Step[]; result: string; stack: string[]; stage?: string; message?: string };
type Mode = 'tree' | 'expansion' | 'execution';
type SyntaxNode = Node<{ tree: Tree; active: boolean; completed: boolean; execution: boolean }, 'syntax'>;

const examples = [
  { name: 'Nested subtraction', source: '10 - (2 + 3)' },
  { name: 'Multiply a group', source: '2 * (3 + 4)' },
  { name: 'Operand order', source: '3 - 10' },
  { name: 'Two branches', source: '(8 - 3) * (2 + 4)' },
];
const symbols: Record<string, string> = { add: '+', subtract: '−', multiply: '×' };

const TreeNode = memo(function TreeNode({ data }: NodeProps<SyntaxNode>) {
  const { tree, active, completed, execution } = data;
  return <div className={`syntax-node ${tree.kind} ${active ? 'active' : ''} ${completed ? 'completed' : ''}`}>
    <Handle type="target" position={Position.Top} isConnectable={false} />
    <span className="node-kind">{tree.kind === 'number' ? 'number' : 'operation'}</span>
    <span className="node-label">{symbols[tree.label] && <span className="operator-symbol">{symbols[tree.label]}</span>}{tree.label}</span>
    {execution && completed && <span className="node-value">→ {tree.value}</span>}
    {tree.children.length > 0 && <Handle type="source" position={Position.Bottom} isConnectable={false} />}
  </div>;
});
const nodeTypes = { syntax: TreeNode };

function Graph({ tree, trace, step, execution }: { tree: Tree; trace: Step[]; step: number; execution: boolean }) {
  const flow = useReactFlow();
  const container = useRef<HTMLDivElement>(null);
  const graph = useMemo(() => {
    const nodes: SyntaxNode[] = [];
    const edges: Edge[] = [];
    let leaf = 0;
    const done = new Set(execution ? trace.slice(0, step).map(s => s.nodeId) : []);
    const active = execution ? trace[step - 1]?.nodeId : null;
    function walk(t: Tree, depth: number): number {
      const xs = t.children.map(child => walk(child, depth + 1));
      const x = xs.length ? (xs[0] + xs[xs.length - 1]) / 2 : leaf++ * 178;
      nodes.push({ id: t.id, type: 'syntax', position: { x, y: depth * 130 },
        data: { tree: t, active: t.id === active, completed: done.has(t.id), execution },
        draggable: false, selectable: false });
      t.children.forEach((child, index) => edges.push({ id: `${t.id}-${child.id}`, source: t.id, target: child.id,
        label: index === 0 ? 'left' : 'right', type: 'smoothstep',
        style: { stroke: done.has(child.id) ? '#248271' : '#a8b4ad', strokeWidth: done.has(child.id) ? 2 : 1.5 },
        labelStyle: { fill: '#748078', fontSize: 11 }, labelBgStyle: { fill: '#f8f9f6' } }));
      return x;
    }
    walk(tree, 0);
    return { nodes, edges, shape: nodes.map(n => `${n.id}:${n.position.x}:${n.position.y}`).join('|') };
  }, [tree, trace, step, execution]);
  useEffect(() => {
    let timer: ReturnType<typeof setTimeout>;
    const fit = () => {
      clearTimeout(timer);
      timer = setTimeout(() => flow.fitView({ padding: .22, maxZoom: 1.2,
        duration: matchMedia('(prefers-reduced-motion: reduce)').matches ? 0 : 220 }), 60);
    };
    const observer = new ResizeObserver(fit);
    if (container.current) observer.observe(container.current);
    fit();
    return () => { clearTimeout(timer); observer.disconnect(); };
  }, [graph.shape, flow]);
  return <div ref={container} style={{ width: '100%', height: '100%' }}><ReactFlow nodes={graph.nodes} edges={graph.edges} nodeTypes={nodeTypes}
    nodesConnectable={false} nodesDraggable={false} elementsSelectable={false} fitView
    fitViewOptions={{ padding: .22, maxZoom: 1.2 }} minZoom={.15} maxZoom={1.8}
    panOnScroll zoomOnDoubleClick={false} aria-label="Constructed arithmetic tree">
    <Background color="#d9e0d9" gap={24} size={1} />
    <Controls showInteractive={false} position="bottom-right" />
  </ReactFlow></div>;
}

function treeNotation(tree: Tree): string {
  return tree.kind === 'number' ? tree.label : `[#'${tree.label}, ${tree.children.map(treeNotation).join(', ')}]`;
}

function Stack({ trace, step }: { trace: Step[]; step: number }) {
  const ids: string[] = [];
  for (const item of trace.slice(0, step)) {
    if (item.instruction[0] !== 'PUSH') ids.splice(0, 2);
    ids.unshift(item.nodeId);
  }
  const values = trace[step - 1]?.after || [];
  return <div className="stack-area">
    <div className="stack-label"><span>STACK</span><span>top ↓</span></div>
    <div className="stack-values" aria-label="Stack, top first" aria-live="polite">
      <AnimatePresence initial={false} mode="popLayout">
        {values.map((value, i) => <motion.div layout key={ids[i]} className={`stack-value ${i === 0 ? 'top' : ''}`}
          initial={{ opacity: 0, x: 16 }} animate={{ opacity: 1, x: 0 }} exit={{ opacity: 0, x: -16 }}
          transition={{ duration: .22 }}><span>{value}</span>{i === 0 && <small>top</small>}</motion.div>)}
      </AnimatePresence>
      {!values.length && <div className="empty-stack">Empty stack</div>}
    </div>
  </div>;
}

export default function ArithmeticApp() {
  const [source, setSource] = useState(() => localStorage.getItem('closer-expression') || examples[0].source);
  const [snapshot, setSnapshot] = useState<Analysis | null>(null);
  const [latest, setLatest] = useState<Analysis | null>(null);
  const [problem, setProblem] = useState('');
  const [pending, setPending] = useState(true);
  const [mode, setMode] = useState<Mode>('tree');
  const [step, setStep] = useState(0);
  const [eventIndex, setEventIndex] = useState(0);
  const [playing, setPlaying] = useState(false);
  const [languageRevision, setLanguageRevision] = useState(0);
  const [macroSource, setMacroSource] = useState('');
  const sequence = useRef(0);
  const current = snapshot?.source === source && latest?.ok && !pending && !problem;
  const expansions = latest?.events || snapshot?.events || [];
  const expansion = expansions[Math.min(eventIndex, Math.max(0, expansions.length - 1))];

  useEffect(() => {
    const events = new EventSource('/api/changes');
    events.onmessage = e => setLanguageRevision(Number(e.data));
    return () => events.close();
  }, []);
  useEffect(() => {
    fetch('/api/language').then(r => r.json()).then(data => setMacroSource(data.source)).catch(() => {});
  }, [languageRevision]);
  useEffect(() => {
    const revision = ++sequence.current;
    const controller = new AbortController();
    setPending(true);
    setProblem('');
    setPlaying(false);
    localStorage.setItem('closer-expression', source);
    const timer = setTimeout(async () => {
      try {
        const response = await fetch('/api/analyze', { method: 'POST', headers: { 'Content-Type': 'application/json' },
          body: JSON.stringify({ source, revision }), signal: controller.signal });
        const data = await response.json();
        if (controller.signal.aborted || revision !== sequence.current) return;
        if (!response.ok) throw new Error(data.message || 'The language process is unavailable.');
        setLatest(data);
        setEventIndex(0);
        if (data.ok) { setSnapshot(data); setStep(0); }
        else setProblem(data.message || 'This expression is incomplete.');
      } catch (error) {
        if (controller.signal.aborted || revision !== sequence.current) return;
        setProblem(error instanceof Error ? error.message : 'Unable to analyze.');
      } finally {
        if (!controller.signal.aborted && revision === sequence.current) setPending(false);
      }
    }, 160);
    return () => { clearTimeout(timer); controller.abort(); };
  }, [source, languageRevision]);
  useEffect(() => {
    if (!playing || !snapshot) return;
    if (step >= snapshot.trace.length) { setPlaying(false); return; }
    const timer = setTimeout(() => setStep(s => s + 1), 720);
    return () => clearTimeout(timer);
  }, [playing, step, snapshot]);

  const activeStep = snapshot?.trace[step - 1];
  const resultAgrees = snapshot?.result === snapshot?.stack[0];
  const status = pending ? 'Analyzing' : problem ? 'Needs attention' : 'Live';
  const errorSummary = problem.replace(/^.*live-input\.rhm:\d+:\d+:\s*/, '').split('\n')[0];

  return <MotionConfig reducedMotion="user"><div className="app-shell">
    <header className="topbar">
      <div className="brand"><span className="brand-mark">c.</span><div><strong>closer</strong><span>language workbench</span></div></div>
      <div className="project-path"><span>01</span> Toy arithmetic <span className="path-divider">/</span> Rhombus</div>
      <div className={`live-status ${problem ? 'warning' : ''}`} role="status"><span className={pending ? 'pulse' : ''} />{status}</div>
    </header>
    <main>
      <aside className="source-pane">
        <div className="section-kicker">CODE FIRST</div>
        <h1>Watch the language<br /> do its work.</h1>
        <p className="intro">Change an expression. Follow the macro, the tree, and the machine.</p>
        <label className="field-label" htmlFor="example">Start with an example</label>
        <select id="example" value={examples.some(e => e.source === source) ? source : ''} onChange={e => setSource(e.target.value)}>
          <option value="" disabled>Custom expression</option>
          {examples.map(e => <option key={e.name} value={e.source}>{e.name}</option>)}
        </select>
        <div className="editor">
          <div className="editor-bar"><span>live-input.rhm</span><span>RHOMBUS</span></div>
          <div className="editor-code"><div className="editor-line"><span className="line-no">1</span><span className="code-comment">// Try changing an operand</span></div>
            <div className="editor-line"><span className="line-no">2</span><span className="code-call">translate(</span></div>
            <div className="editor-line expression-line"><span className="line-no">3</span><textarea aria-label="Arithmetic expression" spellCheck={false} maxLength={500} value={source}
              onChange={e => setSource(e.target.value)} rows={3} /></div>
            <div className="editor-line"><span className="line-no">4</span><span className="code-call">)</span></div></div>
          <div className="editor-footer"><span>Saved in this browser</span><span>{source.length}/500</span></div>
        </div>
        <p className="grammar-note">Numbers, <code>+</code>, <code>−</code>, <code>*</code>. Put nested operations in parentheses: <code>2 * (3 + 4)</code>.</p>
        {problem && <div className="diagnostic" role="alert"><strong>{latest?.stage === 'grammar' ? 'A little more grouping' : 'This edit needs attention'}</strong><p>{errorSummary}</p><details><summary>Full diagnostic</summary><pre>{problem}</pre></details></div>}
        <div className={`result-card ${!current ? 'outdated' : ''}`}>
          <div className="result-heading">{current ? 'RESULT' : snapshot ? 'LAST SUCCESSFUL RESULT' : 'WAITING FOR A RESULT'}<span>{snapshot ? `run ${snapshot.revision}` : '—'}</span></div>
          <div className="result-number">{snapshot?.result ?? '—'}</div>
          <div className="result-caption">{snapshot ? resultAgrees ? 'Interpreter and stack machine agree.' : 'Interpreter and stack machine differ.' : 'The local Rhombus process is starting.'}</div>
          {snapshot && <div className="timing">{Math.round(snapshot.elapsedMs)} ms <span>expand + execute · excludes startup and debounce</span></div>}
        </div>
        <details className="macro-source"><summary>The macro behind this expression <span>↗</span></summary>
          <p>Edit <code>tutorials/1-toy-requirement/translate.rhm</code> in your editor. This view refreshes when it is saved.</p><pre>{macroSource}</pre></details>
        <div className="source-footnote">Local Racket process <span>·</span> Actual Rhombus expansion</div>
      </aside>

      <section className="inspect-pane" aria-label="Language inspection">
        <div className="inspect-header"><div><span className="section-kicker">FOLLOW ONE EXPRESSION</span><h2>{mode === 'tree' ? 'The constructed tree' : mode === 'expansion' ? 'Inside the macro' : 'On the stack machine'}</h2></div>
          <div className="mode-tabs" aria-label="Inspection view">{(['tree', 'expansion', 'execution'] as Mode[]).map((m, i) => <button key={m} aria-pressed={mode === m} onClick={() => { setMode(m); setPlaying(false); }}><span>0{i + 1}</span>{m[0].toUpperCase() + m.slice(1)}</button>)}</div>
        </div>
        {!current && snapshot && <div className="stale-banner" role="status">{pending ? 'Analyzing your edit.' : 'The current edit has no successful run.'} Tree and execution show <code>{snapshot.source}</code> from run {snapshot.revision}.</div>}
        {mode === 'expansion' ? <div className="expansion-view">
          <div className="view-caption">Recorded during macro expansion. These are syntax transformations.</div>
          {latest && <div className="trace-version">Trace for <code>{latest.source}</code>{!latest.ok && <span> · partial trace before the error</span>}{pending && <span> · previous edit, updating</span>}</div>}
          {expansions.length ? <><div className="event-strip" aria-label="Expansion events">{expansions.map((event, index) => <button key={index} aria-pressed={index === eventIndex} onClick={() => setEventIndex(index)}><span>{index + 1}</span>{event.rule}</button>)}</div>
            <AnimatePresence mode="wait" initial={false}><motion.div key={`${latest?.revision}-${eventIndex}`} className="rewrite" initial={{ opacity: 0, y: 5 }} animate={{ opacity: 1, y: 0 }} exit={{ opacity: 0, y: -5 }} transition={{ duration: .13 }}>
              <div className="rewrite-box"><span>MACRO INPUT</span><pre>{expansion?.before}</pre></div>
              <div className="rewrite-connector"><span>↓</span><code>{expansion?.rule}</code><span>rule returns syntax</span></div>
              <div className="rewrite-box output"><span>GENERATED SYNTAX</span><pre>{expansion?.after}</pre></div>
              <div className="captured-source">Source span <code>{latest?.source.slice(expansion?.range.start, expansion?.range.end)}</code></div>
            </motion.div></AnimatePresence>
            <p className="stage-explanation">The macro produces code that constructs a description. The interpreter later gives that description its arithmetic meaning.</p></> : <div className="empty-view">{pending ? 'Waiting for expansion…' : 'No expansion events were reached for this edit.'}</div>}
        </div> : snapshot ? <>
          <div className="graph-caption"><span><span className="legend-dot" />{mode === 'execution' ? 'Highlight follows the executed instruction' : 'Edges connect each operation to its operands'}</span><span>scroll to pan · pinch to zoom</span></div>
          <div className={`graph ${mode === 'execution' ? 'execution-graph' : ''}`}><ReactFlowProvider><Graph tree={snapshot.root} trace={snapshot.trace} step={step} execution={mode === 'execution'} /></ReactFlowProvider></div>
          {mode === 'tree' ? <div className="description-panel"><div className="panel-title">THE TREE AS DATA<span>runtime construction</span></div><pre>{treeNotation(snapshot.root)}</pre><p>The operation names are symbols in a list. This is the input to both <code>run</code> and <code>compile_tree</code>.</p></div> : <div className="execution-panel">
            <div className="playback"><div><button aria-label="Previous instruction" disabled={step === 0} onClick={() => { setPlaying(false); setStep(s => s - 1); }}>←</button><button className="play-button" onClick={() => { if (step === snapshot.trace.length) setStep(0); setPlaying(p => !p); }}>{playing ? 'Pause' : step === snapshot.trace.length ? 'Replay' : 'Play trace'}</button><button aria-label="Next instruction" disabled={step === snapshot.trace.length} onClick={() => { setPlaying(false); setStep(s => s + 1); }}>→</button></div><span>Recorded run · {step} / {snapshot.trace.length}</span></div>
            <input aria-label="Execution step" type="range" min={0} max={snapshot.trace.length} value={step} onChange={e => { setPlaying(false); setStep(Number(e.target.value)); }} />
            <div className="machine-columns"><div className="instruction-area"><div className="panel-title">INSTRUCTIONS<span>execute top to bottom</span></div><ol>{snapshot.trace.map((item, index) => <li key={item.nodeId}><button className={index === step - 1 ? 'selected' : index < step ? 'done' : ''} aria-label={`After instruction ${index + 1}: ${item.instruction.join(' ')}`} onClick={() => { setPlaying(false); setStep(index + 1); }}><span className="instruction-number">{String(index + 1).padStart(2, '0')}</span><code>{item.instruction.join(' ')}</code><span>{index < step ? '✓' : ''}</span></button></li>)}</ol></div><Stack trace={snapshot.trace} step={step} /></div>
            <div className="execution-note" aria-live="polite">{!activeStep ? 'Start with an empty stack. Each PUSH adds a value at the top.' : activeStep.instruction[0] === 'PUSH' ? `Push ${activeStep.instruction[1]} onto the top of the stack.` : `Pop right = ${activeStep.before[0]}, then left = ${activeStep.before[1]}. Push ${activeStep.after[0]}.`}</div>
          </div>}
        </> : <div className="empty-view">{pending ? 'Starting the language process…' : 'Enter a complete expression to see its tree.'}</div>}
      </section>
    </main>
    <footer className="app-footer"><span>Closer / experiment 001</span><span>Source → expansion → description → instructions → execution</span><span>Racket + Rhombus</span></footer>
  </div></MotionConfig>;
}


