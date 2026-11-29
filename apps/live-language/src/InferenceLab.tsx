import { useEffect, useRef, useState } from 'react';
import { motion, MotionConfig } from 'motion/react';
import { inferenceExamples } from './inference-examples';
import './inference.css';

type Range = { start: number; end: number };
type Binding = { name: string; type: string; binding: string; depth: number; range: Range };
type Bound = { variable: string; lower: string; upper: string };
type Step = { title: string; detail: string; judgment: string; context: Binding[]; constraints: string[]; bounds: Bound[]; range: Range | null };
type Analysis = { ok: boolean; source: string; revision: number; stage: string; message: string; expanded: string;
  type: string; steps: Step[]; constraints: string[]; bounds: Bound[]; elapsedMs: number };

export default function InferenceLab() {
  const [source, setSource] = useState(() => localStorage.getItem('closer-inference-source') ?? inferenceExamples[0].source);
  const [analysis, setAnalysis] = useState<Analysis | null>(null);
  const [pending, setPending] = useState(true);
  const [problem, setProblem] = useState('');
  const [retry, setRetry] = useState(0);
  const [index, setIndex] = useState(0);
  const [view, setView] = useState<'infer' | 'expand' | 'protocol'>('infer');
  const editor = useRef<HTMLTextAreaElement>(null);
  const revision = useRef(0);
  const example = inferenceExamples.find(e => e.source === source);
  const current = !pending && !problem && analysis?.source === source;
  const valid = current && analysis?.ok;
  const step = valid ? analysis.steps[Math.min(index, analysis.steps.length - 1)] : undefined;
  useEffect(() => {
    const id = ++revision.current;
    const controller = new AbortController();
    setPending(true); setProblem(''); setIndex(0);
    localStorage.setItem('closer-inference-source', source);
    const timer = setTimeout(async () => {
      try {
        const response = await fetch('/api/inference', { method: 'POST', headers: { 'Content-Type': 'application/json' },
          body: JSON.stringify({ source, revision: id }), signal: controller.signal });
        const result = await response.json();
        if (!response.ok) throw new Error(result.message || 'Inference is unavailable.');
        if (!controller.signal.aborted && id === revision.current) { setAnalysis(result); setPending(false); }
      } catch (error) {
        if (!controller.signal.aborted && id === revision.current) { setProblem((error as Error).message); setPending(false); }
      }
    }, 350);
    return () => { clearTimeout(timer); controller.abort(); };
  }, [source, retry]);
  function select(range: Range | null, focus = true) {
    if (!range || !editor.current) return;
    if (focus) editor.current.focus();
    editor.current.setSelectionRange(range.start, range.end);
    editor.current.scrollTop = Math.max(0, (source.slice(0, range.start).split('\n').length - 5) * 23);
  }
  function move(next: number) {
    setIndex(next);
    select(analysis?.steps[next]?.range ?? null, false);
  }
  const error = problem || (current && !analysis?.ok ? analysis?.message : '');
  return <MotionConfig reducedMotion="user"><div className="algebraic-workspace inference-workspace">
    <div className="workspace-intro">
      <div><span className="section-kicker">ALGEBRAIC LAB · TYPE INFERENCE</span>
        <h1>What must this function accept?</h1>
        <p>Start with unknowns. Follow the context, then collect the requirements of each call.</p></div>
      <div className={`live-status ${!valid ? 'warning' : ''}`} role="status"><span className={pending ? 'pulse' : ''} />
        {pending ? 'Inferring…' : valid ? 'Constraints checked' : 'Needs attention'}</div>
    </div>
    <div className="algebraic-grid">
      <section className="algebraic-source" aria-label="Rhombus inference lesson">
        <div className="algebraic-toolbar">
          <select aria-label="Inference example" value={example?.id ?? 'custom'} onChange={e => {
            const next = inferenceExamples.find(item => item.id === e.target.value); if (next) setSource(next.source);
          }}>
            {!example && <option value="custom">Your experiment</option>}
            {inferenceExamples.map(e => <option key={e.id} value={e.id}>{e.name}</option>)}
          </select>
          <button onClick={() => { setSource(inferenceExamples[0].source); setRetry(n => n + 1); }}>Reset lesson</button>
        </div>
        <div className="algebraic-editor-heading"><span>inference.rhm</span><span>EDITABLE · RHOMBUS</span></div>
        <div className="algebraic-editor"><textarea ref={editor} aria-label="Rhombus inference source" value={source}
          spellCheck={false} autoCapitalize="off" autoCorrect="off" maxLength={12000}
          onChange={e => setSource(e.target.value.replace(/\r\n?/g, '\n'))}
          onKeyDown={e => { if (e.key === 'Tab') {
            e.preventDefault(); const a = e.currentTarget.selectionStart; const b = e.currentTarget.selectionEnd;
            setSource(source.slice(0, a) + '  ' + source.slice(b));
            requestAnimationFrame(() => editor.current?.setSelectionRange(a + 2, a + 2));
          } }} /></div>
        <div className="algebraic-editor-footer"><span>Draft saved in this browser</span>
          <span>{valid ? `${analysis.elapsedMs} ms · revision ${analysis.revision}` : 'Infers after you pause typing'}</span></div>
        <div className="algebraic-lesson"><span className="section-kicker">READ THE NOTATION</span>
          <p>{example?.lesson ?? 'Define subject using functions, calls, literals, local definitions, and if. Its expanded body drives the inference trace.'}</p>
          <div className="inference-legend"><code>Γ ⊢ e : τ</code><span>In context Γ, expression e has type τ.</span>
            <code>A &lt;: B</code><span>Every value of A is allowed by B.</span>
            <code>∨ / ∧</code><span>Union of possibilities / intersection of requirements.</span></div>
          <div className="algebraic-experiment"><strong>Try a small change</strong><p>{example?.experiment ?? 'Make a small edit, then follow the new constraints.'}</p></div>
          <p className="algebraic-language-note">Real Rhombus expansion + our small inference checker. This is a monomorphic teaching fragment, not Fred Fu’s Typed Rhombus prototype. Types shown retain their constraints; they are not simplified principal types.</p>
        </div>
      </section>
      <section className="algebraic-inspector" aria-label="Inference inspector">
        <div className="algebraic-inspector-heading"><span className="section-kicker">FROM SYNTAX TO REQUIREMENTS</span>
          <div className="algebraic-stages" aria-label="Inference stage">
            <button aria-pressed={view === 'infer'} onClick={() => setView('infer')}>Follow inference</button>
            <button aria-pressed={view === 'expand'} onClick={() => setView('expand')}>Expanded code</button>
            <button aria-pressed={view === 'protocol'} onClick={() => setView('protocol')}>The protocol</button>
          </div>
        </div>
        {pending && <div className="algebraic-notice" role="status">Analyzing this revision. Earlier constraints are hidden.</div>}
        {error && <div className="algebraic-error" role="alert"><strong>{problem ? 'Analysis unavailable' : analysis?.stage === 'expand' ? 'Rhombus could not expand this edit' : 'The lesson checker could not infer this body'}</strong>
          <pre>{error}</pre><button onClick={() => setRetry(n => n + 1)}>Try again</button></div>}
        {view === 'infer' && <div className="inference-trace">
          {valid && step ? <>
            <div className="inference-result"><span>CONSTRAINED TYPE OF SUBJECT</span><code data-testid="inference-type">{analysis.type}</code>
              <small>Read this together with the bounds collected below.</small></div>
            <div className="inference-controls"><button disabled={index === 0} aria-label="Previous inference step" onClick={() => move(index - 1)}>←</button>
              <span>Step {index + 1} / {analysis.steps.length}</span>
              <button disabled={index >= analysis.steps.length - 1} aria-label="Next inference step" onClick={() => move(index + 1)}>→</button>
              <button className="inference-last" onClick={() => move(analysis.steps.length - 1)}>All bounds ↓</button></div>
            <input className="inference-slider" aria-label="Inference step" type="range" min={0} max={analysis.steps.length - 1}
              value={index} onChange={e => move(Number(e.target.value))} />
            <motion.div key={`${analysis.revision}-${index}`} initial={{ opacity: 0 }} animate={{ opacity: 1 }} transition={{ duration: .16 }}>
              <h2>{step.title}</h2><p className="inference-detail">{step.detail}</p>
              {step.judgment && <div className="inference-judgment"><code>{step.judgment}</code></div>}
              <div className="inference-context"><div className="inference-card-heading"><strong>Γ</strong><span>CONTEXT AT THIS STEP</span></div>
                {step.context.length ? step.context.map(b => {
                  const repeated = step.context.some(other => other.name === b.name && other.binding !== b.binding);
                  return <button key={b.binding} className="inference-binding" onClick={() => select(b.range)}>
                    <code>{b.name} : {b.type}</code><small>{repeated ? 'distinct binding · ' : ''}function depth {b.depth} ↗</small></button>;
                }) : <p>∅ — no local bindings in this context.</p>}
                <small>Γ lists type assumptions. Depth counts nested functions, not hygiene scopes. Equal spellings keep distinct binding identities.</small>
              </div>
              <div className="inference-constraints"><span className="section-kicker">CONSTRAINTS SO FAR</span>
                {step.constraints.length ? step.constraints.map((c, i) => <code key={c} className={i === step.constraints.length - 1 ? 'latest' : ''}>{c}</code>) : <p>No calls or branch joins have imposed a requirement yet.</p>}</div>
              <div className="inference-bounds"><span className="section-kicker">BOUNDS AT THIS STEP</span>
                <div className="inference-table-scroll"><table><thead><tr><th>Unknown</th><th>Lower · possibilities</th><th>Upper · requirements</th></tr></thead>
                  <tbody>{step.bounds.map(b => <tr key={b.variable}><th>{b.variable}</th><td>{b.lower}</td><td>{b.upper}</td></tr>)}</tbody></table></div>
                <p>Lower &lt;: unknown &lt;: upper. ⊥ means no lower evidence; ⊤ means no upper restriction. Bounds stay symbolic.</p></div>
            </motion.div>
          </> : !pending && !error && <p className="algebraic-placeholder">A supported subject will produce a trace here.</p>}
        </div>}
        {view === 'expand' && <div className="algebraic-expansion"><h2>What the checker receives.</h2>
          <p>This is the actual expanded initializer of <code>subject</code>, following generated top-level aliases. Rhombus introduces local bindings for parameters; <code>#%app</code> marks a call.</p>
          {current && analysis?.expanded ? <pre data-testid="inference-expansion">{analysis.expanded}</pre> : <div className="algebraic-placeholder">The current expansion will appear here.</div>}
          <p>Our pass preserves lexical identities through those aliases. It never runs the function. Expansion does run macro transformers.</p>
          <button className="algebraic-next" onClick={() => setView('infer')}>Follow the inferred requirements →</button></div>}
        {view === 'protocol' && <div className="inference-protocol"><h2>Where a checker can attach.</h2>
          <ol><li><strong>Shrubbery</strong><p>The reader groups text, parentheses, blocks, and operators. Their language meaning is still to be resolved.</p></li>
            <li><strong>Enforestation + expansion</strong><p>The enclosing form selects a space and phase. Lexical lookup finds a prefix or infix transformer. Precedence controls how much an operator consumes.</p></li>
            <li><strong>Expansion + remaining terms</strong><p>The transformer returns replacement syntax (possibly already parsed) and an unconsumed tail. Parsing continues with that result.</p></li>
            <li><strong>Expanded Racket → this lesson’s inference</strong><p>Our checker walks the expanded body, resolves the actual bindings, and collects subtype constraints. The steps shown here belong to this checker, not a recording of Rhombus’s expansion protocol.</p></li></ol>
          <div className="algebraic-experiment"><strong>Binding macros have another protocol</strong><p>An infoer communicates bindings and static information. The oncer, matcher, committer, and binder generate the preparation, matching, commitment, and binding code. Static information is an extension mechanism; it is not by itself a type inference solver.</p></div>
          <p>Standard Rhombus static information differs from a complete static type system. A deeper integration could attach inferred information during expansion; this first lesson analyzes after expansion.</p>
          <div className="inference-links"><a href="https://docs.racket-lang.org/rhombus-model/parsing.html" target="_blank" rel="noreferrer">Rhombus parsing protocol ↗</a>
            <a href="https://docs.racket-lang.org/rhombus-model/bind-macro-protocol.html" target="_blank" rel="noreferrer">Binding macro protocol ↗</a>
            <a href="https://docs.racket-lang.org/rhombus-model/static-info.html" target="_blank" rel="noreferrer">Static information ↗</a></div>
        </div>}
      </section>
    </div>
    <footer className="workspace-footer"><span>Functions · application · literals · local bindings · branch unions. No let polymorphism, records, or occurrence narrowing in this fragment.</span>
      <a href="https://con.racket-lang.org/2026/" target="_blank" rel="noreferrer">Fred Fu’s talk ↗</a>
      <a href="https://cse.hkust.edu.hk/~parreaux/publication/icfp20/" target="_blank" rel="noreferrer">Algebraic subtyping background ↗</a></footer>
  </div></MotionConfig>;
}
