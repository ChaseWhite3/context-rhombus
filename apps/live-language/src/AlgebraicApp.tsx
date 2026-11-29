import { useEffect, useRef, useState } from 'react';
import { motion, MotionConfig } from 'motion/react';
import { occurrenceExamples } from './occurrence-examples';
import './algebraic.css';

type Range = { start: number; end: number };
type Use = { name: string; type: string; range: Range };
type Branch = { code: string; range: Range | null; uses: Use[] };
type BranchKey = 'test' | 'yes' | 'no';
type Analysis = { ok: boolean; source: string; revision: number; message: string; stage: string;
  elapsedMs: number; expanded: string; model: Record<BranchKey, Branch> | null;
  diagnostics: { message: string; range: Range }[];
  runtime: { ok: boolean; result?: string; output?: string; message?: string } | null };
type Stage = 'expand' | 'types' | 'run';
const samples = [{ label: '7', value: 7 }, { label: '−3', value: -3 },
  { label: '"hello"', value: 'hello' }, { label: '#t', value: true }];

async function analyze(source: string, revision: number, action: 'check' | 'run', signal: AbortSignal, sample?: unknown): Promise<Analysis> {
  const response = await fetch('/api/occurrence', { method: 'POST', headers: { 'Content-Type': 'application/json' },
    body: JSON.stringify({ source, revision, action, sample }), signal });
  const data = await response.json();
  if (!response.ok) throw new Error(data.message || 'Typed Racket is unavailable.');
  return data;
}

export default function AlgebraicApp() {
  const [source, setSource] = useState(() => localStorage.getItem('closer-occurrence-source') ?? occurrenceExamples[0].source);
  const [analysis, setAnalysis] = useState<Analysis | null>(null);
  const [pending, setPending] = useState(true);
  const [problem, setProblem] = useState('');
  const [stage, setStage] = useState<Stage>('types');
  const [branch, setBranch] = useState<BranchKey>('test');
  const [sampleIndex, setSampleIndex] = useState(0);
  const [running, setRunning] = useState(false);
  const [runtime, setRuntime] = useState<Analysis['runtime']>(null);
  const [ranSample, setRanSample] = useState('');
  const [retry, setRetry] = useState(0);
  const revision = useRef(0);
  const editor = useRef<HTMLTextAreaElement>(null);
  const runController = useRef<AbortController | null>(null);
  const runSequence = useRef(0);
  const example = occurrenceExamples.find(e => e.source === source);
  const current = !pending && !problem && analysis?.source === source;
  const valid = current && analysis?.ok;
  const model = valid ? analysis.model : null;

  useEffect(() => {
    const id = ++revision.current;
    const controller = new AbortController();
    runController.current?.abort();
    ++runSequence.current;
    setPending(true); setProblem(''); setRuntime(null); setRunning(false);
    localStorage.setItem('closer-occurrence-source', source);
    const timer = setTimeout(async () => {
      try {
        const result = await analyze(source, id, 'check', controller.signal);
        if (!controller.signal.aborted && id === revision.current) { setAnalysis(result); setPending(false); }
      } catch (error) {
        if (!controller.signal.aborted && id === revision.current) {
          setProblem((error as Error).message); setPending(false);
        }
      }
    }, 350);
    return () => { clearTimeout(timer); controller.abort(); runController.current?.abort(); };
  }, [source, retry]);

  function select(range: Range | null) {
    if (!range || !editor.current) return;
    editor.current.focus();
    editor.current.setSelectionRange(range.start, range.end);
    const line = source.slice(0, range.start).split('\n').length;
    editor.current.scrollTop = Math.max(0, (line - 5) * 23);
  }
  function chooseBranch(key: BranchKey) { setBranch(key); select(model?.[key].range ?? null); }
  async function run() {
    if (!valid) return;
    runController.current?.abort();
    const controller = runController.current = new AbortController();
    const id = ++runSequence.current;
    const sourceRevision = revision.current;
    setRunning(true); setRuntime(null); setRanSample(samples[sampleIndex].label);
    try {
      const result = await analyze(source, sourceRevision, 'run', controller.signal, samples[sampleIndex].value);
      if (!controller.signal.aborted && id === runSequence.current && sourceRevision === revision.current) {
        setRuntime(result.runtime ?? { ok: false, message: result.message || 'The program could not run.' });
      }
    } catch (error) {
      if (!controller.signal.aborted && id === runSequence.current) setRuntime({ ok: false, message: (error as Error).message });
    } finally {
      if (!controller.signal.aborted && id === runSequence.current) setRunning(false);
    }
  }
  const shownError = problem || (current && !analysis?.ok ? analysis?.message : '');

  return <MotionConfig reducedMotion="user"><div className="algebraic-workspace">
    <div className="workspace-intro">
      <div><span className="section-kicker">ALGEBRAIC LAB · OCCURRENCE TYPING</span>
        <h1>One value. Different things we know.</h1>
        <p>A macro introduces the branches. Typed Racket checks what each branch can assume.</p></div>
      <div className={`live-status ${pending || !valid ? 'warning' : ''}`} role="status">
        <span className={pending ? 'pulse' : ''} />{pending ? 'Checking types…' : valid ? 'Types checked' : 'Needs attention'}
      </div>
    </div>
    <div className="algebraic-grid">
      <section className="algebraic-source" aria-label="Typed Racket lesson">
        <div className="algebraic-toolbar">
          <select aria-label="Occurrence typing example" value={example?.id ?? 'custom'} onChange={e => {
            const next = occurrenceExamples.find(item => item.id === e.target.value);
            if (next) { setSource(next.source); setBranch('test'); }
          }}>
            {!example && <option value="custom">Your experiment</option>}
            {occurrenceExamples.map(item => <option key={item.id} value={item.id}>{item.name}</option>)}
          </select>
          <button onClick={() => { setSource(occurrenceExamples[0].source); setRetry(n => n + 1); }}>Reset lesson</button>
        </div>
        <div className="algebraic-editor-heading"><span>occurrence.rkt</span><span>EDITABLE · TYPED RACKET</span></div>
        <div className="algebraic-editor">
          <textarea ref={editor} aria-label="Typed Racket source" value={source} spellCheck={false}
            autoCapitalize="off" autoCorrect="off" maxLength={12000}
            onChange={e => setSource(e.target.value.replace(/\r\n?/g, '\n'))}
            onKeyDown={e => { if (e.key === 'Tab') {
              e.preventDefault(); const a = e.currentTarget.selectionStart; const b = e.currentTarget.selectionEnd;
              setSource(source.slice(0, a) + '  ' + source.slice(b));
              requestAnimationFrame(() => editor.current?.setSelectionRange(a + 2, a + 2));
            } }} />
        </div>
        <div className="algebraic-editor-footer"><span>Draft saved in this browser</span><span>{valid ? `${analysis.elapsedMs} ms · revision ${analysis.revision}` : 'Checks after you pause typing'}</span></div>
        <div className="algebraic-lesson">
          <span className="section-kicker">FOLLOW THE SAME BINDING</span>
          <p>{example?.lesson ?? 'Edit the macro or its use. The inferred types and expansion come from the current program.'}</p>
          <div className="algebraic-experiment"><strong>Try a small change</strong><p>{example?.experiment ?? 'Keep an exported measure function with a conditional body to use the branch diagram and sample runner.'}</p></div>
          <p className="algebraic-language-note">This lesson uses <code>#lang typed/racket/base</code>. The types here come from Typed Racket; Rhombus annotations use a different system.</p>
        </div>
      </section>
      <section className="algebraic-inspector" aria-label="Occurrence typing inspector">
        <div className="algebraic-inspector-heading"><span className="section-kicker">FOLLOW THE PROGRAM</span>
          <div className="algebraic-stages" aria-label="Algebraic lab stage">
            {([['expand', '01', 'Expand'], ['types', '02', 'Narrow types'], ['run', '03', 'Run a value']] as const).map(([id, n, label]) =>
              <button key={id} aria-pressed={stage === id} onClick={() => setStage(id)}><small>{n}</small>{' '}{label}</button>)}
          </div>
        </div>
        {pending && <div className="algebraic-notice" role="status">Waiting for this revision’s type check. Earlier types are hidden.</div>}
        {shownError && <div className="algebraic-error" role="alert"><strong>{problem ? 'Analysis unavailable' : 'The checker rejected this program'}</strong>
          <pre>{shownError}</pre>
          {analysis?.diagnostics?.[0] && !problem && <button onClick={() => select(analysis.diagnostics[0].range)}>Show reported location ↗</button>}
          <button onClick={() => setRetry(n => n + 1)}>Check again</button>
        </div>}
        {stage === 'expand' && <div className="algebraic-expansion">
          <h2>After macro expansion.</h2>
          <p>These are the expanded forms of <code>measure</code> that Typed Racket receives before optimization.</p>
          {current && analysis?.expanded ? <pre data-testid="occurrence-expansion">{analysis.expanded}</pre> : <div className="algebraic-placeholder">The current expansion will appear here.</div>}
          <p><code>#%app</code> marks a function application. The test and branch expressions are still code here.</p>
          <button className="algebraic-next" onClick={() => setStage('types')}>Follow the branch facts →</button>
        </div>}
        {stage === 'types' && <div className="algebraic-types">
          <div className="algebraic-type-heading"><h2>What follows from the test?</h2><p>Call the whole test <strong>P</strong>. Follow each branch, then select a type to locate that exact use in the source.</p></div>
          {model ? <>
            <div className="proposition-diagram" aria-label="Proposition branches">
              <button className={`proposition-test ${branch === 'test' ? 'selected' : ''}`} aria-pressed={branch === 'test'} onClick={() => chooseBranch('test')}>
                <span>THE TEST · P</span><code>{model.test.code}</code><small className="proposition-preview">{[...new Set(model.test.uses.map(u => `${u.name}: ${u.type}`))].join(' · ')}</small>
              </button>
              <div className="proposition-wires" aria-hidden="true"><svg viewBox="0 0 400 58" preserveAspectRatio="none"><path d="M200 0 V25 H100 V58 M200 25 H300 V58" /></svg><span>P</span><span>¬P</span></div>
              <div className="proposition-branches">
                {(['yes', 'no'] as const).map(key => <motion.button key={key} layout
                  className={`proposition-branch ${key} ${branch === key ? 'selected' : ''}`} aria-pressed={branch === key} onClick={() => chooseBranch(key)}>
                  <span>{key === 'yes' ? 'TRUE BRANCH' : 'FALSE BRANCH'}</span>
                  <code>{model[key].code}</code>
                  <small className="proposition-preview">{[...new Set(model[key].uses.map(u => `${u.name}: ${u.type}`))].join(' · ')}</small>
                  <small>{key === 'yes' ? 'P holds here' : 'P does not hold here'}</small>
                </motion.button>)}
              </div>
            </div>
            <motion.div layout className="occurrence-types-card" key={branch} initial={{ opacity: .35, y: 5 }} animate={{ opacity: 1, y: 0 }} transition={{ duration: .18 }}>
              <div className="occurrence-types-heading"><strong>{branch === 'test' ? 'Uses inside the test' : branch === 'yes' ? 'Uses in the true branch' : 'Uses in the false branch'}</strong><span>INFERRED BY TYPED RACKET</span></div>
              {model[branch].uses.length ? model[branch].uses.map(use => <button className="occurrence-type-row" key={`${use.range.start}:${use.type}`} onClick={() => select(use.range)}>
                <code>{use.name}</code><span>:</span><code>{use.type}</code><small>line {source.slice(0, use.range.start).split('\n').length} ↗</small>
              </button>) : <p>No inferred parameter uses were reported in this branch.</p>}
              <p>A type belongs to this occurrence. A later use can have a different type when the known facts change.</p>
            </motion.div>
            <div className="algebraic-rule"><span>THE PROPOSITIONAL STEP</span><p><code>Γ, P ⊢ true branch</code><code>Γ, ¬P ⊢ false branch</code></p>
              <p>Γ means the facts already known. These judgments describe how branch checking works; the types above are actual checker results.</p></div>
          </> : !pending && !shownError ? <div className="algebraic-placeholder">This diagram follows a <code>measure</code> function whose expanded body is an <code>if</code>. Your program checked successfully; use Expand to inspect its current shape.</div> : null}
        </div>}
        {stage === 'run' && <div className="algebraic-run">
          <h2>Now give it a value.</h2><p>The checker considered both branches. This call evaluates the program with one input.</p>
          <label htmlFor="occurrence-sample">Argument to <code>measure</code></label>
          <div className="algebraic-run-controls"><select id="occurrence-sample" value={sampleIndex} onChange={e => { setSampleIndex(Number(e.target.value)); setRuntime(null); runController.current?.abort(); ++runSequence.current; setRunning(false); }}>
            {samples.map((sample, i) => <option key={i} value={i}>{sample.label}</option>)}</select>
            <button disabled={!valid || running} onClick={run}>{running ? 'Running…' : 'Run sample'}</button></div>
          {runtime && <div className={`algebraic-runtime ${runtime.ok ? '' : 'failed'}`} role="status"><span>{runtime.ok ? 'RETURNED VALUE' : 'RUNTIME ERROR'}</span>
            <pre>{runtime.ok ? runtime.result : runtime.message}</pre>
            {runtime.ok && <small>from (measure {ranSample})</small>}
            {runtime.output && <pre>{runtime.output}</pre>}
          </div>}
          <p>Changing the sample does not change the function’s static types. Running a sample happens only when you press Run.</p>
        </div>}
      </section>
    </div>
    <footer className="workspace-footer"><span>Local analysis · Racket expansion + Typed Racket’s inferred types</span>
      <a href="https://docs.racket-lang.org/ts-guide/occurrence-typing.html" target="_blank" rel="noreferrer">Occurrence typing guide ↗</a></footer>
  </div></MotionConfig>;
}
