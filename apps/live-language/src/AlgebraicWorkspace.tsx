import { lazy, Suspense, useState } from 'react';
import './algebraic.css';
import './inference.css';
const OccurrenceLab = lazy(() => import('./AlgebraicApp'));
const InferenceLab = lazy(() => import('./InferenceLab'));
export default function AlgebraicWorkspace() {
  const [mode, setMode] = useState<'inference' | 'occurrence'>('inference');
  const [visitedOccurrence, setVisitedOccurrence] = useState(false);
  return <>
    <nav className="algebraic-modes" aria-label="Algebraic lesson"><span>EXPLORE TYPES</span>
      <button aria-pressed={mode === 'inference'} onClick={() => setMode('inference')}>Infer a function</button>
      <button aria-pressed={mode === 'occurrence'} onClick={() => { setMode('occurrence'); setVisitedOccurrence(true); }}>Occurrence typing</button>
    </nav>
    <Suspense fallback={<div className="workspace-loading">Loading the lesson…</div>}>
      <div hidden={mode !== 'inference'}><InferenceLab /></div>
      {visitedOccurrence && <div hidden={mode !== 'occurrence'}><OccurrenceLab /></div>}
    </Suspense>
  </>;
}
