import { lazy, Suspense, useState } from 'react';
import { createRoot } from 'react-dom/client';
import '@xyflow/react/dist/style.css';
import './style.css';
import './workspace.css';
const BindingsWorkspace = lazy(() => import('./BindingsWorkspace'));
const ArithmeticApp = lazy(() => import('./ArithmeticApp'));
const AlgebraicApp = lazy(() => import('./AlgebraicWorkspace'));
const EventReview = lazy(() => import('./EventReview'));
function App() {
  const [mode, setMode] = useState<'bindings' | 'arithmetic' | 'algebraic' | 'events'>('bindings');
  const [visitedArithmetic, setVisitedArithmetic] = useState(false);
  const [visitedAlgebraic, setVisitedAlgebraic] = useState(false);
  const [visitedEvents, setVisitedEvents] = useState(false);
  return <div className="app-shell">
    <header className="workspace-topbar"><div className="brand"><span className="brand-mark">c.</span><div><strong>closer</strong><span>language workbench</span></div></div>
      <nav className="workspace-tabs" aria-label="Workbench view"><button aria-pressed={mode === 'bindings'} onClick={() => setMode('bindings')}>Bindings</button><button aria-pressed={mode === 'arithmetic'} onClick={() => { setVisitedArithmetic(true); setMode('arithmetic'); }}>Arithmetic lab</button><button aria-pressed={mode === 'algebraic'} onClick={() => { setVisitedAlgebraic(true); setMode('algebraic'); }}>Algebraic lab</button><button aria-pressed={mode === 'events'} onClick={() => { setVisitedEvents(true); setMode('events'); }}>Event review</button></nav><span className="local-label">LOCAL WORKSPACE</span></header>
    <Suspense fallback={<div className="workspace-loading">Loading the workbench…</div>}>
      <div hidden={mode !== 'bindings'}><BindingsWorkspace /></div>
      {visitedArithmetic && <div hidden={mode !== 'arithmetic'} className="arithmetic-workspace"><ArithmeticApp /></div>}
      {visitedAlgebraic && <div hidden={mode !== 'algebraic'}><AlgebraicApp /></div>}
      {visitedEvents && <div hidden={mode !== 'events'}><EventReview /></div>}
    </Suspense>
  </div>;
}
createRoot(document.getElementById('root')!).render(<App />);
