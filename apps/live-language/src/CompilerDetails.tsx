import { locationKey, type Binding, type CompilerDetails as Details, type Expansion, type LiteralInspection, type Registration, type SourceLocation } from './LspEditor';

const lineLabel = (loc: SourceLocation) => `${decodeURIComponent(loc.uri.split('/').at(-1) || '')}:${loc.range.start.line + 1}:${loc.range.start.character + 1}`;
export const spaceLabel = (space: string) => ({ expression: 'Expression', 'rhombus/bind': 'Binding', 'rhombus/annot': 'Annotation', 'rhombus/statinfo': 'Static information', 'rhombus/repet': 'Repetition' }[space] || space);
const sameLocation = (a: SourceLocation, b: SourceLocation) => locationKey(a) === locationKey(b);
const beforeOrEqual = (a: { line: number; character: number }, b: { line: number; character: number }) => a.line < b.line || (a.line === b.line && a.character <= b.character);

function Status({ details }: { details?: Details }) {
  return <p className="compiler-status" role="status">{!details || details.state === 'loading' ? 'Reading compiler registrations and expansion origins…' : details.message}</p>;
}

function SelectedOccurrence({ binding, registration, expandedUse }: { binding: Binding; registration?: Registration; expandedUse: boolean }) {
  const definesName = sameLocation(binding.selected, binding.definition);
  const variable = registration?.kind === 'variable';
  const macro = registration?.kind === 'transformer';
  // A variable's defining occurrence is a binding site, even though the
  // resulting name is registered in expression space. For macro uses, report
  // a parsing position only when the expander retained that actual use.
  const position = definesName && variable ? 'Binding'
    : !definesName && expandedUse && registration ? spaceLabel(registration.space) : null;
  const role = definesName ? (variable ? 'Introduces a variable' : macro ? 'Macro definition' : 'Definition')
    : variable ? 'Variable reference' : macro ? 'Macro use' : 'Reference';
  return <div className="selected-occurrence" aria-label="Selected occurrence">
    <div className="section-kicker">SELECTED OCCURRENCE</div>
    <div className="occurrence-facts">
      {position && <div><span>Position</span><strong className={`position-chip ${position === 'Binding' ? 'binding-position' : ''}`}>{position}</strong></div>}
      <div><span>Role</span><strong>{role}</strong></div>
    </div>
    {definesName && variable && registration?.space === 'expression' && <p className="occurrence-explanation">This binding position introduces <code>{binding.name}</code>. The new variable is registered in Expression space so expressions can refer to it.</p>}
    {!definesName && variable && <p className="occurrence-explanation">This occurrence refers to the existing <code>{binding.name}</code> variable.</p>}
    {!definesName && expandedUse && registration?.space === 'rhombus/bind' && <p className="occurrence-explanation">This occurrence uses a binding macro to produce a pattern. Variables introduced by that pattern can be registered in Expression space.</p>}
    {definesName && macro && <p className="occurrence-explanation">This occurrence defines the macro. Its registered space determines where that macro can be used.</p>}
  </div>;
}

function ExpansionCards({ expansions, jump }: { expansions: Expansion[]; jump(location: SourceLocation): void }) {
  return <div className="expansion-cards">{expansions.slice(0, 8).map(expansion => <article className="expansion-card" key={expansion.id}>
    <div className="expansion-route">
      <button onClick={() => jump(expansion.definition)} aria-label={`Definition of ${expansion.name} at ${lineLabel(expansion.definition)}`}><span>MACRO DEFINITION</span><strong>{expansion.name}</strong><small>{lineLabel(expansion.definition)}</small></button>
      <span className="expansion-arrow" aria-hidden="true">→</span>
      <button onClick={() => jump(expansion.use)} aria-label={`Use of ${expansion.name} at ${lineLabel(expansion.use)}`}><span>EXPANDED USE</span><strong>{spaceLabel(expansion.space)} space</strong><small>{lineLabel(expansion.use)}</small></button>
    </div>
    {(expansion.boundNames?.length || 0) > 0 && <div className="expanded-bindings"><span>Names bound inside this expanded form</span><div>{expansion.boundNames.slice(0, 16).map((bound, index) => <button key={index} onClick={() => jump(bound.location)} title={lineLabel(bound.location)}><code>{bound.name}</code><small>↗</small></button>)}</div></div>}
    <details className="expanded-code"><summary>Expanded Racket form</summary><p>This is a final expanded form carrying this macro’s origin. It can include expansion by other macros.</p><pre><code>{expansion.code}{expansion.truncated ? '\n… (preview shortened)' : ''}</code></pre></details>
  </article>)}{expansions.length > 8 && <p className="compiler-status">Showing 8 of {expansions.length} expansion connections.</p>}</div>;
}

export function BindingDetails({ binding, jump }: { binding: Binding; jump(location: SourceLocation): void }) {
  const details = binding.compiler;
  if (details?.state !== 'ready' || !details.index) return <div className="compiler-details"><Status details={details} /></div>;
  const index = details.index;
  const matching = index.bindings.filter(r => r.occurrences.some(o => sameLocation(o.location, binding.selected))
    && (!r.definition || sameLocation(r.definition, binding.definition)))
    .sort((a, b) => (a.space === 'rhombus/statinfo' ? 1 : 0) - (b.space === 'rhombus/statinfo' ? 1 : 0)
      || (a.phase ?? -1) - (b.phase ?? -1) || (a.kind === 'transformer' ? 0 : 1) - (b.kind === 'transformer' ? 0 : 1));
  const registration = matching[0];
  const expansions = index.expansions.filter(e => e.bindingId === registration?.id
    && (sameLocation(binding.selected, binding.definition) || sameLocation(e.use, binding.selected)));
  const staticInfo = registration && index.bindings.some(r => r.space === 'rhombus/statinfo' && r.phase === registration.phase
    && r.definition && sameLocation(r.definition, binding.definition));
  return <div className="compiler-details" aria-label="Compiler binding registration">
    <SelectedOccurrence binding={binding} registration={registration} expandedUse={expansions.some(e => sameLocation(e.use, binding.selected))} />
    <div className="section-kicker">REGISTERED BINDING</div>
    {registration ? <>
      <div className="registration-facts"><div><span>Kind</span><strong>{registration.kind === 'transformer' ? 'Macro / transformer' : registration.kind === 'variable' ? 'Variable' : 'Binding'}</strong></div>
        <div><span>Name registered in</span><strong className={`space-chip ${registration.space === 'rhombus/bind' ? 'bind-space' : ''}`}>{spaceLabel(registration.space)} space</strong></div>
        <div><span>Phase</span><strong>{registration.phase ?? 'Label'}</strong></div></div>
      <p className="compiler-caption">{registration.kind === 'transformer' && registration.phase === 0
        ? 'Phase 0 is where this macro name is used. Its transformer runs during expansion, before the program runs.'
        : registration.phase === 1 ? 'This binding is used in compile-time code.' : 'The compiler resolves this name using its lexical scopes, space, and phase.'}</p>
      {staticInfo && <p className="static-info-note">Static information is also registered for this definition.</p>}
      {matching.length > 1 && <details className="additional-registrations"><summary>{matching.length - 1} additional compiler registration{matching.length > 2 ? 's' : ''} at this source location</summary>
        {matching.slice(1).map(r => <p key={r.id}>{spaceLabel(r.space)} space · phase {r.phase ?? 'label'} · {r.kind}</p>)}</details>}
    </> : <p className="compiler-caption">The language server resolved this name; additional registration metadata was not retained at this source location.</p>}
    {expansions.length > 0 && <div className="compiler-expansions"><div className="section-kicker">EXPANSION CONNECTIONS</div><ExpansionCards expansions={expansions} jump={jump} /></div>}
    {index.truncated && <p className="compiler-status">This large expansion was limited; some connections are omitted.</p>}
  </div>;
}

export function LiteralOrigins({ inspection, jump }: { inspection: LiteralInspection; jump(location: SourceLocation): void }) {
  const details = inspection.compiler;
  const index = details?.index;
  const range = inspection.literal.range;
  const links = index?.literalOrigins.filter(o => o.location.uri === inspection.uri
    && beforeOrEqual(range.start, o.location.range.start) && beforeOrEqual(o.location.range.end, range.end));
  const ids = new Set(links?.flatMap(l => l.expansionIds));
  const expansions = index?.expansions.filter(e => ids.has(e.id)) || [];
  return <div className="literal-origins" aria-label="Literal expansion connections"><div className="section-kicker">EXPANSION CONNECTIONS</div>
    {details?.state !== 'ready' ? <Status details={details} /> : expansions.length ? <>
      <p>The compiler retained this literal’s source location inside these expanded forms. Follow a definition or use to inspect the macro.</p>
      <ExpansionCards expansions={expansions} jump={jump} />
      <p>These links describe expansion containment. They do not say which runtime branch consumes the symbol.</p>
    </> : <p>No macro expansion connection was retained for this literal. A shared symbol name alone does not establish one.</p>}
    {index?.truncated && <p className="compiler-status">Some connections may be omitted from this large expansion.</p>}
  </div>;
}
