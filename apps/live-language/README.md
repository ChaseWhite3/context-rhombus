# Live language workbench

A local, code-first editor with four views:

- **Bindings** edits complete Rhombus files in Monaco. TypeFox's
  `monaco-languageclient` connects to a real local `racket-langserver` for
  diagnostics, definitions, references, completions, and hover information.
  Select an identifier to see its definition and references as source-linked wires.
  Select a symbol literal such as `#'add` to see its meaning, source location, and
  quotation context. The inspector also shows compiler binding registrations
  (kind, space, phase, and the presence of static-information bindings), plus
  source-linked expansion origins. Reading literals does not execute code;
  expansion details run compile-time code, without running the module's runtime body.
- **Arithmetic lab** uses the actual Rhombus `translate`, `run`, `compile_tree`,
  and `step` definitions in `tutorials/1-toy-requirement`. Its expansion and machine
  events come from Racket, not calculations invented by the browser.
- **Algebraic lab** has two lessons. **Infer a function** expands real Rhombus
  and uses our small monomorphic checker to display Γ, call constraints, union
  lower bounds, and intersection upper bounds. **Occurrence typing** edits a
  Typed Racket module with a `choose` macro. Its expansion, occurrence types,
  and diagnostics come from Typed Racket. Explicit sample calls run that
  checked program.
- **Event review** attaches local review comments to source-linked events and
  roles. Edit the actual Rhombus declaration, compare its before/after selection,
  and replay the Redex/CCG command trace. A separate Closer adapter checks the
  formula answers against those relational results.

## Review an event correction

Open **Event review**. The sample comment is explicitly labelled **Example
feedback**: the first declaration uses `Subj`, while the comment asks whether
the alarm should fill `Acc`. Click the connection or the comment, then **Go to
Subj** to select the exact source occurrence. **Apply suggestion: Acc** changes
that token in the browser draft. Typing directly in the editor also works.

The current graph and results disappear while analysis is pending or invalid.
After the edit, compare the comment's saved baseline with the current result:
alarm-1 is selected, one command is queued, and its simulated state becomes
silent. Alarm-2 keeps sounding. Use the replay controls to follow actual named
Redex transitions through converse, composition, object selection, forward CCG
application, event construction and execution. No automatic resolution follows
from a passing check; **Mark reviewed for this revision** records the author's
decision. Further edits make that review stale.

You can attach your own comment to either event's verb, role, alarm or simulator.
Comments retain the original source, source hash, token range, raw text,
optional suggested edit, simulation target and semantic baseline. They persist
in this browser. **Download review** exports those records and the current
analysis as `closer.event-review` v1 JSON. It neither sends comments to another
person nor creates training labels. **Save file** writes only the example's
Rhombus source through the existing content-hash/conflict-checked document API.
**Reload from disk** discards the source draft; it retains comments.

`POST /api/event-review` uses `event-review-inspection.rkt`. The real shrubbery
parser limits automatic evaluation to the lesson's two fixed declarations and
unchanged imports/object bindings/exports. It obtains UTF-16 source ranges from
syntax, expands the complete accepted module with Rhombus, and instantiates it
in a fresh namespace. Actual event values supply the facts. The imported Redex
rules supply the relation and execution trace. Arbitrary forms, extra runtime
code, changed imports, unknown roles and expressions outside the finite lesson
are rejected before expansion. The module's macro definition is shown from
disk, and the expansion preview includes the generated constructors and aliases.

`event-review-closer.py` calls Closer's existing test-only `event_bridge.exchange`
with those newly evaluated event descriptions. Configure a checkout containing
that bridge with `CLOSER_ROOT`, and optionally `CLOSER_PYTHON`. On this Mac the
default checkout is `~/Documents/gitStuff/anote-java-clojure`; the Python default
is `python3`. Each accepted revision checks all four alarm/simulator pairs.
An absent Closer checkout or failed comparison is displayed explicitly; Redex
results remain available without claiming agreement. No Mojo build or Racket
package relinking is performed. Closer's parity checks cover its Mojo twin.

The two fixed binding names (`first`, `second`) identify the lesson's events
across edits. This is a bounded source mapping, not a general hygiene-aware
provenance graph for arbitrary macros. Formula occurrence paths still refer to
the generated JSON fixture; event IDs and separately reported source ranges
connect that fixture to the Rhombus declarations. An absent Acc occurrence is
never mapped to Subj. Source event facts and the authored initial simulated
world remain separate. Refinement searches hypothetical worlds; the reverse
counterexample may simply omit a silence Verb edge.

Run `node --test test/event-review.test.mjs` with Node 22.18+ (TypeScript type
stripping) or Node 25, and Racket on PATH. Tests cover real expansion, corrections,
source ranges, witness separation, deduplication, stale edits/reviews, recovery,
and the live Closer connection when that checkout is present. Restart the
workbench after external changes to the imported reduction models.

## Run

Install Node.js (22.12+ or a current supported version), Racket 9.3, and the Rhombus
package used by the tutorial, plus Typed Racket (included in the full Racket
distribution; otherwise `raco pkg install --auto typed-racket`). `racket` must be on PATH, or set `RACKET_BIN` to its
absolute path.

Install the language server once:

```sh
raco pkg install --auto racket-langserver
```

The LSP adapter is tested with Racket 9.3 and racket-langserver catalog commit
`ae75ba9aaa073b29c46c943df0976783de9df6cc`. Its diagnostic version adapter depends
on this server's publication behavior; rerun the integration tests when updating it.

```sh
cd apps/live-language
npm install
npm run dev
```

Open http://127.0.0.1:4317. Each connected editor has its own language-server process;
the arithmetic lab has a separate persistent Racket process. Saving a `.rhm` or
`.rkt` file in the tutorial directory refreshes the arithmetic lab.

```sh
npm run desktop  # Electron window on its own local port, 4327
npm test         # actual Racket/Rhombus integration tests
npm run build    # TypeScript check and production frontend
npm start        # serve the built frontend and the local Racket backend
```

For access from another device on your Tailscale network, keep the backend on
loopback and use Tailscale Serve as the HTTPS proxy. Configure the exact browser
origin for both HTTP requests and the language-server WebSocket:

```sh
PORT=4319 WORKBENCH_ORIGIN=https://YOUR-MAC.YOUR-TAILNET.ts.net node server.mjs --production
tailscale serve --bg --https=443 http://127.0.0.1:4319
```

Tailscale may request a one-time Serve/HTTPS enablement through its admin page.
This uses Serve within the private network. The backend process must remain
running, and `npm run build` refreshes the production assets. Without
`WORKBENCH_ORIGIN`, the existing loopback-only host/origin policy remains in
effect. An arbitrary browser origin is still rejected.

## What to try

- In **Bindings**, select `reading` on line 9, then on line 12. The first use
  points to the function parameter; the second points to the outer definition.
- Select the `limit` parameter on line 8 of `bindings.rhm`. **Selected
  occurrence** shows **Position: Binding** and **Role: Introduces a variable**;
  **Name registered in** shows **Expression space**. A binding position can
  introduce a variable for expressions to refer to. Selecting `limit` in the
  body on line 9 shows **Variable reference**. Macro definitions and observed
  macro uses have their own occurrence labels; registration space alone is
  never used to guess the syntactic position of a reference.
- Open `binding.rhm` and select the two `AddNode` names on the same `def` line.
  The left occurrence resolves to `bind.macro`; the right to `expr.macro`.
  **Selected occurrence** reports the Binding versus Expression position of
  these macro uses, and **Name registered in** reports their respective spaces.
  Both names are used at phase 0, even though their transformers run during
  expansion. Open **Expanded Racket form** for the compiler's resulting code.
- In `bindings.rhm`, select `twice` on line 21. Its expansion card links the
  `result` binding inside the expanded form back to the macro template; it is
  distinct from the caller's `result` definition on line 20.
- Open `symbols.rhm`. Compare `add` on line 7 with `#'add` on line 10. The former
  has a binding wire; the latter has a Symbol card. Expand **other literal
  occurrences** and jump to the literal inside the macro's syntax quotation.
  Keyword literals such as `#'~mode` receive their own Keyword card.
- In `symbols.rhm`, select `#'add` inside the `MakeAdd` template on line 23.
  **Expansion connections** links the template literal to `MakeAdd`'s definition
  and expanded use on line 25. Click either location to follow it. The standalone
  `#'add` on line 10 has no such connection; equal symbol names are never joined
  as though they were references to the same variable.
- Add an unbound identifier. A real diagnostic appears and current binding wires
  disappear. Repair the edit and analysis recovers.
- Drafts persist locally in this browser. **Save file** or **Cmd/Ctrl+S** writes
  the selected file; stale saves are rejected if disk contents changed.
  **Reload from disk** discards that file's local draft.
- Use **Restart server** after changing imported dependencies externally, or to
  recover a disconnected language process. Imports use files on disk; unsaved
  drafts in other files are not a virtual multi-file filesystem.
- Switch to **Arithmetic lab** for the following tracing examples.
- Change `10 - (2 + 3)` to `10 - (2 + 4)` and watch the result become `4`.
- Open **Expansion** and inspect the actual input/output syntax for each rule.
- Open **Execution** and step through the instructions. The stack's top is shown
  at the top; subtraction pops the right operand before the left operand.
- Delete an operand. Partial expansion events remain available if expansion
  reached them. The last successful tree/result is explicitly labeled as old.
- Repair the expression and the view recovers automatically.
- Open **Algebraic lab → Infer a function**. Step through `f(f(x))`, starting
  with `Γ = {f : αf, x : αx}`. The two calls impose two upper requirements on f.
  Select **The same calls, from a macro**, then change the template to `$f($x)`.
  One constraint disappears. **Two branches → a union** shows `Int ∨ String`
  as a result bound; **Two x bindings** keeps separate lexical identities and
  shows contravariance when applying the inner function. **The protocol**
  explains where Rhombus expansion and this inference pass meet.
- Select **Occurrence typing**. The test sees `value` as `(U Integer String)`;
  its true branch sees `Integer`, and its false branch sees `String`.
  Click a branch, then a type row to select that occurrence in the source.
- In **Expand**, inspect the actual pre-optimization function containing `if`.
  Change the macro and see its resulting code change.
- Change `integer?` to `string?` without swapping the branch bodies. Typed
  Racket rejects the program. Repair the edit or select **Reset lesson**.
- Try **Conjunction**: a failed test does not imply `String`, since a
  nonpositive integer also fails it. **Disjunction** shows exclusion of both
  tested types from a three-way union.
- In **Run a value**, call `measure` with `7` or `"hello"`. Runtime errors
  appear separately from type errors. Edits are browser drafts; they do not
  overwrite `examples/occurrence.rkt`.

## Inference teaching adapter

`POST /api/inference` lazily starts `inference-inspection.rkt`. A fresh Rhombus
module is expanded, then the pass follows the top-level `subject` binding into
its initializer. It does not check unrelated runtime expressions in the module.
The expanded Racket preview is genuine; the inference events are generated by
our own checker, not by Rhombus's macro expander or Fred Fu's Typed Rhombus work.

The fragment includes fixed-arity functions, applications, number/string/Boolean
literals, nonrecursive monomorphic local bindings, and conditional result joins.
Each call constrains the callee to an arrow with fresh result type. Arrow
comparison reverses argument constraints and preserves result constraints.
New lower evidence is checked against existing upper bounds, and vice versa.
Lower bounds are shown as unions and upper bounds as intersections. Bounds may
remain cyclic and symbolic; the display is a constrained type, not a simplified
principal type. There is no polymorphic generalization, record subtyping,
negation type algebra, or occurrence narrowing in this fragment.

Lexical lookup uses `free-identifier=?`, including generated parameter aliases.
Γ snapshots retain distinct binding identities for identical spellings; displayed
depth counts nested functions, not Racket hygiene scopes. Zero-value scaffolding
is recognized by the real `values`/`void` bindings. Unsupported kernel forms or
references produce explicit lesson errors. Inference never runs phase-0 code;
expansion still runs compile-time code. Results are revision-checked, errors hide
partial constraints, source ranges use UTF-16, and worker requests time out.

The editable examples are browser drafts; `examples/inference.rhm` is a runnable
macro example. `test/inference.test.mjs` checks actual expansion edits, union
joins, bound propagation, contravariance, shadowing, hygiene, non-execution,
symbolic cycles, source ranges, and recovery after invalid edits.

Primary background: [Fred Fu's RacketCon talk](https://con.racket-lang.org/2026/),
[Simple-sub](https://cse.hkust.edu.hk/~parreaux/publication/icfp20/),
[Rhombus parsing](https://docs.racket-lang.org/rhombus-model/parsing.html),
[binding macro protocol](https://docs.racket-lang.org/rhombus-model/bind-macro-protocol.html),
and [static information](https://docs.racket-lang.org/rhombus-model/static-info.html).

## Occurrence typing adapter

`POST /api/occurrence` lazily starts `occurrence-inspection.rkt`. Each check expands
a fresh `typed/racket/base` or `typed/racket` module in its own namespace. It reads
Typed Racket's `online-check-syntax` logs: pre-optimization expanded forms,
inferred-type tooltips, and type-error tooltips. This adapter is tested on Racket
9.3 and depends on that log format; rerun `test/occurrence.test.mjs` after upgrades.

The diagram focuses on an exported `measure` function with an expanded `if`
as its last body expression. It walks the actual conditional arms and associates
type records with parameter references using lexical identity and source ranges,
including `#%expression` wrappers introduced by annotations. A shadowed variable
with the same spelling is excluded. Unsupported function shapes show the
expansion without inventing branch information. Type records are specific to
individual occurrences, including narrowed uses within short-circuit tests.
The `P`/`¬P` judgments are explanatory notation, not a solver proof trace.

Checks debounce for 350 ms and time out after 10 seconds. Types from old revisions
and failed checks are hidden; late responses and runtime results are discarded
after edits. Locations use UTF-16 offsets. Automatic checks run macro expansion
but never instantiate the module's runtime body. **Run sample** explicitly checks,
instantiates, and calls the exported `measure` with a selected literal. Runtime
output and errors are reported separately. The local origin restrictions also
apply to this endpoint. This is a Typed Racket lesson, not a claim that Rhombus
has the same type system.

## How the trace is obtained

`trace.rkt` exports `record_expansion`, a small compile-time observation hook.
Each `translate` clause passes its input and returned syntax through this hook.
It logs an event and returns the exact same output syntax object. Normal tutorial
runs keep their behavior. `compile.rhm` additionally exports its existing
`compile_tree` and `step` functions.

`bridge.rkt` expands a small Rhombus module for the current expression, captures
the log events, constructs the tree, and calls the existing interpreter, compiler,
and machine. It records the stack before and after each real `step` invocation.
Numbers cross the JSON boundary as strings so exact integers are not rounded by
JavaScript. Graph labels and instruction origins are derived from the resulting
tree's operand paths and the tutorial compiler's postorder traversal.

The service watches the tutorial files, and the arithmetic interface shows the
current translator source. Edit those definitions in the Bindings file editor
or your normal editor and save to refresh the arithmetic lab.

## Language server and binding model

`lsp-gateway.mjs` bridges JSON-RPC over a local WebSocket to the language server's
stdio protocol. It forwards standard LSP operations and adds
workbench messages: `closer/analysisStatus`, `closer/diagnostics`,
`closer/currentAnalysis`, `closer/sourceLiterals`, and `closer/expansionDetails`.
Source locations carry a URI and UTF-16 range; inspection
results also carry the editor's document version. The visualizer consumes that
data without trying to parse Rhombus or resolve names by spelling.

The tested server publishes diagnostics without versions and can retain an
approximate binding trace after an erroneous edit. To avoid presenting that trace
as current, the gateway serializes analysis per open document and coalesces pending
edits to the latest full snapshot. Secondary Resyntax publications are disabled.
The gateway attaches the submitted version to the diagnostic acknowledgement.
The diagram waits for successful current analysis and rejects results if the
source or selection changes while a request is in flight. Analysis is stopped
after a 30-second timeout; Restart server creates a fresh process.

`source-inspection.rkt` uses the real shrubbery parser to index `#'` literal forms
in the current buffer. A separate persistent reader process performs no expansion,
imports, or evaluation. Comments and strings are excluded by the parser, quotation
ancestry is retained, and locations are converted to UTF-16 (including CRLF and
non-BMP characters). Parsing is cached per document revision and late results are
discarded after edits or file switches. Incomplete syntax produces no guessed
literal metadata. A complete literal can still be inspected when unrelated
binding errors prevent the language server from producing a current binding graph.

`expansion-inspection.rkt` expands the current buffer in a fresh namespace, using
the edited file's directory for relative imports. It walks expanded kernel forms
and the compiler's `origin`, `disappeared-use`, and `disappeared-binding` properties.
Binding identities use Racket's free-identifier tables and phase-aware binding
queries. Space scopes are taken from `syntax-debug-info`; a scope is reported as
a space only when removing it changes the resolved binding. Definition RHSs and
`begin-for-syntax` shift the traversal phase appropriately. Static-information
registrations are detected, but their key/value contents are not decoded.

This is a separate, lazy expansion per requested document revision, in addition
to the language server's expansion. Consequently compile-time code can execute
twice. It never evaluates or instantiates the edited module's runtime body.
Only allowlisted, successfully analyzed, current documents can request it.
Requests share a cached result per revision; the gateway and editor both reject
late results after edits, file switches, and server restarts. A per-editor worker
times out after 10 seconds. Metadata is limited to 2,000 binding identities and
100 expansion connections; code previews are limited to 2,400 characters.

Expansion cards currently cover macros defined in the open file. A card is a
final expanded form carrying that macro's origin, not a complete chronological
macro-step trace. Names bound inside that form link to retained source locations;
this includes bindings contributed by nested macros. Literal connections use preserved source locations within
those expanded forms, including enclosing expansions. They describe containment,
not exclusive authorship or which runtime branch consumes a symbol. No semantic
registry mapping arbitrary symbol tags to interpreter operations is inferred.
Escaped identifier spellings and forms that discard origin/source information
may have no supplemental metadata; the ordinary LSP binding graph still works.

Matching literal occurrences are source locations, not execution-flow edges or
runtime provenance. The source location comes from syntax; the symbol value
itself does not retain that location. Runtime value tracing remains unavailable.

`documents.mjs` restricts file access to listed Rhombus files in the examples and
tutorial directories. Save requests include a content hash, and concurrent saves
are serialized. This is a small workspace editor, not a general file browser.

To add another language, keep the source-location and binding view model, then
provide its language registration, server launch configuration, and a reliable
way to establish which document revision its results describe. LSP supplies
editor semantics; expansion metadata and execution traces need language-specific
adapters. Standard LSP does not provide those traces.

## Deliberate limits

- **Arithmetic lab** input is the tutorial's tiny grammar: a nonnegative numeric literal, a
  parenthesized expression, or two operands separated by `+`, `-`, or `*`.
  Nested operations need parentheses. This view does not claim to implement a
  general Rhombus parser or operator-precedence visualizer.
- The arithmetic expansion trace observes the tutorial's `translate` clauses. It is not a
  trace of every internal Rhombus/Racket expansion or of binding resolution.
- Each accepted edit expands and reruns the small example. This is live feedback,
  not dependency-aware incremental compilation. The displayed duration measures
  backend analysis only, excluding startup, debounce, transport and rendering.
- Execution playback shows a recorded run. Incomplete source is not executed and
  does not become a typed IR hole. Read errors may prevent any expansion events.
- Arithmetic node identity is an operand path within this small tree. General
  macro copying and provenance across revisions need a richer identity model.
  The code assumes the tutorial compiler still uses postorder.
- Binding wires show locations reported by the language server. They are not
  scope-set or macro-expansion histories, runtime values, or stable identities
  across edits. References are limited to those the server reports; the diagram
  displays at most 30. Library locations are shown as paths when outside the picker.
- Macro expansion can execute compile-time code in your local Racket process.
  This editor is intended for your local trusted code, not untrusted remote code.
- React Flow renders the tree; Motion animates stack changes. The small tree uses
  a deterministic layout. ELK and general template-to-template morphing are not
  needed for this first slice.
- The Electron entry is a development launcher. Producing a signed distributable
  with a bundled Racket installation is separate work.

The web service binds to loopback. Nothing is published. All expression execution
happens in the local Racket process.
