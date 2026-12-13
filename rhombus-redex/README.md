# rhombus-redex

A Rhombus front end for [PLT Redex](https://docs.racket-lang.org/redex/).
You write languages, reduction relations, metafunctions, and judgment forms
in shrubbery notation; each form is a thin macro that expands into the
corresponding Racket Redex form. Nothing in Redex is reimplemented.

```
#lang rhombus/static
import: "redex.rhm" open

language Lam:
  e: x
     v
     e(e)
     e + e
  v: n
     fun (x): e
  n: number
  x: variable_not_otherwise_mentioned
  E: hole
     E(e)
     v(E)
     E + e
     v + E
  ~binding_forms:
    fun (x): e ~refers_to x

reduction red(Lam):
  rule beta_v:
    E[(fun (x): e)(v)] --> E[substitute(e, x, v)]
  rule plus:
    E[n_1 + n_2] --> E[$(term(n_1) + term(n_2))]

normal_forms(red, term((fun (x): x + 1)(41)))   // [42]
```

Requires Racket with the `rhombus` and `redex` packages (developed against
Racket 9.3).

```bash
racket examples/lambda.rhm
```

```bash
racket examples/lambda_surface.rhm
```

```bash
racket tests/basic.rhm
```

```bash
racket tests/surface.rhm
```

## What you get back

`Lam` is a real Redex language, `red` is a real `reduction-relation` value,
and terms are ordinary S-expressions. A Racket module can `require` a
module written with this front end and use it with stock Redex:

```racket
(require redex/reduction-semantics (file "examples/lambda.rhm"))
(apply-reduction-relation* red (term ((λ (x) (+ x 1)) 41)))  ; '(42)
(term (add 2 3))                                             ; 5
```

Judgments are the exception: a judgment's name is a Rhombus expression
form (next section), so query judgments from Rhombus rather than with
Racket's `judgment-holds`.

## Judgments as queries

In Racket Redex a judgment's name only means something inside
`judgment-holds`. Here the name itself is an expression, and it knows the
judgment's mode:

```
judgment types(Lam):
  ~mode: I I O
  rule app:
    types(Γ, e_1, t_2 -> t_3)
    types(Γ, e_2, t_2)
    ------------------------
    types(Γ, e_1(e_2), t_3)
  ...

types([], 1 + 2, num)                    // #true: every position given
types([], 1 + 2)                         // #true: inputs only, "has some type"
types.solve([f: num -> num], f(1 + 2))   // [num]: inputs in, outputs back
types.rules                              // ["num", "var", "plus", "app"]
types.derive([], 1 + 2)                  // List.of(Derivation)
types.explain([f: num -> num], f(1 + 2)) // prints each derivation as a stack
types.trace([], 1 + 2(3))                // Attempt: the whole search, failures included
```

A `Derivation` has `conclusion`, `rule`, `premises`, and `bindings` (what
the rule's variables stood for), plus `stack_string()` and `print_stack()`.
The stack view prints one frame per rule application, indented by depth:

```
types([f: num -> num], f(1 + 2), num)    app   e_1 = f, e_2 = 1 + 2, t_3 = num, Γ = [f: num -> num]
  types([f: num -> num], f, num -> num)  var   t = num -> num, x = f
  types([f: num -> num], 1 + 2, num)     plus  e_1 = 1, e_2 = 2
    types([f: num -> num], 1, num)       num   n = 1
    types([f: num -> num], 2, num)       num   n = 2
```

Each frame shows the bindings its rule introduced; a binding unchanged from
the enclosing frame (`Γ` above) is not repeated.

When there is no derivation, `explain` prints the search instead: every
judgment call that was made, whether it held, and where it got stuck.

```
no derivation; the search:
types([], 1 + 2(3), _)  fails  rules that match: plus
  types([], 1, _)       holds  num
  types([], 2(3), _)    fails  rules that match: app  <- stuck here
    types([], 2, _)     holds  num
```

Read it as: `plus` was the only rule for `1 + 2(3)`; its first premise
held; its second premise, typing `2(3)`, failed. For that call `app`
matched and typing `2` gave `num`, but nothing below it failed, so this is
where the search ran out: `num` is not the function type `app` needs.

`j.trace(...)` returns the same search as an `Attempt` (`call`, `results`,
`attempts`, `rules`, `error`, with `holds()`, `stuck()`, `stuck_points()`,
`stack_string()`, `print_stack()`), for successful queries too. "Rules that
match" are the rules whose conclusion matches the call's inputs. `_` marks
an output position. If the search raises an error, such as a metafunction
with no matching clause, the trace keeps the calls made up to that point
and the message.

Stacks and traces print terms in the language's own notation (next
section), using the judgment's `~contract` to know what each position is.

### In patterns and annotations

The same name works in two more binding spaces. As a *binding pattern*, a
judgment matches a value it holds for: `_` marks the input the value goes
in, the other inputs are terms, and each output is an ordinary Rhombus
pattern matched against the first solution.

```
fun type_of(p):
  match p
  | types([], _, t): surface_string(Lam, t)
  | ~else: "ill-typed"

type_of(term(1 + 2))   // "num"
type_of(term(1(2)))    // "ill-typed"

def types([f: num -> num], _, f_type) = term(f)   // f_type is the term num -> num
```

And a language's nonterminals are *annotations*, checked like any other:

```
fun eval(p :: Lam.e) :: Lam.v:
  normal_forms(red, p)[0]

term(1 + 2) is_a Lam.e   // #true
```

This works through a binding space. The Redex judgment form is bound to the
name in a separate `judgment` space, so the plain name is free to be the
expression form, and one `export` carries both. Identifiers inside terms
are looked up in the judgment space first, which is how a premise such as
`types(Γ, e_2, t_2)` finds the judgment form.

## Term and pattern notation

Terms are S-expressions underneath, and you can write them that way. On top
of that, Rhombus-style notation is available as sugar, so an object language
can look like `fun (x): e`, `e(e)`, `e + e`, or `if0 e | e | e`.

| You write | Redex sees | Rule |
| --- | --- | --- |
| `(f a b)` | `(f a b)` | parentheses around one group: a list of its items |
| `a + b` | `(a + b)` | a group of several items is a list |
| `f(a, b + c)` | `(f a (b + c))` | parentheses *touching* the previous term are arguments, one per comma-separated group |
| `[a, b + c]`, `(a, b + c)` | `(a (b + c))` | brackets, or parentheses with commas: one element per group |
| `fun (x): e + 1` | `(fun (x) (e + 1))` | a block appends one element per group |
| `if0 e \| a \| b` | `(if0 e a b)` | each alternative appends one element |
| `match e \| p: a \| ...` | `(match e (p a) ...)` | |
| `[x: t, ...]` | `((x t) ...)` | |
| `E[e]` | `(in-hole E e)` | brackets *touching* the previous term plug a context |
| `⬚` | `hole` | the dotted square is another spelling of `hole` |
| `e_1`, `n ...` | `e_1`, `n ...` | subscripts and ellipses as in Redex |
| `$x`, `$(a + b)` | `,x`, `,(+ a b)` | escape to a Rhombus expression (templates only) |
| `~refers_to` | `#:refers-to` | keywords; `_` becomes `-` |
| `in_hole`, `hide_hole`, `side_condition`, `variable_except`, `variable_prefix`, `variable_not_otherwise_mentioned`, `mf_apply` | the hyphenated name | Rhombus identifiers cannot contain `-` |
| `#{any-name}` | `any-name` | escape hatch, e.g. `#{:}`, `#{..._1}` |

Three things to know:

- **Whitespace matters before `(` and `[`.** `f(x)` is the call `(f x)`, while
  `f (x)` is the two items `f` and `(x)`. That is what lets `fun (x): e` and
  Racket-style `(λ (x) e)` keep their meaning. Rhombus itself does not make
  this distinction.
- **A group is a flat sequence unless the language declares operators.**
  By default `1 + 2 + 3` is the five-element list `(1 + 2 + 3)`, and you
  write `(1 + 2) + 3` as you would nest S-expressions. See "Operator
  precedence" below to have `1 + 2 * 3` read the usual way.
- **A block or `|` runs to the end of the line.** In a rule, write
  `(fun (x): e)(v) --> ...` or `E[if0 0 | e_1 | e_2] --> ...`, not
  `fun (x): e --> ...`.

Since the sugar only changes how lists are written, the two styles mix
freely and metafunction calls work either way: `subst(e, x, v)` and
`(subst e x v)` are the same term. Compare
[examples/lambda.rhm](examples/lambda.rhm) (S-expression style) with
[examples/lambda_surface.rhm](examples/lambda_surface.rhm) (Rhombus style).

Inside a `$` escape, `term(x)` reads a pattern variable. An escape takes one
shrubbery term, so write `$(f(x))`, not `$f(x)`.

## Operator precedence

A language can declare its infix operators, tightest-binding first. Each
line is one precedence level, left-associative unless marked `~right`:

```
language Arith:
  e: n
     e + e
     e - e
     e * e
     e ^ e
     if0 e | e | e
  n: number
  ~operators:
    ~right: ^
    *
    + -

term(Arith, 1 + 2 * 3)    // (1 + (2 * 3))
term(Arith, 1 - 2 - 3)    // ((1 - 2) - 3)
term(Arith, 2 ^ 3 ^ 4)    // (2 ^ (3 ^ 4))
```

Every form that names the language reads terms and patterns this way:
`reduction`, `metafunction`, `judgment` (including queries such as
`types([], 1 + 2 + 3)`), `redex_match`, and `term(Lang, ...)`. The table is
bound to the language's name in its own binding space, so it follows the
language through `export` and `import`, and an extension keeps its parent's
operators unless it declares its own. Printing uses the same table and adds
parentheses only where needed: `(1 + 2) * 3` keeps them, `1 + 2 * 3` has none.

The rules:

- Only declared operators are grouped. Any other operator is an ordinary
  item, so with `%` undeclared, `1 + 2 % 3` is `(1 + (2 % 3))`.
- An operator at the front of a group, as in `(+ 1 2)`, leaves the group
  flat, so S-expression style still works.
- A production that starts with a keyword, such as `if0 e | e | e`, makes
  `if0` a keyword. An operator directly after a keyword is an error rather
  than a guess: write `if0 (a + b) | c | d`. Blocks and alternatives are
  groups of their own, so `fun (x): x + 1` and `if0 a | b + c | d` are fine.
- Forms that do not name a language stay flat: plain `term(...)`,
  `test_step`, `test_reduces`, and `judgment_holds`.

## Book notation

A model can be written the way a textbook writes it. This is what
[the TAPL lessons](../TAPL) use; [tests/book.rhm](tests/book.rhm) pins it down.

```
language Stlc:
  ~strict
  t: x
     true
     false
     if t then t else t
     t t
     λ x: T. t
  T: Bool
     T → T
  Γ: [x: T, ...]
  x: variable_not_otherwise_mentioned
  ~binding_forms:
    λ x: T. t ~refers_to x
  ~operators:
    ~right: →

judgment types(Stlc):
  ~mode: I I O
  ~contract: Γ t T
  ~notation: Γ ⊢ t : T
  rule "T-Var":
    (x: T) ∈ Γ
    ────────────
    Γ ⊢ x : T
  rule "T-App":
    Γ ⊢ t₁ : T₁₁ → T₁₂
    Γ ⊢ t₂ : T₁₁
    ───────────────────
    Γ ⊢ t₁ t₂ : T₁₂

judgment evaluates(Stlc):
  ~mode: I O
  ~notation: t ⟶ t
  rule "E-AppAbs":
    ─────────────────────────────────────
    (λ x: T. t₁₂) v₂ ⟶ [x ↦ v₂] t₁₂
```

| You write | Meaning |
| --- | --- |
| `t₁`, `t′`, `t₁′` | Redex's `t_1`, `t_′`, `t_1′` |
| `if t then t else t`, `λ x: T. t`, `succ t` | a keyword form: a production that starts with a name which is not a nonterminal. Each part takes a whole term, `if f x then y else z`, and runs to the first place its closing literal appears. The last part runs to the end. |
| `t t` | where the grammar has a production of two nonterminals, juxtaposition is application and groups to the left: `f x y` is `((f x) y)` |
| `{a b}` | braces only group; `(a)` is a list of one element |
| `[x ↦ s] t` | `subst(x, s, t)` if a metafunction named `subst` is in scope, and Redex's `substitute(t, x, s)` if not |
| `────────` | a rule's bar, as well as `--------` |
| `~notation: Γ ⊢ t : T` | how the judgment is written. Its operators and colons are literals and everything else is a position, in order. A line of a rule written that way is a use of the judgment, in the rules of this judgment and of those defined after it in the module. Where a literal appears more than once on a line, the last is the judgment's: `Γ ⊢ λ x: T₁. t₂ : T₁ → T₂`. |
| `x ∈ Y`, `x ∉ Y` | a premise: `x` is somewhere, or nowhere, in the list `Y` |
| `a ≠ b` | a premise: different terms |
| `a = b` | a premise: `a` names, or has to match, the term `b` |

These premises are judgments of their own, so a derivation shows them, with
the terms they held of. Derivations and search traces are printed in the
judgment's notation:

```
[] ⊢ λ x: Bool. x : Bool → Bool  T-Abs  ...
  x′ ∉ []
  [x′: Bool] ⊢ x′ : Bool         T-Var  ...
    (x′ Bool) ∈ [x′: Bool]
```

Redex renames a bound variable apart whenever it opens a binder, to
`x«35»`. Printing gives it back its own name, with a prime where that would
clash with a different variable in what is being shown.

### `~strict` languages

`~strict` is for models that proofs are read off. It changes two things.

- **Names are checked.** In the rules of a reduction, metafunction or
  judgment, a name has to be a metavariable (a nonterminal, with or without a
  subscript or prime), a literal of the grammar, or something bound, such as
  a metafunction. Redex reads any other name as a symbol standing for itself,
  which turns a misspelt metavariable into a rule that means something else;
  here it is an error. The name in a call such as `f(a, b)` is not checked.
- **A metafunction's clauses are unordered.** Its value is what the clauses
  that apply agree on, and it is an error for them to disagree or for none to
  apply, so a side condition cannot hide in the order of the clauses. A
  `case:` can carry the premises above as its conditions:

  ```
  metafunction lookup(Stlc):
    ~contract: Γ x -> T
    lookup([x: T, x₁: T₁, ...], x) = T
    case:
      lookup([x₂: T₂, x₁: T₁, ...], x) = lookup([x₁: T₁, ...], x)
      x₂ ≠ x
  ```

  A premise `T = lookup(Γ, x)` is then a step of `lookup`'s clauses: the
  derivation shows which clause was used, and where none applies the rule
  does not apply. A clause whose value is another call follows it the same
  way.

`j.by(term, ...)` gives the rules the derivations of a judgment end in: what
an inversion lemma says it can have come from. `alpha_equivalent(Lang, a, b)`
compares terms up to the names of bound variables.

### Free names and substitution, derived

A model with binding needs the free names of a term and substitution that
does not capture, and both follow from the grammar and its
`~binding_forms`: a clause for each form of term. Two clauses of a
`~strict` or `~exportable` language say to derive them, each with the
contract the metafunction would have:

```
language Stlc:
  ~exportable
  t: x
     t t
     λ x: T. t
     (record (l t) ...)
     ...
  xs: [x, ...]
  ~binding_forms:
    λ x: T. t ~refers_to x
  ~free_names: fv: t -> xs
  ~substitution: subst: x t t -> t
```

`~free_names` defines `fv(t)`, and a helper named for it, `fv_without(xs, x)`. Under a
binder the bound name is taken out of the names of the parts in its
scope, and only those: `let x = t₁ in t₂ ~refers_to x` binds in `t₂`.
`~substitution` defines `[x ↦ s] t`, which goes under a binder when the
bound name is not `x` and not free in `s`; Redex renames a bound name
apart before the clause is tried, so that is always so. It needs
`~free_names`.

They are the metafunctions you would have written: they run, print, and
export to Rocq as relations like any other. A production they cannot be
derived for is a syntax error at the production: a name that is neither
bound nor a term by itself, or a list of terms beside other terms or under
a binder.

## Printing terms back

A `language` remembers how each production was written, so a term can be
printed in the same notation instead of as an S-expression:

```
def prog = term((fun (f): f(1 + 2))(fun (y): if0 y | 10 | y + 100))

term_string(prog)                     // "((fun (f) (f (1 + 2))) (fun (y) (if0 y 10 (y + 100))))"
surface_string(Lam, prog)             // "(fun (f): f(1 + 2))(fun (y): if0 y | 10 | y + 100)"
surface_string(Lam, step(red, prog)[0])
                                      // "(fun (y): if0 y | 10 | y + 100)(1 + 2)"
```

Printing is driven by the grammar: a term is matched against the
language's productions, the first one that fits supplies the punctuation,
and each part is printed as the nonterminal the production says it is.
Parentheses are added only where the text would otherwise read back as a
different term. A list that no production describes prints as an
S-expression, and so does everything in a language written in
S-expression style. An extended language uses its own productions and its
parent's.

## Judgments as relations

`j.handle` is a judgment as a value: where the judgment's name is a form
that takes terms as they are written, a handle takes terms that have been
computed, so a judgment can be passed to a function.

```
def h = types.handle
h.modes                          // [#'I, #'I, #'O]
h.solve([Γ, t])                  // the outputs of each way it holds
h.holds([Γ, t, T])
h.derive([Γ, t, T])              // the derivations that end in T
```

[relations.rhm](relations.rhm) builds on that. A judgment of two positions
is a `Relation`, and a judgment with a context is a `DependentRelation`, a
family of relations with one for each context:

```
import: "relations.rhm" open
def phi = DependentRelation.from_judgment(types.handle, ~index: 0, ~source: 1, ~target: 2)
phi.at(Γ).solve(t)
phi.at(Γ).derive(t, T)
reduces.compose(phi.at(Γ)).explain(t, T)     // typing after a step, with the term in between
```

Relations have meet, join, converse, composition, identity, coreflexives,
closures and residuals, each keeping the reasons its parts gave. The
model, a worked example, the laws proved in Rocq, and a report of what is
established are in [../Algebraic-Metatheory](../Algebraic-Metatheory).

## Backward constraints and weakest preconditions

`Relation.wlp(Q)` computes a coreflexive on the relation's source:

```
R.wlp(Q).holds(x, x)   // every y in R.solve(x) satisfies Q.holds(y, y)
R.wlp(Q).derive(x, x)  // UniversalImage: all outcomes and their evidence
R.wlp(Q).explain(x, x)
```

`Q` must be a **coreflexive on R.target**, normally constructed with
`Relation.coreflexive(domain, description, predicate)`. Domain compatibility
is checked; for arbitrary user-built relations, coreflexivity is a caller
contract, not something decidable over an unlisted domain. `wlp` never
samples a domain. It needs an exhaustive `solve(x)` (an image callback, or a
listed target domain). A missing enumeration raises `Unknown`; a returned
empty image means there are no terminating outcomes, so the liberal
condition holds vacuously. Image callbacks, as elsewhere in this module,
must list **all** outcomes, not a bounded approximation. A finite listed
source is unnecessary: deterministic assignments can return singleton
images over all integers.

With left-to-right composition `R;S = R.compose(S)`, the laws are:

```
wlp(R,Q)(x) = forall y. R(x,y) implies Q(y)
wlp(R,Q) = Delta meet ((R;Q) left-residual R)
         = Relation.identity(R.source).meet(R.compose(Q).implied_by(R))
wlp(A;B,Q) = wlp(A,wlp(B,Q))
wlp(A join B,Q) = wlp(A,Q) meet wlp(B,Q)
wlp(R,Q meet P) = wlp(R,Q) meet wlp(R,P)
Q <= P implies wlp(R,Q) <= wlp(R,P)
wlp(R,Delta) = Delta
```

These are extensional laws. Evidence trees need not be equal across an
algebraic rewrite. `UniversalImage.cases` stores `[outcome, transition
reasons, postcondition reasons]`, retaining **every** reason on both sides.
Judgment views retain their `Derived.derivation` values, including rule
names, premises and bindings; original judgment `by`, `derive`, and
`explain` behavior is unchanged. `DependentRelation.wlp(posts)` performs the
same construction at each context and checks index compatibility. It makes
no additional claim that substitution, weakening or other context maps
preserve these predicates.

For operational composition, import `predicates.rhm`:

```
def add = Operation.primitive(Add3, ~termination: must_finish_add)
def twice = Operation.primitive(Double, ~termination: must_finish_double)
def program = Operation.sequence(add, twice)
def obligation = program.obligation(Q, ~requirements: ["REQ-20"])
obligation.kind()             // #'symbolic: construction performs no search
obligation.expand()           // child obligations, with the same requirement IDs
obligation.status(7)          // #'holds, #'fails, or #'unknown
obligation.derive(7)          // Propagated evidence wrapping original reasons
obligation.explain(7)
program.wp(Q)                // total correctness, subject to termination semantics
```

`Operation.sequence(A,B)` propagates backwards through B then A.
`Operation.choice(A,B)` requires **both** branches; this is universal/demonic
choice, not existence of a successful branch. Nest either constructor to
build larger plans. `.expand()` returns two obligations for sequence (A
gets B's transformed postcondition) or one per choice branch. It leaves
primitive and graph plans opaque. Operation names identify the verbs;
requirement IDs are metadata preserved by the obligation and its expansion,
and appear in successful `Propagated` evidence. They do not affect truth.
Failed or unknown queries do not manufacture a successful derivation.

A primitive relation describes terminating pairs only. `wp(Q)` without
`~termination` returns a predicate whose diagonal queries are `Unknown`.
The optional coreflexive `~termination` is an explicit semantic assertion
that **every execution from that state terminates successfully**, excluding
blocking and divergence; it is not an existential domain-of-relation test.
Under that contract, `wp(Q) = must_finish meet wlp(R,Q)`. The caller must
justify this assertion from their operational semantics; passing identity
claims total successful termination everywhere. The library does not prove
or validate that assertion from the pair relation.

`OperationalGraph(name, domain, nodes, edges, finals)` provides another
explicit operational semantics. An edge is `[from_node, Relation, to_node]`,
where its relation enumerates all **immediate atomic** transitions. Relations
of terminating big-step pairs can hide divergence and are unsuitable as
atomic graph edges. Nodes are compared by ordinary equality, states by
`domain.same`. Each enabled edge and each of its outcomes is a possible
execution; disabled edges contribute none. Final nodes are successful
completion, and may not have outgoing edges.

```
def graph = OperationalGraph("episode", state_domain, [0, 1, 2],
                             [[0, Trigger, 1], [1, Resolve, 2]], [2])
def op = graph.operation(0, ~limit: 64)
op.obligation(Q, ~requirements: ["ALARM-1"], ~mode: #'wp)
```

Graph evaluation explores all operational branches. A final configuration
checks Q; a nonfinal configuration with no successors is deadlock. A
repeated `(node,state)` on a path witnesses a repeatable infinite execution
(no fairness assumption). Liberal checking closes that cycle coinductively
while still checking all other reachable branches. Total checking rejects
it. Graph `wp` therefore checks successful termination as well as Q without
requiring a separate caller-supplied termination predicate.

| Situation | Liberal condition | Total condition |
| --- | --- | --- |
| Exhaustively explored successful runs | Every final state satisfies Q | Same, and every run successfully finishes |
| Deadlock, no successful run | Vacuously holds | Fails |
| Repeatable cycle, other finals satisfy Q | Holds | Fails |
| Final state violates Q | Fails | Fails |
| Missing enumeration or exploration cutoff | Unknown | Unknown |
| Symbolic obligation, not queried | Unevaluated plan | Unevaluated plan |

The graph limit bounds path depth, not elapsed time or number of branches.
An unbounded changing-state execution can remain `Unknown` rather than be
recognized as divergence. `Unknown` propagates conservatively: an unresolved
branch can prevent reporting a known failure on another branch. An image
callback or underlying judgment search must itself finish; this API adds
no timeout to arbitrary callbacks or recursive Redex judgments. Exhaustive
finite exploration is a computation over the declared semantics, not a
symbolic arithmetic proof or a theorem prover.

`tests/predicates.rhm` demonstrates Add3 followed by Double: the postcondition
`x >= 20` pulls back to `2*(x+3) >= 20`, hence `x >= 7` over integers. Queries
use the actual unlisted integer domain; tests check the threshold and a
range of inputs, and exhaust all relations and predicates on a two-element
carrier for residuation, composition, demonic choice, meet and monotonicity.

The alarm example uses states `[phase, notification_count]`:

| Verb | Count effect | Backwards condition for a completed episode with count >= 1 |
| --- | --- | --- |
| Resolve | Preserve | Acknowledged with count >= 1 |
| Acknowledge | Preserve | Active with count >= 1 |
| Notify | Increment | Active with count >= 0 |
| Trigger | Reset to 0 | Idle, independent of the previous episode's count |

These backwards conditions describe enabled runs; relational `wlp` also
includes disabled states vacuously. The graph distinguishes those states as
blocking for `wp`. Omitting Notify produces count 0 after Trigger even if
the previous episode had 99 notifications. A choice between the full path
and the path omitting Notify fails: the omitted branch is a counterexample.
Tests also cover an optional infinite loop alongside a good terminating
pair, pure looping, blocking, completed states and exploration cutoffs.

**Closer boundary:** a formal caller supplies a state `Domain`, coreflexive
postcondition `Relation`, requirement ID list, and either an `Operation`
plan or an `OperationalGraph` plus entry node. The returned `Obligation` is
the integration interface; its `post`, `operation`, `mode`, and
`requirement_ids` remain inspectable. `.expand()` exposes verb-level
obligations, and `.predicate()` exposes the existing relation API. Context
specific callers may first select `DependentRelation.at(context)` or use
pointwise `.wlp`. Supply source derivations as `Evidence` in the
postcondition or edge relations to keep them in successful results.
Requirement elaboration, CCG wiring, natural-language parsing, expression
simplification and external solver integration remain separate.

Run regressions with:

```bash
raco test tests/basic.rhm tests/surface.rhm tests/book.rhm tests/relations.rhm tests/predicates.rhm tests/rocq.rhm
```

## Exporting to Rocq

`rocq(Lang)` gives the language, and every judgment and unordered
metafunction defined on it so far, as Rocq inductive definitions. It is a
string; `rocq(Lang, "Arith.v")` writes it to a file.

```
import:
  "rhombus-redex/redex.rhm" open
  "TAPL/3-Untyped-Arithmetic/arith.rhm" open
rocq(Arith, "Arith.v")
```

```coq
Inductive Arith_t : Type :=
  | t_true : Arith_t
  | t_if : Arith_t -> Arith_t -> Arith_t -> Arith_t
  ...
Inductive is_v : Arith_t -> Prop := ...
with is_nv : Arith_t -> Prop :=
  | nv_zero : is_nv t_zero
  | nv_succ : forall (nv_1 : Arith_t), is_nv nv_1 -> is_nv (t_succ nv_1).

Inductive evaluates : Arith_t -> Arith_t -> Prop :=
  | E_If : forall (t_1 t_2 t_3 t_1' : Arith_t),
      evaluates t_1 t_1' ->
      evaluates (t_if t_1 t_2 t_3) (t_if t_1' t_2 t_3)
  | E_PredSucc : forall (nv_1 : Arith_t),
      is_nv nv_1 ->
      evaluates (t_pred (t_succ nv_1)) nv_1
  ...
```

What each thing becomes:

| In the model | In Rocq |
|---|---|
| a nonterminal with alternatives | an `Inductive` type, `Lang_nt`, with a constructor for each alternative |
| a nonterminal that is one list or tuple, `Γ: [x: T, ...]` | a `Definition`: `list (Lang_x * Lang_T)` |
| a nonterminal that is a variable | `string` |
| a nonterminal all of whose terms are terms of another, as `v` is within `t` | a predicate on the other type, `is_v : Lang_t -> Prop`; a variable `v₁` in a rule is a `Lang_t` with the premise `is_v v_1` |
| ... including through another such nonterminal: `v ↑ W` is a `t ↑ T` once `W` is within `T` | the same predicate, with `is_W` as a premise |
| a judgment | an `Inductive` relation with a constructor for each rule, named for the rule |
| a reduction relation with a `~domain` | an `Inductive` relation between two terms: its rules, and one for each production of its evaluation context |
| a metafunction of a `~strict` language | an `Inductive` relation `f_rel` between its arguments and its value, a constructor for each clause |
| a metafunction call inside a rule | a new variable for its value and a premise `f_rel args value` |
| `x ∈ Y`, `x ∉ Y`, `a ≠ b` | `In x Y`, `~ In x Y`, `a <> b` |
| `[x, ..., y, ...]`, `[x: T, ...]` beside `[x, ...]` | `xs ++ ys`, `xTs` beside `map fst xTs` |
| a premise followed by `...`, `types(Γ, t, T) ...` | `Forall (fun e => types Γ ...) ltTs`: it holds of every element |
| a variable named for `v` under an ellipsis, `(l v) ...` | the list, with `Forall (fun e => is_v ...)`: every element is a value |
| a metafunction call under an ellipsis, `(l [x ↦ s] t) ...` | one more part of each tuple for the call's value, with `Forall (fun e => subst_rel ...)` |
| an ellipsis under an ellipsis, `[[t, ...], ...]`; `[t, ..., ...]` | a list inside each element: `list (list t)`; `concat` or `flat_map` |

Variables that stand under the same ellipsis anywhere in a rule are one
list in Rocq, of tuples with a part for each variable. In TAPL's T-Rcd the
labels, terms and types go together, so there is one list of triples, and
the record and its type are each a `map` over it:

```coq
  | T_Rcd : forall (ltTs : list (Rcd_l * Rcd_t * Rcd_T)) (Γ : Rcd_Γ),
      Forall (fun e => types Γ (snd (fst e)) (snd e)) ltTs ->
      types Γ (t_record (map (fun e => (fst (fst e), snd (fst e))) ltTs))
              (T_Fields (map (fun e => (fst (fst e), snd e)) ltTs))
```

To use such a rule, give it the list: `apply (T_Rcd [("a", t_true, T_Bool)])`.

A judgment with such a premise also gets an induction principle,
`types_ind'`, stated and proved in the file. The one Rocq derives for it has
no hypothesis about the elements of the list, so an induction over typing
derivations could say nothing about a record's fields; `induction H using
types_ind'` gives one for each field.

A judgment or metafunction needs a `~contract` to be exported: that is
where the types of its positions come from. Anything the export does not
understand is left out with a comment in its place saying why, and a count
at the end of the file: a rule with a `~when` Rhombus condition, a
metafunction of a language that is not `~strict` (its clauses are tried in
order, which a relation does not say), or ellipses more than two deep.

**`~exportable`.** A language declared `~exportable` in place of `~strict`
is one meant for proofs in Rocq, and holds its definitions to that. It is
strict, and each judgment and metafunction on it is checked when it is
defined, by running the export: a rule the export would leave out, or one
that stops a lemma the export proves, is an error at that rule, with the
reason.

```
language Stlc:
  ~exportable
  t: x
     ...
```

```
model.rhm:28:2: flat: outside the ~exportable profile
  model.rhm:28:2: rule 2: flat_swap, that it survives an exchange of names,
  is not proved: the rule nested flattens a list of lists or names a literal
```

So the rules of the export are learned from the model file, where they are
broken, and a model that loads is one whose Rocq file has every definition
and every lemma described below. The check runs when the module is run,
not when it is compiled. A language extending an `~exportable` one is
`~exportable` too.

`rocq_problems(Lang)` gives the same findings as a list of strings, without
stopping, for a language that is not declared so.

**Binding.** Names are strings and a term is the term as written; nothing
is renamed. What Redex does by renaming a bound name apart whenever it opens
a binder is said in Rocq as a relation instead. For a type with a binding
form, `λ x: T. t ~refers_to x`, the export defines

| | |
|---|---|
| `Lang_t_swap a b t` | `t` with the names `a` and `b` exchanged everywhere |
| `Lang_t_names t` | every name in `t`, bound or free |
| `Lang_t_aeq t u` | `t` and `u` differ only in their bound names |

Two abstractions are related by `aeq` when their bodies are, once each
bound name has been exchanged for one name `z` that occurs in neither term:

```coq
  | aeq_t_lam : forall (z : Stlc_x) (p1 q1 : Stlc_x) (p2 : Stlc_T) (p3 q3 : Stlc_t),
      ~ In z (Stlc_t_names (t_lam p1 p2 p3)) ->
      ~ In z (Stlc_t_names (t_lam q1 p2 q3)) ->
      Stlc_t_aeq (Stlc_t_swap p1 z p3) (Stlc_t_swap q1 z q3) ->
      Stlc_t_aeq (t_lam p1 p2 p3) (t_lam q1 p2 q3)
```

Every judgment and metafunction with a position of that type then has one
more rule, `name_alpha`: it holds of a term when it holds of a term that
differs only in bound names.

```coq
  | types_alpha : forall (a1 : Stlc_Γ) (a2 a2' : Stlc_t) (a3 : Stlc_T),
      Stlc_t_aeq a2 a2' -> types a1 a2' a3 -> types a1 a2 a3
```

The rule matters. T-Abs asks that the bound name not be in the context,
which in Redex never fails because the name has been renamed apart.
Without `types_alpha`, `λx:Bool. λx:Bool. x` has a type in the Redex model
and none in Rocq; with it, the inner `x` can be read as a `y`.

Names can be of more than one kind. In System F a term binds term
variables with `λ` and type variables with `Λ`, and a type binds type
variables with `∀`. Then a type that holds names of two kinds has an
exchange and a list of names for each (`F_t_swap_x`, `F_t_swap_X`), each
binder takes its fresh name from its own kind, and a term of one type held
inside another, as a `λ`'s annotation is, is compared by its own type's
`aeq` and not by `=`. The lemmas are stated for each kind, with two more
for each pair of kinds: exchanging names of one kind commutes with
exchanging names of another (`_past_`), and leaves its names alone.

With the definitions come lemmas, each with its proof, so the file still
compiles on its own:

| | |
|---|---|
| `Lang_x_fresh` | for any list of names there is a name not in it |
| `Lang_t_swap_invol`, `_comm`, `_swap`, `_fresh`, `_cancel` | exchanging names is its own inverse, does not mind the order of the two names, distributes over another exchange, and does nothing to a term that has neither name |
| `Lang_t_names_swap` | the names of an exchanged term are the exchanged names |
| `Lang_t_aeq_swap` | terms that differ only in bound names still do after an exchange |
| `Lang_t_aeq_rename` | the fresh name used to compare two bodies can be any fresh name |
| `Lang_t_aeq_refl`, `_sym`, `_trans` | `aeq` is an equivalence |
| `Lang_t_aeq_equivalence` | the same as an `Equivalence` instance, so `reflexivity`, `symmetry` and rewriting with an `aeq` hypothesis work |

The proofs do not depend on which constructors the type has, and use no
axioms.

A type can have several binding forms (`λ` and `let`), a binder can bind
in more than one part of its form, and the name it binds need not be the
first. A constructor can hold a list of terms, `(tuple t ...)`, or a list
whose elements have a term among their parts, as the labelled fields of a
record do, `(record (l t) ...)`: names are exchanged in each element, and
two lists are related when their elements are, in order (`Forall2`), a
field's label having to be the same on both sides. For such a type the export also states and
proves `Lang_t_ind'` and `Lang_t_aeq_ind'`, induction principles that give
a hypothesis for each element of a list, which the ones Rocq derives do
not; the lemmas are proved with them, and they are there for your own
proofs. What is left out, with a comment saying so:

- a list inside a form that itself binds, such as a `case` with a
  variable in each branch, or a list of lists;
- a name bound inside a term of another type, where that type holds names
  of the kind bound;
- a `~refers_to` that names more than one binder.

**Free names.** For a type that binds names of one kind, the export
defines the free names of a term, `Lang_t_fv`: the names of a body without
its binder. It proves what a proof about substitution or typing then needs:

```coq
Lemma Lam_t_fv_names : forall u y, In y (Lam_t_fv u) -> In y (Lam_t_names u).
Lemma Lam_t_fv_swap : forall a c u y,
  In y (Lam_t_fv (Lam_t_swap a c u)) <-> In (Lam_x_swap a c y) (Lam_t_fv u).
Lemma Lam_t_aeq_fv : forall t u,
  Lam_t_aeq t u -> forall y, In y (Lam_t_fv t) <-> In y (Lam_t_fv u).
Lemma Lam_t_aeq_swap_notfree : forall a c u,
  ~ In a (Lam_t_fv u) -> ~ In c (Lam_t_names u) -> Lam_t_aeq (Lam_t_swap a c u) u.
Lemma aeq_t_lam_rename : forall z (p1 : Lam_x) (p2 : Lam_t),
  ~ In z (Lam_x_remove p1 (Lam_t_fv p2)) ->
  Lam_t_aeq (t_lam p1 p2) (t_lam z (Lam_t_swap p1 z p2)).
```

The last, one for each form that binds, is that a bound name can be any
name not free in the body. With these come the small facts about
exchanging two names (`Lam_x_swap_cases`, `_flip`, `_inj`, `_in_map`) and
`Lam_t_swap_same`. Free names are not defined for a type that holds two
kinds of name, or terms of another type with names in them; the file says
so in a comment.

**Inversion.** For a relation that holds up to bound names, Rocq's
`inversion` on a derivation is little use: the derivation may end in the
rule for bound names, about some other term that differs in them. So for
each such relation and each form of term the export states and proves what
a derivation about a term of that form gives, as `rel_inv_C`:

```coq
Lemma types_inv_t_app : forall a1 a3 p1 p2,
  types a1 (t_app p1 p2) a3 ->
  (exists (T_11 : Stlc_T) (T_2 : Stlc_T),
     types a1 p1 (T_arrow T_11 a3) /\ types a1 p2 T_2 /\ sub T_2 T_11).
```

The premises are about `p1` and `p2` themselves, not about terms equal to
them up to bound names: the proof moves each premise back. Where several
rules are about one form the lemma is their disjunction, and where none is
it concludes `False`. A position that holds up to bound names and is not
the one the lemma is about is given up to bound names too (`aeq a4 (t_succ
r1)`, not `a4 = t_succ r1`).

A form that holds one list, such as a record, has a lemma too. A rule
about it speaks of one list of tuples, and the lemma gives such a list for
the record asked about, with the premise about its elements:

```coq
Lemma types_inv_t_record : forall a1 a3 fields0,
  types a1 (t_record fields0) a3 ->
  (exists (ltTs : list (Stlc_l * Stlc_t * Stlc_T)),
     fields0 = map (fun e => (fst (fst e), snd (fst e))) ltTs /\
     a3 = T_Fields (map (fun e => (fst (fst e), snd e)) ltTs) /\ ... /\
     Forall (fun e => types a1 (snd (fst e)) (snd e)) ltTs).
```

Through the rule for bound names the derivation is about another list of
fields; `redex_rebuild`, which the export also proves, builds the list for
this one from it.

A form that binds has a lemma of a weaker kind. What a rule says of the
bound name and the body cannot be moved to another name and body by an
argument that fits every judgment, so the lemma gives the rule's own
term, equal to the one asked about up to bound names, and the premises as
the rule has them:

```coq
Lemma types_inv_t_lam : forall a1 a3 p1 p2 p3,
  types a1 (t_lam p1 p2 p3) a3 ->
  (exists (x : Stlc_x) (T_1 : Stlc_T) (t_2 : Stlc_t) (T_2 : Stlc_T)
          (r1 : Stlc_xs) (r2 : Stlc_Γ),
     Stlc_t_aeq (t_lam p1 p2 p3) (t_lam x T_1 t_2) /\ a3 = T_arrow T_1 T_2 /\
     dom_rel a1 r1 /\ extend_rel a1 x T_1 r2 /\ ~ In x r1 /\ types r2 t_2 T_2).
```

This takes the induction over the derivation out of a proof about the
form. Getting from the rule's body to this one's is left to that proof,
and needs that the judgment survives an exchange of names, which the
export does not prove.

For any other form whose rule is not of a shape the premises can be moved
through (one that holds a list beside other parts, or that says more of a
part of the term than a relation that itself holds up to bound names, or
more than one thing of each element of a list) the lemma is of this
weaker kind too. So every form has a lemma for every judgment that holds
up to bound names.

**Reduction relations.** A `reduction` is exported as a relation between
two terms of its `~domain`, like a judgment `t ⟶ t`. Its evaluation
context is compiled away. A rule `E[l] --> E[r]` is the rule `l --> r`,
and each production of the context is a rule that a step inside it is a
step:

```
E: hole                         reduction steps(Stlc):
   E t                            ~domain: t
   v E                            rule "AppAbs":
   ...                              E[(λ x: T. t₁₂) v₂] --> E[[x ↦ (v₂ ↑ T)] t₁₂]
```

```coq
Inductive steps : Stlc_t -> Stlc_t -> Prop :=
  | AppAbs : forall (x : Stlc_x) (T : Stlc_T) (t_12 v_2 r1 : Stlc_t),
      is_v v_2 -> subst_rel x (t_up v_2 T) t_12 r1 ->
      steps (t_app (t_lam x T t_12) v_2) r1
  ...
  | steps_in_3 : forall (v_1 t_91 t_92 : Stlc_t),      (* v E *)
      is_v v_1 -> steps t_91 t_92 ->
      steps (t_app v_1 t_91) (t_app v_1 t_92)
```

So the model keeps the form Redex steps and traces, and the Rocq file has
an ordinary inductive relation, with every lemma a judgment gets. A
nonterminal with `hole` among its productions is taken to be a context and
is not exported as a type. A rule of a reduction can have the premises a
judgment's rule has, on lines after the step: `l ∉ [l₁, ...]`, `x₁ ≠ x`, or
a judgment that holds, whose outputs the right-hand side may use.

What is left out, with the reason: a rule whose context is not the same
one around both sides (one that drops or captures it), a rule about a
whole term in a relation whose other rules step inside a context, a
relation that `~extends` another, one with no `~domain` that is a
nonterminal, and as always a rule with a `~when` condition in Rhombus.

**Exchanging names.** Nothing in a rule can tell one name from another,
so a judgment that holds still holds with two names exchanged throughout.
For a language with one kind of name the export states and proves this
for each judgment, metafunction and predicate, as `rel_swap`:

```coq
Lemma subst_rel_swap : forall swA swB i1 i2 i3 i4,
  subst_rel i1 i2 i3 i4 ->
  subst_rel (Stlc_x_swap swA swB i1) (Stlc_t_swap swA swB i2)
            (Stlc_t_swap swA swB i3) (Stlc_t_swap swA swB i4).
Lemma types_swap : forall swA swB i1 i2 i3,
  types i1 i2 i3 ->
  types (map (fun e => (Stlc_x_swap swA swB (fst e), snd e)) i1)
        (Stlc_t_swap swA swB i2) i3.
```

Each position is exchanged as its type says: a name, a term, a list or a
tuple of those (a context is a list of pairs), and a type with no names in
it is left as it is. A relation with no names in any position has no such
lemma, having nothing to say. This is the fact a proof needs to move what
a rule says about its own bound name to a fresh one, after the inversion
lemma for a form that binds.

The proof applies each rule to its own variables exchanged, so it is
written only where every premise is of a shape it knows how to carry
across: another relation that has the lemma, such a relation said of each
element of a list, a membership, or that two names differ. Otherwise the
file says in a comment which premise stood in the way.

**Modes** are not carried over. A judgment's inputs and outputs are all
just positions of a relation. That a metafunction has one value for its
arguments is a theorem to prove about `f_rel`, not something the definition
says.

[tests/rocq.rhm](tests/rocq.rhm) has an example of each row.
[private/rocq.rkt](private/rocq.rkt) is the translation.

## Forms

```
language Name:
  ~extends: Parent                    // optional: define-extended-language
  ~strict                             // optional: see "Book notation"
  ~exportable                         // optional: strict, and held to the Rocq export
  nt ...: pattern                     // one alternative per line
  ~binding_forms:
    pattern-with-~refers_to ...
  ~free_names: fv: t -> xs            // optional: derive the free names of a term
  ~substitution: subst: x t t -> t    // optional: derive substitution
  ~operators:                         // optional; tightest first
    ~right: op ...
    op ...                            // left-associative

reduction name(Lang):
  ~domain: pattern
  ~extends: other_relation
  lhs --> rhs                         // anonymous rule
  rule name_or_string:
    lhs --> rhs
    ~when: rhombus_expr               // side-condition
    ~where pattern: term
    ~fresh: x ...
    x ∉ Y                             // a premise, as in a judgment:
    (name term ...)                   //   ∈ ∉ ≠, or a judgment that holds

metafunction name(Lang):
  ~contract: pattern ... -> pattern
  (name pattern ...) = term
  case:
    (name pattern ...) = term
    ~when: rhombus_expr
    ~where pattern: term

judgment name(Lang):
  ~mode: I I O
  ~contract: pattern ...
  ~notation: Γ ⊢ t : T                // optional: see "Book notation"
  rule name_or_string:
    (name term ...)                   // premise: judgment use,
    ~where pattern: term              //   ~where, ~when,
    x ∈ Y                             //   or ∈ ∉ ≠ =
    ------------------------
    (name pattern ...)                // conclusion
  rule axiom:
    (name pattern ...)                // no dashes: just a conclusion
```

Wherever a form shows `(name term ...)`, the call spelling
`name(term, ...)` is the same term.

Expressions and functions:

| Form | Meaning |
| --- | --- |
| `term(template)` | build a term |
| `term(Lang, template)` | build a term, reading infix operators by `Lang`'s precedence |
| `redex_match(Lang, pattern, expr)` | does the value match? (`redex-match?`) |
| `j(term, ...)`, `j.holds(term, ...)` | does the judgment hold? All positions, or inputs only |
| `j.solve(input, ...)` | list of outputs (a list of lists if several outputs) |
| `j.derive(term, ...)` | list of `Derivation`s |
| `j.by(term, ...)` | the rules those derivations end in |
| `alpha_equivalent(Lang, expr, expr)` | equal up to the names of bound variables |
| `j.explain(term, ...)` | print each derivation as a stack, or the failed search |
| `j.trace(term, ...)` | the search as an `Attempt`, failures included |
| `j.rules` | rule names |
| `j(term, ..., _, ..., pattern, ...)` in a pattern | match a value the judgment holds for, binding its outputs |
| `Lang.nt` in an annotation | a term matching nonterminal `nt` |
| `find_counterexample(Lang, pattern, expr)`, optionally `~attempts: n` | random testing (`redex-check`): a term that makes `expr` false, or `#false` |
| `generate_term(Lang, pattern, size)` | a random term (`generate-term`) |
| `judgment_holds((j term ...))`, `judgment_holds((j term ...), template)` | Redex's `judgment-holds`, for output patterns other than "anything" |
| `step(rel, t)` | terms reachable in one step, as a `List` |
| `step_named(rel, t)` | `[rule_name, term]` pairs |
| `normal_forms(rel, t)` | `apply-reduction-relation*` |
| `term_string(t)`, `print_term(t)` | S-expression rendering |
| `surface_string(Lang, t)`, `print_surface(Lang, t)` | the term in `Lang`'s own notation |
| `test_step(rel, from, to, ...)` | `test-->` |
| `test_reduces(rel, from, to)` | `test-->>` |
| `test_equal(expr, expr)`, `test_judgment((j term ...))`, `test_results()` | Redex's test forms |
| `j.handle` | the judgment as a `JudgmentHandle`; see "Judgments as relations" |
| `rocq(Lang)`, `rocq(Lang, path)` | the language and its judgments as Rocq definitions; see "Exporting to Rocq" |

## In the editor

In DrRacket, or VS Code with racket-langserver (Magic Racket), a model
written with these forms can be looked up like ordinary code:

- **Go to definition** on `-->`, `rule`, `case`, `hole`, `number`,
  `variable_not_otherwise_mentioned` and the rest of Redex's notation lands
  on its entry in [notation.rhm](notation.rhm), which says what it means.
  On a nonterminal it lands where the language defines it; on an operator
  or keyword of the grammar, such as `⨾` or `if`, on the first production
  that writes it; and on a metafunction or judgment named in a rule, on
  that definition.
- **Hover** shows what the piece under the pointer is: for a notation
  entry, its text; for a nonterminal or a metavariable such as `m_1`, its
  productions (`E ::= hole | □ E | ...`), whether it is a context, and what
  it means in a pattern or a template; for an operator or keyword of the
  grammar, the productions it is written in and how it groups; for the
  brackets of `E[t]`, plugging (go to definition on a bracket opens
  `in_hole`); and for clause keywords such as
  `~domain:`, `~when:` and `~mode:`, what the clause does.

Hover text is sent the way Typed Racket sends types, on the
`online-check-syntax` log, so it shows up only while the editor expands the
file. See `redex-uses` in [private/shim.rkt](private/shim.rkt).

## How it works

- [redex.rhm](redex.rhm) holds the macros. Each one converts shrubbery
  terms to an S-expression tree and hands it to Redex with
  `defn_meta.pack_s_exp` / `expr_meta.pack_s_exp`.
- [private/surface.rkt](private/surface.rkt) prints terms back using the
  layouts that `language` records.
- [private/shim.rkt](private/shim.rkt) re-exports Redex to Rhombus and
  handles two interop details:
  - Redex recognizes `::=`, `-->`, `hole`, `in-hole`, `I`, `O`, and the
    template `...` by *binding*, so the generated code uses identifiers
    from the shim's scope rather than the ones typed in the Rhombus module.
  - Judgment forms are bound in their own binding space (an interned
    scope), added to the judgment's name and to identifiers inside terms.
  - Redex rebuilds the syntax of rule bodies, which drops the lexical
    context Rhombus needs to interpret literals inside `$` escapes. The
    `rhombus-escape` macro reattaches it.

## Limitations

- Precedence covers binary infix operators only: no prefix or postfix
  operators, and a `term` or test form inside a `$` escape does not inherit
  the enclosing form's language (use `term(Lang, ...)`).
- A flat list such as `(1 + 2 * 3)`, built without a language, prints as
  written and would read back grouped in a language that declares `+`
  and `*`.
- Printed terms use one space between items and print on one line, so
  spacing is not preserved (`e.first` prints as `e . first`) and long terms
  are not wrapped.
- Printing picks the first production that fits. If two productions of
  different nonterminals have the same shape, a term printed on its own
  (rather than as part of a larger term or a judgment) may get the wrong
  one's punctuation. Productions written with `E[e]` or `$` have no
  printed form.
- `surface_string` uses Redex's internal `compile-pattern` / `match-pattern`
  to test nonterminal membership, which is not a documented interface.
- `:` and `|` are shrubbery punctuation and never appear in a term. To use
  them as symbols, write `#{:}` / `#{\|}`. A colon in a production or a
  judgment's notation is written as itself and only says where a part ends.
- A keyword form nested in a part of another that is not the last needs
  parentheses when they share a literal, as in
  `if (if a then b else c) then d else e`.
- A judgment's notation is known in the module that defines it. From another
  module, write `j(term, ...)`.
- Two judgments whose notations have the same shape cannot be told apart;
  the one defined last is taken.
- In a `~strict` language a name used before its definition is refused unless
  it is called, as in `f(a)`. Define a metafunction before the rules that use
  it in S-expression style or by a notation.
- The fresh-name printing gives a renamed variable a prime per clash, so a
  term with several renamed copies of `x` shows `x′`, `x′′`.
- A value spliced in with `$` must already be a Redex term: symbols, numbers,
  strings, and `PairList`s. A Rhombus `List` is not converted.
- Not wrapped yet: `define-relation`, `define-union-language`, `context-closure` / `compatible-closure`,
  `traces` / `stepper` (GUI), and typesetting (`render-language` etc.). The
  values are real Redex values, so these can be used from a Racket module in
  the meantime.
- Rule names written as identifiers keep their underscores (`beta_v`).
- A search trace is made of judgment calls. It shows which call got stuck
  and which rules matched it, but not which premise or `~when` condition
  inside a rule failed; that has to be read off the calls beneath it.
  Metafunction calls made from `~where` clauses are not recorded (only an
  error they raise is).
- Tracing uses Redex's `current-traced-metafunctions` hook with caching off,
  and discards anything printed while the search runs.
- "Rules that match" looks judgments up by name, so two judgments with the
  same name in one program share the most recently defined one's rules.
- A frame's bindings come from matching the rule's conclusion, so variables
  that appear only in premises are not listed, unnamed rules list none, and
  neither does a rule whose conclusion calls a metafunction.
- A judgment used as a pattern runs the judgment twice (once to test, once
  to bind), and binds only the first solution.
- Forms that take a language take a plain name, so a language imported
  under a prefix (`m.Lam`) has to be imported without one.
- A term whose head is a judgment's name is read as a use of that judgment,
  as in Racket Redex, so `term(types(...))` is an error.
