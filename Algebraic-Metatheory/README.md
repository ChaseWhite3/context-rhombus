# Algebraic metatheory: judgments as families of relations

A typing judgment is usually asked one question at a time: does this term
have this type in this context? Here it is a family of relations, one for
each context,

    φ(Γ) = { (t, T) | Γ ⊢ t : T }

and the relations have an algebra: inclusion, meet, join, converse,
composition, identity, coreflexives, closures and residuals. A statement
about the calculus becomes an inclusion between relations, and each pair
still has the derivations that put it there.

| | |
|---|---|
| [stlc.rhm](stlc.rhm) | the model: the simply typed lambda calculus with `Nat`, `Bool`, records and subtyping |
| [example.rhm](example.rhm) | the walk through, with its checks |
| [rocq/](rocq/) | the same in Rocq: the algebra with its laws proved, the model exported, and preservation and progress proved for it |
| [REPORT.md](REPORT.md) | which laws are proved, which are tested, which are not supported |
| [../rhombus-redex/relations.rhm](../rhombus-redex/relations.rhm) | the implementation |
| [../rhombus-redex/tests/relations.rhm](../rhombus-redex/tests/relations.rhm) | the laws on finite relations |

    racket example.rhm          the walk through
    raco test example.rhm       its checks
    rocq/build.sh               regenerate the Rocq files and check them

## The model

A **dependent relation** is a family φ = (φ(i)) for i in an index domain I,
with φ(i) ⊆ A(i) × B(i). Two cases matter:

- **Heterogeneous.** Typing relates terms to types. φ(Γ) cannot be composed
  with itself and has no reflexive or transitive closure, and asking for
  either is refused, with the two domains named.
- **Homogeneous.** Evaluation relates terms to terms, so it has `opt` (R?)
  and `star` (R*).

The index here is a typing context. That is a generalization of the
construction this follows, Example 3 of Gavazzo's *An Algebraic Approach to
Formal System Metatheory*, where the index is a finite set of variable
names and a family is required to be closed under renaming. A context
carries a type for each name, so a change of context has to say what
happens to the types as well, and there is more than one kind of change.
The example has both: `phi`, indexed by contexts, and `psi`, evaluation
indexed by sets of names.

## From a judgment to a relation

A judgment's name is a form that takes terms as written. `j.handle` is the
judgment as a value, and the relational view is built from that:

```
def phi = DependentRelation.from_judgment(types.handle, ~index: 0, ~source: 1, ~target: 2)
def reduces = Relation.from_judgment(evaluates.handle)

phi.at(Γ).holds(t, T)      // is the pair in φ(Γ)?
phi.at(Γ).solve(t)         // every T with (t, T) in φ(Γ)
phi.at(Γ).derive(t, T)     // every derivation of it
phi.at(Γ).explain(t, T)    // printed
```

Nothing about the judgment is reimplemented: `solve` is the judgment's own
search and `derive` its own derivations.

A view is asked, not stored. `phi.at(Γ)` does not hold its pairs, so a
relation over all terms is as usable as one over three elements.

## The operations

| | | needs |
|---|---|---|
| `R.meet(S)`, `R.join(S)` | R ∧ S, R ∨ S | the same domains |
| `R.converse()` | R° | |
| `R.compose(S)` | R;S | R to end where S starts |
| `Relation.identity(A)` | Δ | |
| `Relation.coreflexive(A, name, P)` | { (x, x) \| P(x) } | |
| `R.restrict(name, P)`, `R.corestrict(name, Q)` | p;R, R;q | |
| `R.opt()`, `R.star(~limit: n)` | R?, R* | R homogeneous |
| `R.implies(S)`, `S.implied_by(R)` | R → S, S ← R | a source that can be listed |
| `R.leq(S)`, `R.equals(S)`, `R.counterexample(S)` | R ≤ S | the pairs of R |

On a family each is done at every index: `phi.meet(psi).at(i)` is
`phi.at(i).meet(psi.at(i))`.

Domains are checked. Relations that do not fit are refused, not coerced:
`phi.at(Γ).compose(phi.at(Γ))` says that it ends in `Stlc.T` where the
other starts from `Stlc.t`.

Finite table declarations check both values of each row using the corresponding
domain’s equality. Ordinary carriers with the same name can be shared across
modules when they use the same equality function and list the same elements
in any order. Judgment carriers use the Redex language and contract position’s
domain name. Tuple carriers compare their component carriers in wire order.

## Two readings of a relation

**Extensional.** R(x, y) is true or false. This is `holds`.

**Proof-relevant.** E(x, y) is every reason x is related to y. This is
`derive`, and `holds(x, y)` is `derive(x, y) != []`.

The operations are defined on the reasons, and none of them throws a
reason away:

| relation | a reason is | |
|---|---|---|
| a judgment | a derivation: rules, premises, bindings | `Derived` |
| R ∨ S | a reason on the left, or one on the right; both kept | `OnLeft`, `OnRight` |
| R ∧ S | a reason on each side | `Both` |
| R;S | the element in the middle, and a reason for each step | `Through` |
| R° | a reason the other way round | `Backwards` |
| Δ, a coreflexive | the element, and its property | `Same`, `Satisfies` |
| R* | the points passed through, and the reasons for each step | `Path` |
| R → S | a reason for each case that had to be covered | `ForEvery` |

So typing after a step, `reduces.compose(phi.at(Γ))`, answers with the
term in the middle, the derivation of the step, and the derivation of the
typing.

The laws of the algebra are laws of the extensional reading. They are not
all laws of the reasons: R ∨ R has the pairs of R and twice its reasons.
The report says which.

## Changes of context

A `ContextMap` is a way of going from one index to another, with what it
does to the terms and types, and where it is valid. The example defines
four, and they are different things:

| kind | context | term | valid where |
|---|---|---|---|
| renaming | x:T becomes f(x):T | f applied to free names, without capture | f keeps the context's names apart |
| weakening | gains an assumption | unchanged | the name is new |
| substitution | loses the assumption x:S | [x ↦ s] | s has type S in what is left |
| retyping | an assumption's type changes | unchanged | the name is there |

`phi.respects(m, i, pairs)` checks that each pair of φ(i) is carried to a
pair of φ(m i). Typing respects the first three and not the fourth, and
asking about a change where it is not valid is an error, not an answer.

Equality up to bound names is none of these. It changes no context; it is
the equality of the domain of terms.

## Limits

- **What needs every pair needs a list.** `leq`, `equals`, `pairs`, the
  residuals and the converse of a judgment go through a domain element by
  element, and say so when they are given none. The checks in the example
  are over lists of terms it writes out.
- **Unknown is not false.** `star` looks for a path of at most `limit`
  steps. If it finds none and some path went on past the limit, it raises
  `Unknown`; `status` gives `#'holds`, `#'fails` or `#'unknown`.
- **`star` is paths, not a fixed point.** It follows the relation from an
  element; it does not compute μX. Δ ∨ R;X as a set. Its reasons are the
  paths that repeat no point.
- **The judgment's own search is not bounded.** A judgment that does not
  terminate does not terminate here either.
- **A check is not a proof.** Preservation on eleven terms is a check on
  eleven terms. The proofs are in `rocq/`: of the algebra in `Relations.v`,
  and of preservation, progress, safety, uniqueness of types and
  weakening for this calculus in `Soundness.v`.
