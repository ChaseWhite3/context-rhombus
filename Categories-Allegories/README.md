# Categories, Allegories

Freyd and Scedrov's book, a section at a time, written with
[rhombus-redex](../rhombus-redex) the way the [TAPL lessons](../TAPL) are:
the definitions as a model that runs, the book's derivations checked
against it, and what can be proved, proved in Rocq from the model's export.

| Section | File | What is in it |
|---|---|---|
| 1.1 Basic definitions, 1.11 to 1.16 | [1.1-basic-definitions.rhm](1.1-basic-definitions.rhm) | The theory of categories: `□ x`, `x □`, `x ⨾ y` and the axioms as rewrite rules; 1.13 as a checked derivation; the directed equality of 1.12; a small category in which the axioms and the six conditions for an identity morphism are checked |
| Allegory fragment | [allegory.rhm](allegory.rhm) | Composition, converse, and meet, with converse rewrites, order proofs, and a derivation of the opposite modular law |

```sh
racket 1.1-basic-definitions.rhm        # the derivations, printed
raco test 1.1-basic-definitions.rhm     # the checks
raco test allegory.rhm                  # converse rewrites and order proofs
./rocq/build.sh                         # export to Rocq and check the proofs
```

## Notation

The book writes the source of `x` as `□x`, its target as `x□`, and the
composition of `x` and `y` as `xy`: first `x`, then `y`. Here they are
`□ x`, `x □` and `x ⨾ y`. The square is an operation, written on the side
of `x` where that end of the arrow is; it is not the hole of an evaluation
context, which Redex also draws as a square.

## What is checked

An axiom `l = r` is a rule that rewrites `l` to `r` anywhere inside a term.
A derivation in the book is a chain of terms, and `derivation` checks that
each is equal to the next by one use of an axiom, and says which and in
which direction:

```
1.13  the source of a source
    □ (□ x)
  = □ ((□ x) □)      by target of a source ←
  = (□ x) □      by source of a target →
  = □ x      by target of a source →
```

The directed equality of 1.12, `s ≖ t`, says that if `s` is defined then
so is `t` and they are equal. It has an input and an output, as the mode
of a judgment has. `directed_derivation` checks a chain that starts from a
term taken to be defined: besides the axioms, a link may put `x □` and
`□ y` for one another once a composition `x ⨾ y` has been met, because
being defined is that its ends meet. Read backwards the chain fails, at
that link:

```
1.12  the source of a composite, where it is defined
    □ (x ⨾ y)
  ≖ □ (x ⨾ (□ y))      by source of a composite →
  ≖ □ (x ⨾ (x □))      by ends meet in x ⨾ y ←
  ≖ □ x      by it, then target →
```

Composition is partial: `x ⨾ y` is defined iff `x □ = □ y`. Rewriting
terms does not see that, so the model also has a small category with the
operations as tables, in which each axiom is checked in the book's
symmetric sense (1.11) however the variables are given arrows, and the
directed equality of 1.12 is checked to be directed. Those are checks on
one category, not proofs.

## What is proved

[rocq/Cat.v](rocq/Cat.v) is the export of the model: the terms, and one
use of an axiom anywhere inside a term.

[rocq/Basic.v](rocq/Basic.v) takes equality to be what the axioms
generate, and proves 1.13 for every term, and the two equations of 1.12
with "the composition is defined" as the hypothesis that its ends meet.

[rocq/Defined.v](rocq/Defined.v) says which terms are defined, with the
book's first axiom as the definition: a composition is defined when its
parts are and their ends meet. Then:

| | Statement | Theorem |
|---|---|---|
| 1.11 | the axioms hold in the symmetric sense: equal terms are defined together | `equal_defined`, `equal_symmetric` |
| 1.12 | `□(xy) ≖ □x` and `(xy)□ ≖ y□`, from the axioms | `directed_source`, `directed_target` |
| 1.12 | it is directed: were it symmetric, any two morphisms would compose | `directed_source_not_symmetric` |
| 1.12 | the axiom `□(xy) = □(x(□y))`, from the directed rule in its place | `ends_meet_source'`, `axiom_from_directed` |
| | everything the directed rule proves, the axiom proves | `directed_within_axiom` |

`equal_defined` is what lets equality rewrite freely: a chain of equations
between two defined terms passes only through defined terms. Its one hard
case is associativity, where `x(yz)` and `(xy)z` are defined together
because `□(yz)` is `□y` and `(xy)□` is `y□`: the two axioms about the ends
of a composition are there for this.

[rocq/Identity.v](rocq/Identity.v) is page 4: the six properties of a
morphism `e` that each say it is an identity are equivalent
(`identity_conditions`). The four that are equations (`e = □x` for some
`x`, `e = x□` for some `x`, `e = □e`, `e = e□`) are equivalent for any
term. The two that are unit laws (`ex ≖ x` and `xe ≖ x` for all `x`) need
`e` to be a morphism, that is, defined: going from a unit law to an
equation composes `e` with its own target or its own source, and that
composition has to be defined. The source and the target of a morphism
are identities (`source_is_identity`, `target_is_identity`).

[rocq/Models.v](rocq/Models.v) says what a category is: morphisms with a
source, a target and a partial composition, satisfying the axioms as the
book writes them. A term has a value in a category once its variables are
given morphisms, and terms the axioms prove equal have the same value in
every category (`sound`); a term the theory calls defined has a value
(`defined_has_value`).

[rocq/RelationAlgebraModel.v](rocq/RelationAlgebraModel.v) is an optional
adapter for the `RelationAlgebra` library. It interprets `□ x` and `x □`
as identities at the source and target of `x`, and `⨾` as the library's
typed composition. Variables are assigned arrows together with their
endpoints. `rewrites_sound` proves that if the left side of any generated
`rewrites` step denotes an arrow, the right side denotes an equivalent
arrow in the same hom-set. This includes steps inside a larger term.
With `RelationAlgebra` installed, check both adapters from this directory.

```sh
./rocq/build.sh --relation-algebra
```

## Converse, meet, and the modular law

The same exporter generates [rocq/Allegory.v](rocq/Allegory.v) from
the allegory fragment. The converse rules distribute converse over
composition and meet and remove double converse. They apply anywhere in a
term. The modular axiom is `below((p ⨾ q) ∩ r, p ⨾ (q ∩ (p° ⨾ r)))`.

`order_proof(d, s, t)` checks that the supplied proof `d` establishes
`s ≦ t`. It supports reflexivity, chains whose adjacent terms match, and
lifting inequalities through composition, meet, and converse. The
`forward` and `backward` steps both use the same equations as the
stepper. In either direction, supply the equation's left-hand term so
the checker can compute its right-hand term.

For the opposite modular law, let `L = (p ⨾ q) ∩ r` and
`R = (p ∩ (r ⨾ q°)) ⨾ q`. The proof runs through their converses.

```text
L° = (q° ⨾ p°) ∩ r°
   ≦ q° ⨾ (p° ∩ ((q°)° ⨾ r°))
   = R°
```

Taking converse again gives `L ≦ R` by double converse.
`opposite_modular` checks this proof in Rhombus, and
`opposite_modular_derived` checks the exported proof in Rocq.

[rocq/AllegoryModel.v](rocq/AllegoryModel.v) interprets converse by
swapping the endpoints and meet on arrows with the same endpoints.
`converse_rewrites_sound` proves that each generated step preserves
equivalence. The `nested_converse` example applies the generated
context rule with `E = r ⨾ ⬚`. `below_sound` interprets the modular
axiom using RelationAlgebra's `capdotx` law. `order_proof_sound` and
`opposite_modular_sound` turn checked proofs into inequalities between
arrows with the same endpoints.

## Operational DAGs

[operational-dag.rhm](operational-dag.rhm) lowers a finite dataflow graph
to an allegory term and a map from its names to relations. Declare input
wires with `Wire(name, domain)` and nodes with
`DagNode(output, inputs, operation)`. A node's operation is a
`Relation` from the tuple of its input domains to its output domain.
`lower_dag(inputs, nodes, outputs)` checks the wiring and schedules
nodes by dependency. The requested output wire order determines the
result tuple order.

Each step reads a tuple of input wires from a frame and adds one output
binding. Both branches of a fork read the same binding. The compiled
term composes the named frame transitions and ends with a projection to
the requested outputs. `LoweredDag.relation()` interprets that term
using the existing relation operations. Input and output values are
tuples even when there is a single wire.

```sh
racket operational-dag.rhm
raco test operational-dag.rhm
```

The diamond demo lets its first node choose red or blue. The join has
rows that accept mixed pairs, but no graph execution produces those
pairs. The demo returns only the two coherent results.
[rocq/OperationalDag.v](rocq/OperationalDag.v) proves the corresponding
diamond wiring over arbitrary binary relations. Its denotation has one
shared existential witness for the fork, and
`./rocq/build.sh --relation-algebra` checks the proof.

## Special cases of categories

[rocq/Special.v](rocq/Special.v) is 1.14 to 1.16, of categories in
general:

| | Statement | Theorem |
|---|---|---|
| 1.14 | a monoid is a category with `□x = x□ = 1` | `category_of_monoid` |
| 1.14 | the three further equations `□x = □y`, `□x = y□`, `x□ = y□` are equivalent | `one_object_conditions` |
| 1.14 | a non-empty category satisfying one of them is a monoid, its 1 the unique identity | `monoid_of_category`, `unit_unique` |
| 1.14 | and going from a monoid to its category and back gives the monoid | `monoid_round_trip` |
| 1.15 | a set is a category with `□x = x□ = xx = x` | `discrete` |
| 1.15 | `□x = x` and `x□ = x` are equivalent, and a category satisfying them so arises: `xy` is defined only when `x` is `y`, and is `x` | `discrete_conditions`, `discrete_composition` |
| 1.16 | in a category with `□x = x□`, two morphisms compose exactly when they have one source, the composition has it too, and that source is a unit | `compose_within`, `composition_stays`, `identity_is_unit` |
| 1.16 | a monoid and a discrete category are such, the latter with trivial monoids | `one_object_loops`, `discrete_loops`, `discrete_monoids_trivial` |

Two things are said less strongly than the book says them. A set becomes a
category only when it can be decided whether two of its members are the
same, since `xy` has to be a value or not. And 1.16 is stated as those
three facts about the morphisms with a given source; the monoid of each
identity is not built as a monoid in its own right.

The model has one of each as tables (the numbers mod 3, three letters, and
the numbers mod 2 beside those mod 3), and checks the axioms and each
section's further equation in it.

Not proved: that the axiom proves no more than the directed rule does
about defined terms (the other half of "equivalent" in 1.12).
