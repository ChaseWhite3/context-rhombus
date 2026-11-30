# Categories, Allegories

Freyd and Scedrov's book, a section at a time, written with
[rhombus-redex](../rhombus-redex) the way the [TAPL lessons](../TAPL) are:
the definitions as a model that runs, the book's derivations checked
against it, and what can be proved, proved in Rocq from the model's export.

| Section | File | What is in it |
|---|---|---|
| 1.1 Basic definitions | [1.1-basic-definitions.rhm](1.1-basic-definitions.rhm) | The theory of categories: `□ x`, `x □`, `x ⨾ y` and the axioms as rewrite rules; 1.13 as a checked derivation; the directed equality of 1.12; a small category in which the axioms and the six conditions for an identity morphism are checked |

```sh
racket 1.1-basic-definitions.rhm        # the derivations, printed
raco test 1.1-basic-definitions.rhm     # the checks
./rocq/build.sh                         # export to Rocq and check the proofs
```

## Notation

The book writes the source of `x` as `□x`, its target as `x□`, and the
composition of `x` and `y` as `xy`: first `x`, then `y`. Here they are
`□ x`, `x □` and `x ⨾ y`. The square is an operation, written on the side
of `x` where that end of the arrow is; it is not the hole of an evaluation
context, which Redex also draws as a square.

## What is checked and what is proved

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

[rocq/Basic.v](rocq/Basic.v) proves 1.13 for every term, from the axioms
as the export writes them in [rocq/Cat.v](rocq/Cat.v), where equality is
what the axioms generate. It proves the two directed equalities of 1.12
with "the composition is defined" as the hypothesis that its ends meet.
What it does not have is a general account of which terms are defined, so
the converse in 1.12 (that the directed form gives the axiom back) and the
six conditions for an identity are not proved.
