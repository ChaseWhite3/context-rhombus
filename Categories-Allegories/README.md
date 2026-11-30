# Categories, Allegories

Freyd and Scedrov's book, a section at a time, written with
[rhombus-redex](../rhombus-redex) the way the [TAPL lessons](../TAPL) are:
the definitions as a model that runs, the book's derivations checked
against it, and what can be proved, proved in Rocq from the model's export.

| Section | File | What is in it |
|---|---|---|
| 1.1 Basic definitions | [1.1-basic-definitions.rhm](1.1-basic-definitions.rhm) | The theory of categories: `□ x`, `x □`, `x ⨾ y` and the axioms as rewrite rules; 1.13 as a checked derivation; a small category in which the axioms and the six conditions for an identity morphism are checked |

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

Composition is partial: `x ⨾ y` is defined iff `x □ = □ y`. Rewriting
terms does not see that, so the model also has a small category with the
operations as tables, in which each axiom is checked in the book's
symmetric sense (1.11) however the variables are given arrows, and the
directed equality of 1.12 is checked to be directed. Those are checks on
one category, not proofs.

[rocq/Basic.v](rocq/Basic.v) proves 1.13 for every term, from the axioms
as the export writes them in [rocq/Cat.v](rocq/Cat.v). Equality there is
what the axioms generate; definedness is not yet part of it.
