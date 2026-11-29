# Report: what is established

Three levels, and every claim is at exactly one of them.

- **Proved.** A Rocq proof, for all relations over all types, in
  [rocq/Relations.v](rocq/Relations.v). These are about the extensional
  reading: a relation as a predicate on pairs.
- **Tested.** Checked by running the Rhombus implementation on every
  relation between two-element domains, in
  [../rhombus-redex/tests/relations.rhm](../rhombus-redex/tests/relations.rhm).
  This says the implementation agrees with the law on those relations.
- **Checked on listed terms.** Run on the terms written out in
  [example.rhm](example.rhm). Evidence about the calculus, no more.

## The laws of the algebra

| law | proved | tested |
|---|---|---|
| composition is associative | `comp_assoc` | yes |
| Δ is an identity on both sides | `comp_id_l`, `comp_id_r` | yes |
| composition is monotone | `comp_mono` | yes |
| meet and join are commutative and idempotent | `meet_comm`, `join_comm`, `meet_idem`, `join_idem` | yes |
| meet and join are the greatest lower and least upper bounds | `meet_glb`, `join_lub` | yes |
| composition distributes over join | `comp_join_l` | no |
| converse is an involution | `conv_invol` | yes |
| converse is monotone | `conv_mono` | yes |
| (R;S)° = S°;R° | `conv_comp` | yes |
| (R ∧ S)° = R° ∧ S° | `conv_meet` | yes |
| the modular law, (R;S) ∧ T ≤ (R ∧ T;S°);S | `modular` | yes |
| R;X ≤ S exactly when X ≤ R → S | `rres_galois` | yes |
| X;R ≤ S exactly when X ≤ S ← R | `lres_galois` | yes |
| the residual is itself a solution | `rres_cancel` | yes |
| S ← R = (R° → S°)° | `lres_conv` | by construction: it is how `implied_by` is defined |
| a coreflexive is below Δ | `corefl_below` | yes |
| Δ ≤ p exactly when every element has the property | `corefl_all` | yes |
| p;R is R where the source has the property | `corefl_restrict` | yes |
| R? is extensive, reflexive, monotone, idempotent, least | `opt_*` | yes, except least |
| R* is reflexive, contains R, is transitive, and is the least such | `star_reflexive`, `star_extensive`, `star_trans`, `star_least` | yes |
| R* = Δ ∨ R;R* | `star_unfold` | yes |
| R* is monotone and idempotent | `star_mono`, `star_idem` | no |
| a law of relations holds of families at each index | `dconv_dcomp`, `dmodular` | on the typing family, at two contexts |
| families that respect a change of index are closed under ∧, ∨, °, ; | `respects_meet`, `respects_join`, `respects_conv`, `respects_comp` | no |

"Tested" is exhaustive over the 16 relations between each pair of
two-element domains: 4096 triples for the laws with three relations. It is
not a proof, and the proofs do not depend on it.

## The calculus

Nothing about the simply typed lambda calculus is proved here. Each of
these is checked on terms listed in the example, and stated as a
proposition, unproved, in [rocq/Metatheory.v](rocq/Metatheory.v).

| statement | as a relation | checked on |
|---|---|---|
| preservation | ⟶°;φ(Γ) ≤ φ(Γ) | 11 closed terms |
| progress | typed ≤ value ∨ steps, as coreflexives | 11 closed terms |
| uniqueness of types | φ(Γ)°;φ(Γ) ≤ Δ | 11 closed terms, 4 types |
| weakening | φ respects extending the context | 7 typed pairs |
| renaming | φ respects renaming, binding and term together | 7 typed pairs, two renamings |
| substitution | φ respects discharging an assumption | 7 typed pairs |
| evaluation by sets of names respects renaming | ψ respects f : {x} → {w} | one pair |

Two things about them are proved, in the algebra alone, without looking
inside the calculus:

- `preservation_forms`: the statement with a converse and the statement
  with a residual are equivalent.
- `preservation_many`: preservation for one step gives preservation for
  any number of steps.

## Not established, or not supported

**The reasons are not shown to form an allegory, and some laws fail of
them.** The laws above are about which pairs are related. Counting reasons:

- R ∨ R has the pairs of R and twice its reasons, so join is not
  idempotent on reasons.
- R ∧ R has a reason for every two of R's, so neither is meet.
- (R;S);T and R;(S;T) have the same reasons only up to how the two
  `Through`s are nested.

The tests record the first two as facts. No algebra is claimed for the
reasons: what holds is that forgetting them gives a relation for which the
laws hold, `holds(x, y)` being `derive(x, y) != []`.

**`star`'s reasons are not all derivations.** They are the paths that
repeat no point. A relation with a cycle has infinitely many derivations of
some pairs; a finite list cannot hold them.

**Inclusion over a domain that cannot be listed.** `R.leq(S)` needs the
pairs of R. Over all terms it is refused. It is not approximated by
sampling, and no universally quantified statement is decided by the
Rhombus side.

**Residuals over a source that cannot be listed.** `R → S` asks, of every x
related to y by R, whether it is related to z by S. That needs those x.

**The converse of a judgment.** A judgment is searched from its inputs.
What is related to a given output is found only by going through a listed
source.

**The least fixed point as such.** R* is computed by following paths from
an element, within a limit. The abstract characterization, least among the
reflexive transitive relations containing R, is `star_least` in Rocq and a
test on two-element domains; it is not what the code computes.

**Closure under renaming as part of what a family is.** In the
construction this follows, a family is closed under renaming by
definition. Here it is a property that can be checked of a family, on
pairs that are given. A family that fails it can still be built.

**Termination of the judgment.** The limit on `star` bounds its own
search. It does not bound the judgment underneath.

**More of the allegory.** There are no tabulations, no units, no power
objects, and no division beyond the two residuals. Relations take values
in true and false, or in lists of reasons; relations valued in another
lattice, or in a provenance algebra, are left for later.
