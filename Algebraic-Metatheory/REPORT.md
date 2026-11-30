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
  [example.rhm](example.rhm). Evidence about the calculus, no more. Where a
  statement about the calculus is also proved, the table says so.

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

The calculus is the simply typed lambda calculus with `Nat`, `Bool`,
records and subtyping (TAPL chapters 9, 11 and 15).

Preservation, progress, uniqueness of types and weakening are **proved**, in
[rocq/Soundness.v](rocq/Soundness.v), for the calculus as it is exported:
terms with names, every judgment closed under equality up to bound names by
a rule of its own, and substitution as a relation with the book's side
conditions. The proofs assume nothing (`Print Assumptions` reports them
closed).

| statement | as a relation | proved | also checked on |
|---|---|---|---|
| preservation | ⟶°;φ(Γ) ≤ φ(Γ) | `preservation_proved`, for every Γ | 11 closed terms |
| the same with a residual | φ(Γ) ≤ ⟶° → φ(Γ) | `preservation_residual_proved` | |
| preservation along ⟶* | (⟶*)°;φ(Γ) ≤ φ(Γ) | `preservation_star_proved` | one term |
| progress | typed ≤ value ∨ steps, as coreflexives | `progress_proved` | 11 closed terms |
| safety | a closed typed term, evaluated any distance, is a value or steps | `type_safety` | |
| uniqueness of types | φ(Γ)°;φ(Γ) ≤ Δ, where Γ gives each name one type | `unique_types_proved` | 11 closed terms, 4 types |
| ... and not for every Γ | with x at two types, x has both | `unique_types_everywhere_fails` | one context |
| weakening | φ respects extending the context | `weakening_proved`, from `typing_context` | 7 typed pairs |
| renaming | φ respects renaming, binding and term together | `renaming_proved`, for an exchange of two names | 7 typed pairs, two renamings |
| substitution | φ respects discharging an assumption | `subst_typing` | 7 typed pairs |
| evaluation by sets of names respects renaming | ψ respects f : {x} → {w} | no | one pair |

What the proofs needed beyond the argument in the book is the bookkeeping
of names, and each piece is a lemma in the file:

- Evaluation is in the model twice: the judgment `evaluates`, with its
  congruence rules written out, and the reduction relation `steps`, with
  an evaluation context. The export compiles the context into the same
  congruence rules, and `steps_is_evaluates` in `Soundness.v` proves they
  are one relation, so preservation holds of `steps` too
  (`steps_preserve_types`).
- The model's own `fv` and `subst` are no longer written out clause by
  clause: `stlc.rhm` declares `~free_names` and `~substitution`, and they
  are derived from the grammar and the binding form. The proofs are about
  the derived relations, with their clauses in the grammar's order.
- **Free names** (`Stlc_t_fv`) and that terms equal up to bound names have
  the same ones (`Stlc_t_aeq_fv`); that the exported free-names
  metafunction computes them (`fv_rel_fvs`).
- **Renaming a bound name** to any name not free in the term
  (`aeq_t_lam_rename`), and that exchanging a name that is not free for
  one that does not occur changes only bound names
  (`Stlc_t_aeq_swap_notfree`).

  These two pieces, except `fv_rel_fvs`, are no longer in the file: the
  export defines the free names of a term and proves these about them, in
  `Stlc.v`, as it does for any language that binds one kind of name.
- **Typing under a change of names and context** (`typing_perm`): one
  lemma that is weakening, strengthening and renaming at once. It is stated
  for a sequence of exchanges of names because of the binder: going under
  `λ x` into a context that already uses `x`, the bound name has to be
  exchanged for a fresh one, and the induction has to allow for it.
- **Inversion up to bound names.** A derivation need not end in the rule
  for the term's form; it can end in the rule for bound names. So what a
  typing or a substitution says about a term of a given form
  (`inv_app`, `inv_lam`, `sinv_lam`, ...) is each proved through the whole
  derivation. For the forms that do not bind the export now writes and
  proves these (`types_inv_t_app`, `subst_rel_inv_t_succ`,
  `types_inv_t_record`, ...: 39 of them for this model), and the file
  uses them. For an abstraction the export's lemma (`types_inv_t_lam`,
  `subst_rel_inv_t_lam`) gives the rule's own abstraction, equal to the
  one asked about up to bound names; `inv_lam` and `sinv_lam` get from
  there to this one's body, by the exchange of names that typing and
  substitution each survive (`typing_swap`, `subst_rel_swap`), with no
  induction of their own.
- **Substitution is total** (`subst_total`), which progress needs to take
  the β step, and **commutes with an exchange of names** (`subst_rel_swap`, which the
  export now proves, with the same for every other relation of the model).
- **Uniqueness of types needs a condition** that the statement first
  written here did not have. A context is a list, and a list can give one
  name two types; then that name has both. `unique_types` is for contexts
  that give each name one type (`functional`), and
  `unique_types_everywhere_fails` proves that the condition cannot be
  dropped. Contexts reached from the empty one by T-Abs always meet it,
  since T-Abs only adds a name the context does not have.
- **Records are lists of fields**, so every lemma has a case that goes
  field by field. Three things made that workable. The export gives each
  judgment with a premise over a list an induction principle that has a
  hypothesis for the elements (`types_ind'`, `subst_rel_ind'`,
  `fv_rel_ind'`), which Rocq's own do not. A rule about a record speaks of
  one list of triples, label, term and type together, and the record and
  its type are each a `map` over it; so the lemmas that take a derivation
  apart say how the triples of two derivations line up (`rcd_transfer`,
  `srcd_transfer`, `subst_fields`). And a projection takes the *first*
  field with its label, in typing and in evaluation alike, which is what
  makes preservation and uniqueness true of records that repeat a label
  (`first_field`, `first_unique`).
- **Subtyping without subsumption.** The book's rule, "if t : S and S <: T
  then t : T", lets a derivation guess T, and a judgment that is run
  cannot. Here a subtype is used at an argument and at an explicit upcast
  `t ↑ T`, and the upcast stays in the term: a β-step substitutes `v ↑ T`,
  and an upcast function or record is a value that passes the upcast on
  (TAPL 15.6, the coercion semantics). The consequence for the proofs is
  that a step keeps a term's type *exactly*, so preservation, the
  substitution lemma and uniqueness of types are the statements they were
  before, each with new cases. With subsumption a conditional's branches
  could stop agreeing after a step, and typing them would need joins of
  types (16.3) and their theory.
- **What is needed of subtyping is only what it is below.** Each rule that
  takes an upcast apart reads `S <: T` backwards: below `Bool` is `Bool`
  (`sub_bool`), below a function type a function type, contravariantly
  (`sub_arrow`), and below a record type something with each of its fields
  at a subtype (`sub_fields`). Reflexivity and transitivity of `<:` are
  true but are not used, and are not proved here.
- **The substitution lemma** (`subst_typing`), by induction on the size of
  the term, with the context of the body described as "Γ with x at type A,
  hiding any x Γ already had" (`extends`).

Two things are proved in the algebra alone, without looking inside the
calculus, in [rocq/Metatheory.v](rocq/Metatheory.v): `preservation_forms`,
that the statement with a converse and the statement with a residual are
equivalent, and `preservation_many`, that preservation for one step gives
it for any number of steps. `type_safety` is those two and progress put
together.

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
