(* Freyd and Scedrov, Categories, Allegories, 1.1: what follows from the
   axioms, proved.

   Cat.v is the export of ../1.1-basic-definitions.rhm: the terms, and
   `rewrites`, one use of an axiom read left to right, anywhere inside a
   term. Equality is what the axioms generate: `rewrites` in either
   direction, any number of times.

   This is the equational part of the theory. That composition is partial
   is not said here; see part 3 of the model. *)
From Stdlib Require Import String List Setoid Morphisms RelationClasses.
From CA Require Import Cat.

Notation "□ x" := (m_box x) (at level 35, right associativity).
Notation "x □'" := (m_box_after x) (at level 34, left associativity).
Notation "x ⨾ y" := (m_then x y) (at level 40, left associativity).

Inductive equal : Cat_m -> Cat_m -> Prop :=
  | by_axiom : forall a b, rewrites a b -> equal a b
  | equal_refl : forall a, equal a a
  | equal_sym : forall a b, equal a b -> equal b a
  | equal_trans : forall a b c, equal a b -> equal b c -> equal a c.

Infix "≡" := equal (at level 70).

#[export] Instance equal_equivalence : Equivalence equal.
Proof.
  split; [ exact equal_refl | exact equal_sym | exact equal_trans ].
Qed.

(* Equal terms are equal inside a larger term: the rules the export wrote
   for the context, lifted from one use of an axiom to any number. *)
Lemma inside_source : forall a b, a ≡ b -> □ a ≡ □ b.
Proof.
  induction 1; [ apply by_axiom; apply rewrites_in_2; assumption
               | reflexivity | symmetry; assumption | etransitivity; eassumption ].
Qed.

Lemma inside_target : forall a b, a ≡ b -> a □' ≡ b □'.
Proof.
  induction 1; [ apply by_axiom; apply rewrites_in_3; assumption
               | reflexivity | symmetry; assumption | etransitivity; eassumption ].
Qed.

Lemma inside_left : forall a b c, a ≡ b -> a ⨾ c ≡ b ⨾ c.
Proof.
  induction 1; [ apply by_axiom; apply rewrites_in_4; assumption
               | reflexivity | symmetry; assumption | etransitivity; eassumption ].
Qed.

Lemma inside_right : forall a b c, a ≡ b -> c ⨾ a ≡ c ⨾ b.
Proof.
  induction 1; [ apply by_axiom; apply rewrites_in_5; assumption
               | reflexivity | symmetry; assumption | etransitivity; eassumption ].
Qed.

#[export] Instance source_proper : Proper (equal ==> equal) m_box.
Proof. intros a b H. apply inside_source. exact H. Qed.
#[export] Instance target_proper : Proper (equal ==> equal) m_box_after.
Proof. intros a b H. apply inside_target. exact H. Qed.
#[export] Instance then_proper : Proper (equal ==> equal ==> equal) m_then.
Proof.
  intros a b H c d K. transitivity (b ⨾ c); [ apply inside_left | apply inside_right ]; assumption.
Qed.

(* The axioms, as equations. *)
Lemma target_of_source : forall x, (□ x) □' ≡ □ x.
Proof. intro x. apply by_axiom. apply target_of_a_source. Qed.
Lemma source_of_target : forall x, □ (x □') ≡ x □'.
Proof. intro x. apply by_axiom. apply source_of_a_target. Qed.

(* 1.13. □(□x) = □x, because □(□x) = □((□x)□) = (□x)□ = □x. *)
Theorem source_of_source : forall x, □ (□ x) ≡ □ x.
Proof.
  intro x.
  transitivity (□ ((□ x) □')).
  { (* a source is its own target, used right to left inside the outer □ *)
    rewrite target_of_source. reflexivity. }
  transitivity ((□ x) □').
  { apply source_of_target. }
  apply target_of_source.
Qed.

(* Similarly (x□)□ = x□. *)
Theorem target_of_target : forall x, (x □') □' ≡ x □'.
Proof.
  intro x.
  transitivity ((□ (x □')) □').
  { rewrite source_of_target. reflexivity. }
  transitivity (□ (x □')).
  { apply target_of_source. }
  apply source_of_target.
Qed.

Print Assumptions source_of_source.
Print Assumptions target_of_target.
