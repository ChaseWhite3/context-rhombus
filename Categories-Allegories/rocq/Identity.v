(* Freyd and Scedrov, Categories, Allegories, page 4: identity morphisms.

   "The following are equivalent properties on a morphism e", and such an
   e is called an identity morphism. A morphism is a defined term. The
   equations are in the symmetric sense, which for a defined e is that
   the other side is defined and equal to it; the last two are directed,
   in the sense of 1.12. *)
From Stdlib Require Import String List Setoid Morphisms RelationClasses.
From CA Require Import Cat Basic Defined.

Section Identity.
  Variable e : Cat_m.

  (* there exists x such that e = □x *)
  Definition is_a_source : Prop := exists x, e ≡ □ x.
  (* there exists x such that e = x□ *)
  Definition is_a_target : Prop := exists x, e ≡ x □'.
  (* e = □e *)
  Definition own_source : Prop := e ≡ □ e.
  (* e = e□ *)
  Definition own_target : Prop := e ≡ e □'.
  (* for all x, ex ≖ x *)
  Definition left_unit : Prop := forall x, e ⨾ x ≖ x.
  (* for all x, xe ≖ x *)
  Definition right_unit : Prop := forall x, x ⨾ e ≖ x.

  (* The first four are equivalent as equations: they need nothing of e. *)

  Lemma source_own_source : is_a_source <-> own_source.
  Proof.
    split.
    - (* e = □x, so □e = □(□x) = □x = e *)
      intros [x E]. unfold own_source.
      rewrite E at 2. rewrite source_of_source. exact E.
    - intro E. exists e. exact E.
  Qed.

  Lemma target_own_target : is_a_target <-> own_target.
  Proof.
    split.
    - intros [x E]. unfold own_target.
      rewrite E at 2. rewrite target_of_target. exact E.
    - intro E. exists e. exact E.
  Qed.

  Lemma own_source_own_target : own_source <-> own_target.
  Proof.
    unfold own_source, own_target. split; intro E.
    - (* e□ = (□e)□ = □e = e *)
      rewrite E at 2. rewrite target_of_source. exact E.
    - (* □e = □(e□) = e□ = e *)
      rewrite E at 2. rewrite source_of_target. exact E.
  Qed.

  (* The last two say what e does to what it is composed with. Going from
     them to the equations, e is composed with its own target and with its
     own source, and for those compositions to be defined e has to be. *)
  Hypothesis morphism : defined e.

  Lemma own_source_left_unit : own_source <-> left_unit.
  Proof.
    split.
    - (* where ex is defined, e = e□ = □x, so ex = (□x)x = x *)
      intros E x [_ [Dx M]]. unfold ends_meet in M.
      split; [ exact Dx | ].
      assert (E' : e ≡ □ x)
        by (rewrite <- M; apply own_source_own_target; exact E).
      rewrite E'. apply its_source_then_it.
    - (* e(e□) is defined, and is e; the unit law says it is e□ *)
      intro U. apply own_source_own_target. unfold own_target.
      destruct (U (e □')) as [_ K].
      + simpl. repeat split; try assumption. unfold ends_meet.
        symmetry. apply source_of_target.
      + rewrite <- K. symmetry. apply it_then_its_target.
  Qed.

  Lemma own_source_right_unit : own_source <-> right_unit.
  Proof.
    split.
    - (* where xe is defined, x□ = □e = e, so xe = x(x□) = x *)
      intros E x [Dx [_ M]]. unfold ends_meet in M.
      split; [ exact Dx | ].
      assert (E' : e ≡ x □') by (rewrite M; exact E).
      rewrite E'. apply it_then_its_target.
    - (* (□e)e is defined, and is e; the unit law says it is □e *)
      intro U. unfold own_source.
      destruct (U (□ e)) as [_ K].
      + simpl. repeat split; try assumption. unfold ends_meet.
        apply target_of_source.
      + rewrite <- K. symmetry. apply its_source_then_it.
  Qed.

  (* The six are equivalent. *)
  Theorem identity_conditions :
    (is_a_source <-> is_a_target)
    /\ (is_a_target <-> own_source)
    /\ (own_source <-> own_target)
    /\ (own_target <-> left_unit)
    /\ (left_unit <-> right_unit).
  Proof.
    pose proof source_own_source. pose proof target_own_target.
    pose proof own_source_own_target. pose proof own_source_left_unit.
    pose proof own_source_right_unit. tauto.
  Qed.
End Identity.

(* Such an e is called an IDENTITY MORPHISM. *)
Definition identity (e : Cat_m) : Prop := defined e /\ own_source e.

(* The source and the target of a morphism are identity morphisms. *)
Theorem source_is_identity : forall x, defined x -> identity (□ x).
Proof.
  intros x D. split; [ exact D | ]. unfold own_source. symmetry. apply source_of_source.
Qed.

Theorem target_is_identity : forall x, defined x -> identity (x □').
Proof.
  intros x D. split; [ exact D | ]. apply own_source_own_target. unfold own_target.
  symmetry. apply target_of_target.
Qed.

(* and an identity is a unit for composition on both sides, wherever the
   composition is defined *)
Corollary identity_units : forall e, identity e ->
  (forall x, e ⨾ x ≖ x) /\ (forall x, x ⨾ e ≖ x).
Proof.
  intros e [D E]. split.
  - apply own_source_left_unit; assumption.
  - apply own_source_right_unit; assumption.
Qed.

Print Assumptions identity_conditions.
Print Assumptions identity_units.
