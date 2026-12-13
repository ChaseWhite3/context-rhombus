(* Interpret the exported allegory fragment using RelationAlgebra. *)
From Stdlib Require Import Program.Equality.
From RelationAlgebra Require Import monoid.
From CA Require Import Allegory.

Local Open Scope ra_terms.
Local Open Scope ra_scope.

Section Model.
  Context {X : monoid.ops}.
  Variable env : Allegory_x -> { a : ob X & { b : ob X & X a b } }.

  Inductive denotes : Allegory_m -> forall a b : ob X, X a b -> Prop :=
  | denotes_var : forall v,
      denotes (m_x v) (projT1 (env v)) (projT1 (projT2 (env v)))
        (projT2 (projT2 (env v)))
  | denotes_compose : forall s t a b c (x : X a b) (y : X b c),
      denotes s a b x -> denotes t b c y ->
      denotes (m_then s t) a c (x ⋅ y)
  | denotes_converse : forall t a b (x : X a b),
      denotes t a b x -> denotes (m_converse_after t) b a (x°)
  | denotes_meet : forall s t a b (x y : X a b),
      denotes s a b x -> denotes t a b y ->
      denotes (m_meet s t) a b (x ∩ y).

  Context {l : level} {laws : monoid.laws l X} {allegory : AL ≪ l}.

  Lemma converse_axiom_sound : forall k s t,
    converse_axiom k s t ->
    forall a b (x : X a b), denotes s a b x ->
    exists y : X a b, denotes t a b y /\ x ≡ y.
  Proof.
    intros k s t H a b x D; destruct H; dependent destruction D.
    - match goal with
      | H : denotes (m_then _ _) _ _ _ |- _ => dependent destruction H
      end.
      eexists. split.
      + eapply denotes_compose; eapply denotes_converse; eassumption.
      + apply cnvdot.
    - match goal with
      | H : denotes (m_converse_after _) _ _ _ |- _ => dependent destruction H
      end.
      eexists. split; [eassumption | apply cnv_invol].
    - match goal with
      | H : denotes (m_meet _ _) _ _ _ |- _ => dependent destruction H
      end.
      eexists. split.
      + eapply denotes_meet; eapply denotes_converse; eassumption.
      + apply cnvcap.
  Qed.

  Lemma converse_axiom_sound_backward : forall k s t,
    converse_axiom k s t ->
    forall a b (x : X a b), denotes t a b x ->
    exists y : X a b, denotes s a b y /\ x ≡ y.
  Proof.
    intros k s t H a b x D; destruct H.
    - dependent destruction D.
      do 2 match goal with
      | H : denotes (m_converse_after _) _ _ _ |- _ => dependent destruction H
      end.
      eexists. split.
      + eapply denotes_converse, denotes_compose; eassumption.
      + symmetry. apply cnvdot.
    - eexists. split.
      + apply denotes_converse, denotes_converse. exact D.
      + symmetry. apply cnv_invol.
    - dependent destruction D.
      do 2 match goal with
      | H : denotes (m_converse_after _) _ _ _ |- _ => dependent destruction H
      end.
      eexists. split.
      + eapply denotes_converse, denotes_meet; eassumption.
      + symmetry. apply cnvcap.
  Qed.

  Theorem converse_rewrites_sound : forall s t,
    converse_rewrites s t ->
    forall a b (x : X a b), denotes s a b x ->
    exists y : X a b, denotes t a b y /\ x ≡ y.
  Proof.
    intros s t H; induction H; intros a b x D.
    all: try solve [eapply converse_axiom_sound; eassumption].
    all: dependent destruction D.
    - edestruct IHconverse_rewrites as [x' [Dx Ex]]; [eassumption |].
      eexists. split.
      + eapply denotes_compose; [exact Dx | eassumption].
      + apply dot_weq; [exact Ex | reflexivity].
    - edestruct IHconverse_rewrites as [y' [Dy Ey]]; [eassumption |].
      eexists. split.
      + eapply denotes_compose; [eassumption | exact Dy].
      + apply dot_weq; [reflexivity | exact Ey].
    - edestruct IHconverse_rewrites as [x' [Dx Ex]]; [eassumption |].
      eexists. split; [eapply denotes_converse; exact Dx | now apply cnv_weq].
    - edestruct IHconverse_rewrites as [x' [Dx Ex]]; [eassumption |].
      eexists. split.
      + eapply denotes_meet; [exact Dx | eassumption].
      + apply cap_weq; [exact Ex | reflexivity].
    - edestruct IHconverse_rewrites as [y' [Dy Ey]]; [eassumption |].
      eexists. split.
      + eapply denotes_meet; [eassumption | exact Dy].
      + apply cap_weq; [reflexivity | exact Ey].
  Qed.

  Theorem below_sound : forall s t,
    below s t ->
    forall a b (x : X a b), denotes s a b x ->
    exists y : X a b, denotes t a b y /\ x ≦ y.
  Proof.
    intros s t H a b x D; destruct H; dependent destruction D.
    match goal with
    | H : denotes (m_then _ _) _ _ _ |- _ => dependent destruction H
    end.
    eexists. split.
    - eapply denotes_compose; [eassumption |].
      eapply denotes_meet; [eassumption |].
      eapply denotes_compose; [eapply denotes_converse |]; eassumption.
    - apply capdotx.
  Qed.

  Theorem order_proof_sound : forall d s t,
    order_proof d s t ->
    forall a b (x : X a b), denotes s a b x ->
    exists y : X a b, denotes t a b y /\ x ≦ y.
  Proof.
    intros d s t H; induction H; intros a b x D.
    - exists x. split; [exact D | reflexivity].
    - destruct (IHorder_proof1 _ _ _ D) as [y [Dy Exy]].
      destruct (IHorder_proof2 _ _ _ Dy) as [z [Dz Eyz]].
      exists z. split; [exact Dz | now transitivity y].
    - eapply below_sound; eassumption.
    - edestruct converse_axiom_sound as [y [Dy E]]; [eassumption | exact D |].
      exists y. split; [exact Dy | now apply weq_leq].
    - edestruct converse_axiom_sound_backward as [y [Dy E]]; [eassumption | exact D |].
      exists y. split; [exact Dy | now apply weq_leq].
    - dependent destruction D.
      edestruct IHorder_proof as [x' [Dx Ex]]; [eassumption |].
      eexists. split.
      + eapply denotes_compose; [exact Dx | eassumption].
      + apply dot_leq; [exact Ex | reflexivity].
    - dependent destruction D.
      edestruct IHorder_proof as [y' [Dy Ey]]; [eassumption |].
      eexists. split.
      + eapply denotes_compose; [eassumption | exact Dy].
      + apply dot_leq; [reflexivity | exact Ey].
    - dependent destruction D.
      edestruct IHorder_proof as [x' [Dx Ex]]; [eassumption |].
      eexists. split.
      + eapply denotes_meet; [exact Dx | eassumption].
      + apply cap_leq; [exact Ex | reflexivity].
    - dependent destruction D.
      edestruct IHorder_proof as [y' [Dy Ey]]; [eassumption |].
      eexists. split.
      + eapply denotes_meet; [eassumption | exact Dy].
      + apply cap_leq; [reflexivity | exact Ey].
    - dependent destruction D.
      edestruct IHorder_proof as [x' [Dx Ex]]; [eassumption |].
      eexists. split; [eapply denotes_converse; exact Dx | now apply cnv_leq].
  Qed.

  Theorem opposite_modular_sound : forall s t,
    opposite_modular s t ->
    forall a b (x : X a b), denotes s a b x ->
    exists y : X a b, denotes t a b y /\ x ≦ y.
  Proof.
    intros s t H a b x D. destruct H.
    eapply order_proof_sound; eassumption.
  Qed.

  (* E is r ⨾ ⬚. The arrow denoted by r ends where (p ⨾ q)° starts. *)
  Example nested_converse : forall p q r a b c d
    (x : X a b) (y : X b c) (z : X d c),
    denotes p a b x -> denotes q b c y -> denotes r d c z ->
    exists w : X d a,
      denotes (m_then r (m_then (m_converse_after q) (m_converse_after p))) d a w
      /\ z ⋅ ((x ⋅ y)°) ≡ w.
  Proof.
    intros p q r a b c d x y z Dx Dy Dz.
    eapply converse_rewrites_sound.
    - apply converse_rewrites_in_3, converse_of_a_composite, composite_equation.
    - apply denotes_compose; [exact Dz |].
      apply denotes_converse, denotes_compose; assumption.
  Qed.
End Model.

Theorem opposite_modular_derived : forall p q r,
  opposite_modular (m_meet (m_then p q) r)
    (m_then (m_meet p (m_then r (m_converse_after q))) q).
Proof.
  intros p q r. apply derive_opposite_modularity.
  now repeat econstructor.
Qed.
