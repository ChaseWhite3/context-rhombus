(* Interpret the exported category terms in a typed RelationAlgebra model. *)
From Stdlib Require Import Program.Equality.
From RelationAlgebra Require Import monoid.
From CA Require Import Cat.

Local Open Scope ra_terms.
Local Open Scope ra_scope.

Section Model.
  Context {X : monoid.ops}.
  Variable env : Cat_x -> { a : ob X & { b : ob X & X a b } }.

  (* Composition is interpretable when both arrows share a middle object. *)
  Inductive denotes : Cat_m -> forall a b : ob X, X a b -> Prop :=
  | denotes_var : forall v,
      denotes (m_x v) (projT1 (env v)) (projT1 (projT2 (env v)))
        (projT2 (projT2 (env v)))
  | denotes_source : forall t a b (x : X a b),
      denotes t a b x -> denotes (m_box t) a a (one a)
  | denotes_target : forall t a b (x : X a b),
      denotes t a b x -> denotes (m_box_after t) b b (one b)
  | denotes_compose : forall s t a b c (x : X a b) (y : X b c),
      denotes s a b x -> denotes t b c y ->
      denotes (m_then s t) a c (x ⋅ y).

  Context {l : level} {laws : monoid.laws l X}.

  (* Equivalence is the library's equality within a hom-set. *)
  Theorem rewrites_sound : forall s t,
    rewrites s t ->
    forall a b (x : X a b), denotes s a b x ->
    exists y : X a b, denotes t a b y /\ x ≡ y.
  Proof.
    intros s t H; induction H; intros a b x D.
    all: dependent destruction D.
    all: repeat match goal with
      | H : denotes (m_box _) _ _ _ |- _ => dependent destruction H
      | H : denotes (m_box_after _) _ _ _ |- _ => dependent destruction H
      | H : denotes (m_then _ _) _ _ _ |- _ => dependent destruction H
      end.
    - eexists. split; [eapply denotes_source; eassumption | reflexivity].
    - eexists. split; [eapply denotes_target; eassumption | reflexivity].
    - eexists. split; [eassumption | apply dot1x].
    - eexists. split; [eassumption | apply dotx1].
    - eexists. split.
      + eapply denotes_source, denotes_compose; [eassumption |].
        eapply denotes_source; eassumption.
      + reflexivity.
    - eexists. split.
      + eapply denotes_target, denotes_compose; [| eassumption].
        eapply denotes_target; eassumption.
      + reflexivity.
    - eexists. split.
      + eapply denotes_compose; [eapply denotes_compose |]; eassumption.
      + apply dotA.
    - edestruct IHrewrites as [y [Dy _]]; [eassumption |].
      eexists. split; [eapply denotes_source; exact Dy | reflexivity].
    - edestruct IHrewrites as [y [Dy _]]; [eassumption |].
      eexists. split; [eapply denotes_target; exact Dy | reflexivity].
    - edestruct IHrewrites as [x' [Dx Ex]]; [eassumption |].
      eexists. split.
      + eapply denotes_compose; [exact Dx | eassumption].
      + apply dot_weq; [exact Ex | reflexivity].
    - edestruct IHrewrites as [y' [Dy Ey]]; [eassumption |].
      eexists. split.
      + eapply denotes_compose; [eassumption | exact Dy].
      + apply dot_weq; [reflexivity | exact Ey].
  Qed.
End Model.
