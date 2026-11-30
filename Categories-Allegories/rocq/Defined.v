(* Freyd and Scedrov, Categories, Allegories, 1.11 and 1.12: which terms
   are defined, and the two senses of equality.

   Composition is a partial operation, and the first axiom says where it
   is defined: xy is defined iff x□ = □y. Here that is the definition of
   `defined`, a property of terms. Then:

     1.11  the axioms hold in the symmetric sense: equal terms are
           defined together (`equal_defined`). This is a theorem about
           the axioms, and it is what lets equality in Basic.v rewrite
           freely: a chain between defined terms is of defined terms.
     1.12  directed equality, and that the axiom □(xy) = □(x(□y)) and the
           directed □(xy) ≖ □x each give the other. *)
From Stdlib Require Import String List Setoid Morphisms RelationClasses.
From CA Require Import Cat Basic.

(* ---------------------------------------------------------------------- *)
(* Defined terms *)

(* A variable stands for a morphism. The source and target of a morphism
   are morphisms. A composition is one when its parts are and their ends
   meet. *)
Fixpoint defined (t : Cat_m) : Prop :=
  match t with
  | m_x _ => True
  | □ m => defined m
  | m □' => defined m
  | m ⨾ n => defined m /\ defined n /\ ends_meet m n
  end.

(* 1.11: "if either side is defined then so is the other and they are
   equal" *)
Definition symmetric (s t : Cat_m) : Prop :=
  (defined s \/ defined t) -> defined s /\ defined t /\ s ≡ t.

(* 1.12: "if the left side is defined then so is the right and they are
   equal" *)
Definition directed (s t : Cat_m) : Prop :=
  defined s -> defined t /\ s ≡ t.

Infix "≖" := directed (at level 70).

(* ---------------------------------------------------------------------- *)
(* 1.11: the axioms hold in the symmetric sense *)

(* One use of an axiom, anywhere in a term, keeps it defined, and keeps it
   undefined. Associativity is where the two axioms about the ends of a
   composition are needed: x(yz) and (xy)z are defined together because
   □(yz) is □y and (xy)□ is y□. *)
Lemma rewrites_defined : forall a b, rewrites a b -> (defined a <-> defined b).
Proof.
  intros a b H. induction H; simpl; unfold ends_meet.
  - (* (□x)□ = □x *) tauto.
  - (* □(x□) = x□ *) tauto.
  - (* (□x)x = x *)
    pose proof (target_of_source m). tauto.
  - (* x(x□) = x *)
    pose proof (source_of_target m) as K. symmetry in K. tauto.
  - (* □(xy) = □(x(□y)) *)
    rewrite (source_of_source m_2). tauto.
  - (* (xy)□ = ((x□)y)□ *)
    rewrite (target_of_target m_1). tauto.
  - (* x(yz) = (xy)z *)
    split.
    + intros [D1 [[D2 [D3 E23]] E1]].
      assert (E12 : m_1 □' ≡ □ m_2)
        by (rewrite E1; apply source_of_composite; exact E23).
      repeat split; try assumption.
      rewrite (target_of_composite m_1 m_2 E12). exact E23.
    + intros [[D1 [D2 E12]] [D3 E3]].
      assert (E23 : m_2 □' ≡ □ m_3)
        by (rewrite <- E3; symmetry; apply target_of_composite; exact E12).
      repeat split; try assumption.
      rewrite E12. symmetry. apply source_of_composite. exact E23.
  - (* inside □ *) exact IHrewrites.
  - (* inside the target *) exact IHrewrites.
  - (* on the left of a composition *)
    pose proof (by_axiom _ _ H) as K.
    split; intros [D1 [D2 E]]; repeat split; try tauto.
    + rewrite <- K. exact E.
    + rewrite K. exact E.
  - (* on the right *)
    pose proof (by_axiom _ _ H) as K.
    split; intros [D1 [D2 E]]; repeat split; try tauto.
    + rewrite <- K. exact E.
    + rewrite K. exact E.
Qed.

Theorem equal_defined : forall a b, a ≡ b -> (defined a <-> defined b).
Proof.
  induction 1; [ apply rewrites_defined; assumption | tauto | tauto | tauto ].
Qed.

Corollary equal_symmetric : forall a b, a ≡ b -> symmetric a b.
Proof.
  intros a b H D. pose proof (equal_defined a b H). tauto.
Qed.

(* and a symmetric equation is a directed one each way *)
Lemma symmetric_directed : forall s t, symmetric s t <-> (s ≖ t /\ t ≖ s).
Proof.
  intros s t. unfold symmetric, directed. split.
  - intro H. split; intro D; [ destruct H as [? [? ?]]; auto
                             | destruct H as [? [? E]]; auto; split; [ assumption | symmetry; exact E ] ].
  - intros [H K] [D | D]; [ destruct (H D) as [? ?] | destruct (K D) as [? E] ];
      repeat split; try assumption. symmetry. exact E.
Qed.

(* ---------------------------------------------------------------------- *)
(* 1.12: □(xy) ≖ □x, from the axiom *)

Theorem directed_source : forall x y, □ (x ⨾ y) ≖ □ x.
Proof.
  intros x y [Dx [Dy E]]. split; [ exact Dx | apply source_of_composite; exact E ].
Qed.

Theorem directed_target : forall x y, (x ⨾ y) □' ≖ y □'.
Proof.
  intros x y [Dx [Dy E]]. split; [ exact Dy | apply target_of_composite; exact E ].
Qed.

(* It is directed and not symmetric: □x is defined whatever y is, and xy
   is not. The ends of x and y would have to meet for every x and y. *)
Lemma directed_source_not_symmetric :
  (forall x y, symmetric (□ (x ⨾ y)) (□ x)) -> forall x y, defined x -> defined y -> ends_meet x y.
Proof.
  intros H x y Dx Dy. destruct (H x y (or_intror Dx)) as [[_ [_ E]] _]. exact E.
Qed.

(* ---------------------------------------------------------------------- *)
(* 1.12: the axiom, from □(xy) ≖ □x

   The theory with the directed rule in place of the axiom: every other
   axiom as it was, and □(xy) = □x where the ends of x and y meet. *)
Inductive equal' : Cat_m -> Cat_m -> Prop :=
  | target_of_source' : forall m, equal' ((□ m) □') (□ m)
  | source_of_target' : forall m, equal' (□ (m □')) (m □')
  | source_then_it' : forall m, equal' ((□ m) ⨾ m) m
  | it_then_target' : forall m, equal' (m ⨾ (m □')) m
  | directed_source' : forall x y, equal' (x □') (□ y) -> equal' (□ (x ⨾ y)) (□ x)
  | target_of_a_composite' : forall x y, equal' ((x ⨾ y) □') (((x □') ⨾ y) □')
  | associativity' : forall x y z, equal' (x ⨾ (y ⨾ z)) ((x ⨾ y) ⨾ z)
  | inside_source' : forall a b, equal' a b -> equal' (□ a) (□ b)
  | inside_target' : forall a b, equal' a b -> equal' (a □') (b □')
  | inside_then' : forall a b c d, equal' a b -> equal' c d -> equal' (a ⨾ c) (b ⨾ d)
  | equal_refl' : forall a, equal' a a
  | equal_sym' : forall a b, equal' a b -> equal' b a
  | equal_trans' : forall a b c, equal' a b -> equal' b c -> equal' a c.

Infix "≡'" := equal' (at level 70).

#[export] Instance equal'_equivalence : Equivalence equal'.
Proof. split; [ exact equal_refl' | exact equal_sym' | exact equal_trans' ]. Qed.
#[export] Instance source_proper' : Proper (equal' ==> equal') m_box.
Proof. intros a b H. apply inside_source'. exact H. Qed.
#[export] Instance target_proper' : Proper (equal' ==> equal') m_box_after.
Proof. intros a b H. apply inside_target'. exact H. Qed.
#[export] Instance then_proper' : Proper (equal' ==> equal' ==> equal') m_then.
Proof. intros a b H c d K. apply inside_then'; assumption. Qed.

(* 1.13 is of the earlier axioms, so it is here too *)
Lemma source_of_source' : forall x, □ (□ x) ≡' □ x.
Proof.
  intro x. transitivity (□ ((□ x) □')).
  - rewrite target_of_source'. reflexivity.
  - rewrite source_of_target'. apply target_of_source'.
Qed.

(* the two sides of the axiom are defined together: the ends of x and □y
   meet exactly when those of x and y do *)
Lemma ends_meet_source' : forall x y, x □' ≡' □ (□ y) <-> x □' ≡' □ y.
Proof. intros x y. rewrite source_of_source'. reflexivity. Qed.

(* and where they are defined, they are equal: both are □x *)
Theorem axiom_from_directed : forall x y, x □' ≡' □ y -> □ (x ⨾ y) ≡' □ (x ⨾ (□ y)).
Proof.
  intros x y E.
  transitivity (□ x).
  - apply directed_source'. exact E.
  - symmetry. apply directed_source'. apply ends_meet_source'. exact E.
Qed.

(* Everything the directed rule proves, the axiom proves. (The other way
   holds of defined terms only: the axiom is an equation between two
   terms neither of which need be defined, and the rule says nothing of
   those.) *)
Theorem directed_within_axiom : forall a b, a ≡' b -> a ≡ b.
Proof.
  induction 1.
  - apply target_of_source.
  - apply source_of_target.
  - apply its_source_then_it.
  - apply it_then_its_target.
  - apply source_of_composite. exact IHequal'.
  - apply by_axiom. apply target_of_a_composite.
  - apply by_axiom. apply associativity.
  - rewrite IHequal'. reflexivity.
  - rewrite IHequal'. reflexivity.
  - rewrite IHequal'1, IHequal'2. reflexivity.
  - reflexivity.
  - symmetry. assumption.
  - etransitivity; eassumption.
Qed.

Print Assumptions equal_defined.
Print Assumptions directed_source.
Print Assumptions axiom_from_directed.
Print Assumptions directed_within_axiom.
