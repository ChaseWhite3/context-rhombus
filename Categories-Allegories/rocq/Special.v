(* Freyd and Scedrov, Categories, Allegories, 1.14 to 1.16: special cases
   of categories.

     1.14  a monoid is a category with □x = x□ = 1, and a non-empty
           category with □x = □y is a monoid
     1.15  a set is a category with □x = x□ = xx = x, and a category with
           □x = x so arises: the DISCRETE CATEGORIES
     1.16  a category with □x = x□ is a disjoint union of monoids, one for
           each identity morphism *)
From Stdlib Require Import String List Setoid Morphisms RelationClasses.
From CA Require Import Cat Basic Defined Models.

(* 1.13 in a category: the source of a source is that source *)
Lemma src_src : forall (C : Category) (x : mor C), src (src x) = src x.
Proof.
  intros C x. transitivity (src (tgt (src x))).
  - rewrite tgt_src. reflexivity.
  - rewrite src_tgt. apply tgt_src.
Qed.

(* ---------------------------------------------------------------------- *)
(* 1.14 Monoids *)

(* "a constant 1 and a binary operation xy with equations
    1x = x, x1 = x, x(yz) = (xy)z" *)
Record Monoid : Type := {
  carrier : Type;
  one : carrier;
  mul : carrier -> carrier -> carrier;
  one_mul : forall x, mul one x = x;
  mul_one : forall x, mul x one = x;
  mul_assoc : forall x y z, mul x (mul y z) = mul (mul x y) z
}.

(* "Given such we obtain a category by defining □x = x□ = 1." *)
Definition category_of_monoid (M : Monoid) : Category.
Proof.
  refine {| mor := carrier M;
            src := fun _ => one M;
            tgt := fun _ => one M;
            comp := fun x y => Some (mul M x y) |}.
  - intros x y. split; [ reflexivity | discriminate ].
  - reflexivity.
  - reflexivity.
  - intro x. rewrite one_mul. reflexivity.
  - intro x. rewrite mul_one. reflexivity.
  - reflexivity.
  - reflexivity.
  - intros x y z. simpl. rewrite mul_assoc. reflexivity.
Defined.

(* "In the other direction, given a non-empty category satisfying any one
    of the following further equations: □x = □y, □x = y□, x□ = y□" *)
Section OneObject.
  Variable C : Category.

  Definition sources_agree : Prop := forall x y : mor C, src x = src y.
  Definition source_is_target : Prop := forall x y : mor C, src x = tgt y.
  Definition targets_agree : Prop := forall x y : mor C, tgt x = tgt y.

  (* any one of them: they are equivalent *)
  Lemma one_object_conditions :
    (sources_agree <-> source_is_target) /\ (source_is_target <-> targets_agree).
  Proof.
    unfold sources_agree, source_is_target, targets_agree. repeat split.
    - intros H x y. rewrite (H x (tgt y)). apply src_tgt.
    - intros H x y. rewrite (H x x), (H y x). reflexivity.
    - intros H x y. rewrite <- (src_tgt C x). apply H.
    - intros H x y. rewrite <- (tgt_src C x). apply H.
  Qed.

  Hypothesis same : sources_agree.
  (* non-empty *)
  Variable some : mor C.

  (* Every two morphisms compose. *)
  Lemma ends_always_meet : forall x y : mor C, tgt x = src y.
  Proof. intros x y. rewrite <- (src_tgt C x). apply same. Qed.

  Definition times (x y : mor C) : mor C :=
    match comp x y with Some z => z | None => x end.

  Lemma comp_times : forall x y, comp x y = Some (times x y).
  Proof.
    intros x y. unfold times.
    destruct (comp_some C x y (ends_always_meet x y)) as [z E]. rewrite E. reflexivity.
  Qed.

  (* "we define 1 as the unique identity morphism" *)
  Definition unit : mor C := src some.

  Lemma unit_is_identity : src unit = unit.
  Proof. apply src_src. Qed.

  Lemma unit_unique : forall e : mor C, src e = e -> e = unit.
  Proof. intros e E. rewrite <- E. apply same. Qed.

  (* "and obtain a monoid" *)
  Definition monoid_of_category : Monoid.
  Proof.
    refine {| carrier := mor C; one := unit; mul := times |}.
    - (* 1x = x: 1 is □x, and (□x)x = x *)
      intro x. unfold unit, times. rewrite (same some x), src_comp_it. reflexivity.
    - (* x1 = x: 1 is x□, and x(x□) = x *)
      intro x. unfold unit, times. rewrite <- (ends_always_meet x some), it_comp_tgt. reflexivity.
    - intros x y z. pose proof (comp_assoc C x y z) as K.
      rewrite !comp_times in K. simpl in K. rewrite !comp_times in K. congruence.
  Defined.
End OneObject.

(* "Monoids, therefore, may be viewed as special cases of categories": the
   category of a monoid has one source, and its monoid is the one it came
   from. *)
Theorem monoid_category_one_object : forall M, sources_agree (category_of_monoid M).
Proof. intros M x y. reflexivity. Qed.

Theorem monoid_round_trip : forall (M : Monoid) (x : carrier M),
  let M' := monoid_of_category (category_of_monoid M) (monoid_category_one_object M) x in
  one M' = one M /\ forall a b, mul M' a b = mul M a b.
Proof. intros M x. split; reflexivity. Qed.

(* ---------------------------------------------------------------------- *)
(* 1.15 Discrete categories *)

(* "Given any set we may define □x = x□ = xx = x and obtain a category."
   For xy to be a value or not, it has to be decided whether x is y. *)
Definition discrete (A : Type) (same : forall x y : A, {x = y} + {x <> y}) : Category.
Proof.
  refine {| mor := A;
            src := fun x => x;
            tgt := fun x => x;
            comp := fun x y => if same x y then Some x else None |}.
  - intros x y. destruct (same x y); split; congruence.
  - reflexivity.
  - reflexivity.
  - intro x. destruct (same x x); congruence.
  - intro x. destruct (same x x); congruence.
  - reflexivity.
  - reflexivity.
  - intros x y z. destruct (same y z), (same x y); simpl;
      repeat match goal with |- context [same ?a ?b] => destruct (same a b) end; congruence.
Defined.

(* "Conversely, any category which satisfies either of the further
    equations □x = x or x□ = x necessarily so arises." *)
Section Discrete.
  Variable C : Category.

  Definition is_own_source : Prop := forall x : mor C, src x = x.
  Definition is_own_target : Prop := forall x : mor C, tgt x = x.

  (* either: they are equivalent *)
  Lemma discrete_conditions : is_own_source <-> is_own_target.
  Proof.
    unfold is_own_source, is_own_target. split; intros H x.
    - rewrite <- (H x) at 1. rewrite tgt_src. apply H.
    - rewrite <- (H x) at 1. rewrite src_tgt. apply H.
  Qed.

  Hypothesis own : is_own_source.

  (* so arises: xy is defined exactly when x is y, and xx = x *)
  Theorem discrete_composition : forall x y z : mor C, comp x y = Some z <-> x = y /\ z = x.
  Proof.
    pose proof (proj1 discrete_conditions own) as own'.
    intros x y z. split.
    - intro H. assert (E : x = y)
        by (rewrite <- (own' x), <- (own y); apply (comp_ends C x y z H)).
      subst y. split; [ reflexivity | ].
      pose proof (src_comp_it C x) as K. rewrite own in K. congruence.
    - intros [E1 E2]. subst y z. pose proof (src_comp_it C x) as K. rewrite own in K. exact K.
  Qed.
End Discrete.

Theorem discrete_is_discrete : forall A same, is_own_source (discrete A same).
Proof. intros A same x. reflexivity. Qed.

(* ---------------------------------------------------------------------- *)
(* 1.16 Disjoint unions of monoids *)

(* "A category that satisfies the further equation □x = x□ may be viewed
    as a disjoint union of monoids (one for each identity morphism)."

   The monoid of an identity e is the morphisms whose source is e. Two
   morphisms compose exactly when they are in one of these, the
   composition is in it too, and e is its unit. *)
Section Union.
  Variable C : Category.
  Hypothesis loops : forall x : mor C, src x = tgt x.

  Theorem compose_within : forall x y : mor C, comp x y <> None <-> src x = src y.
  Proof. intros x y. rewrite (loops x). apply comp_defined. Qed.

  Theorem composition_stays : forall x y z : mor C, comp x y = Some z -> src z = src x.
  Proof. apply src_comp. Qed.

  Theorem identity_is_unit : forall e x : mor C, src x = e ->
    comp e x = Some x /\ comp x e = Some x.
  Proof.
    intros e x E. subst e. split; [ apply src_comp_it | ].
    rewrite (loops x). apply it_comp_tgt.
  Qed.

  (* each morphism is in exactly one: that of its source, an identity *)
  Theorem its_monoid : forall x : mor C, src (src x) = src x.
  Proof. intro x. apply src_src. Qed.
End Union.

(* a monoid is the case of one, and a discrete category of trivial ones:
   "a disjoint union of trivial monoids" *)
Theorem one_object_loops : forall C, sources_agree C -> forall x : mor C, src x = tgt x.
Proof. intros C H x. rewrite <- (src_tgt C x). apply H. Qed.

Theorem discrete_loops : forall C, is_own_source C -> forall x : mor C, src x = tgt x.
Proof. intros C H x. rewrite (H x). symmetry. apply (proj1 (discrete_conditions C) H). Qed.

Theorem discrete_monoids_trivial : forall C, is_own_source C ->
  forall x y : mor C, src x = src y -> x = y.
Proof. intros C H x y E. rewrite <- (H x), <- (H y). exact E. Qed.

Print Assumptions monoid_round_trip.
Print Assumptions discrete_composition.
Print Assumptions identity_is_unit.
