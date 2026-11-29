(* Relations between types, and families of them indexed by a type.

   This is the extensional reading of "rhombus-redex/relations.rhm": a
   relation is a predicate on pairs. Every law below is proved, for all
   relations over all types. The Rhombus tests check the same laws on
   finite relations; here they hold with nothing listed.

   What is not here is the proof-relevant reading, in which x R y is the
   collection of its derivations. See REPORT.md. *)

Definition Rel (A B : Type) : Type := A -> B -> Prop.

Section Operations.
  Context {A B C D : Type}.

  (* R ≤ S, and having the same pairs *)
  Definition incl (R S : Rel A B) : Prop := forall x y, R x y -> S x y.
  Definition same (R S : Rel A B) : Prop := forall x y, R x y <-> S x y.

  Definition meet (R S : Rel A B) : Rel A B := fun x y => R x y /\ S x y.
  Definition join (R S : Rel A B) : Rel A B := fun x y => R x y \/ S x y.
  Definition conv (R : Rel A B) : Rel B A := fun y x => R x y.
  Definition comp (R : Rel A B) (S : Rel B C) : Rel A C :=
    fun x z => exists y, R x y /\ S y z.

  (* R → S: the greatest X with R;X ≤ S *)
  Definition rres (R : Rel A B) (S : Rel A C) : Rel B C :=
    fun y z => forall x, R x y -> S x z.
  (* S ← R: the greatest X with X;R ≤ S *)
  Definition lres (S : Rel A C) (R : Rel B C) : Rel A B :=
    fun x w => forall y, R w y -> S x y.
End Operations.

Definition id {A : Type} : Rel A A := fun x y => x = y.
(* the coreflexive of a property *)
Definition corefl {A : Type} (P : A -> Prop) : Rel A A := fun x y => x = y /\ P x.
(* R? = Δ ∨ R *)
Definition opt {A : Type} (R : Rel A A) : Rel A A := join id R.
(* R* = μX. Δ ∨ R;X, as the least relation closed under these two rules *)
Inductive star {A : Type} (R : Rel A A) : Rel A A :=
  | star_refl : forall x, star R x x
  | star_step : forall x y z, R x y -> star R y z -> star R x z.

Infix "⊆" := incl (at level 70).
Infix "≡" := same (at level 70).
Infix ";;" := comp (at level 45, right associativity).
Infix "⊓" := meet (at level 40, left associativity).
Infix "⊔" := join (at level 50, left associativity).
Notation "R °" := (conv R) (at level 30, format "R °").

Ltac relate := unfold same, incl, meet, join, conv, comp, rres, lres, id, corefl, opt in *; firstorder (subst; eauto).

Section Laws.
  Context {A B C D : Type}.
  Implicit Types (R : Rel A B) (S : Rel B C) (T : Rel C D).

  (* ---- the order ---- *)
  Lemma incl_refl R : R ⊆ R. Proof. relate. Qed.
  Lemma incl_trans (R1 R2 R3 : Rel A B) : R1 ⊆ R2 -> R2 ⊆ R3 -> R1 ⊆ R3. Proof. relate. Qed.
  Lemma same_incl (R1 R2 : Rel A B) : R1 ≡ R2 <-> R1 ⊆ R2 /\ R2 ⊆ R1. Proof. relate. Qed.

  (* ---- composition ---- *)
  Lemma comp_assoc R S T : (R ;; S) ;; T ≡ R ;; (S ;; T). Proof. relate. Qed.
  Lemma comp_id_l R : id ;; R ≡ R. Proof. relate. Qed.
  Lemma comp_id_r R : R ;; id ≡ R. Proof. relate. Qed.
  Lemma comp_mono R R' S S' : R ⊆ R' -> S ⊆ S' -> R ;; S ⊆ R' ;; S'. Proof. relate. Qed.

  (* ---- meet and join ---- *)
  Lemma meet_comm (R1 R2 : Rel A B) : R1 ⊓ R2 ≡ R2 ⊓ R1. Proof. relate. Qed.
  Lemma join_comm (R1 R2 : Rel A B) : R1 ⊔ R2 ≡ R2 ⊔ R1. Proof. relate. Qed.
  Lemma meet_idem R : R ⊓ R ≡ R. Proof. relate. Qed.
  Lemma join_idem R : R ⊔ R ≡ R. Proof. relate. Qed.
  Lemma meet_glb (R1 R2 X : Rel A B) : X ⊆ R1 ⊓ R2 <-> X ⊆ R1 /\ X ⊆ R2. Proof. relate. Qed.
  Lemma join_lub (R1 R2 X : Rel A B) : R1 ⊔ R2 ⊆ X <-> R1 ⊆ X /\ R2 ⊆ X. Proof. relate. Qed.
  (* composition distributes over join; over meet only one way *)
  Lemma comp_join_l (R1 R2 : Rel A B) S : (R1 ⊔ R2) ;; S ≡ (R1 ;; S) ⊔ (R2 ;; S). Proof. relate. Qed.
  Lemma comp_meet_l (R1 R2 : Rel A B) S : (R1 ⊓ R2) ;; S ⊆ (R1 ;; S) ⊓ (R2 ;; S). Proof. relate. Qed.

  (* ---- converse ---- *)
  Lemma conv_invol R : R°° ≡ R. Proof. relate. Qed.
  Lemma conv_mono (R1 R2 : Rel A B) : R1 ⊆ R2 <-> R1° ⊆ R2°. Proof. relate. Qed.
  Lemma conv_comp R S : (R ;; S)° ≡ S° ;; R°. Proof. relate. Qed.
  Lemma conv_meet (R1 R2 : Rel A B) : (R1 ⊓ R2)° ≡ R1° ⊓ R2°. Proof. relate. Qed.
  Lemma conv_join (R1 R2 : Rel A B) : (R1 ⊔ R2)° ≡ R1° ⊔ R2°. Proof. relate. Qed.

  (* ---- the modular law ---- *)
  Lemma modular R S (T : Rel A C) : (R ;; S) ⊓ T ⊆ (R ⊓ (T ;; S°)) ;; S. Proof. relate. Qed.

  (* ---- residuals ---- *)
  Lemma rres_galois R (S : Rel A C) (X : Rel B C) : R ;; X ⊆ S <-> X ⊆ rres R S. Proof. relate. Qed.
  Lemma lres_galois (R : Rel B C) (S : Rel A C) (X : Rel A B) : X ;; R ⊆ S <-> X ⊆ lres S R.
  Proof. relate. Qed.
  (* so the residual is the greatest solution, and is one *)
  Lemma rres_cancel R (S : Rel A C) : R ;; rres R S ⊆ S. Proof. relate. Qed.
  Lemma lres_conv (R : Rel B C) (S : Rel A C) : lres S R ≡ (rres (R°) (S°))°. Proof. relate. Qed.
End Laws.

Section Homogeneous.
  Context {A : Type}.
  Implicit Types (R S : Rel A A) (P Q : A -> Prop).

  (* ---- coreflexives ---- *)
  Lemma corefl_below P : corefl P ⊆ id. Proof. relate. Qed.
  Lemma corefl_all P : id ⊆ corefl P <-> forall x, P x.
  Proof.
    unfold incl, id, corefl. split.
    - intros H x. apply (H x x eq_refl).
    - intros H x y E. split; [ exact E | apply H ].
  Qed.
  Lemma corefl_mono P Q : corefl P ⊆ corefl Q <-> forall x, P x -> Q x.
  Proof.
    unfold incl, corefl. split.
    - intros H x Px. apply (H x x). split; [ reflexivity | exact Px ].
    - intros H x y [E Px]. split; [ exact E | apply H; exact Px ].
  Qed.
  Lemma corefl_meet P Q : corefl P ;; corefl Q ≡ corefl (fun x => P x /\ Q x). Proof. relate. Qed.

  (* ---- reflexive closure ---- *)
  Lemma opt_extensive R : R ⊆ opt R. Proof. relate. Qed.
  Lemma opt_reflexive R : id ⊆ opt R. Proof. relate. Qed.
  Lemma opt_mono R S : R ⊆ S -> opt R ⊆ opt S. Proof. relate. Qed.
  Lemma opt_idem R : opt (opt R) ≡ opt R. Proof. relate. Qed.
  Lemma opt_least R S : id ⊆ S -> R ⊆ S -> opt R ⊆ S. Proof. relate. Qed.

  (* ---- reflexive and transitive closure ---- *)
  Lemma star_reflexive R : id ⊆ star R.
  Proof. intros x y E. unfold id in E. subst. apply star_refl. Qed.
  Lemma star_extensive R : R ⊆ star R.
  Proof. intros x y H. eapply star_step; [ exact H | apply star_refl ]. Qed.
  Lemma star_trans R : star R ;; star R ⊆ star R.
  Proof.
    intros x z [y [H1 H2]]. induction H1; [ exact H2 | ].
    eapply star_step; eauto.
  Qed.
  (* least: below any reflexive, transitive relation that contains R *)
  Lemma star_least R S : id ⊆ S -> R ⊆ S -> S ;; S ⊆ S -> star R ⊆ S.
  Proof.
    intros Hr He Ht x y H. induction H.
    - apply Hr. reflexivity.
    - apply Ht. exists y. split; [ apply He; assumption | assumption ].
  Qed.
  (* the fixed point equation R* = Δ ∨ R;R* *)
  Lemma star_unfold R : star R ≡ id ⊔ (R ;; star R).
  Proof.
    intros x z. split.
    - intros H. destruct H; [ left; reflexivity | right; eexists; eauto ].
    - intros [E | [y [H1 H2]]]; [ unfold id in E; subst; apply star_refl | eapply star_step; eauto ].
  Qed.
  Lemma star_mono R S : R ⊆ S -> star R ⊆ star S.
  Proof. intros H x y Hs. induction Hs; [ apply star_refl | eapply star_step; eauto ]. Qed.
  Lemma star_idem R : star (star R) ≡ star R.
  Proof.
    apply same_incl. split.
    - apply star_least; [ apply star_reflexive | apply incl_refl | apply star_trans ].
    - apply star_extensive.
  Qed.
End Homogeneous.

Section Restriction.
  Context {A B : Type}.
  (* p;R is R where the source has the property *)
  Lemma corefl_restrict (P : A -> Prop) (R : Rel A B) x y :
    (corefl P ;; R) x y <-> P x /\ R x y.
  Proof. relate. Qed.
  Lemma corefl_corestrict (Q : B -> Prop) (R : Rel A B) x y :
    (R ;; corefl Q) x y <-> R x y /\ Q y.
  Proof. relate. Qed.
End Restriction.

(* ---------------------------------------------------------------------- *)
(* Families of relations: φ = (φ(i)) for i in I *)

Definition DepRel (I A B : Type) : Type := I -> Rel A B.

Section Families.
  Context {I A B C : Type}.

  (* the operations, at each index *)
  Definition dincl (phi psi : DepRel I A B) : Prop := forall i, phi i ⊆ psi i.
  Definition dsame (phi psi : DepRel I A B) : Prop := forall i, phi i ≡ psi i.
  Definition dmeet (phi psi : DepRel I A B) : DepRel I A B := fun i => phi i ⊓ psi i.
  Definition djoin (phi psi : DepRel I A B) : DepRel I A B := fun i => phi i ⊔ psi i.
  Definition dconv (phi : DepRel I A B) : DepRel I B A := fun i => (phi i)°.
  Definition dcomp (phi : DepRel I A B) (psi : DepRel I B C) : DepRel I A C :=
    fun i => phi i ;; psi i.

End Families.

Section FamilyLaws.
  Context {I A B C : Type}.

  (* a law of relations is a law of families, index by index *)
  Lemma dconv_dcomp (phi : DepRel I A B) (psi : DepRel I B C) :
    dsame (dconv (dcomp phi psi)) (dcomp (dconv psi) (dconv phi)).
  Proof. intro i. apply conv_comp. Qed.
  Lemma dmodular (phi : DepRel I A B) (psi : DepRel I B C) (chi : DepRel I A C) :
    dincl (dmeet (dcomp phi psi) chi) (dcomp (dmeet phi (dcomp chi (dconv psi))) psi).
  Proof. intro i. apply modular. Qed.
End FamilyLaws.

Section Changes.
  Context {I A B C : Type}.

  (* A family respects a change of index, with what the change does to the
     elements: (x, y) ∈ φ(i) gives (f x, g y) ∈ φ(h i), wherever the change
     is valid. Renaming, weakening and substitution are each such a change,
     with a different h, f, g and a different validity. *)
  Definition respects (phi : DepRel I A B) (valid : I -> Prop)
             (h : I -> I) (f : A -> A) (g : B -> B) : Prop :=
    forall i x y, valid i -> phi i x y -> phi (h i) (f x) (g y).

End Changes.

Section ChangeLaws.
  Context {I A B C : Type}.

  (* the families that respect a change are closed under the operations *)
  Lemma respects_meet (phi psi : DepRel I A B) valid h f g :
    respects phi valid h f g -> respects psi valid h f g -> respects (dmeet phi psi) valid h f g.
  Proof. unfold respects, dmeet. relate. Qed.
  Lemma respects_join (phi psi : DepRel I A B) valid h f g :
    respects phi valid h f g -> respects psi valid h f g -> respects (djoin phi psi) valid h f g.
  Proof. unfold respects, djoin. relate. Qed.
  Lemma respects_conv (phi : DepRel I A B) valid h f g :
    respects phi valid h f g -> respects (dconv phi) valid h g f.
  Proof. unfold respects, dconv. relate. Qed.
  Lemma respects_comp (phi : DepRel I A B) (psi : DepRel I B C) valid h f g k :
    respects phi valid h f g -> respects psi valid h g k -> respects (dcomp phi psi) valid h f k.
  Proof.
    unfold respects, dcomp. intros H1 H2 i x z V [y [Hxy Hyz]].
    exists (g y). split; eauto.
  Qed.
End ChangeLaws.
