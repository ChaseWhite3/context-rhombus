(* The metatheory of the calculus, stated in the algebra of relations.

   Each statement below is a `Definition` of a proposition, in the form
   the algebra gives it. What is proved in this file is what follows in
   the algebra alone: that the different ways of writing a statement
   agree, and some facts about particular terms. Preservation and progress
   themselves, uniqueness of types and weakening are proved in Soundness.v. *)
From Stdlib Require Import String List.
Import ListNotations.
From AM Require Import Relations Stlc Families.
Open Scope string_scope.

(* ---- the statements ---- *)

(* preservation: a step keeps a term's types.  ⟶° ; φ(Γ) ≤ φ(Γ) *)
Definition preservation : Prop :=
  forall Γ, reduces° ;; phi Γ ⊆ phi Γ.
(* the same with a residual: φ(Γ) ≤ ⟶° → φ(Γ) *)
Definition preservation_residual : Prop :=
  forall Γ, phi Γ ⊆ rres (reduces°) (phi Γ).

(* progress: a closed typed term is a value or takes a step, as an
   inclusion of coreflexives *)
Definition progress : Prop :=
  corefl (fun t => exists T, phi [] t T)
    ⊆ corefl is_v ⊔ corefl (fun t => exists t', reduces t t').

(* A context is a list of assumptions, and a list can give one name two
   types. One that does not is a function from names to types. *)
Definition functional (Γ : Stlc_Γ) : Prop :=
  forall x A B, In (x, A) Γ -> In (x, B) Γ -> A = B.

(* uniqueness of types: φ(Γ)° ; φ(Γ) ≤ Δ, where Γ is a function. Without
   that it is false: see `unique_types_everywhere_fails` in Soundness.v. *)
Definition unique_types : Prop :=
  forall Γ, functional Γ -> (phi Γ)° ;; phi Γ ⊆ id.
(* the same asked of every context *)
Definition unique_types_everywhere : Prop :=
  forall Γ, (phi Γ)° ;; phi Γ ⊆ id.

(* weakening, as φ respecting a change of context that leaves terms and
   types alone *)
Definition weakening : Prop :=
  forall x T,
    respects phi (fun Γ => ~ In x (map fst Γ)) (fun Γ => (x, T) :: Γ) (fun t => t) (fun T => T).

(* types are kept along a whole evaluation: preservation for ⟶* *)
Definition preservation_star : Prop :=
  forall Γ, (star reduces)° ;; phi Γ ⊆ phi Γ.

(* ---- what follows in the algebra alone ---- *)

(* the two forms of preservation say the same thing: residuation *)
Lemma preservation_forms : preservation <-> preservation_residual.
Proof.
  unfold preservation, preservation_residual. split; intros H Γ; apply rres_galois; apply H.
Qed.

(* preservation for one step gives it for any number of steps *)
Lemma preservation_many : preservation -> preservation_star.
Proof.
  intros H Γ t' T [t [Hs Ht]]. unfold conv in Hs.
  induction Hs; [ exact Ht | ].
  apply IHHs. apply (H Γ). exists x. split; assumption.
Qed.

(* ---- facts about particular terms ---- *)

(* φ(Γ₁) and φ(Γ₂) at Γ₁ = x:Nat and Γ₂ = x:Nat, y:Bool *)
Definition Γ1 : Stlc_Γ := [("x", T_Nat)].
Definition Γ2 : Stlc_Γ := [("x", T_Nat); ("y", T_Bool)].

Example succ_x_1 : phi Γ1 (t_succ (t_x "x")) T_Nat.
Proof. apply T_Succ. apply T_Var. simpl. auto. Qed.

Example if_y_2 : phi Γ2 (t_if (t_x "y") (t_succ (t_x "x")) t_zero) T_Nat.
Proof.
  apply T_If.
  - apply T_Var. simpl. auto.
  - apply T_Succ. apply T_Var. simpl. auto.
  - apply T_Zero.
Qed.

(* typing after a step: the pair is in ⟶ ; φ(Γ₂), through the term in
   between. The argument goes into the body with its upcast to the
   parameter's type. *)
Example after_step :
  (reduces ;; phi Γ2) (t_app (t_lam "z" T_Nat (t_succ (t_x "z"))) t_zero) T_Nat.
Proof.
  exists (t_succ (t_up t_zero T_Nat)). split.
  - eapply E_AppAbs.
    + apply v_nv. apply nv_zero.
    + apply subst_6. apply subst_1.
  - apply T_Succ. eapply T_Up; [ apply T_Zero | apply S_Nat ].
Qed.
