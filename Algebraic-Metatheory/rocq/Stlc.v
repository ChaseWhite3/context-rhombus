(* The language Stlc, exported from Redex by rhombus-redex. *)
From Stdlib Require Import String Ascii List PeanoNat Lia RelationClasses.
Import ListNotations.

Inductive Stlc_T : Type :=
  | T_Bool : Stlc_T
  | T_Nat : Stlc_T
  | T_arrow : Stlc_T -> Stlc_T -> Stlc_T
.

Definition Stlc_x : Type := string.

Inductive Stlc_t : Type :=
  | t_x : Stlc_x -> Stlc_t
  | t_true : Stlc_t
  | t_false : Stlc_t
  | t_zero : Stlc_t
  | t_succ : Stlc_t -> Stlc_t
  | t_if : Stlc_t -> Stlc_t -> Stlc_t -> Stlc_t
  | t_app : Stlc_t -> Stlc_t -> Stlc_t
  | t_lam : Stlc_x -> Stlc_T -> Stlc_t -> Stlc_t
.

Definition Stlc_Γ : Type := list (Stlc_x * Stlc_T).

Definition Stlc_xs : Type := list Stlc_x.

Create HintDb redex.
Lemma redex_map_fresh : forall {A B : Type} (f : A -> A) (g : A -> list B) (a b : B) (l : list A),
  Forall (fun e => ~ In a (g e) -> ~ In b (g e) -> f e = e) l ->
  ~ In a (flat_map g l) -> ~ In b (flat_map g l) -> map f l = l.
Proof.
  intros A B f g a b l H. induction H; simpl; intros Ha Hb; [ reflexivity | ].
  rewrite in_app_iff in Ha, Hb. f_equal; intuition.
Qed.

Lemma redex_Forall2_trans : forall {A : Type} (R : A -> A -> Prop) (l m : list A),
  Forall2 (fun t u => forall v, R u v -> R t v) l m ->
  forall n, Forall2 R m n -> Forall2 R l n.
Proof.
  intros A R l m H. induction H; intros n H2; inversion H2; subst; constructor; eauto.
Qed.

(* Names: x. *)
Definition Stlc_x_swap (a b c : Stlc_x) : Stlc_x :=
  if String.eqb c a then b else if String.eqb c b then a else c.

Fixpoint Stlc_x_pad (n : nat) : string :=
  match n with 0 => EmptyString | S n => String "a"%char (Stlc_x_pad n) end.
Fixpoint Stlc_x_bound (l : list Stlc_x) : nat :=
  match l with [] => 0 | s :: l => S (String.length s + Stlc_x_bound l) end.
Lemma Stlc_x_fresh : forall l : list Stlc_x, exists z, ~ In z l.
Proof.
  assert (L : forall n, String.length (Stlc_x_pad n) = n) by (induction n; simpl; auto).
  assert (B : forall l s, In s l -> String.length s < Stlc_x_bound l).
  { induction l; simpl; intros s H; [contradiction|].
    destruct H as [H|H]; [subst; lia | apply IHl in H; lia]. }
  intros l. exists (Stlc_x_pad (Stlc_x_bound l)). intro H. apply B in H. rewrite L in H. lia.
Qed.
Ltac Stlc_x_cases :=
  unfold Stlc_x_swap;
  repeat match goal with
         | |- context [String.eqb ?x ?y] =>
             is_var x; is_var y; destruct (String.eqb_spec x y); subst; simpl
         end;
  congruence.
Lemma Stlc_x_swap_invol : forall a b c, Stlc_x_swap a b (Stlc_x_swap a b c) = c.
Proof. intros. Stlc_x_cases. Qed.
Lemma Stlc_x_swap_comm : forall a b c, Stlc_x_swap a b c = Stlc_x_swap b a c.
Proof. intros. Stlc_x_cases. Qed.
Lemma Stlc_x_swap_swap : forall a b c d e,
  Stlc_x_swap a b (Stlc_x_swap c d e) = Stlc_x_swap (Stlc_x_swap a b c) (Stlc_x_swap a b d) (Stlc_x_swap a b e).
Proof. intros. Stlc_x_cases. Qed.
Lemma Stlc_x_swap_fresh : forall a b c, c <> a -> c <> b -> Stlc_x_swap a b c = c.
Proof. intros. Stlc_x_cases. Qed.
Lemma Stlc_x_swap_left : forall a b, Stlc_x_swap a b a = b.
Proof. intros. Stlc_x_cases. Qed.
#[export] Hint Resolve Stlc_x_swap_invol Stlc_x_swap_comm Stlc_x_swap_swap : redex.

(* Names in t, which binds: λ x (T . t). *)
Fixpoint Stlc_t_swap (a b : Stlc_x) (u : Stlc_t) : Stlc_t :=
  match u with
  | t_x p1 => t_x (Stlc_x_swap a b p1)
  | t_true => t_true
  | t_false => t_false
  | t_zero => t_zero
  | t_succ p1 => t_succ (Stlc_t_swap a b p1)
  | t_if p1 p2 p3 => t_if (Stlc_t_swap a b p1) (Stlc_t_swap a b p2) (Stlc_t_swap a b p3)
  | t_app p1 p2 => t_app (Stlc_t_swap a b p1) (Stlc_t_swap a b p2)
  | t_lam p1 p2 p3 => t_lam (Stlc_x_swap a b p1) p2 (Stlc_t_swap a b p3)
  end.

Fixpoint Stlc_t_names (u : Stlc_t) : list Stlc_x :=
  match u with
  | t_x p1 => [p1]
  | t_true => []
  | t_false => []
  | t_zero => []
  | t_succ p1 => Stlc_t_names p1
  | t_if p1 p2 p3 => Stlc_t_names p1 ++ Stlc_t_names p2 ++ Stlc_t_names p3
  | t_app p1 p2 => Stlc_t_names p1 ++ Stlc_t_names p2
  | t_lam p1 p2 p3 => [p1] ++ Stlc_t_names p3
  end.

(* For a constructor that holds a list: the fact about the list from the
   fact about each of its elements. An element is a term, or a tuple with
   terms among its parts. *)
Ltac Stlc_t_pairs :=
  repeat match goal with
         | e : (_ * _)%type |- _ => destruct e
         end.
Ltac Stlc_t_list_eq :=
  match goal with
  | IH : Forall _ _ |- _ =>
      induction IH; Stlc_t_pairs; simpl in *; rewrite ?map_app; simpl;
      first [ congruence
            | repeat match goal with
                     | |- _ :: _ = _ :: _ => f_equal
                     | |- (_, _) = (_, _) => f_equal
                     end;
              solve [ congruence | auto with redex ] ]
  end.
Ltac Stlc_t_lists :=
  match goal with
  | IH : Forall _ ?l |- Forall2 _ ?l ?l =>
      induction IH; constructor; solve [ auto with redex | simpl in *; intuition (auto with redex; congruence) ]
  | IH : Forall2 _ ?l ?m, H2 : Forall2 ?R ?m ?n |- Forall2 ?R ?l ?n =>
      apply (redex_Forall2_trans R l m); [ | exact H2 ];
      first [ exact IH
            | eapply Forall2_impl; [ | exact IH ];
              simpl; intros; solve [ intuition (eauto with redex; congruence) ] ]
  (* the hypothesis about the two lists themselves is set aside first, so
     that the induction is on the fact about their elements alone *)
  | IH : Forall2 _ ?l ?m, H : Forall2 _ ?l ?m |- Forall2 _ _ _ =>
      clear H; induction IH; simpl; constructor;
      solve [ auto with redex | simpl in *; intuition (auto with redex; congruence) ]
  end.

Ltac Stlc_t_swap_list_fresh a b :=
  match goal with
  | IH : Forall _ ?l, Ha : context [flat_map ?g ?l] |- map ?f ?l = ?l =>
      apply (redex_map_fresh f g a b);
      [ eapply Forall_impl; [ | exact IH ];
        let e := fresh "e" in
        let He := fresh "He" in
        let Hae := fresh "Hae" in
        let Hbe := fresh "Hbe" in
        intros e He Hae Hbe;
        first [ exact (He Hae Hbe)
              | Stlc_t_pairs; simpl in *; rewrite ?in_app_iff in *; simpl in *;
                repeat match goal with
                       | |- (_, _) = (_, _) => f_equal
                       end;
                solve [ apply Stlc_x_swap_fresh; intuition congruence
                      | apply He; intuition congruence
                      | intuition congruence ] ]
      | intuition congruence
      | intuition congruence ]
  end.
Lemma Stlc_t_swap_invol : forall a b u, Stlc_t_swap a b (Stlc_t_swap a b u) = u.
Proof. intros a b u. induction u; simpl; f_equal; first [ Stlc_t_list_eq | auto with redex ]. Qed.
#[export] Hint Resolve Stlc_t_swap_invol : redex.
Lemma Stlc_t_swap_comm : forall a b u, Stlc_t_swap a b u = Stlc_t_swap b a u.
Proof. intros a b u. induction u; simpl; f_equal; first [ Stlc_t_list_eq | auto with redex ]. Qed.
#[export] Hint Resolve Stlc_t_swap_comm : redex.
Lemma Stlc_t_swap_swap : forall a b c d u,
  Stlc_t_swap a b (Stlc_t_swap c d u) = Stlc_t_swap (Stlc_x_swap a b c) (Stlc_x_swap a b d) (Stlc_t_swap a b u).
Proof. intros a b c d u. induction u; simpl; f_equal; first [ Stlc_t_list_eq | auto with redex ]. Qed.
#[export] Hint Resolve Stlc_t_swap_swap : redex.
Lemma Stlc_t_swap_fresh : forall a b u,
  ~ In a (Stlc_t_names u) -> ~ In b (Stlc_t_names u) -> Stlc_t_swap a b u = u.
Proof.
  intros a b u. induction u; simpl; intros Ha Hb; rewrite ?in_app_iff in Ha, Hb; simpl in Ha, Hb;
    f_equal; first [ Stlc_t_swap_list_fresh a b | apply Stlc_x_swap_fresh | auto ]; intuition congruence.
Qed.
Lemma Stlc_t_names_swap : forall a b u,
  Stlc_t_names (Stlc_t_swap a b u) = map (Stlc_x_swap a b) (Stlc_t_names u).
Proof.
  intros a b u. induction u; simpl; rewrite ?map_app; simpl;
    first [ congruence
          | repeat match goal with
                   | |- _ ++ _ = _ ++ _ => f_equal
                   | |- _ :: _ = _ :: _ => f_equal
                   end;
            first [ Stlc_t_list_eq | congruence | auto with redex ] ].
Qed.
#[export] Hint Resolve Stlc_t_names_swap : redex.
Lemma Stlc_t_names_swap_in : forall a b z u,
  In (Stlc_x_swap a b z) (Stlc_t_names (Stlc_t_swap a b u)) -> In z (Stlc_t_names u).
Proof.
  intros a b z u H. rewrite Stlc_t_names_swap in H. apply in_map_iff in H.
  destruct H as [y [E Hy]].
  assert (y = z) by (rewrite <- (Stlc_x_swap_invol a b y), E; apply Stlc_x_swap_invol).
  subst. assumption.
Qed.
Lemma Stlc_t_swap_cancel : forall z z' x u,
  x <> z -> x <> z' -> ~ In z (Stlc_t_names u) -> ~ In z' (Stlc_t_names u) ->
  Stlc_t_swap z z' (Stlc_t_swap x z u) = Stlc_t_swap x z' u.
Proof.
  intros z z' x u ? ? ? ?.
  rewrite Stlc_t_swap_swap, (Stlc_x_swap_fresh z z' x), Stlc_x_swap_left, (Stlc_t_swap_fresh z z' u); auto.
Qed.

Inductive Stlc_t_aeq : Stlc_t -> Stlc_t -> Prop :=
  | aeq_t_x : forall (p1 : Stlc_x), Stlc_t_aeq (t_x p1) (t_x p1)
  | aeq_t_true : Stlc_t_aeq t_true t_true
  | aeq_t_false : Stlc_t_aeq t_false t_false
  | aeq_t_zero : Stlc_t_aeq t_zero t_zero
  | aeq_t_succ : forall (p1 q1 : Stlc_t),
      Stlc_t_aeq p1 q1 ->
      Stlc_t_aeq (t_succ p1) (t_succ q1)
  | aeq_t_if : forall (p1 q1 : Stlc_t) (p2 q2 : Stlc_t) (p3 q3 : Stlc_t),
      Stlc_t_aeq p1 q1 ->
      Stlc_t_aeq p2 q2 ->
      Stlc_t_aeq p3 q3 ->
      Stlc_t_aeq (t_if p1 p2 p3) (t_if q1 q2 q3)
  | aeq_t_app : forall (p1 q1 : Stlc_t) (p2 q2 : Stlc_t),
      Stlc_t_aeq p1 q1 ->
      Stlc_t_aeq p2 q2 ->
      Stlc_t_aeq (t_app p1 p2) (t_app q1 q2)
  | aeq_t_lam : forall (z : Stlc_x) (p1 q1 : Stlc_x) (p2 : Stlc_T) (p3 q3 : Stlc_t),
      ~ In z (Stlc_t_names (t_lam p1 p2 p3)) ->
      ~ In z (Stlc_t_names (t_lam q1 p2 q3)) ->
      Stlc_t_aeq (Stlc_t_swap p1 z p3) (Stlc_t_swap q1 z q3) ->
      Stlc_t_aeq (t_lam p1 p2 p3) (t_lam q1 p2 q3)
.

Ltac Stlc_t_aeq_binder zexp :=
  first [ apply aeq_t_lam with (z := zexp) ].
Lemma Stlc_t_aeq_swap : forall a b t u,
  Stlc_t_aeq t u -> Stlc_t_aeq (Stlc_t_swap a b t) (Stlc_t_swap a b u).
Proof.
  intros a b t u H. induction H; simpl; try (constructor; first [ Stlc_t_lists | auto with redex ]; fail).
  all: match goal with
       | Hz : ~ In ?z _ |- _ =>
           (Stlc_t_aeq_binder (Stlc_x_swap a b z) + Stlc_t_aeq_binder z);
           first [ match goal with
                   | Hf : ~ In z (Stlc_t_names ?t) |- _ =>
                       intro Hin; apply Hf; apply (Stlc_t_names_swap_in a b z t); exact Hin
                   end
                 | rewrite <- ?Stlc_t_swap_swap; assumption
                 | assumption
                 | solve [ auto with redex ] ]
       end.
Qed.
#[export] Hint Resolve Stlc_t_aeq_swap : redex.
Lemma Stlc_t_aeq_refl : forall t, Stlc_t_aeq t t.
Proof.
  intros t. induction t; try (constructor; first [ Stlc_t_lists | auto with redex ]; fail).
  all: match goal with
       | |- Stlc_t_aeq ?t ?t =>
           first [ solve [ let zz := fresh "zz" in
                           let Hzz := fresh "Hzz" in
                           destruct (Stlc_x_fresh (Stlc_t_names t)) as [zz Hzz]; Stlc_t_aeq_binder zz; auto with redex ] ]
       end.
Qed.
#[export] Hint Resolve Stlc_t_aeq_refl : redex.
Lemma Stlc_t_aeq_sym : forall t u, Stlc_t_aeq t u -> Stlc_t_aeq u t.
Proof.
  intros t u H. induction H; try (constructor; first [ Stlc_t_lists | auto with redex ]; fail).
  all: match goal with
       | Hz : ~ In ?z _ |- _ => Stlc_t_aeq_binder z; solve [ auto with redex ]
       end.
Qed.
#[export] Hint Resolve Stlc_t_aeq_sym : redex.
Lemma Stlc_t_aeq_rename : forall z z' x y t u,
  x <> z -> x <> z' -> ~ In z (Stlc_t_names t) -> ~ In z' (Stlc_t_names t) ->
  y <> z -> y <> z' -> ~ In z (Stlc_t_names u) -> ~ In z' (Stlc_t_names u) ->
  Stlc_t_aeq (Stlc_t_swap x z t) (Stlc_t_swap y z u) ->
  Stlc_t_aeq (Stlc_t_swap x z' t) (Stlc_t_swap y z' u).
Proof.
  intros z z' x y t u ? ? ? ? ? ? ? ? H.
  apply (Stlc_t_aeq_swap z z') in H.
  rewrite !Stlc_t_swap_cancel in H; auto.
Qed.
Ltac Stlc_t_aeq_trans_step :=
  match goal with
  | Ha : ~ In ?za (Stlc_t_names ?tp), Hb : ~ In ?zb (Stlc_t_names ?tr) |- Stlc_t_aeq ?tp ?tr =>
      match goal with
      | Hq : ~ In za (Stlc_t_names ?tq) |- _ =>
          let zz := fresh "zz" in
          let Hzz := fresh "Hzz" in
          destruct (Stlc_x_fresh (Stlc_t_names tp ++ Stlc_t_names tq ++ Stlc_t_names tr ++ [za; zb])) as [zz Hzz];
          repeat (progress (simpl in *; rewrite ?in_app_iff in * ));
          Stlc_t_aeq_binder zz; simpl; rewrite ?in_app_iff; simpl;
          first [ match goal with
                  | Hpq : Stlc_t_aeq (Stlc_t_swap ?x ?z1 ?t) (Stlc_t_swap ?y ?z1 ?u),
                    Hqr : Stlc_t_aeq (Stlc_t_swap ?y ?z2 ?u) (Stlc_t_swap ?w ?z2 ?s)
                    |- Stlc_t_aeq (Stlc_t_swap ?x zz ?t) (Stlc_t_swap ?w zz ?s) =>
                      let A := fresh "A" in
                      assert (A : Stlc_t_aeq (Stlc_t_swap y zz u) (Stlc_t_swap w zz s));
                      [ apply (Stlc_t_aeq_rename z2 zz); solve [ assumption | intuition congruence ] | ];
                      apply (Stlc_t_aeq_swap zz z1) in A;
                      rewrite (Stlc_t_swap_cancel zz z1 y u) in A by (intuition congruence);
                      match goal with
                      | IH : forall v, _ -> Stlc_t_aeq (Stlc_t_swap x z1 t) v |- _ => apply IH in A
                      end;
                      apply (Stlc_t_aeq_swap z1 zz) in A;
                      rewrite (Stlc_t_swap_cancel z1 zz x t) in A by (intuition congruence);
                      rewrite (Stlc_t_swap_comm z1 zz), Stlc_t_swap_invol in A;
                      exact A
                  end
                | solve [ eauto with redex ]
                | solve [ intuition congruence ] ]
      end
  end.
Lemma Stlc_t_aeq_trans : forall t u, Stlc_t_aeq t u -> forall v, Stlc_t_aeq u v -> Stlc_t_aeq t v.
Proof.
  intros t u H. induction H; intros v Hv; inversion Hv; subst;
    try (constructor; first [ Stlc_t_lists | eauto with redex ]; fail).
  all: first [ Stlc_t_aeq_trans_step ].
Qed.
#[export] Hint Resolve Stlc_t_aeq_trans : redex.

#[export] Instance Stlc_t_aeq_equivalence : Equivalence Stlc_t_aeq.
Proof.
  split.
  - exact Stlc_t_aeq_refl.
  - exact Stlc_t_aeq_sym.
  - intros t u v H1 H2. exact (Stlc_t_aeq_trans t u H1 v H2).
Qed.

Inductive is_v : Stlc_t -> Prop :=
  | v_true : is_v t_true
  | v_false : is_v t_false
  | v_nv : forall (nv_1 : Stlc_t),
      is_nv nv_1 ->
      is_v nv_1
  | v_lam : forall (x_1 : Stlc_x) (T_2 : Stlc_T) (t_3 : Stlc_t),
      is_v (t_lam x_1 T_2 t_3)
with is_nv : Stlc_t -> Prop :=
  | nv_zero : is_nv t_zero
  | nv_succ : forall (nv_1 : Stlc_t),
      is_nv nv_1 ->
      is_nv (t_succ nv_1)
.

Inductive extend_rel : Stlc_Γ -> Stlc_x -> Stlc_T -> Stlc_Γ -> Prop :=
  | extend_1 : forall (x_1T_1s : list (Stlc_x * Stlc_T)) (x : Stlc_x) (T : Stlc_T),
      extend_rel x_1T_1s x T ((x, T) :: x_1T_1s)
.

Inductive dom_rel : Stlc_Γ -> Stlc_xs -> Prop :=
  | dom_1 : forall (xTs : list (Stlc_x * Stlc_T)),
      dom_rel xTs (map fst xTs)
.

Inductive without_rel : Stlc_xs -> Stlc_x -> Stlc_xs -> Prop :=
  | without_1 : forall (x : Stlc_x),
      without_rel [] x []
  | without_2 : forall (x_1s : list Stlc_x) (x : Stlc_x) (any_value : Stlc_xs),
      without_rel x_1s x any_value ->
      without_rel (x :: x_1s) x any_value
  | without_3 : forall (x_1s x_3s : list Stlc_x) (x_2 x : Stlc_x),
      x_2 <> x ->
      without_rel x_1s x x_3s ->
      without_rel (x_2 :: x_1s) x (x_2 :: x_3s)
.

Inductive fv_rel : Stlc_t -> Stlc_xs -> Prop :=
  | fv_1 : forall (x : Stlc_x),
      fv_rel (t_x x) [x]
  | fv_2 : fv_rel t_true []
  | fv_3 : fv_rel t_false []
  | fv_4 : fv_rel t_zero []
  | fv_5 : forall (t : Stlc_t) (any_value : Stlc_xs),
      fv_rel t any_value ->
      fv_rel (t_succ t) any_value
  | fv_6 : forall (x_1s x_2s : list Stlc_x) (t_1 t_2 : Stlc_t),
      fv_rel t_1 x_1s ->
      fv_rel t_2 x_2s ->
      fv_rel (t_app t_1 t_2) (x_1s ++ x_2s)
  | fv_7 : forall (x_1s x_2s x_3s : list Stlc_x) (t_1 t_2 t_3 : Stlc_t),
      fv_rel t_1 x_1s ->
      fv_rel t_2 x_2s ->
      fv_rel t_3 x_3s ->
      fv_rel (t_if t_1 t_2 t_3) (x_1s ++ (x_2s ++ x_3s))
  | fv_8 : forall (x : Stlc_x) (T : Stlc_T) (t_1 : Stlc_t) (any_value r1 : Stlc_xs),
      fv_rel t_1 r1 ->
      without_rel r1 x any_value ->
      fv_rel (t_lam x T t_1) any_value
  | fv_rel_alpha : forall (a1 a1' : Stlc_t) (a2 : Stlc_xs),
      Stlc_t_aeq a1 a1' ->
      fv_rel a1' a2 ->
      fv_rel a1 a2
.

Inductive subst_rel : Stlc_x -> Stlc_t -> Stlc_t -> Stlc_t -> Prop :=
  | subst_1 : forall (x : Stlc_x) (t_1 : Stlc_t),
      subst_rel x t_1 (t_x x) t_1
  | subst_2 : forall (x : Stlc_x) (t_1 : Stlc_t) (x_1 : Stlc_x),
      x_1 <> x ->
      subst_rel x t_1 (t_x x_1) (t_x x_1)
  | subst_3 : forall (x : Stlc_x) (t_1 : Stlc_t),
      subst_rel x t_1 t_true t_true
  | subst_4 : forall (x : Stlc_x) (t_1 : Stlc_t),
      subst_rel x t_1 t_false t_false
  | subst_5 : forall (x : Stlc_x) (t_1 : Stlc_t),
      subst_rel x t_1 t_zero t_zero
  | subst_6 : forall (x : Stlc_x) (t_1 t_2 r1 : Stlc_t),
      subst_rel x t_1 t_2 r1 ->
      subst_rel x t_1 (t_succ t_2) (t_succ r1)
  | subst_7 : forall (x : Stlc_x) (t_1 t_2 t_3 t_4 r1 r2 r3 : Stlc_t),
      subst_rel x t_1 t_2 r1 ->
      subst_rel x t_1 t_3 r2 ->
      subst_rel x t_1 t_4 r3 ->
      subst_rel x t_1 (t_if t_2 t_3 t_4) (t_if r1 r2 r3)
  | subst_8 : forall (x : Stlc_x) (t_1 t_2 t_3 r1 r2 : Stlc_t),
      subst_rel x t_1 t_2 r1 ->
      subst_rel x t_1 t_3 r2 ->
      subst_rel x t_1 (t_app t_2 t_3) (t_app r1 r2)
  | subst_9 : forall (x : Stlc_x) (t_1 : Stlc_t) (x_1 : Stlc_x) (T : Stlc_T) (t_2 r1 : Stlc_t) (r2 : Stlc_xs),
      subst_rel x t_1 t_2 r1 ->
      fv_rel t_1 r2 ->
      x_1 <> x ->
      ~ In x_1 r2 ->
      subst_rel x t_1 (t_lam x_1 T t_2) (t_lam x_1 T r1)
  | subst_rel_alpha : forall (a1 : Stlc_x) (a2 a2' : Stlc_t) (a3 a3' : Stlc_t) (a4 a4' : Stlc_t),
      Stlc_t_aeq a2 a2' ->
      Stlc_t_aeq a3 a3' ->
      Stlc_t_aeq a4 a4' ->
      subst_rel a1 a2' a3' a4' ->
      subst_rel a1 a2 a3 a4
.

Inductive evaluates : Stlc_t -> Stlc_t -> Prop :=
  | E_App1 : forall (t_1 t_2 t_1' : Stlc_t),
      evaluates t_1 t_1' ->
      evaluates (t_app t_1 t_2) (t_app t_1' t_2)
  | E_App2 : forall (v_1 t_2 t_2' : Stlc_t),
      is_v v_1 ->
      evaluates t_2 t_2' ->
      evaluates (t_app v_1 t_2) (t_app v_1 t_2')
  | E_AppAbs : forall (x : Stlc_x) (T : Stlc_T) (t_12 v_2 r1 : Stlc_t),
      is_v v_2 ->
      subst_rel x v_2 t_12 r1 ->
      evaluates (t_app (t_lam x T t_12) v_2) r1
  | E_Succ : forall (t_1 t_1' : Stlc_t),
      evaluates t_1 t_1' ->
      evaluates (t_succ t_1) (t_succ t_1')
  | E_IfTrue : forall (t_2 t_3 : Stlc_t),
      evaluates (t_if t_true t_2 t_3) t_2
  | E_IfFalse : forall (t_2 t_3 : Stlc_t),
      evaluates (t_if t_false t_2 t_3) t_3
  | E_If : forall (t_1 t_2 t_3 t_1' : Stlc_t),
      evaluates t_1 t_1' ->
      evaluates (t_if t_1 t_2 t_3) (t_if t_1' t_2 t_3)
  | evaluates_alpha : forall (a1 a1' : Stlc_t) (a2 a2' : Stlc_t),
      Stlc_t_aeq a1 a1' ->
      Stlc_t_aeq a2 a2' ->
      evaluates a1' a2' ->
      evaluates a1 a2
.

Inductive types : Stlc_Γ -> Stlc_t -> Stlc_T -> Prop :=
  | T_Var : forall (Γ : Stlc_Γ) (x : Stlc_x) (T : Stlc_T),
      In (x, T) Γ ->
      types Γ (t_x x) T
  | T_Abs : forall (Γ : Stlc_Γ) (x : Stlc_x) (T_1 : Stlc_T) (t_2 : Stlc_t) (T_2 : Stlc_T) (r1 : Stlc_xs) (r2 : Stlc_Γ),
      dom_rel Γ r1 ->
      extend_rel Γ x T_1 r2 ->
      ~ In x r1 ->
      types r2 t_2 T_2 ->
      types Γ (t_lam x T_1 t_2) (T_arrow T_1 T_2)
  | T_App : forall (Γ : Stlc_Γ) (t_1 t_2 : Stlc_t) (T_12 T_11 : Stlc_T),
      types Γ t_1 (T_arrow T_11 T_12) ->
      types Γ t_2 T_11 ->
      types Γ (t_app t_1 t_2) T_12
  | T_True : forall (Γ : Stlc_Γ),
      types Γ t_true T_Bool
  | T_False : forall (Γ : Stlc_Γ),
      types Γ t_false T_Bool
  | T_Zero : forall (Γ : Stlc_Γ),
      types Γ t_zero T_Nat
  | T_Succ : forall (Γ : Stlc_Γ) (t_1 : Stlc_t),
      types Γ t_1 T_Nat ->
      types Γ (t_succ t_1) T_Nat
  | T_If : forall (Γ : Stlc_Γ) (t_1 t_2 t_3 : Stlc_t) (T : Stlc_T),
      types Γ t_1 T_Bool ->
      types Γ t_2 T ->
      types Γ t_3 T ->
      types Γ (t_if t_1 t_2 t_3) T
  | types_alpha : forall (a1 : Stlc_Γ) (a2 a2' : Stlc_t) (a3 : Stlc_T),
      Stlc_t_aeq a2 a2' ->
      types a1 a2' a3 ->
      types a1 a2 a3
.

