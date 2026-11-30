(* The language Stlc, exported from Redex by rhombus-redex. *)
From Stdlib Require Import String Ascii List PeanoNat Lia RelationClasses Setoid.
Import ListNotations.

Definition Stlc_x : Type := string.

Definition Stlc_xs : Type := list Stlc_x.

Definition Stlc_l : Type := string.

Inductive Stlc_T : Type :=
  | T_Bool : Stlc_T
  | T_Nat : Stlc_T
  | T_arrow : Stlc_T -> Stlc_T -> Stlc_T
  | T_Fields : (list (Stlc_l * Stlc_T)) -> Stlc_T
  | T_Top : Stlc_T
.

Inductive Stlc_t : Type :=
  | t_x : Stlc_x -> Stlc_t
  | t_true : Stlc_t
  | t_false : Stlc_t
  | t_zero : Stlc_t
  | t_succ : Stlc_t -> Stlc_t
  | t_if : Stlc_t -> Stlc_t -> Stlc_t -> Stlc_t
  | t_app : Stlc_t -> Stlc_t -> Stlc_t
  | t_lam : Stlc_x -> Stlc_T -> Stlc_t -> Stlc_t
  | t_record : (list (Stlc_l * Stlc_t)) -> Stlc_t
  | t_dot : Stlc_t -> Stlc_l -> Stlc_t
  | t_up : Stlc_t -> Stlc_T -> Stlc_t
.

Definition Stlc_Γ : Type := list (Stlc_x * Stlc_T).

Definition Stlc_ls : Type := list Stlc_l.

Create HintDb redex.
Lemma redex_map_fresh : forall {A B : Type} (f : A -> A) (g : A -> list B) (a b : B) (l : list A),
  Forall (fun e => ~ In a (g e) -> ~ In b (g e) -> f e = e) l ->
  ~ In a (flat_map g l) -> ~ In b (flat_map g l) -> map f l = l.
Proof.
  intros A B f g a b l H. induction H; simpl; intros Ha Hb; [ reflexivity | ].
  rewrite in_app_iff in Ha, Hb. f_equal; intuition.
Qed.

(* A list that is related, element by element, to the images of another
   list's elements is the list of images of a third: each element of the
   other, with what was related put in its place. Whatever held of the
   other's elements gives, across that, what is wanted of the third's. This is how a
   fact about a record equal up to bound names is carried back. *)
Lemma redex_map_flat_map : forall {A B C : Type} (f : B -> C) (g : A -> list B) (l : list A),
  map f (flat_map g l) = flat_map (fun x => map f (g x)) l.
Proof. intros. induction l; simpl; [ reflexivity | rewrite map_app; congruence ]. Qed.
Lemma redex_flat_map_map : forall {A B C : Type} (f : A -> B) (g : B -> list C) (l : list A),
  flat_map g (map f l) = flat_map (fun x => g (f x)) l.
Proof. intros. induction l; simpl; congruence. Qed.
(* maps over maps, joined lists and flattened lists, pushed inward *)
Ltac redex_maps :=
  simpl in *;
  repeat first [ rewrite map_map in * | rewrite map_app in *
               | rewrite redex_map_flat_map in * | rewrite redex_flat_map_map in * ];
  simpl in *.
Lemma redex_rebuild : forall {G K : Type} (g' : list G) (l : list K)
    (F : G -> K) (upd : K -> G -> G) (Q : K -> K -> Prop) (P P' : G -> Prop),
  (forall k e, Q k (F e) -> F (upd k e) = k) ->
  (forall k e, Q k (F e) -> P e -> P' (upd k e)) ->
  Forall2 Q l (map F g') -> Forall P g' ->
  exists g, l = map F g /\ Forall P' g
            /\ Forall2 (fun e e' => exists k, Q k (F e') /\ e = upd k e') g g'.
Proof.
  intros G K g'. induction g' as [| e' g' IH]; intros l F upd Q P P' HF HP H2 HA; simpl in H2.
  - inversion H2; subst. exists []. repeat split; constructor.
  - inversion H2 as [| k e0 l1 fs Hk H2' ]; subst. inversion HA as [| e1 g1 Pe HA' ]; subst.
    destruct (IH l1 F upd Q P P' HF HP H2' HA') as [g [El [Pg Hrel]]].
    exists (upd k e' :: g). repeat split.
    + simpl. rewrite (HF k e' Hk). congruence.
    + constructor; [ apply HP; assumption | assumption ].
    + constructor; [ exists k; auto | assumption ].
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
Lemma Stlc_x_swap_same : forall a c, Stlc_x_swap a a c = c.
Proof. intros. Stlc_x_cases. Qed.
Lemma Stlc_x_swap_right : forall a b, Stlc_x_swap a b b = a.
Proof. intros. Stlc_x_cases. Qed.
Lemma Stlc_x_swap_inj : forall a b c d, Stlc_x_swap a b c = Stlc_x_swap a b d -> c = d.
Proof. intros a b c d H. rewrite <- (Stlc_x_swap_invol a b c), H. apply Stlc_x_swap_invol. Qed.
Lemma Stlc_x_swap_flip : forall a b c d, Stlc_x_swap a b c = d <-> c = Stlc_x_swap a b d.
Proof. intros; split; intro; subst; rewrite Stlc_x_swap_invol; reflexivity. Qed.
Lemma Stlc_x_swap_in_swap : forall a b x l, In (Stlc_x_swap a b x) (map (Stlc_x_swap a b) l) -> In x l.
Proof.
  intros a b x l H. apply in_map_iff in H. destruct H as [y [E Hy]].
  apply Stlc_x_swap_inj in E. subst. assumption.
Qed.
(* exchanging two names sends a name to one of the two, or leaves it *)
Lemma Stlc_x_swap_cases : forall a b c,
  Stlc_x_swap a b c = b /\ c = a \/ Stlc_x_swap a b c = a /\ c = b \/ Stlc_x_swap a b c = c /\ c <> a /\ c <> b.
Proof.
  intros a b c. unfold Stlc_x_swap.
  destruct (String.eqb_spec c a); [ left; auto | ].
  destruct (String.eqb_spec c b); [ right; left; auto | right; right; auto ].
Qed.
Lemma Stlc_x_swap_in_map : forall a b w l, In w (map (Stlc_x_swap a b) l) -> w = a \/ w = b \/ In w l.
Proof.
  intros a b w l H. apply in_map_iff in H. destruct H as [y [E Hy]]. subst.
  destruct (Stlc_x_swap_cases a b y) as [[E _] | [[E _] | [E _]]]; rewrite E; auto.
Qed.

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
  | t_record p1 => t_record (map (fun e => ((fst e), Stlc_t_swap a b (snd e))) p1)
  | t_dot p1 p2 => t_dot (Stlc_t_swap a b p1) p2
  | t_up p1 p2 => t_up (Stlc_t_swap a b p1) p2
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
  | t_record p1 => flat_map (fun e => Stlc_t_names (snd e)) p1
  | t_dot p1 p2 => Stlc_t_names p1
  | t_up p1 p2 => Stlc_t_names p1
  end.

Lemma Stlc_t_ind' : forall (P : Stlc_t -> Prop),
  (forall (p1 : Stlc_x), P (t_x p1)) ->
  (P t_true) ->
  (P t_false) ->
  (P t_zero) ->
  (forall (p1 : Stlc_t), P p1 -> P (t_succ p1)) ->
  (forall (p1 : Stlc_t) (p2 : Stlc_t) (p3 : Stlc_t), P p1 -> P p2 -> P p3 -> P (t_if p1 p2 p3)) ->
  (forall (p1 : Stlc_t) (p2 : Stlc_t), P p1 -> P p2 -> P (t_app p1 p2)) ->
  (forall (p1 : Stlc_x) (p2 : Stlc_T) (p3 : Stlc_t), P p3 -> P (t_lam p1 p2 p3)) ->
  (forall (p1 : list (Stlc_l * Stlc_t)), Forall (fun e => P (snd e)) p1 -> P (t_record p1)) ->
  (forall (p1 : Stlc_t) (p2 : Stlc_l), P p1 -> P (t_dot p1 p2)) ->
  (forall (p1 : Stlc_t) (p2 : Stlc_T), P p1 -> P (t_up p1 p2)) ->
  forall u, P u.
Proof.
  intros P H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11. fix IH 1. intros u. destruct u.
  all: [> apply H1; first [ match goal with |- Forall _ ?l => induction l; constructor; [ repeat split; apply IH | assumption ] end | apply IH ]
        | apply H2; first [ match goal with |- Forall _ ?l => induction l; constructor; [ repeat split; apply IH | assumption ] end | apply IH ]
        | apply H3; first [ match goal with |- Forall _ ?l => induction l; constructor; [ repeat split; apply IH | assumption ] end | apply IH ]
        | apply H4; first [ match goal with |- Forall _ ?l => induction l; constructor; [ repeat split; apply IH | assumption ] end | apply IH ]
        | apply H5; first [ match goal with |- Forall _ ?l => induction l; constructor; [ repeat split; apply IH | assumption ] end | apply IH ]
        | apply H6; first [ match goal with |- Forall _ ?l => induction l; constructor; [ repeat split; apply IH | assumption ] end | apply IH ]
        | apply H7; first [ match goal with |- Forall _ ?l => induction l; constructor; [ repeat split; apply IH | assumption ] end | apply IH ]
        | apply H8; first [ match goal with |- Forall _ ?l => induction l; constructor; [ repeat split; apply IH | assumption ] end | apply IH ]
        | apply H9; first [ match goal with |- Forall _ ?l => induction l; constructor; [ repeat split; apply IH | assumption ] end | apply IH ]
        | apply H10; first [ match goal with |- Forall _ ?l => induction l; constructor; [ repeat split; apply IH | assumption ] end | apply IH ]
        | apply H11; first [ match goal with |- Forall _ ?l => induction l; constructor; [ repeat split; apply IH | assumption ] end | apply IH ] ].
Qed.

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
Proof. intros a b u. induction u using Stlc_t_ind'; simpl; f_equal; first [ Stlc_t_list_eq | auto with redex ]. Qed.
#[export] Hint Resolve Stlc_t_swap_invol : redex.
Lemma Stlc_t_swap_comm : forall a b u, Stlc_t_swap a b u = Stlc_t_swap b a u.
Proof. intros a b u. induction u using Stlc_t_ind'; simpl; f_equal; first [ Stlc_t_list_eq | auto with redex ]. Qed.
#[export] Hint Resolve Stlc_t_swap_comm : redex.
Lemma Stlc_t_swap_swap : forall a b c d u,
  Stlc_t_swap a b (Stlc_t_swap c d u) = Stlc_t_swap (Stlc_x_swap a b c) (Stlc_x_swap a b d) (Stlc_t_swap a b u).
Proof. intros a b c d u. induction u using Stlc_t_ind'; simpl; f_equal; first [ Stlc_t_list_eq | auto with redex ]. Qed.
#[export] Hint Resolve Stlc_t_swap_swap : redex.
Lemma Stlc_t_swap_fresh : forall a b u,
  ~ In a (Stlc_t_names u) -> ~ In b (Stlc_t_names u) -> Stlc_t_swap a b u = u.
Proof.
  intros a b u. induction u using Stlc_t_ind'; simpl; intros Ha Hb; rewrite ?in_app_iff in Ha, Hb; simpl in Ha, Hb;
    f_equal; first [ Stlc_t_swap_list_fresh a b | apply Stlc_x_swap_fresh | auto ]; intuition congruence.
Qed.
Lemma Stlc_t_names_swap : forall a b u,
  Stlc_t_names (Stlc_t_swap a b u) = map (Stlc_x_swap a b) (Stlc_t_names u).
Proof.
  intros a b u. induction u using Stlc_t_ind'; simpl; rewrite ?map_app; simpl;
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
  | aeq_t_record : forall (p1 q1 : list (Stlc_l * Stlc_t)),
      Forall2 (fun e f => (fst e) = (fst f) /\ Stlc_t_aeq (snd e) (snd f)) p1 q1 ->
      Stlc_t_aeq (t_record p1) (t_record q1)
  | aeq_t_dot : forall (p1 q1 : Stlc_t) (p2 : Stlc_l),
      Stlc_t_aeq p1 q1 ->
      Stlc_t_aeq (t_dot p1 p2) (t_dot q1 p2)
  | aeq_t_up : forall (p1 q1 : Stlc_t) (p2 : Stlc_T),
      Stlc_t_aeq p1 q1 ->
      Stlc_t_aeq (t_up p1 p2) (t_up q1 p2)
.

Lemma Stlc_t_aeq_ind' : forall (P : Stlc_t -> Stlc_t -> Prop),
  (forall (p1 : Stlc_x), P (t_x p1) (t_x p1)) ->
  (P t_true t_true) ->
  (P t_false t_false) ->
  (P t_zero t_zero) ->
  (forall (p1 q1 : Stlc_t), Stlc_t_aeq p1 q1 -> P p1 q1 -> P (t_succ p1) (t_succ q1)) ->
  (forall (p1 q1 : Stlc_t) (p2 q2 : Stlc_t) (p3 q3 : Stlc_t), Stlc_t_aeq p1 q1 -> P p1 q1 -> Stlc_t_aeq p2 q2 -> P p2 q2 -> Stlc_t_aeq p3 q3 -> P p3 q3 -> P (t_if p1 p2 p3) (t_if q1 q2 q3)) ->
  (forall (p1 q1 : Stlc_t) (p2 q2 : Stlc_t), Stlc_t_aeq p1 q1 -> P p1 q1 -> Stlc_t_aeq p2 q2 -> P p2 q2 -> P (t_app p1 p2) (t_app q1 q2)) ->
  (forall (z : Stlc_x) (p1 q1 : Stlc_x) (p2 : Stlc_T) (p3 q3 : Stlc_t), ~ In z (Stlc_t_names (t_lam p1 p2 p3)) -> ~ In z (Stlc_t_names (t_lam q1 p2 q3)) -> Stlc_t_aeq (Stlc_t_swap p1 z p3) (Stlc_t_swap q1 z q3) -> P (Stlc_t_swap p1 z p3) (Stlc_t_swap q1 z q3) -> P (t_lam p1 p2 p3) (t_lam q1 p2 q3)) ->
  (forall (p1 q1 : list (Stlc_l * Stlc_t)), Forall2 (fun e f => (fst e) = (fst f) /\ Stlc_t_aeq (snd e) (snd f)) p1 q1 -> Forall2 (fun e f => (fst e) = (fst f) /\ P (snd e) (snd f)) p1 q1 -> P (t_record p1) (t_record q1)) ->
  (forall (p1 q1 : Stlc_t) (p2 : Stlc_l), Stlc_t_aeq p1 q1 -> P p1 q1 -> P (t_dot p1 p2) (t_dot q1 p2)) ->
  (forall (p1 q1 : Stlc_t) (p2 : Stlc_T), Stlc_t_aeq p1 q1 -> P p1 q1 -> P (t_up p1 p2) (t_up q1 p2)) ->
  forall t u, Stlc_t_aeq t u -> P t u.
Proof.
  intros P H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11. fix IH 3. intros t u H. destruct H.
  all: [> eapply H1; first [ eassumption | match goal with HF : Forall2 _ ?l ?m |- Forall2 _ ?l ?m => induction HF; constructor; [ repeat match goal with Hc : _ /\ _ |- _ => destruct Hc end; repeat split; first [ assumption | apply IH; assumption ] | assumption ] end | apply IH; assumption ]
        | eapply H2; first [ eassumption | match goal with HF : Forall2 _ ?l ?m |- Forall2 _ ?l ?m => induction HF; constructor; [ repeat match goal with Hc : _ /\ _ |- _ => destruct Hc end; repeat split; first [ assumption | apply IH; assumption ] | assumption ] end | apply IH; assumption ]
        | eapply H3; first [ eassumption | match goal with HF : Forall2 _ ?l ?m |- Forall2 _ ?l ?m => induction HF; constructor; [ repeat match goal with Hc : _ /\ _ |- _ => destruct Hc end; repeat split; first [ assumption | apply IH; assumption ] | assumption ] end | apply IH; assumption ]
        | eapply H4; first [ eassumption | match goal with HF : Forall2 _ ?l ?m |- Forall2 _ ?l ?m => induction HF; constructor; [ repeat match goal with Hc : _ /\ _ |- _ => destruct Hc end; repeat split; first [ assumption | apply IH; assumption ] | assumption ] end | apply IH; assumption ]
        | eapply H5; first [ eassumption | match goal with HF : Forall2 _ ?l ?m |- Forall2 _ ?l ?m => induction HF; constructor; [ repeat match goal with Hc : _ /\ _ |- _ => destruct Hc end; repeat split; first [ assumption | apply IH; assumption ] | assumption ] end | apply IH; assumption ]
        | eapply H6; first [ eassumption | match goal with HF : Forall2 _ ?l ?m |- Forall2 _ ?l ?m => induction HF; constructor; [ repeat match goal with Hc : _ /\ _ |- _ => destruct Hc end; repeat split; first [ assumption | apply IH; assumption ] | assumption ] end | apply IH; assumption ]
        | eapply H7; first [ eassumption | match goal with HF : Forall2 _ ?l ?m |- Forall2 _ ?l ?m => induction HF; constructor; [ repeat match goal with Hc : _ /\ _ |- _ => destruct Hc end; repeat split; first [ assumption | apply IH; assumption ] | assumption ] end | apply IH; assumption ]
        | eapply H8; first [ eassumption | match goal with HF : Forall2 _ ?l ?m |- Forall2 _ ?l ?m => induction HF; constructor; [ repeat match goal with Hc : _ /\ _ |- _ => destruct Hc end; repeat split; first [ assumption | apply IH; assumption ] | assumption ] end | apply IH; assumption ]
        | eapply H9; first [ eassumption | match goal with HF : Forall2 _ ?l ?m |- Forall2 _ ?l ?m => induction HF; constructor; [ repeat match goal with Hc : _ /\ _ |- _ => destruct Hc end; repeat split; first [ assumption | apply IH; assumption ] | assumption ] end | apply IH; assumption ]
        | eapply H10; first [ eassumption | match goal with HF : Forall2 _ ?l ?m |- Forall2 _ ?l ?m => induction HF; constructor; [ repeat match goal with Hc : _ /\ _ |- _ => destruct Hc end; repeat split; first [ assumption | apply IH; assumption ] | assumption ] end | apply IH; assumption ]
        | eapply H11; first [ eassumption | match goal with HF : Forall2 _ ?l ?m |- Forall2 _ ?l ?m => induction HF; constructor; [ repeat match goal with Hc : _ /\ _ |- _ => destruct Hc end; repeat split; first [ assumption | apply IH; assumption ] | assumption ] end | apply IH; assumption ] ].
Qed.

Ltac Stlc_t_aeq_binder zexp :=
  first [ apply aeq_t_lam with (z := zexp) ].
Lemma Stlc_t_aeq_swap : forall a b t u,
  Stlc_t_aeq t u -> Stlc_t_aeq (Stlc_t_swap a b t) (Stlc_t_swap a b u).
Proof.
  intros a b t u H. induction H using Stlc_t_aeq_ind'; simpl; try (constructor; first [ Stlc_t_lists | auto with redex ]; fail).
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
  intros t. induction t using Stlc_t_ind'; try (constructor; first [ Stlc_t_lists | auto with redex ]; fail).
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
  intros t u H. induction H using Stlc_t_aeq_ind'; try (constructor; first [ Stlc_t_lists | auto with redex ]; fail).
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
  intros t u H. induction H using Stlc_t_aeq_ind'; intros v Hv; inversion Hv; subst;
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

(* A list of names without one of them. *)
Fixpoint Stlc_x_remove (x : Stlc_x) (l : list Stlc_x) : list Stlc_x :=
  match l with
  | [] => []
  | y :: l => if String.eqb y x then Stlc_x_remove x l else y :: Stlc_x_remove x l
  end.
Lemma Stlc_x_remove_in : forall y x l, In y (Stlc_x_remove x l) <-> In y l /\ y <> x.
Proof.
  intros y x l. induction l as [| h l IH]; simpl; [ tauto | ].
  destruct (String.eqb_spec h x); simpl; rewrite IH; intuition congruence.
Qed.
(* what it is for a name to be in a list, spelled out *)
Ltac Stlc_x_ins :=
  repeat first [ progress simpl | rewrite in_app_iff | rewrite Stlc_x_remove_in ].
Ltac Stlc_x_ins_all :=
  repeat first [ progress simpl in * | rewrite in_app_iff in * | rewrite Stlc_x_remove_in in * ].

(* Free names in t. *)
Fixpoint Stlc_t_fv (u : Stlc_t) : list Stlc_x :=
  match u with
  | t_x p1 => [p1]
  | t_true => []
  | t_false => []
  | t_zero => []
  | t_succ p1 => Stlc_t_fv p1
  | t_if p1 p2 p3 => Stlc_t_fv p1 ++ Stlc_t_fv p2 ++ Stlc_t_fv p3
  | t_app p1 p2 => Stlc_t_fv p1 ++ Stlc_t_fv p2
  | t_lam p1 p2 p3 => Stlc_x_remove p1 (Stlc_t_fv p3)
  | t_record p1 => flat_map (fun e => Stlc_t_fv (snd e)) p1
  | t_dot p1 p2 => Stlc_t_fv p1
  | t_up p1 p2 => Stlc_t_fv p1
  end.

Ltac Stlc_t_fv_ands :=
  repeat match goal with D : _ /\ _ |- _ => destruct D end.
Ltac Stlc_t_fv_at y :=
  repeat match goal with IH : forall _ : Stlc_x, _ <-> _ |- _ => specialize (IH y) end.
Ltac Stlc_t_fv_flips a c y :=
  repeat match goal with
         | p : Stlc_x |- _ =>
             lazymatch goal with
             | _ : Stlc_x_swap a c p = y <-> _ |- _ => fail
             | _ => pose proof (Stlc_x_swap_flip a c p y); pose proof (Stlc_x_swap_flip a c y p)
             end
         end.
(* a free name is a name *)
Lemma Stlc_t_fv_names : forall u y, In y (Stlc_t_fv u) -> In y (Stlc_t_names u).
Proof.
  intros u y. induction u using Stlc_t_ind'; Stlc_x_ins;
    first [ solve [ intuition ]
          | match goal with
            | IH : Forall _ _ |- _ =>
                induction IH; Stlc_t_pairs; Stlc_x_ins_all; solve [ intuition ]
            end ].
Qed.
Lemma Stlc_t_fv_swap : forall a c u y, In y (Stlc_t_fv (Stlc_t_swap a c u)) <-> In (Stlc_x_swap a c y) (Stlc_t_fv u).
Proof.
  intros a c u. induction u using Stlc_t_ind'; intro y; Stlc_x_ins;
    repeat match goal with
           | IH : Forall _ ?l |- context [flat_map ?F (map ?S ?l)] =>
               let K := fresh "K" in
               assert (K : forall y, In y (flat_map F (map S l)) <-> In (Stlc_x_swap a c y) (flat_map F l))
                 by (clear - IH; induction IH; intro y'; Stlc_t_pairs; Stlc_x_ins_all;
                     [ tauto | Stlc_t_fv_ands; Stlc_t_fv_at y'; Stlc_t_fv_flips a c y'; tauto ]);
               clear IH
           end;
    Stlc_t_fv_at y; Stlc_t_fv_flips a c y; tauto.
Qed.
(* the free names of a body, seen through a fresh name for its binder *)
Lemma Stlc_t_fv_open : forall p z u y, ~ In z (Stlc_t_names u) ->
  (In y (Stlc_x_remove p (Stlc_t_fv u)) <-> In y (Stlc_t_fv (Stlc_t_swap p z u)) /\ y <> z).
Proof.
  intros p z u y Hz. rewrite Stlc_x_remove_in, Stlc_t_fv_swap.
  assert (Hzu : ~ In z (Stlc_t_fv u)) by (intro K; apply Hz; apply Stlc_t_fv_names; exact K).
  split.
  - intros [Hy Hp]. assert (y <> z) by congruence. rewrite Stlc_x_swap_fresh; auto.
  - intros [Hy Hyz].
    destruct (Stlc_x_swap_cases p z y) as [[E F] | [[E F] | [E [F G]]]]; rewrite E in Hy; tauto.
Qed.
(* terms that differ only in bound names have the same free names *)
Lemma Stlc_t_aeq_fv : forall t u, Stlc_t_aeq t u -> forall y, In y (Stlc_t_fv t) <-> In y (Stlc_t_fv u).
Proof.
  intros t u H. induction H using Stlc_t_aeq_ind'; intro y; simpl; rewrite ?in_app_iff;
    repeat match goal with
           | F : ~ In ?z (Stlc_t_names _) |- context [In ?y' (Stlc_x_remove ?p (Stlc_t_fv ?b))] =>
               rewrite (Stlc_t_fv_open p z b y') by (clear - F; Stlc_x_ins_all; tauto)
           end;
    repeat match goal with
           | HF : Forall2 _ ?l1 ?l2 |- context [flat_map ?F ?l1] =>
               let K := fresh "K" in
               assert (K : forall y, In y (flat_map F l1) <-> In y (flat_map F l2))
                 by (clear - HF; induction HF; intro y'; Stlc_t_pairs; Stlc_x_ins_all;
                     [ tauto | Stlc_t_fv_ands; subst; Stlc_t_fv_at y'; tauto ]);
               clear HF
           end;
    Stlc_t_fv_at y; simpl; tauto.
Qed.
Lemma Stlc_t_swap_same : forall a u, Stlc_t_swap a a u = u.
Proof.
  intros a u. induction u using Stlc_t_ind'; simpl; rewrite ?Stlc_x_swap_same; f_equal;
    first [ match goal with
            | IH : Forall _ _ |- _ =>
                induction IH; Stlc_t_pairs; simpl in *; rewrite ?Stlc_x_swap_same; congruence
            end
          | congruence | auto ].
Qed.
(* exchanging a name that is not free for one that does not occur changes
   only bound names *)
Lemma Stlc_t_aeq_swap_notfree : forall a c u,
  ~ In a (Stlc_t_fv u) -> ~ In c (Stlc_t_names u) -> Stlc_t_aeq (Stlc_t_swap a c u) u.
Proof.
  intros a c u. induction u using Stlc_t_ind'; intros Ha Hc; Stlc_x_ins_all;
    repeat match goal with
           | |- context [Stlc_x_swap a c ?n] =>
               rewrite (Stlc_x_swap_fresh a c n) by (clear - Ha Hc; intuition congruence)
           end;
    first
      [ apply Stlc_t_aeq_refl
      | (* a form that does not bind *)
        constructor;
        first [ match goal with IH : _ -> _ -> ?G |- ?G => apply IH; clear - Ha Hc; tauto end
              | match goal with
                | IH : Forall _ ?l |- Forall2 _ (map _ ?l) ?l =>
                    induction IH; Stlc_t_pairs; Stlc_x_ins_all;
                    [ constructor
                    | Stlc_t_fv_ands; constructor;
                      [ repeat split;
                        first [ reflexivity
                              | apply Stlc_x_swap_fresh; clear - Ha Hc; intuition congruence
                              | match goal with IHe : _ -> _ -> ?G |- ?G => apply IHe; clear - Ha Hc; tauto end ]
                      | match goal with IHl : _ -> _ -> ?G |- ?G => apply IHl; clear - Ha Hc; tauto end ] ]
                end ]
      | (* a form that binds: the bodies are compared at a fresh name *)
        try match goal with
            | |- context [Stlc_x_swap a c ?p] =>
                destruct (String.eqb_spec p a);
                [ subst p; rewrite Stlc_x_swap_left
                | rewrite (Stlc_x_swap_fresh a c p) by (clear - Ha Hc n; intuition congruence) ]
            end;
        match goal with
        | |- Stlc_t_aeq ?L ?R =>
            let w := fresh "w" in
            let Hw := fresh "Hw" in
            destruct (Stlc_x_fresh (a :: c :: Stlc_t_names L ++ Stlc_t_names R)) as [w Hw];
            assert (HwL : ~ In w (Stlc_t_names L))
              by (intro K; apply Hw; do 2 apply in_cons; apply in_or_app; left; exact K);
            assert (HwR : ~ In w (Stlc_t_names R))
              by (intro K; apply Hw; do 2 apply in_cons; apply in_or_app; right; exact K);
            Stlc_t_aeq_binder w;
            first [ exact HwL | exact HwR
                  | rewrite Stlc_t_swap_cancel by (Stlc_x_ins_all; intuition congruence); apply Stlc_t_aeq_refl
                  | apply Stlc_t_aeq_swap;
                    match goal with IH : _ -> _ -> ?G |- ?G => apply IH; intuition congruence end
                  | match goal with IH : _ -> _ -> ?G |- ?G => apply IH; intuition congruence end ]
        end ].
Qed.

Lemma aeq_t_lam_rename : forall z (p1 : Stlc_x) (p2 : Stlc_T) (p3 : Stlc_t),
  ~ In z (Stlc_x_remove p1 (Stlc_t_fv p3)) ->
  Stlc_t_aeq (t_lam p1 p2 p3) (t_lam z p2 (Stlc_t_swap p1 z p3)).
Proof.
  intros z p1 p2 p3; intros; Stlc_x_ins_all.
  destruct (String.eqb_spec z p1); [ subst; rewrite ?Stlc_t_swap_same; apply Stlc_t_aeq_refl | ].
  match goal with
  | |- Stlc_t_aeq ?L _ =>
      destruct (Stlc_x_fresh (z :: p1 :: Stlc_t_names L)) as [w Hw]
  end.
  Stlc_t_aeq_binder w;
    first
      [ apply Stlc_t_aeq_refl
      | rewrite Stlc_t_swap_swap, (Stlc_x_swap_fresh z w p1), Stlc_x_swap_left by (Stlc_x_ins_all; intuition congruence);
        apply Stlc_t_aeq_sym; apply Stlc_t_aeq_swap; apply Stlc_t_aeq_swap_notfree; Stlc_x_ins_all; intuition congruence
      | Stlc_x_ins_all; rewrite ?Stlc_t_names_swap; intro K;
        repeat match goal with
               | D : _ \/ _ |- _ => destruct D
               | D : In _ (map _ _) |- _ => apply Stlc_x_swap_in_map in D
               end;
        intuition congruence ].
Qed.

Inductive is_W : Stlc_T -> Prop :=
  | W_arrow : forall (T_1 T_2 : Stlc_T),
      is_W (T_arrow T_1 T_2)
  | W_Fields : forall (l_1T_2s : list (Stlc_l * Stlc_T)),
      is_W (T_Fields l_1T_2s)
  | W_Top : is_W T_Top
with is_R : Stlc_T -> Prop :=
  | R_Fields : forall (l_1T_2s : list (Stlc_l * Stlc_T)),
      is_R (T_Fields l_1T_2s)
.

Inductive is_v : Stlc_t -> Prop :=
  | v_true : is_v t_true
  | v_false : is_v t_false
  | v_nv : forall (nv_1 : Stlc_t),
      is_nv nv_1 ->
      is_v nv_1
  | v_lam : forall (x_1 : Stlc_x) (T_2 : Stlc_T) (t_3 : Stlc_t),
      is_v (t_lam x_1 T_2 t_3)
  | v_record : forall (l_1v_2s : list (Stlc_l * Stlc_t)),
      Forall (fun e => is_v (snd e)) l_1v_2s ->
      is_v (t_record l_1v_2s)
  | v_up : forall (v_1 : Stlc_t) (W_2 : Stlc_T),
      is_v v_1 ->
      is_W W_2 ->
      is_v (t_up v_1 W_2)
with is_nv : Stlc_t -> Prop :=
  | nv_zero : is_nv t_zero
  | nv_succ : forall (nv_1 : Stlc_t),
      is_nv nv_1 ->
      is_nv (t_succ nv_1)
.

#[local] Hint Constructors is_v is_nv : redex_swap.
Lemma is_v_swap_all : forall swA swB u,
  (is_v u -> is_v (Stlc_t_swap swA swB u)) /\ (is_nv u -> is_nv (Stlc_t_swap swA swB u)).
Proof.
  intros swA swB u. induction u using Stlc_t_ind'; repeat split; intro Hp;
    repeat match goal with
           | Hq : is_v ?t |- _ => tryif is_var t then fail else (inversion Hq; subst; clear Hq)
           | Hq : is_nv ?t |- _ => tryif is_var t then fail else (inversion Hq; subst; clear Hq)
           end;
    repeat match goal with D : _ /\ _ |- _ => destruct D end; simpl;
    solve [ eauto 7 with redex_swap
          | econstructor; rewrite ?Forall_map; rewrite Forall_forall in *; intros e He;
            repeat match goal with Hq : forall x, In x _ -> _ |- _ => specialize (Hq e He) end;
            simpl in *; repeat match goal with D : _ /\ _ |- _ => destruct D end;
            eauto 7 with redex_swap ].
Qed.
Lemma is_v_swap : forall swA swB u, is_v u -> is_v (Stlc_t_swap swA swB u).
Proof. intros swA swB u. apply is_v_swap_all. Qed.
Lemma is_nv_swap : forall swA swB u, is_nv u -> is_nv (Stlc_t_swap swA swB u).
Proof. intros swA swB u. apply is_v_swap_all. Qed.

Inductive fv_without_rel : Stlc_xs -> Stlc_x -> Stlc_xs -> Prop :=
  | fv_without_1 : forall (x : Stlc_x),
      fv_without_rel [] x []
  | fv_without_2 : forall (x_1s : list Stlc_x) (x : Stlc_x) (any_value : Stlc_xs),
      fv_without_rel x_1s x any_value ->
      fv_without_rel (x :: x_1s) x any_value
  | fv_without_3 : forall (x_1s x_3s : list Stlc_x) (x_2 x : Stlc_x),
      x_2 <> x ->
      fv_without_rel x_1s x x_3s ->
      fv_without_rel (x_2 :: x_1s) x (x_2 :: x_3s)
.

Lemma fv_without_rel_swap : forall swA swB i1 i2 i3,
  fv_without_rel i1 i2 i3 ->
  fv_without_rel (map (Stlc_x_swap swA swB) i1) (Stlc_x_swap swA swB i2) (map (Stlc_x_swap swA swB) i3).
Proof.
  intros swA swB i1 i2 i3 Hrel0. induction Hrel0.
  - repeat match goal with
           | Hx : is_v _ |- _ => apply (is_v_swap swA swB) in Hx; revert Hx
           | Hx : is_nv _ |- _ => apply (is_nv_swap swA swB) in Hx; revert Hx
           end; intros;
    pose proof (fv_without_1 (Stlc_x_swap swA swB x)) as K0; redex_maps;
    apply K0; clear K0;
    first [ eassumption
          | rewrite ?Forall_map;
            match goal with
            | HF : Forall _ ?g |- Forall _ ?g =>
                solve [ eapply Forall_impl; [ | exact HF ]; intros e He; first [ exact He | apply (is_v_swap swA swB) in He; exact He | apply (is_nv_swap swA swB) in He; exact He ] ]
            end
          | intro Kx; apply Stlc_x_swap_inj in Kx; contradiction
          | intro Kx; apply Stlc_x_swap_in_swap in Kx; contradiction
          | match goal with Hx : In ?e ?l |- In _ (map ?F ?l) => exact (in_map F l e Hx) end ].
  - repeat match goal with
           | Hx : is_v _ |- _ => apply (is_v_swap swA swB) in Hx; revert Hx
           | Hx : is_nv _ |- _ => apply (is_nv_swap swA swB) in Hx; revert Hx
           end; intros;
    pose proof (fv_without_2 (map (Stlc_x_swap swA swB) x_1s) (Stlc_x_swap swA swB x) (map (Stlc_x_swap swA swB) any_value)) as K0; redex_maps;
    apply K0; clear K0;
    first [ eassumption
          | rewrite ?Forall_map;
            match goal with
            | HF : Forall _ ?g |- Forall _ ?g =>
                solve [ eapply Forall_impl; [ | exact HF ]; intros e He; first [ exact He | apply (is_v_swap swA swB) in He; exact He | apply (is_nv_swap swA swB) in He; exact He ] ]
            end
          | intro Kx; apply Stlc_x_swap_inj in Kx; contradiction
          | intro Kx; apply Stlc_x_swap_in_swap in Kx; contradiction
          | match goal with Hx : In ?e ?l |- In _ (map ?F ?l) => exact (in_map F l e Hx) end ].
  - repeat match goal with
           | Hx : is_v _ |- _ => apply (is_v_swap swA swB) in Hx; revert Hx
           | Hx : is_nv _ |- _ => apply (is_nv_swap swA swB) in Hx; revert Hx
           end; intros;
    pose proof (fv_without_3 (map (Stlc_x_swap swA swB) x_1s) (map (Stlc_x_swap swA swB) x_3s) (Stlc_x_swap swA swB x_2) (Stlc_x_swap swA swB x)) as K0; redex_maps;
    apply K0; clear K0;
    first [ eassumption
          | rewrite ?Forall_map;
            match goal with
            | HF : Forall _ ?g |- Forall _ ?g =>
                solve [ eapply Forall_impl; [ | exact HF ]; intros e He; first [ exact He | apply (is_v_swap swA swB) in He; exact He | apply (is_nv_swap swA swB) in He; exact He ] ]
            end
          | intro Kx; apply Stlc_x_swap_inj in Kx; contradiction
          | intro Kx; apply Stlc_x_swap_in_swap in Kx; contradiction
          | match goal with Hx : In ?e ?l |- In _ (map ?F ?l) => exact (in_map F l e Hx) end ].
Qed.

Inductive fv_rel : Stlc_t -> Stlc_xs -> Prop :=
  | fv_1 : forall (x_1 : Stlc_x),
      fv_rel (t_x x_1) [x_1]
  | fv_2 : fv_rel t_true []
  | fv_3 : fv_rel t_false []
  | fv_4 : fv_rel t_zero []
  | fv_5 : forall (t_1 : Stlc_t) (any_value : Stlc_xs),
      fv_rel t_1 any_value ->
      fv_rel (t_succ t_1) any_value
  | fv_6 : forall (x_90s x_91s x_92s : list Stlc_x) (t_1 t_2 t_3 : Stlc_t),
      fv_rel t_1 x_90s ->
      fv_rel t_2 x_91s ->
      fv_rel t_3 x_92s ->
      fv_rel (t_if t_1 t_2 t_3) (x_90s ++ (x_91s ++ x_92s))
  | fv_7 : forall (x_90s x_91s : list Stlc_x) (t_1 t_2 : Stlc_t),
      fv_rel t_1 x_90s ->
      fv_rel t_2 x_91s ->
      fv_rel (t_app t_1 t_2) (x_90s ++ x_91s)
  | fv_8 : forall (x_1 : Stlc_x) (T_1 : Stlc_T) (t_1 : Stlc_t) (any_value r1 : Stlc_xs),
      fv_rel t_1 r1 ->
      fv_without_rel r1 x_1 any_value ->
      fv_rel (t_lam x_1 T_1 t_1) any_value
  | fv_9 : forall (l_1t_1x_90s : list (Stlc_l * Stlc_t * (list Stlc_x))),
      Forall (fun e => fv_rel (snd (fst e)) (snd e)) l_1t_1x_90s ->
      fv_rel (t_record (map (fun e => ((fst (fst e)), (snd (fst e)))) l_1t_1x_90s)) (flat_map (fun e => (snd e)) l_1t_1x_90s)
  | fv_10 : forall (t_1 : Stlc_t) (l_1 : Stlc_l) (any_value : Stlc_xs),
      fv_rel t_1 any_value ->
      fv_rel (t_dot t_1 l_1) any_value
  | fv_11 : forall (t_1 : Stlc_t) (T_1 : Stlc_T) (any_value : Stlc_xs),
      fv_rel t_1 any_value ->
      fv_rel (t_up t_1 T_1) any_value
  | fv_rel_alpha : forall (a1 a1' : Stlc_t) (a2 : Stlc_xs),
      Stlc_t_aeq a1 a1' ->
      fv_rel a1' a2 ->
      fv_rel a1 a2
.

Lemma fv_rel_ind' : forall (P : Stlc_t -> Stlc_xs -> Prop),
  (forall (x_1 : Stlc_x), P (t_x x_1) [x_1]) ->
  (P t_true []) ->
  (P t_false []) ->
  (P t_zero []) ->
  (forall (t_1 : Stlc_t) (any_value : Stlc_xs), fv_rel t_1 any_value -> P t_1 any_value -> P (t_succ t_1) any_value) ->
  (forall (x_90s x_91s x_92s : list Stlc_x) (t_1 t_2 t_3 : Stlc_t), fv_rel t_1 x_90s -> P t_1 x_90s -> fv_rel t_2 x_91s -> P t_2 x_91s -> fv_rel t_3 x_92s -> P t_3 x_92s -> P (t_if t_1 t_2 t_3) (x_90s ++ (x_91s ++ x_92s))) ->
  (forall (x_90s x_91s : list Stlc_x) (t_1 t_2 : Stlc_t), fv_rel t_1 x_90s -> P t_1 x_90s -> fv_rel t_2 x_91s -> P t_2 x_91s -> P (t_app t_1 t_2) (x_90s ++ x_91s)) ->
  (forall (x_1 : Stlc_x) (T_1 : Stlc_T) (t_1 : Stlc_t) (any_value r1 : Stlc_xs), fv_rel t_1 r1 -> P t_1 r1 -> fv_without_rel r1 x_1 any_value -> P (t_lam x_1 T_1 t_1) any_value) ->
  (forall (l_1t_1x_90s : list (Stlc_l * Stlc_t * (list Stlc_x))), Forall (fun e => fv_rel (snd (fst e)) (snd e)) l_1t_1x_90s -> Forall (fun e => P (snd (fst e)) (snd e)) l_1t_1x_90s -> P (t_record (map (fun e => ((fst (fst e)), (snd (fst e)))) l_1t_1x_90s)) (flat_map (fun e => (snd e)) l_1t_1x_90s)) ->
  (forall (t_1 : Stlc_t) (l_1 : Stlc_l) (any_value : Stlc_xs), fv_rel t_1 any_value -> P t_1 any_value -> P (t_dot t_1 l_1) any_value) ->
  (forall (t_1 : Stlc_t) (T_1 : Stlc_T) (any_value : Stlc_xs), fv_rel t_1 any_value -> P t_1 any_value -> P (t_up t_1 T_1) any_value) ->
  (forall (a1 a1' : Stlc_t) (a2 : Stlc_xs), Stlc_t_aeq a1 a1' -> fv_rel a1' a2 -> P a1' a2 -> P a1 a2) ->
  forall i1 i2, fv_rel i1 i2 -> P i1 i2.
Proof.
  intros P H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12. fix IH 3. intros i1 i2 H. destruct H.
  all: [> eapply H1; first [ eassumption | match goal with HF : Forall _ ?l |- Forall _ ?l => repeat match goal with HO : Forall _ l |- _ => assert_fails (constr_eq HO HF); clear HO end; induction HF; constructor; [ apply IH; assumption | assumption ] end | apply IH; assumption ]
        | eapply H2; first [ eassumption | match goal with HF : Forall _ ?l |- Forall _ ?l => repeat match goal with HO : Forall _ l |- _ => assert_fails (constr_eq HO HF); clear HO end; induction HF; constructor; [ apply IH; assumption | assumption ] end | apply IH; assumption ]
        | eapply H3; first [ eassumption | match goal with HF : Forall _ ?l |- Forall _ ?l => repeat match goal with HO : Forall _ l |- _ => assert_fails (constr_eq HO HF); clear HO end; induction HF; constructor; [ apply IH; assumption | assumption ] end | apply IH; assumption ]
        | eapply H4; first [ eassumption | match goal with HF : Forall _ ?l |- Forall _ ?l => repeat match goal with HO : Forall _ l |- _ => assert_fails (constr_eq HO HF); clear HO end; induction HF; constructor; [ apply IH; assumption | assumption ] end | apply IH; assumption ]
        | eapply H5; first [ eassumption | match goal with HF : Forall _ ?l |- Forall _ ?l => repeat match goal with HO : Forall _ l |- _ => assert_fails (constr_eq HO HF); clear HO end; induction HF; constructor; [ apply IH; assumption | assumption ] end | apply IH; assumption ]
        | eapply H6; first [ eassumption | match goal with HF : Forall _ ?l |- Forall _ ?l => repeat match goal with HO : Forall _ l |- _ => assert_fails (constr_eq HO HF); clear HO end; induction HF; constructor; [ apply IH; assumption | assumption ] end | apply IH; assumption ]
        | eapply H7; first [ eassumption | match goal with HF : Forall _ ?l |- Forall _ ?l => repeat match goal with HO : Forall _ l |- _ => assert_fails (constr_eq HO HF); clear HO end; induction HF; constructor; [ apply IH; assumption | assumption ] end | apply IH; assumption ]
        | eapply H8; first [ eassumption | match goal with HF : Forall _ ?l |- Forall _ ?l => repeat match goal with HO : Forall _ l |- _ => assert_fails (constr_eq HO HF); clear HO end; induction HF; constructor; [ apply IH; assumption | assumption ] end | apply IH; assumption ]
        | eapply H9; first [ eassumption | match goal with HF : Forall _ ?l |- Forall _ ?l => repeat match goal with HO : Forall _ l |- _ => assert_fails (constr_eq HO HF); clear HO end; induction HF; constructor; [ apply IH; assumption | assumption ] end | apply IH; assumption ]
        | eapply H10; first [ eassumption | match goal with HF : Forall _ ?l |- Forall _ ?l => repeat match goal with HO : Forall _ l |- _ => assert_fails (constr_eq HO HF); clear HO end; induction HF; constructor; [ apply IH; assumption | assumption ] end | apply IH; assumption ]
        | eapply H11; first [ eassumption | match goal with HF : Forall _ ?l |- Forall _ ?l => repeat match goal with HO : Forall _ l |- _ => assert_fails (constr_eq HO HF); clear HO end; induction HF; constructor; [ apply IH; assumption | assumption ] end | apply IH; assumption ]
        | eapply H12; first [ eassumption | match goal with HF : Forall _ ?l |- Forall _ ?l => repeat match goal with HO : Forall _ l |- _ => assert_fails (constr_eq HO HF); clear HO end; induction HF; constructor; [ apply IH; assumption | assumption ] end | apply IH; assumption ] ].
Qed.

Lemma fv_rel_inv_t_lam : forall a2 p1 p2 p3,
  fv_rel (t_lam p1 p2 p3) a2 ->
  (exists (x_1 : Stlc_x) (T_1 : Stlc_T) (t_1 : Stlc_t) (r1 : Stlc_xs), Stlc_t_aeq (t_lam p1 p2 p3) (t_lam x_1 T_1 t_1) /\ fv_rel t_1 r1 /\ fv_without_rel r1 x_1 a2).
Proof.
  intros a2 p1 p2 p3 H. remember (t_lam p1 p2 p3) as u eqn:E. revert p1 p2 p3 E.
  induction H; intros p1 p2 p3 E; try discriminate.
  all: first
    [ (* a derivation that ends in the rule for bound names *)
      subst;
      match goal with
      | A : Stlc_t_aeq (t_lam _ _ _) _ |- _ =>
          let A0 := fresh "A0" in
          pose proof A as A0; inversion A; subst;
          specialize (IHfv_rel _ _ _ eq_refl);
          repeat match goal with
                 | D : False |- _ => destruct D
                 | D : _ \/ _ |- _ => destruct D
                 | D : exists _, _ |- _ => destruct D
                 | D : _ /\ _ |- _ => destruct D
                 end;
          first [ idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end;
                    first [ solve [ etransitivity; [ exact A0 | eassumption ] ]
                          | solve [ etransitivity; [ eassumption | eassumption ] ]
                          | eassumption | reflexivity ] ] ]
      end
    | (* a derivation that ends in a rule for this form *)
      inversion E; subst;
      first [ idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end; first [ eassumption | reflexivity ] ] ] ].
Qed.

Lemma fv_rel_inv_t_x : forall a2 p1,
  fv_rel (t_x p1) a2 ->
  (a2 = [p1]).
Proof.
  intros a2 p1 H. remember (t_x p1) as u eqn:E. revert p1 E.
  induction H; intros p1 E; try discriminate.
  all: first
    [ (* a derivation that ends in the rule for bound names *)
      subst;
      match goal with A : Stlc_t_aeq (t_x _) _ |- _ => inversion A; subst; clear A end;
      specialize (IHfv_rel _ eq_refl);
      repeat match goal with
             | D : False |- _ => destruct D
             | D : _ \/ _ |- _ => destruct D
             | D : exists _, _ |- _ => destruct D
             | D : _ /\ _ |- _ => destruct D
             end;
      subst;
      first [ idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end;
                      first [ eassumption | reflexivity
                            | solve [ repeat first [ eassumption | reflexivity | symmetry; eassumption
                                                   | etransitivity; [ eassumption | ] ] ]
                              | solve [ eapply fv_rel_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ] ] ] ]
    | (* a derivation that ends in a rule for this form *)
      inversion E; subst;
      first [ idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end; first [ eassumption | reflexivity ] ] ] ].
Qed.

Lemma fv_rel_inv_t_true : forall a2,
  fv_rel t_true a2 ->
  (a2 = []).
Proof.
  intros a2 H. remember t_true as u eqn:E. revert E.
  induction H; intros E; try discriminate.
  all: first
    [ (* a derivation that ends in the rule for bound names *)
      subst;
      match goal with A : Stlc_t_aeq t_true _ |- _ => inversion A; subst; clear A end;
      specialize (IHfv_rel eq_refl);
      repeat match goal with
             | D : False |- _ => destruct D
             | D : _ \/ _ |- _ => destruct D
             | D : exists _, _ |- _ => destruct D
             | D : _ /\ _ |- _ => destruct D
             end;
      subst;
      first [ idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end;
                      first [ eassumption | reflexivity
                            | solve [ repeat first [ eassumption | reflexivity | symmetry; eassumption
                                                   | etransitivity; [ eassumption | ] ] ]
                              | solve [ eapply fv_rel_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ] ] ] ]
    | (* a derivation that ends in a rule for this form *)
      inversion E; subst;
      first [ idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end; first [ eassumption | reflexivity ] ] ] ].
Qed.

Lemma fv_rel_inv_t_false : forall a2,
  fv_rel t_false a2 ->
  (a2 = []).
Proof.
  intros a2 H. remember t_false as u eqn:E. revert E.
  induction H; intros E; try discriminate.
  all: first
    [ (* a derivation that ends in the rule for bound names *)
      subst;
      match goal with A : Stlc_t_aeq t_false _ |- _ => inversion A; subst; clear A end;
      specialize (IHfv_rel eq_refl);
      repeat match goal with
             | D : False |- _ => destruct D
             | D : _ \/ _ |- _ => destruct D
             | D : exists _, _ |- _ => destruct D
             | D : _ /\ _ |- _ => destruct D
             end;
      subst;
      first [ idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end;
                      first [ eassumption | reflexivity
                            | solve [ repeat first [ eassumption | reflexivity | symmetry; eassumption
                                                   | etransitivity; [ eassumption | ] ] ]
                              | solve [ eapply fv_rel_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ] ] ] ]
    | (* a derivation that ends in a rule for this form *)
      inversion E; subst;
      first [ idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end; first [ eassumption | reflexivity ] ] ] ].
Qed.

Lemma fv_rel_inv_t_zero : forall a2,
  fv_rel t_zero a2 ->
  (a2 = []).
Proof.
  intros a2 H. remember t_zero as u eqn:E. revert E.
  induction H; intros E; try discriminate.
  all: first
    [ (* a derivation that ends in the rule for bound names *)
      subst;
      match goal with A : Stlc_t_aeq t_zero _ |- _ => inversion A; subst; clear A end;
      specialize (IHfv_rel eq_refl);
      repeat match goal with
             | D : False |- _ => destruct D
             | D : _ \/ _ |- _ => destruct D
             | D : exists _, _ |- _ => destruct D
             | D : _ /\ _ |- _ => destruct D
             end;
      subst;
      first [ idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end;
                      first [ eassumption | reflexivity
                            | solve [ repeat first [ eassumption | reflexivity | symmetry; eassumption
                                                   | etransitivity; [ eassumption | ] ] ]
                              | solve [ eapply fv_rel_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ] ] ] ]
    | (* a derivation that ends in a rule for this form *)
      inversion E; subst;
      first [ idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end; first [ eassumption | reflexivity ] ] ] ].
Qed.

Lemma fv_rel_inv_t_succ : forall a2 p1,
  fv_rel (t_succ p1) a2 ->
  (fv_rel p1 a2).
Proof.
  intros a2 p1 H. remember (t_succ p1) as u eqn:E. revert p1 E.
  induction H; intros p1 E; try discriminate.
  all: first
    [ (* a derivation that ends in the rule for bound names *)
      subst;
      match goal with A : Stlc_t_aeq (t_succ _) _ |- _ => inversion A; subst; clear A end;
      specialize (IHfv_rel _ eq_refl);
      repeat match goal with
             | D : False |- _ => destruct D
             | D : _ \/ _ |- _ => destruct D
             | D : exists _, _ |- _ => destruct D
             | D : _ /\ _ |- _ => destruct D
             end;
      subst;
      first [ idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end;
                      first [ eassumption | reflexivity
                            | solve [ repeat first [ eassumption | reflexivity | symmetry; eassumption
                                                   | etransitivity; [ eassumption | ] ] ]
                              | solve [ eapply fv_rel_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ] ] ] ]
    | (* a derivation that ends in a rule for this form *)
      inversion E; subst;
      first [ idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end; first [ eassumption | reflexivity ] ] ] ].
Qed.

Lemma fv_rel_inv_t_if : forall a2 p1 p2 p3,
  fv_rel (t_if p1 p2 p3) a2 ->
  (exists (x_90s : list Stlc_x) (x_91s : list Stlc_x) (x_92s : list Stlc_x), a2 = (x_90s ++ (x_91s ++ x_92s)) /\ fv_rel p1 x_90s /\ fv_rel p2 x_91s /\ fv_rel p3 x_92s).
Proof.
  intros a2 p1 p2 p3 H. remember (t_if p1 p2 p3) as u eqn:E. revert p1 p2 p3 E.
  induction H; intros p1 p2 p3 E; try discriminate.
  all: first
    [ (* a derivation that ends in the rule for bound names *)
      subst;
      match goal with A : Stlc_t_aeq (t_if _ _ _) _ |- _ => inversion A; subst; clear A end;
      specialize (IHfv_rel _ _ _ eq_refl);
      repeat match goal with
             | D : False |- _ => destruct D
             | D : _ \/ _ |- _ => destruct D
             | D : exists _, _ |- _ => destruct D
             | D : _ /\ _ |- _ => destruct D
             end;
      subst;
      first [ idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end;
                      first [ eassumption | reflexivity
                            | solve [ repeat first [ eassumption | reflexivity | symmetry; eassumption
                                                   | etransitivity; [ eassumption | ] ] ]
                              | solve [ eapply fv_rel_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ] ] ] ]
    | (* a derivation that ends in a rule for this form *)
      inversion E; subst;
      first [ idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end; first [ eassumption | reflexivity ] ] ] ].
Qed.

Lemma fv_rel_inv_t_app : forall a2 p1 p2,
  fv_rel (t_app p1 p2) a2 ->
  (exists (x_90s : list Stlc_x) (x_91s : list Stlc_x), a2 = (x_90s ++ x_91s) /\ fv_rel p1 x_90s /\ fv_rel p2 x_91s).
Proof.
  intros a2 p1 p2 H. remember (t_app p1 p2) as u eqn:E. revert p1 p2 E.
  induction H; intros p1 p2 E; try discriminate.
  all: first
    [ (* a derivation that ends in the rule for bound names *)
      subst;
      match goal with A : Stlc_t_aeq (t_app _ _) _ |- _ => inversion A; subst; clear A end;
      specialize (IHfv_rel _ _ eq_refl);
      repeat match goal with
             | D : False |- _ => destruct D
             | D : _ \/ _ |- _ => destruct D
             | D : exists _, _ |- _ => destruct D
             | D : _ /\ _ |- _ => destruct D
             end;
      subst;
      first [ idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end;
                      first [ eassumption | reflexivity
                            | solve [ repeat first [ eassumption | reflexivity | symmetry; eassumption
                                                   | etransitivity; [ eassumption | ] ] ]
                              | solve [ eapply fv_rel_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ] ] ] ]
    | (* a derivation that ends in a rule for this form *)
      inversion E; subst;
      first [ idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end; first [ eassumption | reflexivity ] ] ] ].
Qed.

Lemma fv_rel_inv_t_dot : forall a2 p1 p2,
  fv_rel (t_dot p1 p2) a2 ->
  (fv_rel p1 a2).
Proof.
  intros a2 p1 p2 H. remember (t_dot p1 p2) as u eqn:E. revert p1 p2 E.
  induction H; intros p1 p2 E; try discriminate.
  all: first
    [ (* a derivation that ends in the rule for bound names *)
      subst;
      match goal with A : Stlc_t_aeq (t_dot _ _) _ |- _ => inversion A; subst; clear A end;
      specialize (IHfv_rel _ _ eq_refl);
      repeat match goal with
             | D : False |- _ => destruct D
             | D : _ \/ _ |- _ => destruct D
             | D : exists _, _ |- _ => destruct D
             | D : _ /\ _ |- _ => destruct D
             end;
      subst;
      first [ idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end;
                      first [ eassumption | reflexivity
                            | solve [ repeat first [ eassumption | reflexivity | symmetry; eassumption
                                                   | etransitivity; [ eassumption | ] ] ]
                              | solve [ eapply fv_rel_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ] ] ] ]
    | (* a derivation that ends in a rule for this form *)
      inversion E; subst;
      first [ idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end; first [ eassumption | reflexivity ] ] ] ].
Qed.

Lemma fv_rel_inv_t_up : forall a2 p1 p2,
  fv_rel (t_up p1 p2) a2 ->
  (fv_rel p1 a2).
Proof.
  intros a2 p1 p2 H. remember (t_up p1 p2) as u eqn:E. revert p1 p2 E.
  induction H; intros p1 p2 E; try discriminate.
  all: first
    [ (* a derivation that ends in the rule for bound names *)
      subst;
      match goal with A : Stlc_t_aeq (t_up _ _) _ |- _ => inversion A; subst; clear A end;
      specialize (IHfv_rel _ _ eq_refl);
      repeat match goal with
             | D : False |- _ => destruct D
             | D : _ \/ _ |- _ => destruct D
             | D : exists _, _ |- _ => destruct D
             | D : _ /\ _ |- _ => destruct D
             end;
      subst;
      first [ idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end;
                      first [ eassumption | reflexivity
                            | solve [ repeat first [ eassumption | reflexivity | symmetry; eassumption
                                                   | etransitivity; [ eassumption | ] ] ]
                              | solve [ eapply fv_rel_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ] ] ] ]
    | (* a derivation that ends in a rule for this form *)
      inversion E; subst;
      first [ idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end; first [ eassumption | reflexivity ] ] ] ].
Qed.

Lemma fv_rel_inv_t_record : forall a2 fields0,
  fv_rel (t_record fields0) a2 ->
  (exists (l_1t_1x_90s : list (Stlc_l * Stlc_t * (list Stlc_x))), fields0 = (map (fun e => ((fst (fst e)), (snd (fst e)))) l_1t_1x_90s) /\ a2 = (flat_map (fun e => (snd e)) l_1t_1x_90s) /\ Forall (fun e => fv_rel (snd (fst e)) (snd e)) l_1t_1x_90s).
Proof.
  intros a2 fields0 H. remember (t_record fields0) as u eqn:E. revert fields0 E.
  induction H; intros fields0 E; try discriminate.
  - inversion E; subst; idtac;
    solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end;
            first [ eassumption | reflexivity | exact I ] ].
  - (* a derivation that ends in the rule for bound names: it is about another
       list, and this one's is rebuilt from it *)
    subst.
    match goal with A : Stlc_t_aeq (t_record _) _ |- _ => inversion A; subst; clear A end.
    specialize (IHfv_rel _ eq_refl).
    repeat match goal with
           | D : False |- _ => destruct D
           | D : _ \/ _ |- _ => destruct D
           | D : exists _, _ |- _ => destruct D
           | D : _ /\ _ |- _ => destruct D
           end;
    subst;
    first
      [ match goal with
        | HF2 : Forall2 _ ?lst (map _ ?gold) |- _ =>
            match goal with
            | HA : Forall ?Pold gold |- _ =>
                assert (L1 : forall k (e : Stlc_l * Stlc_t * (list Stlc_x)), (fun e f => (fst e) = (fst f) /\ Stlc_t_aeq (snd e) (snd f)) k ((fun e => ((fst (fst e)), (snd (fst e)))) e) -> (fun e => ((fst (fst e)), (snd (fst e)))) ((fun k e => ((fst k), (snd k), (snd e))) k e) = k)
                  by (intros k e _; repeat match goal with x : (_ * _)%type |- _ => destruct x end; reflexivity);
                assert (L2 : forall k (e : Stlc_l * Stlc_t * (list Stlc_x)), (fun e f => (fst e) = (fst f) /\ Stlc_t_aeq (snd e) (snd f)) k ((fun e => ((fst (fst e)), (snd (fst e)))) e) -> Pold e -> (fun e => fv_rel (snd (fst e)) (snd e)) ((fun k e => ((fst k), (snd k), (snd e))) k e))
                  by (intros k e HQ HP; repeat match goal with x : (_ * _)%type |- _ => destruct x end; simpl in *; repeat match goal with D : _ /\ _ |- _ => destruct D end; subst;
                      repeat match goal with |- _ /\ _ => split end;
                      first [ eassumption | exact I | solve [ eapply fv_rel_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ] ]);
                destruct (redex_rebuild gold lst (fun e => ((fst (fst e)), (snd (fst e)))) (fun k e => ((fst k), (snd k), (snd e)))
                            (fun e f => (fst e) = (fst f) /\ Stlc_t_aeq (snd e) (snd f))
                            Pold (fun e => fv_rel (snd (fst e)) (snd e)) L1 L2 HF2 HA) as [gnew [El [HPg Hrel]]];
                assert (Hm1 : (flat_map (fun e => (snd e)) gnew) = (flat_map (fun e => (snd e)) gold))
                  by (clear - Hrel; induction Hrel as [| e1 e2 r1 r2 [k [HQ He]] _ IHr]; simpl;
                      [ reflexivity | subst; repeat match goal with x : (_ * _)%type |- _ => destruct x end; simpl in *; repeat match goal with D : _ /\ _ |- _ => destruct D end; subst; congruence ]);
                idtac;
                solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end;
                        first [ exact El | exact HPg | eassumption | reflexivity | exact I | congruence
                              | solve [ rewrite ?Hm1; repeat first [ eassumption | reflexivity | symmetry; eassumption | etransitivity; [ eassumption | ] ] ] ] ]
            end
        end
      ].
Qed.

Lemma fv_rel_swap : forall swA swB i1 i2,
  fv_rel i1 i2 ->
  fv_rel (Stlc_t_swap swA swB i1) (map (Stlc_x_swap swA swB) i2).
Proof.
  intros swA swB i1 i2 Hrel0. induction Hrel0 using fv_rel_ind'.
  - repeat match goal with
           | Hx : fv_without_rel _ _ _ |- _ => apply (fv_without_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_v _ |- _ => apply (is_v_swap swA swB) in Hx; revert Hx
           | Hx : is_nv _ |- _ => apply (is_nv_swap swA swB) in Hx; revert Hx
           end; intros;
    pose proof (fv_1 (Stlc_x_swap swA swB x_1)) as K0; redex_maps;
    apply K0; clear K0;
    first [ eassumption
          | rewrite ?Forall_map;
            match goal with
            | HF : Forall _ ?g |- Forall _ ?g =>
                solve [ eapply Forall_impl; [ | exact HF ]; intros e He; first [ exact He | apply (fv_without_rel_swap swA swB) in He; exact He | apply (is_v_swap swA swB) in He; exact He | apply (is_nv_swap swA swB) in He; exact He ] ]
            end
          | intro Kx; apply Stlc_x_swap_inj in Kx; contradiction
          | intro Kx; apply Stlc_x_swap_in_swap in Kx; contradiction
          | match goal with Hx : In ?e ?l |- In _ (map ?F ?l) => exact (in_map F l e Hx) end ].
  - repeat match goal with
           | Hx : fv_without_rel _ _ _ |- _ => apply (fv_without_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_v _ |- _ => apply (is_v_swap swA swB) in Hx; revert Hx
           | Hx : is_nv _ |- _ => apply (is_nv_swap swA swB) in Hx; revert Hx
           end; intros;
    pose proof (fv_2) as K0; redex_maps;
    apply K0; clear K0;
    first [ eassumption
          | rewrite ?Forall_map;
            match goal with
            | HF : Forall _ ?g |- Forall _ ?g =>
                solve [ eapply Forall_impl; [ | exact HF ]; intros e He; first [ exact He | apply (fv_without_rel_swap swA swB) in He; exact He | apply (is_v_swap swA swB) in He; exact He | apply (is_nv_swap swA swB) in He; exact He ] ]
            end
          | intro Kx; apply Stlc_x_swap_inj in Kx; contradiction
          | intro Kx; apply Stlc_x_swap_in_swap in Kx; contradiction
          | match goal with Hx : In ?e ?l |- In _ (map ?F ?l) => exact (in_map F l e Hx) end ].
  - repeat match goal with
           | Hx : fv_without_rel _ _ _ |- _ => apply (fv_without_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_v _ |- _ => apply (is_v_swap swA swB) in Hx; revert Hx
           | Hx : is_nv _ |- _ => apply (is_nv_swap swA swB) in Hx; revert Hx
           end; intros;
    pose proof (fv_3) as K0; redex_maps;
    apply K0; clear K0;
    first [ eassumption
          | rewrite ?Forall_map;
            match goal with
            | HF : Forall _ ?g |- Forall _ ?g =>
                solve [ eapply Forall_impl; [ | exact HF ]; intros e He; first [ exact He | apply (fv_without_rel_swap swA swB) in He; exact He | apply (is_v_swap swA swB) in He; exact He | apply (is_nv_swap swA swB) in He; exact He ] ]
            end
          | intro Kx; apply Stlc_x_swap_inj in Kx; contradiction
          | intro Kx; apply Stlc_x_swap_in_swap in Kx; contradiction
          | match goal with Hx : In ?e ?l |- In _ (map ?F ?l) => exact (in_map F l e Hx) end ].
  - repeat match goal with
           | Hx : fv_without_rel _ _ _ |- _ => apply (fv_without_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_v _ |- _ => apply (is_v_swap swA swB) in Hx; revert Hx
           | Hx : is_nv _ |- _ => apply (is_nv_swap swA swB) in Hx; revert Hx
           end; intros;
    pose proof (fv_4) as K0; redex_maps;
    apply K0; clear K0;
    first [ eassumption
          | rewrite ?Forall_map;
            match goal with
            | HF : Forall _ ?g |- Forall _ ?g =>
                solve [ eapply Forall_impl; [ | exact HF ]; intros e He; first [ exact He | apply (fv_without_rel_swap swA swB) in He; exact He | apply (is_v_swap swA swB) in He; exact He | apply (is_nv_swap swA swB) in He; exact He ] ]
            end
          | intro Kx; apply Stlc_x_swap_inj in Kx; contradiction
          | intro Kx; apply Stlc_x_swap_in_swap in Kx; contradiction
          | match goal with Hx : In ?e ?l |- In _ (map ?F ?l) => exact (in_map F l e Hx) end ].
  - repeat match goal with
           | Hx : fv_without_rel _ _ _ |- _ => apply (fv_without_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_v _ |- _ => apply (is_v_swap swA swB) in Hx; revert Hx
           | Hx : is_nv _ |- _ => apply (is_nv_swap swA swB) in Hx; revert Hx
           end; intros;
    pose proof (fv_5 (Stlc_t_swap swA swB t_1) (map (Stlc_x_swap swA swB) any_value)) as K0; redex_maps;
    apply K0; clear K0;
    first [ eassumption
          | rewrite ?Forall_map;
            match goal with
            | HF : Forall _ ?g |- Forall _ ?g =>
                solve [ eapply Forall_impl; [ | exact HF ]; intros e He; first [ exact He | apply (fv_without_rel_swap swA swB) in He; exact He | apply (is_v_swap swA swB) in He; exact He | apply (is_nv_swap swA swB) in He; exact He ] ]
            end
          | intro Kx; apply Stlc_x_swap_inj in Kx; contradiction
          | intro Kx; apply Stlc_x_swap_in_swap in Kx; contradiction
          | match goal with Hx : In ?e ?l |- In _ (map ?F ?l) => exact (in_map F l e Hx) end ].
  - repeat match goal with
           | Hx : fv_without_rel _ _ _ |- _ => apply (fv_without_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_v _ |- _ => apply (is_v_swap swA swB) in Hx; revert Hx
           | Hx : is_nv _ |- _ => apply (is_nv_swap swA swB) in Hx; revert Hx
           end; intros;
    pose proof (fv_6 (map (Stlc_x_swap swA swB) x_90s) (map (Stlc_x_swap swA swB) x_91s) (map (Stlc_x_swap swA swB) x_92s) (Stlc_t_swap swA swB t_1) (Stlc_t_swap swA swB t_2) (Stlc_t_swap swA swB t_3)) as K0; redex_maps;
    apply K0; clear K0;
    first [ eassumption
          | rewrite ?Forall_map;
            match goal with
            | HF : Forall _ ?g |- Forall _ ?g =>
                solve [ eapply Forall_impl; [ | exact HF ]; intros e He; first [ exact He | apply (fv_without_rel_swap swA swB) in He; exact He | apply (is_v_swap swA swB) in He; exact He | apply (is_nv_swap swA swB) in He; exact He ] ]
            end
          | intro Kx; apply Stlc_x_swap_inj in Kx; contradiction
          | intro Kx; apply Stlc_x_swap_in_swap in Kx; contradiction
          | match goal with Hx : In ?e ?l |- In _ (map ?F ?l) => exact (in_map F l e Hx) end ].
  - repeat match goal with
           | Hx : fv_without_rel _ _ _ |- _ => apply (fv_without_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_v _ |- _ => apply (is_v_swap swA swB) in Hx; revert Hx
           | Hx : is_nv _ |- _ => apply (is_nv_swap swA swB) in Hx; revert Hx
           end; intros;
    pose proof (fv_7 (map (Stlc_x_swap swA swB) x_90s) (map (Stlc_x_swap swA swB) x_91s) (Stlc_t_swap swA swB t_1) (Stlc_t_swap swA swB t_2)) as K0; redex_maps;
    apply K0; clear K0;
    first [ eassumption
          | rewrite ?Forall_map;
            match goal with
            | HF : Forall _ ?g |- Forall _ ?g =>
                solve [ eapply Forall_impl; [ | exact HF ]; intros e He; first [ exact He | apply (fv_without_rel_swap swA swB) in He; exact He | apply (is_v_swap swA swB) in He; exact He | apply (is_nv_swap swA swB) in He; exact He ] ]
            end
          | intro Kx; apply Stlc_x_swap_inj in Kx; contradiction
          | intro Kx; apply Stlc_x_swap_in_swap in Kx; contradiction
          | match goal with Hx : In ?e ?l |- In _ (map ?F ?l) => exact (in_map F l e Hx) end ].
  - repeat match goal with
           | Hx : fv_without_rel _ _ _ |- _ => apply (fv_without_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_v _ |- _ => apply (is_v_swap swA swB) in Hx; revert Hx
           | Hx : is_nv _ |- _ => apply (is_nv_swap swA swB) in Hx; revert Hx
           end; intros;
    pose proof (fv_8 (Stlc_x_swap swA swB x_1) T_1 (Stlc_t_swap swA swB t_1) (map (Stlc_x_swap swA swB) any_value) (map (Stlc_x_swap swA swB) r1)) as K0; redex_maps;
    apply K0; clear K0;
    first [ eassumption
          | rewrite ?Forall_map;
            match goal with
            | HF : Forall _ ?g |- Forall _ ?g =>
                solve [ eapply Forall_impl; [ | exact HF ]; intros e He; first [ exact He | apply (fv_without_rel_swap swA swB) in He; exact He | apply (is_v_swap swA swB) in He; exact He | apply (is_nv_swap swA swB) in He; exact He ] ]
            end
          | intro Kx; apply Stlc_x_swap_inj in Kx; contradiction
          | intro Kx; apply Stlc_x_swap_in_swap in Kx; contradiction
          | match goal with Hx : In ?e ?l |- In _ (map ?F ?l) => exact (in_map F l e Hx) end ].
  - repeat match goal with
           | Hx : fv_without_rel _ _ _ |- _ => apply (fv_without_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_v _ |- _ => apply (is_v_swap swA swB) in Hx; revert Hx
           | Hx : is_nv _ |- _ => apply (is_nv_swap swA swB) in Hx; revert Hx
           end; intros;
    pose proof (fv_9 (map (fun e => ((fst (fst e)), (Stlc_t_swap swA swB (snd (fst e))), (map (Stlc_x_swap swA swB) (snd e)))) l_1t_1x_90s)) as K0; redex_maps;
    apply K0; clear K0;
    first [ eassumption
          | rewrite ?Forall_map;
            match goal with
            | HF : Forall _ ?g |- Forall _ ?g =>
                solve [ eapply Forall_impl; [ | exact HF ]; intros e He; first [ exact He | apply (fv_without_rel_swap swA swB) in He; exact He | apply (is_v_swap swA swB) in He; exact He | apply (is_nv_swap swA swB) in He; exact He ] ]
            end
          | intro Kx; apply Stlc_x_swap_inj in Kx; contradiction
          | intro Kx; apply Stlc_x_swap_in_swap in Kx; contradiction
          | match goal with Hx : In ?e ?l |- In _ (map ?F ?l) => exact (in_map F l e Hx) end ].
  - repeat match goal with
           | Hx : fv_without_rel _ _ _ |- _ => apply (fv_without_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_v _ |- _ => apply (is_v_swap swA swB) in Hx; revert Hx
           | Hx : is_nv _ |- _ => apply (is_nv_swap swA swB) in Hx; revert Hx
           end; intros;
    pose proof (fv_10 (Stlc_t_swap swA swB t_1) l_1 (map (Stlc_x_swap swA swB) any_value)) as K0; redex_maps;
    apply K0; clear K0;
    first [ eassumption
          | rewrite ?Forall_map;
            match goal with
            | HF : Forall _ ?g |- Forall _ ?g =>
                solve [ eapply Forall_impl; [ | exact HF ]; intros e He; first [ exact He | apply (fv_without_rel_swap swA swB) in He; exact He | apply (is_v_swap swA swB) in He; exact He | apply (is_nv_swap swA swB) in He; exact He ] ]
            end
          | intro Kx; apply Stlc_x_swap_inj in Kx; contradiction
          | intro Kx; apply Stlc_x_swap_in_swap in Kx; contradiction
          | match goal with Hx : In ?e ?l |- In _ (map ?F ?l) => exact (in_map F l e Hx) end ].
  - repeat match goal with
           | Hx : fv_without_rel _ _ _ |- _ => apply (fv_without_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_v _ |- _ => apply (is_v_swap swA swB) in Hx; revert Hx
           | Hx : is_nv _ |- _ => apply (is_nv_swap swA swB) in Hx; revert Hx
           end; intros;
    pose proof (fv_11 (Stlc_t_swap swA swB t_1) T_1 (map (Stlc_x_swap swA swB) any_value)) as K0; redex_maps;
    apply K0; clear K0;
    first [ eassumption
          | rewrite ?Forall_map;
            match goal with
            | HF : Forall _ ?g |- Forall _ ?g =>
                solve [ eapply Forall_impl; [ | exact HF ]; intros e He; first [ exact He | apply (fv_without_rel_swap swA swB) in He; exact He | apply (is_v_swap swA swB) in He; exact He | apply (is_nv_swap swA swB) in He; exact He ] ]
            end
          | intro Kx; apply Stlc_x_swap_inj in Kx; contradiction
          | intro Kx; apply Stlc_x_swap_in_swap in Kx; contradiction
          | match goal with Hx : In ?e ?l |- In _ (map ?F ?l) => exact (in_map F l e Hx) end ].
  - eapply fv_rel_alpha; [ first [ apply Stlc_t_aeq_swap ]; eassumption .. | eassumption ].
Qed.

Inductive subst_rel : Stlc_x -> Stlc_t -> Stlc_t -> Stlc_t -> Prop :=
  | subst_1 : forall (x : Stlc_x) (t_1 : Stlc_t),
      subst_rel x t_1 (t_x x) t_1
  | subst_2 : forall (x : Stlc_x) (t_1 : Stlc_t) (x_2 : Stlc_x),
      x_2 <> x ->
      subst_rel x t_1 (t_x x_2) (t_x x_2)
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
  | subst_9 : forall (x : Stlc_x) (t_1 : Stlc_t) (x_2 : Stlc_x) (T_2 : Stlc_T) (t_2 r1 : Stlc_t) (r2 : Stlc_xs),
      subst_rel x t_1 t_2 r1 ->
      fv_rel t_1 r2 ->
      x_2 <> x ->
      ~ In x_2 r2 ->
      subst_rel x t_1 (t_lam x_2 T_2 t_2) (t_lam x_2 T_2 r1)
  | subst_10 : forall (l_2t_2s : list (Stlc_l * Stlc_t * Stlc_t)) (x : Stlc_x) (t_1 : Stlc_t),
      Forall (fun e => subst_rel x t_1 (snd (fst e)) (snd e)) l_2t_2s ->
      subst_rel x t_1 (t_record (map (fun e => ((fst (fst e)), (snd (fst e)))) l_2t_2s)) (t_record (map (fun e => ((fst (fst e)), (snd e))) l_2t_2s))
  | subst_11 : forall (x : Stlc_x) (t_1 t_2 : Stlc_t) (l_2 : Stlc_l) (r1 : Stlc_t),
      subst_rel x t_1 t_2 r1 ->
      subst_rel x t_1 (t_dot t_2 l_2) (t_dot r1 l_2)
  | subst_12 : forall (x : Stlc_x) (t_1 t_2 : Stlc_t) (T_2 : Stlc_T) (r1 : Stlc_t),
      subst_rel x t_1 t_2 r1 ->
      subst_rel x t_1 (t_up t_2 T_2) (t_up r1 T_2)
  | subst_rel_alpha : forall (a1 : Stlc_x) (a2 a2' : Stlc_t) (a3 a3' : Stlc_t) (a4 a4' : Stlc_t),
      Stlc_t_aeq a2 a2' ->
      Stlc_t_aeq a3 a3' ->
      Stlc_t_aeq a4 a4' ->
      subst_rel a1 a2' a3' a4' ->
      subst_rel a1 a2 a3 a4
.

Lemma subst_rel_ind' : forall (P : Stlc_x -> Stlc_t -> Stlc_t -> Stlc_t -> Prop),
  (forall (x : Stlc_x) (t_1 : Stlc_t), P x t_1 (t_x x) t_1) ->
  (forall (x : Stlc_x) (t_1 : Stlc_t) (x_2 : Stlc_x), x_2 <> x -> P x t_1 (t_x x_2) (t_x x_2)) ->
  (forall (x : Stlc_x) (t_1 : Stlc_t), P x t_1 t_true t_true) ->
  (forall (x : Stlc_x) (t_1 : Stlc_t), P x t_1 t_false t_false) ->
  (forall (x : Stlc_x) (t_1 : Stlc_t), P x t_1 t_zero t_zero) ->
  (forall (x : Stlc_x) (t_1 t_2 r1 : Stlc_t), subst_rel x t_1 t_2 r1 -> P x t_1 t_2 r1 -> P x t_1 (t_succ t_2) (t_succ r1)) ->
  (forall (x : Stlc_x) (t_1 t_2 t_3 t_4 r1 r2 r3 : Stlc_t), subst_rel x t_1 t_2 r1 -> P x t_1 t_2 r1 -> subst_rel x t_1 t_3 r2 -> P x t_1 t_3 r2 -> subst_rel x t_1 t_4 r3 -> P x t_1 t_4 r3 -> P x t_1 (t_if t_2 t_3 t_4) (t_if r1 r2 r3)) ->
  (forall (x : Stlc_x) (t_1 t_2 t_3 r1 r2 : Stlc_t), subst_rel x t_1 t_2 r1 -> P x t_1 t_2 r1 -> subst_rel x t_1 t_3 r2 -> P x t_1 t_3 r2 -> P x t_1 (t_app t_2 t_3) (t_app r1 r2)) ->
  (forall (x : Stlc_x) (t_1 : Stlc_t) (x_2 : Stlc_x) (T_2 : Stlc_T) (t_2 r1 : Stlc_t) (r2 : Stlc_xs), subst_rel x t_1 t_2 r1 -> P x t_1 t_2 r1 -> fv_rel t_1 r2 -> x_2 <> x -> ~ In x_2 r2 -> P x t_1 (t_lam x_2 T_2 t_2) (t_lam x_2 T_2 r1)) ->
  (forall (l_2t_2s : list (Stlc_l * Stlc_t * Stlc_t)) (x : Stlc_x) (t_1 : Stlc_t), Forall (fun e => subst_rel x t_1 (snd (fst e)) (snd e)) l_2t_2s -> Forall (fun e => P x t_1 (snd (fst e)) (snd e)) l_2t_2s -> P x t_1 (t_record (map (fun e => ((fst (fst e)), (snd (fst e)))) l_2t_2s)) (t_record (map (fun e => ((fst (fst e)), (snd e))) l_2t_2s))) ->
  (forall (x : Stlc_x) (t_1 t_2 : Stlc_t) (l_2 : Stlc_l) (r1 : Stlc_t), subst_rel x t_1 t_2 r1 -> P x t_1 t_2 r1 -> P x t_1 (t_dot t_2 l_2) (t_dot r1 l_2)) ->
  (forall (x : Stlc_x) (t_1 t_2 : Stlc_t) (T_2 : Stlc_T) (r1 : Stlc_t), subst_rel x t_1 t_2 r1 -> P x t_1 t_2 r1 -> P x t_1 (t_up t_2 T_2) (t_up r1 T_2)) ->
  (forall (a1 : Stlc_x) (a2 a2' : Stlc_t) (a3 a3' : Stlc_t) (a4 a4' : Stlc_t), Stlc_t_aeq a2 a2' -> Stlc_t_aeq a3 a3' -> Stlc_t_aeq a4 a4' -> subst_rel a1 a2' a3' a4' -> P a1 a2' a3' a4' -> P a1 a2 a3 a4) ->
  forall i1 i2 i3 i4, subst_rel i1 i2 i3 i4 -> P i1 i2 i3 i4.
Proof.
  intros P H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13. fix IH 5. intros i1 i2 i3 i4 H. destruct H.
  all: [> eapply H1; first [ eassumption | match goal with HF : Forall _ ?l |- Forall _ ?l => repeat match goal with HO : Forall _ l |- _ => assert_fails (constr_eq HO HF); clear HO end; induction HF; constructor; [ apply IH; assumption | assumption ] end | apply IH; assumption ]
        | eapply H2; first [ eassumption | match goal with HF : Forall _ ?l |- Forall _ ?l => repeat match goal with HO : Forall _ l |- _ => assert_fails (constr_eq HO HF); clear HO end; induction HF; constructor; [ apply IH; assumption | assumption ] end | apply IH; assumption ]
        | eapply H3; first [ eassumption | match goal with HF : Forall _ ?l |- Forall _ ?l => repeat match goal with HO : Forall _ l |- _ => assert_fails (constr_eq HO HF); clear HO end; induction HF; constructor; [ apply IH; assumption | assumption ] end | apply IH; assumption ]
        | eapply H4; first [ eassumption | match goal with HF : Forall _ ?l |- Forall _ ?l => repeat match goal with HO : Forall _ l |- _ => assert_fails (constr_eq HO HF); clear HO end; induction HF; constructor; [ apply IH; assumption | assumption ] end | apply IH; assumption ]
        | eapply H5; first [ eassumption | match goal with HF : Forall _ ?l |- Forall _ ?l => repeat match goal with HO : Forall _ l |- _ => assert_fails (constr_eq HO HF); clear HO end; induction HF; constructor; [ apply IH; assumption | assumption ] end | apply IH; assumption ]
        | eapply H6; first [ eassumption | match goal with HF : Forall _ ?l |- Forall _ ?l => repeat match goal with HO : Forall _ l |- _ => assert_fails (constr_eq HO HF); clear HO end; induction HF; constructor; [ apply IH; assumption | assumption ] end | apply IH; assumption ]
        | eapply H7; first [ eassumption | match goal with HF : Forall _ ?l |- Forall _ ?l => repeat match goal with HO : Forall _ l |- _ => assert_fails (constr_eq HO HF); clear HO end; induction HF; constructor; [ apply IH; assumption | assumption ] end | apply IH; assumption ]
        | eapply H8; first [ eassumption | match goal with HF : Forall _ ?l |- Forall _ ?l => repeat match goal with HO : Forall _ l |- _ => assert_fails (constr_eq HO HF); clear HO end; induction HF; constructor; [ apply IH; assumption | assumption ] end | apply IH; assumption ]
        | eapply H9; first [ eassumption | match goal with HF : Forall _ ?l |- Forall _ ?l => repeat match goal with HO : Forall _ l |- _ => assert_fails (constr_eq HO HF); clear HO end; induction HF; constructor; [ apply IH; assumption | assumption ] end | apply IH; assumption ]
        | eapply H10; first [ eassumption | match goal with HF : Forall _ ?l |- Forall _ ?l => repeat match goal with HO : Forall _ l |- _ => assert_fails (constr_eq HO HF); clear HO end; induction HF; constructor; [ apply IH; assumption | assumption ] end | apply IH; assumption ]
        | eapply H11; first [ eassumption | match goal with HF : Forall _ ?l |- Forall _ ?l => repeat match goal with HO : Forall _ l |- _ => assert_fails (constr_eq HO HF); clear HO end; induction HF; constructor; [ apply IH; assumption | assumption ] end | apply IH; assumption ]
        | eapply H12; first [ eassumption | match goal with HF : Forall _ ?l |- Forall _ ?l => repeat match goal with HO : Forall _ l |- _ => assert_fails (constr_eq HO HF); clear HO end; induction HF; constructor; [ apply IH; assumption | assumption ] end | apply IH; assumption ]
        | eapply H13; first [ eassumption | match goal with HF : Forall _ ?l |- Forall _ ?l => repeat match goal with HO : Forall _ l |- _ => assert_fails (constr_eq HO HF); clear HO end; induction HF; constructor; [ apply IH; assumption | assumption ] end | apply IH; assumption ] ].
Qed.

Lemma subst_rel_inv_t_lam : forall a1 a2 a4 p1 p2 p3,
  subst_rel a1 a2 (t_lam p1 p2 p3) a4 ->
  (exists (t_1 : Stlc_t) (x_2 : Stlc_x) (T_2 : Stlc_T) (t_2 : Stlc_t) (r1 : Stlc_t) (r2 : Stlc_xs), Stlc_t_aeq (t_lam p1 p2 p3) (t_lam x_2 T_2 t_2) /\ Stlc_t_aeq a2 t_1 /\ Stlc_t_aeq a4 (t_lam x_2 T_2 r1) /\ subst_rel a1 t_1 t_2 r1 /\ fv_rel t_1 r2 /\ x_2 <> a1 /\ ~ In x_2 r2).
Proof.
  intros a1 a2 a4 p1 p2 p3 H. remember (t_lam p1 p2 p3) as u eqn:E. revert p1 p2 p3 E.
  induction H; intros p1 p2 p3 E; try discriminate.
  all: first
    [ (* a derivation that ends in the rule for bound names *)
      subst;
      match goal with
      | A : Stlc_t_aeq (t_lam _ _ _) _ |- _ =>
          let A0 := fresh "A0" in
          pose proof A as A0; inversion A; subst;
          specialize (IHsubst_rel _ _ _ eq_refl);
          repeat match goal with
                 | D : False |- _ => destruct D
                 | D : _ \/ _ |- _ => destruct D
                 | D : exists _, _ |- _ => destruct D
                 | D : _ /\ _ |- _ => destruct D
                 end;
          first [ idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end;
                    first [ solve [ etransitivity; [ exact A0 | eassumption ] ]
                          | solve [ etransitivity; [ eassumption | eassumption ] ]
                          | eassumption | reflexivity ] ] ]
      end
    | (* a derivation that ends in a rule for this form *)
      inversion E; subst;
      first [ idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end; first [ eassumption | reflexivity ] ] ] ].
Qed.

Lemma subst_rel_inv_t_x : forall a1 a2 a4 p1,
  subst_rel a1 a2 (t_x p1) a4 ->
  (a1 = p1 /\ Stlc_t_aeq a4 a2)
  \/ (Stlc_t_aeq a4 (t_x p1) /\ p1 <> a1).
Proof.
  intros a1 a2 a4 p1 H. remember (t_x p1) as u eqn:E. revert p1 E.
  induction H; intros p1 E; try discriminate.
  all: first
    [ (* a derivation that ends in the rule for bound names *)
      subst;
      match goal with A : Stlc_t_aeq (t_x _) _ |- _ => inversion A; subst; clear A end;
      specialize (IHsubst_rel _ eq_refl);
      repeat match goal with
             | D : False |- _ => destruct D
             | D : _ \/ _ |- _ => destruct D
             | D : exists _, _ |- _ => destruct D
             | D : _ /\ _ |- _ => destruct D
             end;
      subst;
      first [ left; idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end;
                      first [ eassumption | reflexivity
                            | solve [ repeat first [ eassumption | reflexivity | symmetry; eassumption
                                                   | etransitivity; [ eassumption | ] ] ]
                              | solve [ eapply subst_rel_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ]
                              | solve [ eapply fv_rel_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ] ] ]
              | right; idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end;
                      first [ eassumption | reflexivity
                            | solve [ repeat first [ eassumption | reflexivity | symmetry; eassumption
                                                   | etransitivity; [ eassumption | ] ] ]
                              | solve [ eapply subst_rel_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ]
                              | solve [ eapply fv_rel_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ] ] ] ]
    | (* a derivation that ends in a rule for this form *)
      inversion E; subst;
      first [ left; idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end; first [ eassumption | reflexivity ] ]
              | right; idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end; first [ eassumption | reflexivity ] ] ] ].
Qed.

Lemma subst_rel_inv_t_true : forall a1 a2 a4,
  subst_rel a1 a2 t_true a4 ->
  (Stlc_t_aeq a4 t_true).
Proof.
  intros a1 a2 a4 H. remember t_true as u eqn:E. revert E.
  induction H; intros E; try discriminate.
  all: first
    [ (* a derivation that ends in the rule for bound names *)
      subst;
      match goal with A : Stlc_t_aeq t_true _ |- _ => inversion A; subst; clear A end;
      specialize (IHsubst_rel eq_refl);
      repeat match goal with
             | D : False |- _ => destruct D
             | D : _ \/ _ |- _ => destruct D
             | D : exists _, _ |- _ => destruct D
             | D : _ /\ _ |- _ => destruct D
             end;
      subst;
      first [ idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end;
                      first [ eassumption | reflexivity
                            | solve [ repeat first [ eassumption | reflexivity | symmetry; eassumption
                                                   | etransitivity; [ eassumption | ] ] ]
                              | solve [ eapply subst_rel_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ]
                              | solve [ eapply fv_rel_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ] ] ] ]
    | (* a derivation that ends in a rule for this form *)
      inversion E; subst;
      first [ idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end; first [ eassumption | reflexivity ] ] ] ].
Qed.

Lemma subst_rel_inv_t_false : forall a1 a2 a4,
  subst_rel a1 a2 t_false a4 ->
  (Stlc_t_aeq a4 t_false).
Proof.
  intros a1 a2 a4 H. remember t_false as u eqn:E. revert E.
  induction H; intros E; try discriminate.
  all: first
    [ (* a derivation that ends in the rule for bound names *)
      subst;
      match goal with A : Stlc_t_aeq t_false _ |- _ => inversion A; subst; clear A end;
      specialize (IHsubst_rel eq_refl);
      repeat match goal with
             | D : False |- _ => destruct D
             | D : _ \/ _ |- _ => destruct D
             | D : exists _, _ |- _ => destruct D
             | D : _ /\ _ |- _ => destruct D
             end;
      subst;
      first [ idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end;
                      first [ eassumption | reflexivity
                            | solve [ repeat first [ eassumption | reflexivity | symmetry; eassumption
                                                   | etransitivity; [ eassumption | ] ] ]
                              | solve [ eapply subst_rel_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ]
                              | solve [ eapply fv_rel_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ] ] ] ]
    | (* a derivation that ends in a rule for this form *)
      inversion E; subst;
      first [ idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end; first [ eassumption | reflexivity ] ] ] ].
Qed.

Lemma subst_rel_inv_t_zero : forall a1 a2 a4,
  subst_rel a1 a2 t_zero a4 ->
  (Stlc_t_aeq a4 t_zero).
Proof.
  intros a1 a2 a4 H. remember t_zero as u eqn:E. revert E.
  induction H; intros E; try discriminate.
  all: first
    [ (* a derivation that ends in the rule for bound names *)
      subst;
      match goal with A : Stlc_t_aeq t_zero _ |- _ => inversion A; subst; clear A end;
      specialize (IHsubst_rel eq_refl);
      repeat match goal with
             | D : False |- _ => destruct D
             | D : _ \/ _ |- _ => destruct D
             | D : exists _, _ |- _ => destruct D
             | D : _ /\ _ |- _ => destruct D
             end;
      subst;
      first [ idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end;
                      first [ eassumption | reflexivity
                            | solve [ repeat first [ eassumption | reflexivity | symmetry; eassumption
                                                   | etransitivity; [ eassumption | ] ] ]
                              | solve [ eapply subst_rel_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ]
                              | solve [ eapply fv_rel_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ] ] ] ]
    | (* a derivation that ends in a rule for this form *)
      inversion E; subst;
      first [ idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end; first [ eassumption | reflexivity ] ] ] ].
Qed.

Lemma subst_rel_inv_t_succ : forall a1 a2 a4 p1,
  subst_rel a1 a2 (t_succ p1) a4 ->
  (exists (r1 : Stlc_t), Stlc_t_aeq a4 (t_succ r1) /\ subst_rel a1 a2 p1 r1).
Proof.
  intros a1 a2 a4 p1 H. remember (t_succ p1) as u eqn:E. revert p1 E.
  induction H; intros p1 E; try discriminate.
  all: first
    [ (* a derivation that ends in the rule for bound names *)
      subst;
      match goal with A : Stlc_t_aeq (t_succ _) _ |- _ => inversion A; subst; clear A end;
      specialize (IHsubst_rel _ eq_refl);
      repeat match goal with
             | D : False |- _ => destruct D
             | D : _ \/ _ |- _ => destruct D
             | D : exists _, _ |- _ => destruct D
             | D : _ /\ _ |- _ => destruct D
             end;
      subst;
      first [ idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end;
                      first [ eassumption | reflexivity
                            | solve [ repeat first [ eassumption | reflexivity | symmetry; eassumption
                                                   | etransitivity; [ eassumption | ] ] ]
                              | solve [ eapply subst_rel_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ]
                              | solve [ eapply fv_rel_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ] ] ] ]
    | (* a derivation that ends in a rule for this form *)
      inversion E; subst;
      first [ idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end; first [ eassumption | reflexivity ] ] ] ].
Qed.

Lemma subst_rel_inv_t_if : forall a1 a2 a4 p1 p2 p3,
  subst_rel a1 a2 (t_if p1 p2 p3) a4 ->
  (exists (r1 : Stlc_t) (r2 : Stlc_t) (r3 : Stlc_t), Stlc_t_aeq a4 (t_if r1 r2 r3) /\ subst_rel a1 a2 p1 r1 /\ subst_rel a1 a2 p2 r2 /\ subst_rel a1 a2 p3 r3).
Proof.
  intros a1 a2 a4 p1 p2 p3 H. remember (t_if p1 p2 p3) as u eqn:E. revert p1 p2 p3 E.
  induction H; intros p1 p2 p3 E; try discriminate.
  all: first
    [ (* a derivation that ends in the rule for bound names *)
      subst;
      match goal with A : Stlc_t_aeq (t_if _ _ _) _ |- _ => inversion A; subst; clear A end;
      specialize (IHsubst_rel _ _ _ eq_refl);
      repeat match goal with
             | D : False |- _ => destruct D
             | D : _ \/ _ |- _ => destruct D
             | D : exists _, _ |- _ => destruct D
             | D : _ /\ _ |- _ => destruct D
             end;
      subst;
      first [ idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end;
                      first [ eassumption | reflexivity
                            | solve [ repeat first [ eassumption | reflexivity | symmetry; eassumption
                                                   | etransitivity; [ eassumption | ] ] ]
                              | solve [ eapply subst_rel_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ]
                              | solve [ eapply fv_rel_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ] ] ] ]
    | (* a derivation that ends in a rule for this form *)
      inversion E; subst;
      first [ idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end; first [ eassumption | reflexivity ] ] ] ].
Qed.

Lemma subst_rel_inv_t_app : forall a1 a2 a4 p1 p2,
  subst_rel a1 a2 (t_app p1 p2) a4 ->
  (exists (r1 : Stlc_t) (r2 : Stlc_t), Stlc_t_aeq a4 (t_app r1 r2) /\ subst_rel a1 a2 p1 r1 /\ subst_rel a1 a2 p2 r2).
Proof.
  intros a1 a2 a4 p1 p2 H. remember (t_app p1 p2) as u eqn:E. revert p1 p2 E.
  induction H; intros p1 p2 E; try discriminate.
  all: first
    [ (* a derivation that ends in the rule for bound names *)
      subst;
      match goal with A : Stlc_t_aeq (t_app _ _) _ |- _ => inversion A; subst; clear A end;
      specialize (IHsubst_rel _ _ eq_refl);
      repeat match goal with
             | D : False |- _ => destruct D
             | D : _ \/ _ |- _ => destruct D
             | D : exists _, _ |- _ => destruct D
             | D : _ /\ _ |- _ => destruct D
             end;
      subst;
      first [ idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end;
                      first [ eassumption | reflexivity
                            | solve [ repeat first [ eassumption | reflexivity | symmetry; eassumption
                                                   | etransitivity; [ eassumption | ] ] ]
                              | solve [ eapply subst_rel_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ]
                              | solve [ eapply fv_rel_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ] ] ] ]
    | (* a derivation that ends in a rule for this form *)
      inversion E; subst;
      first [ idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end; first [ eassumption | reflexivity ] ] ] ].
Qed.

Lemma subst_rel_inv_t_dot : forall a1 a2 a4 p1 p2,
  subst_rel a1 a2 (t_dot p1 p2) a4 ->
  (exists (r1 : Stlc_t), Stlc_t_aeq a4 (t_dot r1 p2) /\ subst_rel a1 a2 p1 r1).
Proof.
  intros a1 a2 a4 p1 p2 H. remember (t_dot p1 p2) as u eqn:E. revert p1 p2 E.
  induction H; intros p1 p2 E; try discriminate.
  all: first
    [ (* a derivation that ends in the rule for bound names *)
      subst;
      match goal with A : Stlc_t_aeq (t_dot _ _) _ |- _ => inversion A; subst; clear A end;
      specialize (IHsubst_rel _ _ eq_refl);
      repeat match goal with
             | D : False |- _ => destruct D
             | D : _ \/ _ |- _ => destruct D
             | D : exists _, _ |- _ => destruct D
             | D : _ /\ _ |- _ => destruct D
             end;
      subst;
      first [ idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end;
                      first [ eassumption | reflexivity
                            | solve [ repeat first [ eassumption | reflexivity | symmetry; eassumption
                                                   | etransitivity; [ eassumption | ] ] ]
                              | solve [ eapply subst_rel_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ]
                              | solve [ eapply fv_rel_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ] ] ] ]
    | (* a derivation that ends in a rule for this form *)
      inversion E; subst;
      first [ idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end; first [ eassumption | reflexivity ] ] ] ].
Qed.

Lemma subst_rel_inv_t_up : forall a1 a2 a4 p1 p2,
  subst_rel a1 a2 (t_up p1 p2) a4 ->
  (exists (r1 : Stlc_t), Stlc_t_aeq a4 (t_up r1 p2) /\ subst_rel a1 a2 p1 r1).
Proof.
  intros a1 a2 a4 p1 p2 H. remember (t_up p1 p2) as u eqn:E. revert p1 p2 E.
  induction H; intros p1 p2 E; try discriminate.
  all: first
    [ (* a derivation that ends in the rule for bound names *)
      subst;
      match goal with A : Stlc_t_aeq (t_up _ _) _ |- _ => inversion A; subst; clear A end;
      specialize (IHsubst_rel _ _ eq_refl);
      repeat match goal with
             | D : False |- _ => destruct D
             | D : _ \/ _ |- _ => destruct D
             | D : exists _, _ |- _ => destruct D
             | D : _ /\ _ |- _ => destruct D
             end;
      subst;
      first [ idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end;
                      first [ eassumption | reflexivity
                            | solve [ repeat first [ eassumption | reflexivity | symmetry; eassumption
                                                   | etransitivity; [ eassumption | ] ] ]
                              | solve [ eapply subst_rel_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ]
                              | solve [ eapply fv_rel_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ] ] ] ]
    | (* a derivation that ends in a rule for this form *)
      inversion E; subst;
      first [ idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end; first [ eassumption | reflexivity ] ] ] ].
Qed.

Lemma subst_rel_inv_t_record : forall a1 a2 a4 fields0,
  subst_rel a1 a2 (t_record fields0) a4 ->
  (exists (l_2t_2s : list (Stlc_l * Stlc_t * Stlc_t)), fields0 = (map (fun e => ((fst (fst e)), (snd (fst e)))) l_2t_2s) /\ Stlc_t_aeq a4 (t_record (map (fun e => ((fst (fst e)), (snd e))) l_2t_2s)) /\ Forall (fun e => subst_rel a1 a2 (snd (fst e)) (snd e)) l_2t_2s).
Proof.
  intros a1 a2 a4 fields0 H. remember (t_record fields0) as u eqn:E. revert fields0 E.
  induction H; intros fields0 E; try discriminate.
  - inversion E; subst; idtac;
    solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end;
            first [ eassumption | reflexivity | exact I ] ].
  - (* a derivation that ends in the rule for bound names: it is about another
       list, and this one's is rebuilt from it *)
    subst.
    match goal with A : Stlc_t_aeq (t_record _) _ |- _ => inversion A; subst; clear A end.
    specialize (IHsubst_rel _ eq_refl).
    repeat match goal with
           | D : False |- _ => destruct D
           | D : _ \/ _ |- _ => destruct D
           | D : exists _, _ |- _ => destruct D
           | D : _ /\ _ |- _ => destruct D
           end;
    subst;
    first
      [ match goal with
        | HF2 : Forall2 _ ?lst (map _ ?gold) |- _ =>
            match goal with
            | HA : Forall ?Pold gold |- _ =>
                assert (L1 : forall k (e : Stlc_l * Stlc_t * Stlc_t), (fun e f => (fst e) = (fst f) /\ Stlc_t_aeq (snd e) (snd f)) k ((fun e => ((fst (fst e)), (snd (fst e)))) e) -> (fun e => ((fst (fst e)), (snd (fst e)))) ((fun k e => ((fst k), (snd k), (snd e))) k e) = k)
                  by (intros k e _; repeat match goal with x : (_ * _)%type |- _ => destruct x end; reflexivity);
                assert (L2 : forall k (e : Stlc_l * Stlc_t * Stlc_t), (fun e f => (fst e) = (fst f) /\ Stlc_t_aeq (snd e) (snd f)) k ((fun e => ((fst (fst e)), (snd (fst e)))) e) -> Pold e -> (fun e => subst_rel a1 a2 (snd (fst e)) (snd e)) ((fun k e => ((fst k), (snd k), (snd e))) k e))
                  by (intros k e HQ HP; repeat match goal with x : (_ * _)%type |- _ => destruct x end; simpl in *; repeat match goal with D : _ /\ _ |- _ => destruct D end; subst;
                      repeat match goal with |- _ /\ _ => split end;
                      first [ eassumption | exact I | solve [ eapply subst_rel_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ] | solve [ eapply fv_rel_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ] ]);
                destruct (redex_rebuild gold lst (fun e => ((fst (fst e)), (snd (fst e)))) (fun k e => ((fst k), (snd k), (snd e)))
                            (fun e f => (fst e) = (fst f) /\ Stlc_t_aeq (snd e) (snd f))
                            Pold (fun e => subst_rel a1 a2 (snd (fst e)) (snd e)) L1 L2 HF2 HA) as [gnew [El [HPg Hrel]]];
                assert (Hm1 : (map (fun e => ((fst (fst e)), (snd e))) gnew) = (map (fun e => ((fst (fst e)), (snd e))) gold))
                  by (clear - Hrel; induction Hrel as [| e1 e2 r1 r2 [k [HQ He]] _ IHr]; simpl;
                      [ reflexivity | subst; repeat match goal with x : (_ * _)%type |- _ => destruct x end; simpl in *; repeat match goal with D : _ /\ _ |- _ => destruct D end; subst; congruence ]);
                idtac;
                solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end;
                        first [ exact El | exact HPg | eassumption | reflexivity | exact I | congruence
                              | solve [ rewrite ?Hm1; repeat first [ eassumption | reflexivity | symmetry; eassumption | etransitivity; [ eassumption | ] ] ] ] ]
            end
        end
      ].
Qed.

Lemma subst_rel_swap : forall swA swB i1 i2 i3 i4,
  subst_rel i1 i2 i3 i4 ->
  subst_rel (Stlc_x_swap swA swB i1) (Stlc_t_swap swA swB i2) (Stlc_t_swap swA swB i3) (Stlc_t_swap swA swB i4).
Proof.
  intros swA swB i1 i2 i3 i4 Hrel0. induction Hrel0 using subst_rel_ind'.
  - repeat match goal with
           | Hx : fv_rel _ _ |- _ => apply (fv_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_without_rel _ _ _ |- _ => apply (fv_without_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_v _ |- _ => apply (is_v_swap swA swB) in Hx; revert Hx
           | Hx : is_nv _ |- _ => apply (is_nv_swap swA swB) in Hx; revert Hx
           end; intros;
    pose proof (subst_1 (Stlc_x_swap swA swB x) (Stlc_t_swap swA swB t_1)) as K0; redex_maps;
    apply K0; clear K0;
    first [ eassumption
          | rewrite ?Forall_map;
            match goal with
            | HF : Forall _ ?g |- Forall _ ?g =>
                solve [ eapply Forall_impl; [ | exact HF ]; intros e He; first [ exact He | apply (fv_rel_swap swA swB) in He; exact He | apply (fv_without_rel_swap swA swB) in He; exact He | apply (is_v_swap swA swB) in He; exact He | apply (is_nv_swap swA swB) in He; exact He ] ]
            end
          | intro Kx; apply Stlc_x_swap_inj in Kx; contradiction
          | intro Kx; apply Stlc_x_swap_in_swap in Kx; contradiction
          | match goal with Hx : In ?e ?l |- In _ (map ?F ?l) => exact (in_map F l e Hx) end ].
  - repeat match goal with
           | Hx : fv_rel _ _ |- _ => apply (fv_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_without_rel _ _ _ |- _ => apply (fv_without_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_v _ |- _ => apply (is_v_swap swA swB) in Hx; revert Hx
           | Hx : is_nv _ |- _ => apply (is_nv_swap swA swB) in Hx; revert Hx
           end; intros;
    pose proof (subst_2 (Stlc_x_swap swA swB x) (Stlc_t_swap swA swB t_1) (Stlc_x_swap swA swB x_2)) as K0; redex_maps;
    apply K0; clear K0;
    first [ eassumption
          | rewrite ?Forall_map;
            match goal with
            | HF : Forall _ ?g |- Forall _ ?g =>
                solve [ eapply Forall_impl; [ | exact HF ]; intros e He; first [ exact He | apply (fv_rel_swap swA swB) in He; exact He | apply (fv_without_rel_swap swA swB) in He; exact He | apply (is_v_swap swA swB) in He; exact He | apply (is_nv_swap swA swB) in He; exact He ] ]
            end
          | intro Kx; apply Stlc_x_swap_inj in Kx; contradiction
          | intro Kx; apply Stlc_x_swap_in_swap in Kx; contradiction
          | match goal with Hx : In ?e ?l |- In _ (map ?F ?l) => exact (in_map F l e Hx) end ].
  - repeat match goal with
           | Hx : fv_rel _ _ |- _ => apply (fv_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_without_rel _ _ _ |- _ => apply (fv_without_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_v _ |- _ => apply (is_v_swap swA swB) in Hx; revert Hx
           | Hx : is_nv _ |- _ => apply (is_nv_swap swA swB) in Hx; revert Hx
           end; intros;
    pose proof (subst_3 (Stlc_x_swap swA swB x) (Stlc_t_swap swA swB t_1)) as K0; redex_maps;
    apply K0; clear K0;
    first [ eassumption
          | rewrite ?Forall_map;
            match goal with
            | HF : Forall _ ?g |- Forall _ ?g =>
                solve [ eapply Forall_impl; [ | exact HF ]; intros e He; first [ exact He | apply (fv_rel_swap swA swB) in He; exact He | apply (fv_without_rel_swap swA swB) in He; exact He | apply (is_v_swap swA swB) in He; exact He | apply (is_nv_swap swA swB) in He; exact He ] ]
            end
          | intro Kx; apply Stlc_x_swap_inj in Kx; contradiction
          | intro Kx; apply Stlc_x_swap_in_swap in Kx; contradiction
          | match goal with Hx : In ?e ?l |- In _ (map ?F ?l) => exact (in_map F l e Hx) end ].
  - repeat match goal with
           | Hx : fv_rel _ _ |- _ => apply (fv_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_without_rel _ _ _ |- _ => apply (fv_without_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_v _ |- _ => apply (is_v_swap swA swB) in Hx; revert Hx
           | Hx : is_nv _ |- _ => apply (is_nv_swap swA swB) in Hx; revert Hx
           end; intros;
    pose proof (subst_4 (Stlc_x_swap swA swB x) (Stlc_t_swap swA swB t_1)) as K0; redex_maps;
    apply K0; clear K0;
    first [ eassumption
          | rewrite ?Forall_map;
            match goal with
            | HF : Forall _ ?g |- Forall _ ?g =>
                solve [ eapply Forall_impl; [ | exact HF ]; intros e He; first [ exact He | apply (fv_rel_swap swA swB) in He; exact He | apply (fv_without_rel_swap swA swB) in He; exact He | apply (is_v_swap swA swB) in He; exact He | apply (is_nv_swap swA swB) in He; exact He ] ]
            end
          | intro Kx; apply Stlc_x_swap_inj in Kx; contradiction
          | intro Kx; apply Stlc_x_swap_in_swap in Kx; contradiction
          | match goal with Hx : In ?e ?l |- In _ (map ?F ?l) => exact (in_map F l e Hx) end ].
  - repeat match goal with
           | Hx : fv_rel _ _ |- _ => apply (fv_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_without_rel _ _ _ |- _ => apply (fv_without_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_v _ |- _ => apply (is_v_swap swA swB) in Hx; revert Hx
           | Hx : is_nv _ |- _ => apply (is_nv_swap swA swB) in Hx; revert Hx
           end; intros;
    pose proof (subst_5 (Stlc_x_swap swA swB x) (Stlc_t_swap swA swB t_1)) as K0; redex_maps;
    apply K0; clear K0;
    first [ eassumption
          | rewrite ?Forall_map;
            match goal with
            | HF : Forall _ ?g |- Forall _ ?g =>
                solve [ eapply Forall_impl; [ | exact HF ]; intros e He; first [ exact He | apply (fv_rel_swap swA swB) in He; exact He | apply (fv_without_rel_swap swA swB) in He; exact He | apply (is_v_swap swA swB) in He; exact He | apply (is_nv_swap swA swB) in He; exact He ] ]
            end
          | intro Kx; apply Stlc_x_swap_inj in Kx; contradiction
          | intro Kx; apply Stlc_x_swap_in_swap in Kx; contradiction
          | match goal with Hx : In ?e ?l |- In _ (map ?F ?l) => exact (in_map F l e Hx) end ].
  - repeat match goal with
           | Hx : fv_rel _ _ |- _ => apply (fv_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_without_rel _ _ _ |- _ => apply (fv_without_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_v _ |- _ => apply (is_v_swap swA swB) in Hx; revert Hx
           | Hx : is_nv _ |- _ => apply (is_nv_swap swA swB) in Hx; revert Hx
           end; intros;
    pose proof (subst_6 (Stlc_x_swap swA swB x) (Stlc_t_swap swA swB t_1) (Stlc_t_swap swA swB t_2) (Stlc_t_swap swA swB r1)) as K0; redex_maps;
    apply K0; clear K0;
    first [ eassumption
          | rewrite ?Forall_map;
            match goal with
            | HF : Forall _ ?g |- Forall _ ?g =>
                solve [ eapply Forall_impl; [ | exact HF ]; intros e He; first [ exact He | apply (fv_rel_swap swA swB) in He; exact He | apply (fv_without_rel_swap swA swB) in He; exact He | apply (is_v_swap swA swB) in He; exact He | apply (is_nv_swap swA swB) in He; exact He ] ]
            end
          | intro Kx; apply Stlc_x_swap_inj in Kx; contradiction
          | intro Kx; apply Stlc_x_swap_in_swap in Kx; contradiction
          | match goal with Hx : In ?e ?l |- In _ (map ?F ?l) => exact (in_map F l e Hx) end ].
  - repeat match goal with
           | Hx : fv_rel _ _ |- _ => apply (fv_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_without_rel _ _ _ |- _ => apply (fv_without_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_v _ |- _ => apply (is_v_swap swA swB) in Hx; revert Hx
           | Hx : is_nv _ |- _ => apply (is_nv_swap swA swB) in Hx; revert Hx
           end; intros;
    pose proof (subst_7 (Stlc_x_swap swA swB x) (Stlc_t_swap swA swB t_1) (Stlc_t_swap swA swB t_2) (Stlc_t_swap swA swB t_3) (Stlc_t_swap swA swB t_4) (Stlc_t_swap swA swB r1) (Stlc_t_swap swA swB r2) (Stlc_t_swap swA swB r3)) as K0; redex_maps;
    apply K0; clear K0;
    first [ eassumption
          | rewrite ?Forall_map;
            match goal with
            | HF : Forall _ ?g |- Forall _ ?g =>
                solve [ eapply Forall_impl; [ | exact HF ]; intros e He; first [ exact He | apply (fv_rel_swap swA swB) in He; exact He | apply (fv_without_rel_swap swA swB) in He; exact He | apply (is_v_swap swA swB) in He; exact He | apply (is_nv_swap swA swB) in He; exact He ] ]
            end
          | intro Kx; apply Stlc_x_swap_inj in Kx; contradiction
          | intro Kx; apply Stlc_x_swap_in_swap in Kx; contradiction
          | match goal with Hx : In ?e ?l |- In _ (map ?F ?l) => exact (in_map F l e Hx) end ].
  - repeat match goal with
           | Hx : fv_rel _ _ |- _ => apply (fv_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_without_rel _ _ _ |- _ => apply (fv_without_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_v _ |- _ => apply (is_v_swap swA swB) in Hx; revert Hx
           | Hx : is_nv _ |- _ => apply (is_nv_swap swA swB) in Hx; revert Hx
           end; intros;
    pose proof (subst_8 (Stlc_x_swap swA swB x) (Stlc_t_swap swA swB t_1) (Stlc_t_swap swA swB t_2) (Stlc_t_swap swA swB t_3) (Stlc_t_swap swA swB r1) (Stlc_t_swap swA swB r2)) as K0; redex_maps;
    apply K0; clear K0;
    first [ eassumption
          | rewrite ?Forall_map;
            match goal with
            | HF : Forall _ ?g |- Forall _ ?g =>
                solve [ eapply Forall_impl; [ | exact HF ]; intros e He; first [ exact He | apply (fv_rel_swap swA swB) in He; exact He | apply (fv_without_rel_swap swA swB) in He; exact He | apply (is_v_swap swA swB) in He; exact He | apply (is_nv_swap swA swB) in He; exact He ] ]
            end
          | intro Kx; apply Stlc_x_swap_inj in Kx; contradiction
          | intro Kx; apply Stlc_x_swap_in_swap in Kx; contradiction
          | match goal with Hx : In ?e ?l |- In _ (map ?F ?l) => exact (in_map F l e Hx) end ].
  - repeat match goal with
           | Hx : fv_rel _ _ |- _ => apply (fv_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_without_rel _ _ _ |- _ => apply (fv_without_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_v _ |- _ => apply (is_v_swap swA swB) in Hx; revert Hx
           | Hx : is_nv _ |- _ => apply (is_nv_swap swA swB) in Hx; revert Hx
           end; intros;
    pose proof (subst_9 (Stlc_x_swap swA swB x) (Stlc_t_swap swA swB t_1) (Stlc_x_swap swA swB x_2) T_2 (Stlc_t_swap swA swB t_2) (Stlc_t_swap swA swB r1) (map (Stlc_x_swap swA swB) r2)) as K0; redex_maps;
    apply K0; clear K0;
    first [ eassumption
          | rewrite ?Forall_map;
            match goal with
            | HF : Forall _ ?g |- Forall _ ?g =>
                solve [ eapply Forall_impl; [ | exact HF ]; intros e He; first [ exact He | apply (fv_rel_swap swA swB) in He; exact He | apply (fv_without_rel_swap swA swB) in He; exact He | apply (is_v_swap swA swB) in He; exact He | apply (is_nv_swap swA swB) in He; exact He ] ]
            end
          | intro Kx; apply Stlc_x_swap_inj in Kx; contradiction
          | intro Kx; apply Stlc_x_swap_in_swap in Kx; contradiction
          | match goal with Hx : In ?e ?l |- In _ (map ?F ?l) => exact (in_map F l e Hx) end ].
  - repeat match goal with
           | Hx : fv_rel _ _ |- _ => apply (fv_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_without_rel _ _ _ |- _ => apply (fv_without_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_v _ |- _ => apply (is_v_swap swA swB) in Hx; revert Hx
           | Hx : is_nv _ |- _ => apply (is_nv_swap swA swB) in Hx; revert Hx
           end; intros;
    pose proof (subst_10 (map (fun e => ((fst (fst e)), (Stlc_t_swap swA swB (snd (fst e))), (Stlc_t_swap swA swB (snd e)))) l_2t_2s) (Stlc_x_swap swA swB x) (Stlc_t_swap swA swB t_1)) as K0; redex_maps;
    apply K0; clear K0;
    first [ eassumption
          | rewrite ?Forall_map;
            match goal with
            | HF : Forall _ ?g |- Forall _ ?g =>
                solve [ eapply Forall_impl; [ | exact HF ]; intros e He; first [ exact He | apply (fv_rel_swap swA swB) in He; exact He | apply (fv_without_rel_swap swA swB) in He; exact He | apply (is_v_swap swA swB) in He; exact He | apply (is_nv_swap swA swB) in He; exact He ] ]
            end
          | intro Kx; apply Stlc_x_swap_inj in Kx; contradiction
          | intro Kx; apply Stlc_x_swap_in_swap in Kx; contradiction
          | match goal with Hx : In ?e ?l |- In _ (map ?F ?l) => exact (in_map F l e Hx) end ].
  - repeat match goal with
           | Hx : fv_rel _ _ |- _ => apply (fv_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_without_rel _ _ _ |- _ => apply (fv_without_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_v _ |- _ => apply (is_v_swap swA swB) in Hx; revert Hx
           | Hx : is_nv _ |- _ => apply (is_nv_swap swA swB) in Hx; revert Hx
           end; intros;
    pose proof (subst_11 (Stlc_x_swap swA swB x) (Stlc_t_swap swA swB t_1) (Stlc_t_swap swA swB t_2) l_2 (Stlc_t_swap swA swB r1)) as K0; redex_maps;
    apply K0; clear K0;
    first [ eassumption
          | rewrite ?Forall_map;
            match goal with
            | HF : Forall _ ?g |- Forall _ ?g =>
                solve [ eapply Forall_impl; [ | exact HF ]; intros e He; first [ exact He | apply (fv_rel_swap swA swB) in He; exact He | apply (fv_without_rel_swap swA swB) in He; exact He | apply (is_v_swap swA swB) in He; exact He | apply (is_nv_swap swA swB) in He; exact He ] ]
            end
          | intro Kx; apply Stlc_x_swap_inj in Kx; contradiction
          | intro Kx; apply Stlc_x_swap_in_swap in Kx; contradiction
          | match goal with Hx : In ?e ?l |- In _ (map ?F ?l) => exact (in_map F l e Hx) end ].
  - repeat match goal with
           | Hx : fv_rel _ _ |- _ => apply (fv_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_without_rel _ _ _ |- _ => apply (fv_without_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_v _ |- _ => apply (is_v_swap swA swB) in Hx; revert Hx
           | Hx : is_nv _ |- _ => apply (is_nv_swap swA swB) in Hx; revert Hx
           end; intros;
    pose proof (subst_12 (Stlc_x_swap swA swB x) (Stlc_t_swap swA swB t_1) (Stlc_t_swap swA swB t_2) T_2 (Stlc_t_swap swA swB r1)) as K0; redex_maps;
    apply K0; clear K0;
    first [ eassumption
          | rewrite ?Forall_map;
            match goal with
            | HF : Forall _ ?g |- Forall _ ?g =>
                solve [ eapply Forall_impl; [ | exact HF ]; intros e He; first [ exact He | apply (fv_rel_swap swA swB) in He; exact He | apply (fv_without_rel_swap swA swB) in He; exact He | apply (is_v_swap swA swB) in He; exact He | apply (is_nv_swap swA swB) in He; exact He ] ]
            end
          | intro Kx; apply Stlc_x_swap_inj in Kx; contradiction
          | intro Kx; apply Stlc_x_swap_in_swap in Kx; contradiction
          | match goal with Hx : In ?e ?l |- In _ (map ?F ?l) => exact (in_map F l e Hx) end ].
  - eapply subst_rel_alpha; [ first [ apply Stlc_t_aeq_swap ]; eassumption .. | eassumption ].
Qed.

Inductive extend_rel : Stlc_Γ -> Stlc_x -> Stlc_T -> Stlc_Γ -> Prop :=
  | extend_1 : forall (x_1T_1s : list (Stlc_x * Stlc_T)) (x : Stlc_x) (T : Stlc_T),
      extend_rel x_1T_1s x T ((x, T) :: x_1T_1s)
.

Lemma extend_rel_swap : forall swA swB i1 i2 i3 i4,
  extend_rel i1 i2 i3 i4 ->
  extend_rel (map (fun e => ((Stlc_x_swap swA swB (fst e)), (snd e))) i1) (Stlc_x_swap swA swB i2) i3 (map (fun e => ((Stlc_x_swap swA swB (fst e)), (snd e))) i4).
Proof.
  intros swA swB i1 i2 i3 i4 Hrel0. induction Hrel0.
  - repeat match goal with
           | Hx : subst_rel _ _ _ _ |- _ => apply (subst_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_rel _ _ |- _ => apply (fv_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_without_rel _ _ _ |- _ => apply (fv_without_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_v _ |- _ => apply (is_v_swap swA swB) in Hx; revert Hx
           | Hx : is_nv _ |- _ => apply (is_nv_swap swA swB) in Hx; revert Hx
           end; intros;
    pose proof (extend_1 (map (fun e => ((Stlc_x_swap swA swB (fst e)), (snd e))) x_1T_1s) (Stlc_x_swap swA swB x) T) as K0; redex_maps;
    apply K0; clear K0;
    first [ eassumption
          | rewrite ?Forall_map;
            match goal with
            | HF : Forall _ ?g |- Forall _ ?g =>
                solve [ eapply Forall_impl; [ | exact HF ]; intros e He; first [ exact He | apply (subst_rel_swap swA swB) in He; exact He | apply (fv_rel_swap swA swB) in He; exact He | apply (fv_without_rel_swap swA swB) in He; exact He | apply (is_v_swap swA swB) in He; exact He | apply (is_nv_swap swA swB) in He; exact He ] ]
            end
          | intro Kx; apply Stlc_x_swap_inj in Kx; contradiction
          | intro Kx; apply Stlc_x_swap_in_swap in Kx; contradiction
          | match goal with Hx : In ?e ?l |- In _ (map ?F ?l) => exact (in_map F l e Hx) end ].
Qed.

Inductive dom_rel : Stlc_Γ -> Stlc_xs -> Prop :=
  | dom_1 : forall (xTs : list (Stlc_x * Stlc_T)),
      dom_rel xTs (map fst xTs)
.

Lemma dom_rel_swap : forall swA swB i1 i2,
  dom_rel i1 i2 ->
  dom_rel (map (fun e => ((Stlc_x_swap swA swB (fst e)), (snd e))) i1) (map (Stlc_x_swap swA swB) i2).
Proof.
  intros swA swB i1 i2 Hrel0. induction Hrel0.
  - repeat match goal with
           | Hx : subst_rel _ _ _ _ |- _ => apply (subst_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_rel _ _ |- _ => apply (fv_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_without_rel _ _ _ |- _ => apply (fv_without_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_v _ |- _ => apply (is_v_swap swA swB) in Hx; revert Hx
           | Hx : is_nv _ |- _ => apply (is_nv_swap swA swB) in Hx; revert Hx
           | Hx : extend_rel _ _ _ _ |- _ => apply (extend_rel_swap swA swB) in Hx; revert Hx
           end; intros;
    pose proof (dom_1 (map (fun e => ((Stlc_x_swap swA swB (fst e)), (snd e))) xTs)) as K0; redex_maps;
    apply K0; clear K0;
    first [ eassumption
          | rewrite ?Forall_map;
            match goal with
            | HF : Forall _ ?g |- Forall _ ?g =>
                solve [ eapply Forall_impl; [ | exact HF ]; intros e He; first [ exact He | apply (subst_rel_swap swA swB) in He; exact He | apply (fv_rel_swap swA swB) in He; exact He | apply (fv_without_rel_swap swA swB) in He; exact He | apply (is_v_swap swA swB) in He; exact He | apply (is_nv_swap swA swB) in He; exact He | apply (extend_rel_swap swA swB) in He; exact He ] ]
            end
          | intro Kx; apply Stlc_x_swap_inj in Kx; contradiction
          | intro Kx; apply Stlc_x_swap_in_swap in Kx; contradiction
          | match goal with Hx : In ?e ?l |- In _ (map ?F ?l) => exact (in_map F l e Hx) end ].
Qed.

Inductive lookup : Stlc_T -> Stlc_l -> Stlc_T -> Prop :=
  | L_Here : forall (l_1T_1s : list (Stlc_l * Stlc_T)) (l : Stlc_l) (T : Stlc_T),
      lookup (T_Fields ((l, T) :: l_1T_1s)) l T
  | L_There : forall (l_2T_2s : list (Stlc_l * Stlc_T)) (l_1 : Stlc_l) (T_1 : Stlc_T) (l : Stlc_l) (T : Stlc_T),
      l_1 <> l ->
      lookup (T_Fields l_2T_2s) l T ->
      lookup (T_Fields ((l_1, T_1) :: l_2T_2s)) l T
.

Inductive sub : Stlc_T -> Stlc_T -> Prop :=
  | S_Bool : sub T_Bool T_Bool
  | S_Nat : sub T_Nat T_Nat
  | S_Top : forall (T : Stlc_T),
      sub T T_Top
  | S_Arrow : forall (T_11 T_12 T_21 T_22 : Stlc_T),
      sub T_21 T_11 ->
      sub T_12 T_22 ->
      sub (T_arrow T_11 T_12) (T_arrow T_21 T_22)
  | S_Rcd : forall (lTT_1s : list (Stlc_l * Stlc_T * Stlc_T)) (R : Stlc_T),
      is_R R ->
      Forall (fun e => lookup R (fst (fst e)) (snd e)) lTT_1s ->
      Forall (fun e => sub (snd e) (snd (fst e))) lTT_1s ->
      sub R (T_Fields (map (fun e => ((fst (fst e)), (snd (fst e)))) lTT_1s))
.

Lemma sub_ind' : forall (P : Stlc_T -> Stlc_T -> Prop),
  (P T_Bool T_Bool) ->
  (P T_Nat T_Nat) ->
  (forall (T : Stlc_T), P T T_Top) ->
  (forall (T_11 T_12 T_21 T_22 : Stlc_T), sub T_21 T_11 -> P T_21 T_11 -> sub T_12 T_22 -> P T_12 T_22 -> P (T_arrow T_11 T_12) (T_arrow T_21 T_22)) ->
  (forall (lTT_1s : list (Stlc_l * Stlc_T * Stlc_T)) (R : Stlc_T), is_R R -> Forall (fun e => lookup R (fst (fst e)) (snd e)) lTT_1s -> Forall (fun e => sub (snd e) (snd (fst e))) lTT_1s -> Forall (fun e => P (snd e) (snd (fst e))) lTT_1s -> P R (T_Fields (map (fun e => ((fst (fst e)), (snd (fst e)))) lTT_1s))) ->
  forall i1 i2, sub i1 i2 -> P i1 i2.
Proof.
  intros P H1 H2 H3 H4 H5. fix IH 3. intros i1 i2 H. destruct H.
  all: [> eapply H1; first [ eassumption | match goal with HF : Forall _ ?l |- Forall _ ?l => repeat match goal with HO : Forall _ l |- _ => assert_fails (constr_eq HO HF); clear HO end; induction HF; constructor; [ apply IH; assumption | assumption ] end | apply IH; assumption ]
        | eapply H2; first [ eassumption | match goal with HF : Forall _ ?l |- Forall _ ?l => repeat match goal with HO : Forall _ l |- _ => assert_fails (constr_eq HO HF); clear HO end; induction HF; constructor; [ apply IH; assumption | assumption ] end | apply IH; assumption ]
        | eapply H3; first [ eassumption | match goal with HF : Forall _ ?l |- Forall _ ?l => repeat match goal with HO : Forall _ l |- _ => assert_fails (constr_eq HO HF); clear HO end; induction HF; constructor; [ apply IH; assumption | assumption ] end | apply IH; assumption ]
        | eapply H4; first [ eassumption | match goal with HF : Forall _ ?l |- Forall _ ?l => repeat match goal with HO : Forall _ l |- _ => assert_fails (constr_eq HO HF); clear HO end; induction HF; constructor; [ apply IH; assumption | assumption ] end | apply IH; assumption ]
        | eapply H5; first [ eassumption | match goal with HF : Forall _ ?l |- Forall _ ?l => repeat match goal with HO : Forall _ l |- _ => assert_fails (constr_eq HO HF); clear HO end; induction HF; constructor; [ apply IH; assumption | assumption ] end | apply IH; assumption ] ].
Qed.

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
      subst_rel x (t_up v_2 T) t_12 r1 ->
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
  | E_ProjRcd : forall (l_2v_2s l_1v_1s : list (Stlc_l * Stlc_t)) (l : Stlc_l) (v : Stlc_t),
      Forall (fun e => is_v (snd e)) l_2v_2s ->
      Forall (fun e => is_v (snd e)) l_1v_1s ->
      is_v v ->
      ~ In l (map fst l_1v_1s) ->
      evaluates (t_dot (t_record (l_1v_1s ++ ((l, v) :: l_2v_2s))) l) v
  | E_Proj : forall (t_1 : Stlc_t) (l : Stlc_l) (t_1' : Stlc_t),
      evaluates t_1 t_1' ->
      evaluates (t_dot t_1 l) (t_dot t_1' l)
  | E_Rcd : forall (l_1v_1s l_2t_2s : list (Stlc_l * Stlc_t)) (l : Stlc_l) (t t_' : Stlc_t),
      Forall (fun e => is_v (snd e)) l_1v_1s ->
      evaluates t t_' ->
      evaluates (t_record (l_1v_1s ++ ((l, t) :: l_2t_2s))) (t_record (l_1v_1s ++ ((l, t_') :: l_2t_2s)))
  | E_Up : forall (t : Stlc_t) (T : Stlc_T) (t_' : Stlc_t),
      evaluates t t_' ->
      evaluates (t_up t T) (t_up t_' T)
  | E_UpBool : forall (v : Stlc_t),
      is_v v ->
      evaluates (t_up v T_Bool) v
  | E_UpNat : forall (v : Stlc_t),
      is_v v ->
      evaluates (t_up v T_Nat) v
  | E_AppUp : forall (v_1 : Stlc_t) (T_1 T_2 : Stlc_T) (v_2 : Stlc_t),
      is_v v_1 ->
      is_v v_2 ->
      evaluates (t_app (t_up v_1 (T_arrow T_1 T_2)) v_2) (t_up (t_app v_1 (t_up v_2 T_1)) T_2)
  | E_ProjUp : forall (l_1T_1s : list (Stlc_l * Stlc_T)) (v : Stlc_t) (l : Stlc_l) (T : Stlc_T),
      is_v v ->
      lookup (T_Fields l_1T_1s) l T ->
      evaluates (t_dot (t_up v (T_Fields l_1T_1s)) l) (t_up (t_dot v l) T)
  | evaluates_alpha : forall (a1 a1' : Stlc_t) (a2 a2' : Stlc_t),
      Stlc_t_aeq a1 a1' ->
      Stlc_t_aeq a2 a2' ->
      evaluates a1' a2' ->
      evaluates a1 a2
.

Lemma evaluates_inv_t_lam : forall a2 p1 p2 p3,
  evaluates (t_lam p1 p2 p3) a2 ->
  False.
Proof.
  intros a2 p1 p2 p3 H. remember (t_lam p1 p2 p3) as u eqn:E. revert p1 p2 p3 E.
  induction H; intros p1 p2 p3 E; try discriminate.
  all: first
    [ (* a derivation that ends in the rule for bound names *)
      subst;
      match goal with
      | A : Stlc_t_aeq (t_lam _ _ _) _ |- _ =>
          let A0 := fresh "A0" in
          pose proof A as A0; inversion A; subst;
          specialize (IHevaluates _ _ _ eq_refl);
          repeat match goal with
                 | D : False |- _ => destruct D
                 | D : _ \/ _ |- _ => destruct D
                 | D : exists _, _ |- _ => destruct D
                 | D : _ /\ _ |- _ => destruct D
                 end;
          first [ fail ]
      end
    | (* a derivation that ends in a rule for this form *)
      inversion E; subst;
      first [ fail ] ].
Qed.

Lemma evaluates_inv_t_x : forall a2 p1,
  evaluates (t_x p1) a2 ->
  False.
Proof.
  intros a2 p1 H. remember (t_x p1) as u eqn:E. revert p1 E.
  induction H; intros p1 E; try discriminate.
  all: first
    [ (* a derivation that ends in the rule for bound names *)
      subst;
      match goal with A : Stlc_t_aeq (t_x _) _ |- _ => inversion A; subst; clear A end;
      specialize (IHevaluates _ eq_refl);
      repeat match goal with
             | D : False |- _ => destruct D
             | D : _ \/ _ |- _ => destruct D
             | D : exists _, _ |- _ => destruct D
             | D : _ /\ _ |- _ => destruct D
             end;
      subst;
      first [ fail ]
    | (* a derivation that ends in a rule for this form *)
      inversion E; subst;
      first [ fail ] ].
Qed.

Lemma evaluates_inv_t_true : forall a2,
  evaluates t_true a2 ->
  False.
Proof.
  intros a2 H. remember t_true as u eqn:E. revert E.
  induction H; intros E; try discriminate.
  all: first
    [ (* a derivation that ends in the rule for bound names *)
      subst;
      match goal with A : Stlc_t_aeq t_true _ |- _ => inversion A; subst; clear A end;
      specialize (IHevaluates eq_refl);
      repeat match goal with
             | D : False |- _ => destruct D
             | D : _ \/ _ |- _ => destruct D
             | D : exists _, _ |- _ => destruct D
             | D : _ /\ _ |- _ => destruct D
             end;
      subst;
      first [ fail ]
    | (* a derivation that ends in a rule for this form *)
      inversion E; subst;
      first [ fail ] ].
Qed.

Lemma evaluates_inv_t_false : forall a2,
  evaluates t_false a2 ->
  False.
Proof.
  intros a2 H. remember t_false as u eqn:E. revert E.
  induction H; intros E; try discriminate.
  all: first
    [ (* a derivation that ends in the rule for bound names *)
      subst;
      match goal with A : Stlc_t_aeq t_false _ |- _ => inversion A; subst; clear A end;
      specialize (IHevaluates eq_refl);
      repeat match goal with
             | D : False |- _ => destruct D
             | D : _ \/ _ |- _ => destruct D
             | D : exists _, _ |- _ => destruct D
             | D : _ /\ _ |- _ => destruct D
             end;
      subst;
      first [ fail ]
    | (* a derivation that ends in a rule for this form *)
      inversion E; subst;
      first [ fail ] ].
Qed.

Lemma evaluates_inv_t_zero : forall a2,
  evaluates t_zero a2 ->
  False.
Proof.
  intros a2 H. remember t_zero as u eqn:E. revert E.
  induction H; intros E; try discriminate.
  all: first
    [ (* a derivation that ends in the rule for bound names *)
      subst;
      match goal with A : Stlc_t_aeq t_zero _ |- _ => inversion A; subst; clear A end;
      specialize (IHevaluates eq_refl);
      repeat match goal with
             | D : False |- _ => destruct D
             | D : _ \/ _ |- _ => destruct D
             | D : exists _, _ |- _ => destruct D
             | D : _ /\ _ |- _ => destruct D
             end;
      subst;
      first [ fail ]
    | (* a derivation that ends in a rule for this form *)
      inversion E; subst;
      first [ fail ] ].
Qed.

Lemma evaluates_inv_t_succ : forall a2 p1,
  evaluates (t_succ p1) a2 ->
  (exists (t_1' : Stlc_t), Stlc_t_aeq a2 (t_succ t_1') /\ evaluates p1 t_1').
Proof.
  intros a2 p1 H. remember (t_succ p1) as u eqn:E. revert p1 E.
  induction H; intros p1 E; try discriminate.
  all: first
    [ (* a derivation that ends in the rule for bound names *)
      subst;
      match goal with A : Stlc_t_aeq (t_succ _) _ |- _ => inversion A; subst; clear A end;
      specialize (IHevaluates _ eq_refl);
      repeat match goal with
             | D : False |- _ => destruct D
             | D : _ \/ _ |- _ => destruct D
             | D : exists _, _ |- _ => destruct D
             | D : _ /\ _ |- _ => destruct D
             end;
      subst;
      first [ idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end;
                      first [ eassumption | reflexivity
                            | solve [ repeat first [ eassumption | reflexivity | symmetry; eassumption
                                                   | etransitivity; [ eassumption | ] ] ]
                              | solve [ eapply subst_rel_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ]
                              | solve [ eapply fv_rel_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ]
                              | solve [ eapply evaluates_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ] ] ] ]
    | (* a derivation that ends in a rule for this form *)
      inversion E; subst;
      first [ idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end; first [ eassumption | reflexivity ] ] ] ].
Qed.

Lemma evaluates_inv_t_if : forall a2 p1 p2 p3,
  evaluates (t_if p1 p2 p3) a2 ->
  (exists (t_2 : Stlc_t) (t_3 : Stlc_t), Stlc_t_aeq (t_if p1 p2 p3) (t_if t_true t_2 t_3) /\ Stlc_t_aeq a2 t_2)
  \/ (exists (t_2 : Stlc_t) (t_3 : Stlc_t), Stlc_t_aeq (t_if p1 p2 p3) (t_if t_false t_2 t_3) /\ Stlc_t_aeq a2 t_3)
  \/ (exists (t_1 : Stlc_t) (t_2 : Stlc_t) (t_3 : Stlc_t) (t_1' : Stlc_t), Stlc_t_aeq (t_if p1 p2 p3) (t_if t_1 t_2 t_3) /\ Stlc_t_aeq a2 (t_if t_1' t_2 t_3) /\ evaluates t_1 t_1').
Proof.
  intros a2 p1 p2 p3 H. remember (t_if p1 p2 p3) as u eqn:E. revert p1 p2 p3 E.
  induction H; intros p1 p2 p3 E; try discriminate.
  all: first
    [ (* a derivation that ends in the rule for bound names *)
      subst;
      match goal with
      | A : Stlc_t_aeq (t_if _ _ _) _ |- _ =>
          let A0 := fresh "A0" in
          pose proof A as A0; inversion A; subst;
          specialize (IHevaluates _ _ _ eq_refl);
          repeat match goal with
                 | D : False |- _ => destruct D
                 | D : _ \/ _ |- _ => destruct D
                 | D : exists _, _ |- _ => destruct D
                 | D : _ /\ _ |- _ => destruct D
                 end;
          first [ left; idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end;
                    first [ solve [ etransitivity; [ exact A0 | eassumption ] ]
                          | solve [ etransitivity; [ eassumption | eassumption ] ]
                          | eassumption | reflexivity ] ]
                | right; left; idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end;
                    first [ solve [ etransitivity; [ exact A0 | eassumption ] ]
                          | solve [ etransitivity; [ eassumption | eassumption ] ]
                          | eassumption | reflexivity ] ]
                | right; right; idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end;
                    first [ solve [ etransitivity; [ exact A0 | eassumption ] ]
                          | solve [ etransitivity; [ eassumption | eassumption ] ]
                          | eassumption | reflexivity ] ] ]
      end
    | (* a derivation that ends in a rule for this form *)
      inversion E; subst;
      first [ left; idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end; first [ eassumption | reflexivity ] ]
            | right; left; idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end; first [ eassumption | reflexivity ] ]
            | right; right; idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end; first [ eassumption | reflexivity ] ] ] ].
Qed.

Lemma evaluates_inv_t_app : forall a2 p1 p2,
  evaluates (t_app p1 p2) a2 ->
  (exists (t_1 : Stlc_t) (t_2 : Stlc_t) (t_1' : Stlc_t), Stlc_t_aeq (t_app p1 p2) (t_app t_1 t_2) /\ Stlc_t_aeq a2 (t_app t_1' t_2) /\ evaluates t_1 t_1')
  \/ (exists (v_1 : Stlc_t) (t_2 : Stlc_t) (t_2' : Stlc_t), Stlc_t_aeq (t_app p1 p2) (t_app v_1 t_2) /\ Stlc_t_aeq a2 (t_app v_1 t_2') /\ is_v v_1 /\ evaluates t_2 t_2')
  \/ (exists (x : Stlc_x) (T : Stlc_T) (t_12 : Stlc_t) (v_2 : Stlc_t) (r1 : Stlc_t), Stlc_t_aeq (t_app p1 p2) (t_app (t_lam x T t_12) v_2) /\ Stlc_t_aeq a2 r1 /\ is_v v_2 /\ subst_rel x (t_up v_2 T) t_12 r1)
  \/ (exists (v_1 : Stlc_t) (T_1 : Stlc_T) (T_2 : Stlc_T) (v_2 : Stlc_t), Stlc_t_aeq (t_app p1 p2) (t_app (t_up v_1 (T_arrow T_1 T_2)) v_2) /\ Stlc_t_aeq a2 (t_up (t_app v_1 (t_up v_2 T_1)) T_2) /\ is_v v_1 /\ is_v v_2).
Proof.
  intros a2 p1 p2 H. remember (t_app p1 p2) as u eqn:E. revert p1 p2 E.
  induction H; intros p1 p2 E; try discriminate.
  all: first
    [ (* a derivation that ends in the rule for bound names *)
      subst;
      match goal with
      | A : Stlc_t_aeq (t_app _ _) _ |- _ =>
          let A0 := fresh "A0" in
          pose proof A as A0; inversion A; subst;
          specialize (IHevaluates _ _ eq_refl);
          repeat match goal with
                 | D : False |- _ => destruct D
                 | D : _ \/ _ |- _ => destruct D
                 | D : exists _, _ |- _ => destruct D
                 | D : _ /\ _ |- _ => destruct D
                 end;
          first [ left; idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end;
                    first [ solve [ etransitivity; [ exact A0 | eassumption ] ]
                          | solve [ etransitivity; [ eassumption | eassumption ] ]
                          | eassumption | reflexivity ] ]
                | right; left; idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end;
                    first [ solve [ etransitivity; [ exact A0 | eassumption ] ]
                          | solve [ etransitivity; [ eassumption | eassumption ] ]
                          | eassumption | reflexivity ] ]
                | right; right; left; idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end;
                    first [ solve [ etransitivity; [ exact A0 | eassumption ] ]
                          | solve [ etransitivity; [ eassumption | eassumption ] ]
                          | eassumption | reflexivity ] ]
                | right; right; right; idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end;
                    first [ solve [ etransitivity; [ exact A0 | eassumption ] ]
                          | solve [ etransitivity; [ eassumption | eassumption ] ]
                          | eassumption | reflexivity ] ] ]
      end
    | (* a derivation that ends in a rule for this form *)
      inversion E; subst;
      first [ left; idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end; first [ eassumption | reflexivity ] ]
            | right; left; idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end; first [ eassumption | reflexivity ] ]
            | right; right; left; idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end; first [ eassumption | reflexivity ] ]
            | right; right; right; idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end; first [ eassumption | reflexivity ] ] ] ].
Qed.

Lemma evaluates_inv_t_dot : forall a2 p1 p2,
  evaluates (t_dot p1 p2) a2 ->
  (exists (l_2v_2s : list (Stlc_l * Stlc_t)) (l_1v_1s : list (Stlc_l * Stlc_t)) (l : Stlc_l) (v : Stlc_t), Stlc_t_aeq (t_dot p1 p2) (t_dot (t_record (l_1v_1s ++ ((l, v) :: l_2v_2s))) l) /\ Stlc_t_aeq a2 v /\ Forall (fun e => is_v (snd e)) l_2v_2s /\ Forall (fun e => is_v (snd e)) l_1v_1s /\ is_v v /\ ~ In l (map fst l_1v_1s))
  \/ (exists (t_1 : Stlc_t) (l : Stlc_l) (t_1' : Stlc_t), Stlc_t_aeq (t_dot p1 p2) (t_dot t_1 l) /\ Stlc_t_aeq a2 (t_dot t_1' l) /\ evaluates t_1 t_1')
  \/ (exists (l_1T_1s : list (Stlc_l * Stlc_T)) (v : Stlc_t) (l : Stlc_l) (T : Stlc_T), Stlc_t_aeq (t_dot p1 p2) (t_dot (t_up v (T_Fields l_1T_1s)) l) /\ Stlc_t_aeq a2 (t_up (t_dot v l) T) /\ is_v v /\ lookup (T_Fields l_1T_1s) l T).
Proof.
  intros a2 p1 p2 H. remember (t_dot p1 p2) as u eqn:E. revert p1 p2 E.
  induction H; intros p1 p2 E; try discriminate.
  all: first
    [ (* a derivation that ends in the rule for bound names *)
      subst;
      match goal with
      | A : Stlc_t_aeq (t_dot _ _) _ |- _ =>
          let A0 := fresh "A0" in
          pose proof A as A0; inversion A; subst;
          specialize (IHevaluates _ _ eq_refl);
          repeat match goal with
                 | D : False |- _ => destruct D
                 | D : _ \/ _ |- _ => destruct D
                 | D : exists _, _ |- _ => destruct D
                 | D : _ /\ _ |- _ => destruct D
                 end;
          first [ left; idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end;
                    first [ solve [ etransitivity; [ exact A0 | eassumption ] ]
                          | solve [ etransitivity; [ eassumption | eassumption ] ]
                          | eassumption | reflexivity ] ]
                | right; left; idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end;
                    first [ solve [ etransitivity; [ exact A0 | eassumption ] ]
                          | solve [ etransitivity; [ eassumption | eassumption ] ]
                          | eassumption | reflexivity ] ]
                | right; right; idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end;
                    first [ solve [ etransitivity; [ exact A0 | eassumption ] ]
                          | solve [ etransitivity; [ eassumption | eassumption ] ]
                          | eassumption | reflexivity ] ] ]
      end
    | (* a derivation that ends in a rule for this form *)
      inversion E; subst;
      first [ left; idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end; first [ eassumption | reflexivity ] ]
            | right; left; idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end; first [ eassumption | reflexivity ] ]
            | right; right; idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end; first [ eassumption | reflexivity ] ] ] ].
Qed.

Lemma evaluates_inv_t_up : forall a2 p1 p2,
  evaluates (t_up p1 p2) a2 ->
  (exists (t : Stlc_t) (T : Stlc_T) (t_' : Stlc_t), Stlc_t_aeq (t_up p1 p2) (t_up t T) /\ Stlc_t_aeq a2 (t_up t_' T) /\ evaluates t t_')
  \/ (exists (v : Stlc_t), Stlc_t_aeq (t_up p1 p2) (t_up v T_Bool) /\ Stlc_t_aeq a2 v /\ is_v v)
  \/ (exists (v : Stlc_t), Stlc_t_aeq (t_up p1 p2) (t_up v T_Nat) /\ Stlc_t_aeq a2 v /\ is_v v).
Proof.
  intros a2 p1 p2 H. remember (t_up p1 p2) as u eqn:E. revert p1 p2 E.
  induction H; intros p1 p2 E; try discriminate.
  all: first
    [ (* a derivation that ends in the rule for bound names *)
      subst;
      match goal with
      | A : Stlc_t_aeq (t_up _ _) _ |- _ =>
          let A0 := fresh "A0" in
          pose proof A as A0; inversion A; subst;
          specialize (IHevaluates _ _ eq_refl);
          repeat match goal with
                 | D : False |- _ => destruct D
                 | D : _ \/ _ |- _ => destruct D
                 | D : exists _, _ |- _ => destruct D
                 | D : _ /\ _ |- _ => destruct D
                 end;
          first [ left; idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end;
                    first [ solve [ etransitivity; [ exact A0 | eassumption ] ]
                          | solve [ etransitivity; [ eassumption | eassumption ] ]
                          | eassumption | reflexivity ] ]
                | right; left; idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end;
                    first [ solve [ etransitivity; [ exact A0 | eassumption ] ]
                          | solve [ etransitivity; [ eassumption | eassumption ] ]
                          | eassumption | reflexivity ] ]
                | right; right; idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end;
                    first [ solve [ etransitivity; [ exact A0 | eassumption ] ]
                          | solve [ etransitivity; [ eassumption | eassumption ] ]
                          | eassumption | reflexivity ] ] ]
      end
    | (* a derivation that ends in a rule for this form *)
      inversion E; subst;
      first [ left; idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end; first [ eassumption | reflexivity ] ]
            | right; left; idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end; first [ eassumption | reflexivity ] ]
            | right; right; idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end; first [ eassumption | reflexivity ] ] ] ].
Qed.

Lemma evaluates_inv_t_record : forall a2 p1,
  evaluates (t_record p1) a2 ->
  (exists (l_1v_1s : list (Stlc_l * Stlc_t)) (l_2t_2s : list (Stlc_l * Stlc_t)) (l : Stlc_l) (t : Stlc_t) (t_' : Stlc_t), Stlc_t_aeq (t_record p1) (t_record (l_1v_1s ++ ((l, t) :: l_2t_2s))) /\ Stlc_t_aeq a2 (t_record (l_1v_1s ++ ((l, t_') :: l_2t_2s))) /\ Forall (fun e => is_v (snd e)) l_1v_1s /\ evaluates t t_').
Proof.
  intros a2 p1 H. remember (t_record p1) as u eqn:E. revert p1 E.
  induction H; intros p1 E; try discriminate.
  all: first
    [ (* a derivation that ends in the rule for bound names *)
      subst;
      match goal with
      | A : Stlc_t_aeq (t_record _) _ |- _ =>
          let A0 := fresh "A0" in
          pose proof A as A0; inversion A; subst;
          specialize (IHevaluates _ eq_refl);
          repeat match goal with
                 | D : False |- _ => destruct D
                 | D : _ \/ _ |- _ => destruct D
                 | D : exists _, _ |- _ => destruct D
                 | D : _ /\ _ |- _ => destruct D
                 end;
          first [ idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end;
                    first [ solve [ etransitivity; [ exact A0 | eassumption ] ]
                          | solve [ etransitivity; [ eassumption | eassumption ] ]
                          | eassumption | reflexivity ] ] ]
      end
    | (* a derivation that ends in a rule for this form *)
      inversion E; subst;
      first [ idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end; first [ eassumption | reflexivity ] ] ] ].
Qed.

Lemma evaluates_swap : forall swA swB i1 i2,
  evaluates i1 i2 ->
  evaluates (Stlc_t_swap swA swB i1) (Stlc_t_swap swA swB i2).
Proof.
  intros swA swB i1 i2 Hrel0. induction Hrel0.
  - repeat match goal with
           | Hx : subst_rel _ _ _ _ |- _ => apply (subst_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_rel _ _ |- _ => apply (fv_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_without_rel _ _ _ |- _ => apply (fv_without_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_v _ |- _ => apply (is_v_swap swA swB) in Hx; revert Hx
           | Hx : dom_rel _ _ |- _ => apply (dom_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_nv _ |- _ => apply (is_nv_swap swA swB) in Hx; revert Hx
           | Hx : extend_rel _ _ _ _ |- _ => apply (extend_rel_swap swA swB) in Hx; revert Hx
           end; intros;
    pose proof (E_App1 (Stlc_t_swap swA swB t_1) (Stlc_t_swap swA swB t_2) (Stlc_t_swap swA swB t_1')) as K0; redex_maps;
    apply K0; clear K0;
    first [ eassumption
          | rewrite ?Forall_map;
            match goal with
            | HF : Forall _ ?g |- Forall _ ?g =>
                solve [ eapply Forall_impl; [ | exact HF ]; intros e He; first [ exact He | apply (subst_rel_swap swA swB) in He; exact He | apply (fv_rel_swap swA swB) in He; exact He | apply (fv_without_rel_swap swA swB) in He; exact He | apply (is_v_swap swA swB) in He; exact He | apply (dom_rel_swap swA swB) in He; exact He | apply (is_nv_swap swA swB) in He; exact He | apply (extend_rel_swap swA swB) in He; exact He ] ]
            end
          | intro Kx; apply Stlc_x_swap_inj in Kx; contradiction
          | intro Kx; apply Stlc_x_swap_in_swap in Kx; contradiction
          | match goal with Hx : In ?e ?l |- In _ (map ?F ?l) => exact (in_map F l e Hx) end ].
  - repeat match goal with
           | Hx : subst_rel _ _ _ _ |- _ => apply (subst_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_rel _ _ |- _ => apply (fv_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_without_rel _ _ _ |- _ => apply (fv_without_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_v _ |- _ => apply (is_v_swap swA swB) in Hx; revert Hx
           | Hx : dom_rel _ _ |- _ => apply (dom_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_nv _ |- _ => apply (is_nv_swap swA swB) in Hx; revert Hx
           | Hx : extend_rel _ _ _ _ |- _ => apply (extend_rel_swap swA swB) in Hx; revert Hx
           end; intros;
    pose proof (E_App2 (Stlc_t_swap swA swB v_1) (Stlc_t_swap swA swB t_2) (Stlc_t_swap swA swB t_2')) as K0; redex_maps;
    apply K0; clear K0;
    first [ eassumption
          | rewrite ?Forall_map;
            match goal with
            | HF : Forall _ ?g |- Forall _ ?g =>
                solve [ eapply Forall_impl; [ | exact HF ]; intros e He; first [ exact He | apply (subst_rel_swap swA swB) in He; exact He | apply (fv_rel_swap swA swB) in He; exact He | apply (fv_without_rel_swap swA swB) in He; exact He | apply (is_v_swap swA swB) in He; exact He | apply (dom_rel_swap swA swB) in He; exact He | apply (is_nv_swap swA swB) in He; exact He | apply (extend_rel_swap swA swB) in He; exact He ] ]
            end
          | intro Kx; apply Stlc_x_swap_inj in Kx; contradiction
          | intro Kx; apply Stlc_x_swap_in_swap in Kx; contradiction
          | match goal with Hx : In ?e ?l |- In _ (map ?F ?l) => exact (in_map F l e Hx) end ].
  - repeat match goal with
           | Hx : subst_rel _ _ _ _ |- _ => apply (subst_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_rel _ _ |- _ => apply (fv_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_without_rel _ _ _ |- _ => apply (fv_without_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_v _ |- _ => apply (is_v_swap swA swB) in Hx; revert Hx
           | Hx : dom_rel _ _ |- _ => apply (dom_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_nv _ |- _ => apply (is_nv_swap swA swB) in Hx; revert Hx
           | Hx : extend_rel _ _ _ _ |- _ => apply (extend_rel_swap swA swB) in Hx; revert Hx
           end; intros;
    pose proof (E_AppAbs (Stlc_x_swap swA swB x) T (Stlc_t_swap swA swB t_12) (Stlc_t_swap swA swB v_2) (Stlc_t_swap swA swB r1)) as K0; redex_maps;
    apply K0; clear K0;
    first [ eassumption
          | rewrite ?Forall_map;
            match goal with
            | HF : Forall _ ?g |- Forall _ ?g =>
                solve [ eapply Forall_impl; [ | exact HF ]; intros e He; first [ exact He | apply (subst_rel_swap swA swB) in He; exact He | apply (fv_rel_swap swA swB) in He; exact He | apply (fv_without_rel_swap swA swB) in He; exact He | apply (is_v_swap swA swB) in He; exact He | apply (dom_rel_swap swA swB) in He; exact He | apply (is_nv_swap swA swB) in He; exact He | apply (extend_rel_swap swA swB) in He; exact He ] ]
            end
          | intro Kx; apply Stlc_x_swap_inj in Kx; contradiction
          | intro Kx; apply Stlc_x_swap_in_swap in Kx; contradiction
          | match goal with Hx : In ?e ?l |- In _ (map ?F ?l) => exact (in_map F l e Hx) end ].
  - repeat match goal with
           | Hx : subst_rel _ _ _ _ |- _ => apply (subst_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_rel _ _ |- _ => apply (fv_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_without_rel _ _ _ |- _ => apply (fv_without_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_v _ |- _ => apply (is_v_swap swA swB) in Hx; revert Hx
           | Hx : dom_rel _ _ |- _ => apply (dom_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_nv _ |- _ => apply (is_nv_swap swA swB) in Hx; revert Hx
           | Hx : extend_rel _ _ _ _ |- _ => apply (extend_rel_swap swA swB) in Hx; revert Hx
           end; intros;
    pose proof (E_Succ (Stlc_t_swap swA swB t_1) (Stlc_t_swap swA swB t_1')) as K0; redex_maps;
    apply K0; clear K0;
    first [ eassumption
          | rewrite ?Forall_map;
            match goal with
            | HF : Forall _ ?g |- Forall _ ?g =>
                solve [ eapply Forall_impl; [ | exact HF ]; intros e He; first [ exact He | apply (subst_rel_swap swA swB) in He; exact He | apply (fv_rel_swap swA swB) in He; exact He | apply (fv_without_rel_swap swA swB) in He; exact He | apply (is_v_swap swA swB) in He; exact He | apply (dom_rel_swap swA swB) in He; exact He | apply (is_nv_swap swA swB) in He; exact He | apply (extend_rel_swap swA swB) in He; exact He ] ]
            end
          | intro Kx; apply Stlc_x_swap_inj in Kx; contradiction
          | intro Kx; apply Stlc_x_swap_in_swap in Kx; contradiction
          | match goal with Hx : In ?e ?l |- In _ (map ?F ?l) => exact (in_map F l e Hx) end ].
  - repeat match goal with
           | Hx : subst_rel _ _ _ _ |- _ => apply (subst_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_rel _ _ |- _ => apply (fv_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_without_rel _ _ _ |- _ => apply (fv_without_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_v _ |- _ => apply (is_v_swap swA swB) in Hx; revert Hx
           | Hx : dom_rel _ _ |- _ => apply (dom_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_nv _ |- _ => apply (is_nv_swap swA swB) in Hx; revert Hx
           | Hx : extend_rel _ _ _ _ |- _ => apply (extend_rel_swap swA swB) in Hx; revert Hx
           end; intros;
    pose proof (E_IfTrue (Stlc_t_swap swA swB t_2) (Stlc_t_swap swA swB t_3)) as K0; redex_maps;
    apply K0; clear K0;
    first [ eassumption
          | rewrite ?Forall_map;
            match goal with
            | HF : Forall _ ?g |- Forall _ ?g =>
                solve [ eapply Forall_impl; [ | exact HF ]; intros e He; first [ exact He | apply (subst_rel_swap swA swB) in He; exact He | apply (fv_rel_swap swA swB) in He; exact He | apply (fv_without_rel_swap swA swB) in He; exact He | apply (is_v_swap swA swB) in He; exact He | apply (dom_rel_swap swA swB) in He; exact He | apply (is_nv_swap swA swB) in He; exact He | apply (extend_rel_swap swA swB) in He; exact He ] ]
            end
          | intro Kx; apply Stlc_x_swap_inj in Kx; contradiction
          | intro Kx; apply Stlc_x_swap_in_swap in Kx; contradiction
          | match goal with Hx : In ?e ?l |- In _ (map ?F ?l) => exact (in_map F l e Hx) end ].
  - repeat match goal with
           | Hx : subst_rel _ _ _ _ |- _ => apply (subst_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_rel _ _ |- _ => apply (fv_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_without_rel _ _ _ |- _ => apply (fv_without_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_v _ |- _ => apply (is_v_swap swA swB) in Hx; revert Hx
           | Hx : dom_rel _ _ |- _ => apply (dom_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_nv _ |- _ => apply (is_nv_swap swA swB) in Hx; revert Hx
           | Hx : extend_rel _ _ _ _ |- _ => apply (extend_rel_swap swA swB) in Hx; revert Hx
           end; intros;
    pose proof (E_IfFalse (Stlc_t_swap swA swB t_2) (Stlc_t_swap swA swB t_3)) as K0; redex_maps;
    apply K0; clear K0;
    first [ eassumption
          | rewrite ?Forall_map;
            match goal with
            | HF : Forall _ ?g |- Forall _ ?g =>
                solve [ eapply Forall_impl; [ | exact HF ]; intros e He; first [ exact He | apply (subst_rel_swap swA swB) in He; exact He | apply (fv_rel_swap swA swB) in He; exact He | apply (fv_without_rel_swap swA swB) in He; exact He | apply (is_v_swap swA swB) in He; exact He | apply (dom_rel_swap swA swB) in He; exact He | apply (is_nv_swap swA swB) in He; exact He | apply (extend_rel_swap swA swB) in He; exact He ] ]
            end
          | intro Kx; apply Stlc_x_swap_inj in Kx; contradiction
          | intro Kx; apply Stlc_x_swap_in_swap in Kx; contradiction
          | match goal with Hx : In ?e ?l |- In _ (map ?F ?l) => exact (in_map F l e Hx) end ].
  - repeat match goal with
           | Hx : subst_rel _ _ _ _ |- _ => apply (subst_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_rel _ _ |- _ => apply (fv_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_without_rel _ _ _ |- _ => apply (fv_without_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_v _ |- _ => apply (is_v_swap swA swB) in Hx; revert Hx
           | Hx : dom_rel _ _ |- _ => apply (dom_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_nv _ |- _ => apply (is_nv_swap swA swB) in Hx; revert Hx
           | Hx : extend_rel _ _ _ _ |- _ => apply (extend_rel_swap swA swB) in Hx; revert Hx
           end; intros;
    pose proof (E_If (Stlc_t_swap swA swB t_1) (Stlc_t_swap swA swB t_2) (Stlc_t_swap swA swB t_3) (Stlc_t_swap swA swB t_1')) as K0; redex_maps;
    apply K0; clear K0;
    first [ eassumption
          | rewrite ?Forall_map;
            match goal with
            | HF : Forall _ ?g |- Forall _ ?g =>
                solve [ eapply Forall_impl; [ | exact HF ]; intros e He; first [ exact He | apply (subst_rel_swap swA swB) in He; exact He | apply (fv_rel_swap swA swB) in He; exact He | apply (fv_without_rel_swap swA swB) in He; exact He | apply (is_v_swap swA swB) in He; exact He | apply (dom_rel_swap swA swB) in He; exact He | apply (is_nv_swap swA swB) in He; exact He | apply (extend_rel_swap swA swB) in He; exact He ] ]
            end
          | intro Kx; apply Stlc_x_swap_inj in Kx; contradiction
          | intro Kx; apply Stlc_x_swap_in_swap in Kx; contradiction
          | match goal with Hx : In ?e ?l |- In _ (map ?F ?l) => exact (in_map F l e Hx) end ].
  - repeat match goal with
           | Hx : subst_rel _ _ _ _ |- _ => apply (subst_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_rel _ _ |- _ => apply (fv_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_without_rel _ _ _ |- _ => apply (fv_without_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_v _ |- _ => apply (is_v_swap swA swB) in Hx; revert Hx
           | Hx : dom_rel _ _ |- _ => apply (dom_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_nv _ |- _ => apply (is_nv_swap swA swB) in Hx; revert Hx
           | Hx : extend_rel _ _ _ _ |- _ => apply (extend_rel_swap swA swB) in Hx; revert Hx
           end; intros;
    pose proof (E_ProjRcd (map (fun e => ((fst e), (Stlc_t_swap swA swB (snd e)))) l_2v_2s) (map (fun e => ((fst e), (Stlc_t_swap swA swB (snd e)))) l_1v_1s) l (Stlc_t_swap swA swB v)) as K0; redex_maps;
    apply K0; clear K0;
    first [ eassumption
          | rewrite ?Forall_map;
            match goal with
            | HF : Forall _ ?g |- Forall _ ?g =>
                solve [ eapply Forall_impl; [ | exact HF ]; intros e He; first [ exact He | apply (subst_rel_swap swA swB) in He; exact He | apply (fv_rel_swap swA swB) in He; exact He | apply (fv_without_rel_swap swA swB) in He; exact He | apply (is_v_swap swA swB) in He; exact He | apply (dom_rel_swap swA swB) in He; exact He | apply (is_nv_swap swA swB) in He; exact He | apply (extend_rel_swap swA swB) in He; exact He ] ]
            end
          | intro Kx; apply Stlc_x_swap_inj in Kx; contradiction
          | intro Kx; apply Stlc_x_swap_in_swap in Kx; contradiction
          | match goal with Hx : In ?e ?l |- In _ (map ?F ?l) => exact (in_map F l e Hx) end ].
  - repeat match goal with
           | Hx : subst_rel _ _ _ _ |- _ => apply (subst_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_rel _ _ |- _ => apply (fv_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_without_rel _ _ _ |- _ => apply (fv_without_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_v _ |- _ => apply (is_v_swap swA swB) in Hx; revert Hx
           | Hx : dom_rel _ _ |- _ => apply (dom_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_nv _ |- _ => apply (is_nv_swap swA swB) in Hx; revert Hx
           | Hx : extend_rel _ _ _ _ |- _ => apply (extend_rel_swap swA swB) in Hx; revert Hx
           end; intros;
    pose proof (E_Proj (Stlc_t_swap swA swB t_1) l (Stlc_t_swap swA swB t_1')) as K0; redex_maps;
    apply K0; clear K0;
    first [ eassumption
          | rewrite ?Forall_map;
            match goal with
            | HF : Forall _ ?g |- Forall _ ?g =>
                solve [ eapply Forall_impl; [ | exact HF ]; intros e He; first [ exact He | apply (subst_rel_swap swA swB) in He; exact He | apply (fv_rel_swap swA swB) in He; exact He | apply (fv_without_rel_swap swA swB) in He; exact He | apply (is_v_swap swA swB) in He; exact He | apply (dom_rel_swap swA swB) in He; exact He | apply (is_nv_swap swA swB) in He; exact He | apply (extend_rel_swap swA swB) in He; exact He ] ]
            end
          | intro Kx; apply Stlc_x_swap_inj in Kx; contradiction
          | intro Kx; apply Stlc_x_swap_in_swap in Kx; contradiction
          | match goal with Hx : In ?e ?l |- In _ (map ?F ?l) => exact (in_map F l e Hx) end ].
  - repeat match goal with
           | Hx : subst_rel _ _ _ _ |- _ => apply (subst_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_rel _ _ |- _ => apply (fv_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_without_rel _ _ _ |- _ => apply (fv_without_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_v _ |- _ => apply (is_v_swap swA swB) in Hx; revert Hx
           | Hx : dom_rel _ _ |- _ => apply (dom_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_nv _ |- _ => apply (is_nv_swap swA swB) in Hx; revert Hx
           | Hx : extend_rel _ _ _ _ |- _ => apply (extend_rel_swap swA swB) in Hx; revert Hx
           end; intros;
    pose proof (E_Rcd (map (fun e => ((fst e), (Stlc_t_swap swA swB (snd e)))) l_1v_1s) (map (fun e => ((fst e), (Stlc_t_swap swA swB (snd e)))) l_2t_2s) l (Stlc_t_swap swA swB t) (Stlc_t_swap swA swB t_')) as K0; redex_maps;
    apply K0; clear K0;
    first [ eassumption
          | rewrite ?Forall_map;
            match goal with
            | HF : Forall _ ?g |- Forall _ ?g =>
                solve [ eapply Forall_impl; [ | exact HF ]; intros e He; first [ exact He | apply (subst_rel_swap swA swB) in He; exact He | apply (fv_rel_swap swA swB) in He; exact He | apply (fv_without_rel_swap swA swB) in He; exact He | apply (is_v_swap swA swB) in He; exact He | apply (dom_rel_swap swA swB) in He; exact He | apply (is_nv_swap swA swB) in He; exact He | apply (extend_rel_swap swA swB) in He; exact He ] ]
            end
          | intro Kx; apply Stlc_x_swap_inj in Kx; contradiction
          | intro Kx; apply Stlc_x_swap_in_swap in Kx; contradiction
          | match goal with Hx : In ?e ?l |- In _ (map ?F ?l) => exact (in_map F l e Hx) end ].
  - repeat match goal with
           | Hx : subst_rel _ _ _ _ |- _ => apply (subst_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_rel _ _ |- _ => apply (fv_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_without_rel _ _ _ |- _ => apply (fv_without_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_v _ |- _ => apply (is_v_swap swA swB) in Hx; revert Hx
           | Hx : dom_rel _ _ |- _ => apply (dom_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_nv _ |- _ => apply (is_nv_swap swA swB) in Hx; revert Hx
           | Hx : extend_rel _ _ _ _ |- _ => apply (extend_rel_swap swA swB) in Hx; revert Hx
           end; intros;
    pose proof (E_Up (Stlc_t_swap swA swB t) T (Stlc_t_swap swA swB t_')) as K0; redex_maps;
    apply K0; clear K0;
    first [ eassumption
          | rewrite ?Forall_map;
            match goal with
            | HF : Forall _ ?g |- Forall _ ?g =>
                solve [ eapply Forall_impl; [ | exact HF ]; intros e He; first [ exact He | apply (subst_rel_swap swA swB) in He; exact He | apply (fv_rel_swap swA swB) in He; exact He | apply (fv_without_rel_swap swA swB) in He; exact He | apply (is_v_swap swA swB) in He; exact He | apply (dom_rel_swap swA swB) in He; exact He | apply (is_nv_swap swA swB) in He; exact He | apply (extend_rel_swap swA swB) in He; exact He ] ]
            end
          | intro Kx; apply Stlc_x_swap_inj in Kx; contradiction
          | intro Kx; apply Stlc_x_swap_in_swap in Kx; contradiction
          | match goal with Hx : In ?e ?l |- In _ (map ?F ?l) => exact (in_map F l e Hx) end ].
  - repeat match goal with
           | Hx : subst_rel _ _ _ _ |- _ => apply (subst_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_rel _ _ |- _ => apply (fv_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_without_rel _ _ _ |- _ => apply (fv_without_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_v _ |- _ => apply (is_v_swap swA swB) in Hx; revert Hx
           | Hx : dom_rel _ _ |- _ => apply (dom_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_nv _ |- _ => apply (is_nv_swap swA swB) in Hx; revert Hx
           | Hx : extend_rel _ _ _ _ |- _ => apply (extend_rel_swap swA swB) in Hx; revert Hx
           end; intros;
    pose proof (E_UpBool (Stlc_t_swap swA swB v)) as K0; redex_maps;
    apply K0; clear K0;
    first [ eassumption
          | rewrite ?Forall_map;
            match goal with
            | HF : Forall _ ?g |- Forall _ ?g =>
                solve [ eapply Forall_impl; [ | exact HF ]; intros e He; first [ exact He | apply (subst_rel_swap swA swB) in He; exact He | apply (fv_rel_swap swA swB) in He; exact He | apply (fv_without_rel_swap swA swB) in He; exact He | apply (is_v_swap swA swB) in He; exact He | apply (dom_rel_swap swA swB) in He; exact He | apply (is_nv_swap swA swB) in He; exact He | apply (extend_rel_swap swA swB) in He; exact He ] ]
            end
          | intro Kx; apply Stlc_x_swap_inj in Kx; contradiction
          | intro Kx; apply Stlc_x_swap_in_swap in Kx; contradiction
          | match goal with Hx : In ?e ?l |- In _ (map ?F ?l) => exact (in_map F l e Hx) end ].
  - repeat match goal with
           | Hx : subst_rel _ _ _ _ |- _ => apply (subst_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_rel _ _ |- _ => apply (fv_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_without_rel _ _ _ |- _ => apply (fv_without_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_v _ |- _ => apply (is_v_swap swA swB) in Hx; revert Hx
           | Hx : dom_rel _ _ |- _ => apply (dom_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_nv _ |- _ => apply (is_nv_swap swA swB) in Hx; revert Hx
           | Hx : extend_rel _ _ _ _ |- _ => apply (extend_rel_swap swA swB) in Hx; revert Hx
           end; intros;
    pose proof (E_UpNat (Stlc_t_swap swA swB v)) as K0; redex_maps;
    apply K0; clear K0;
    first [ eassumption
          | rewrite ?Forall_map;
            match goal with
            | HF : Forall _ ?g |- Forall _ ?g =>
                solve [ eapply Forall_impl; [ | exact HF ]; intros e He; first [ exact He | apply (subst_rel_swap swA swB) in He; exact He | apply (fv_rel_swap swA swB) in He; exact He | apply (fv_without_rel_swap swA swB) in He; exact He | apply (is_v_swap swA swB) in He; exact He | apply (dom_rel_swap swA swB) in He; exact He | apply (is_nv_swap swA swB) in He; exact He | apply (extend_rel_swap swA swB) in He; exact He ] ]
            end
          | intro Kx; apply Stlc_x_swap_inj in Kx; contradiction
          | intro Kx; apply Stlc_x_swap_in_swap in Kx; contradiction
          | match goal with Hx : In ?e ?l |- In _ (map ?F ?l) => exact (in_map F l e Hx) end ].
  - repeat match goal with
           | Hx : subst_rel _ _ _ _ |- _ => apply (subst_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_rel _ _ |- _ => apply (fv_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_without_rel _ _ _ |- _ => apply (fv_without_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_v _ |- _ => apply (is_v_swap swA swB) in Hx; revert Hx
           | Hx : dom_rel _ _ |- _ => apply (dom_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_nv _ |- _ => apply (is_nv_swap swA swB) in Hx; revert Hx
           | Hx : extend_rel _ _ _ _ |- _ => apply (extend_rel_swap swA swB) in Hx; revert Hx
           end; intros;
    pose proof (E_AppUp (Stlc_t_swap swA swB v_1) T_1 T_2 (Stlc_t_swap swA swB v_2)) as K0; redex_maps;
    apply K0; clear K0;
    first [ eassumption
          | rewrite ?Forall_map;
            match goal with
            | HF : Forall _ ?g |- Forall _ ?g =>
                solve [ eapply Forall_impl; [ | exact HF ]; intros e He; first [ exact He | apply (subst_rel_swap swA swB) in He; exact He | apply (fv_rel_swap swA swB) in He; exact He | apply (fv_without_rel_swap swA swB) in He; exact He | apply (is_v_swap swA swB) in He; exact He | apply (dom_rel_swap swA swB) in He; exact He | apply (is_nv_swap swA swB) in He; exact He | apply (extend_rel_swap swA swB) in He; exact He ] ]
            end
          | intro Kx; apply Stlc_x_swap_inj in Kx; contradiction
          | intro Kx; apply Stlc_x_swap_in_swap in Kx; contradiction
          | match goal with Hx : In ?e ?l |- In _ (map ?F ?l) => exact (in_map F l e Hx) end ].
  - repeat match goal with
           | Hx : subst_rel _ _ _ _ |- _ => apply (subst_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_rel _ _ |- _ => apply (fv_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_without_rel _ _ _ |- _ => apply (fv_without_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_v _ |- _ => apply (is_v_swap swA swB) in Hx; revert Hx
           | Hx : dom_rel _ _ |- _ => apply (dom_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_nv _ |- _ => apply (is_nv_swap swA swB) in Hx; revert Hx
           | Hx : extend_rel _ _ _ _ |- _ => apply (extend_rel_swap swA swB) in Hx; revert Hx
           end; intros;
    pose proof (E_ProjUp l_1T_1s (Stlc_t_swap swA swB v) l T) as K0; redex_maps;
    apply K0; clear K0;
    first [ eassumption
          | rewrite ?Forall_map;
            match goal with
            | HF : Forall _ ?g |- Forall _ ?g =>
                solve [ eapply Forall_impl; [ | exact HF ]; intros e He; first [ exact He | apply (subst_rel_swap swA swB) in He; exact He | apply (fv_rel_swap swA swB) in He; exact He | apply (fv_without_rel_swap swA swB) in He; exact He | apply (is_v_swap swA swB) in He; exact He | apply (dom_rel_swap swA swB) in He; exact He | apply (is_nv_swap swA swB) in He; exact He | apply (extend_rel_swap swA swB) in He; exact He ] ]
            end
          | intro Kx; apply Stlc_x_swap_inj in Kx; contradiction
          | intro Kx; apply Stlc_x_swap_in_swap in Kx; contradiction
          | match goal with Hx : In ?e ?l |- In _ (map ?F ?l) => exact (in_map F l e Hx) end ].
  - eapply evaluates_alpha; [ first [ apply Stlc_t_aeq_swap ]; eassumption .. | eassumption ].
Qed.

Inductive steps : Stlc_t -> Stlc_t -> Prop :=
  | AppAbs : forall (x : Stlc_x) (T : Stlc_T) (t_12 v_2 r1 : Stlc_t),
      is_v v_2 ->
      subst_rel x (t_up v_2 T) t_12 r1 ->
      steps (t_app (t_lam x T t_12) v_2) r1
  | IfTrue : forall (t_2 t_3 : Stlc_t),
      steps (t_if t_true t_2 t_3) t_2
  | IfFalse : forall (t_2 t_3 : Stlc_t),
      steps (t_if t_false t_2 t_3) t_3
  | ProjRcd : forall (l_2v_2s l_1v_1s : list (Stlc_l * Stlc_t)) (l : Stlc_l) (v : Stlc_t),
      Forall (fun e => is_v (snd e)) l_2v_2s ->
      Forall (fun e => is_v (snd e)) l_1v_1s ->
      is_v v ->
      ~ In l (map fst l_1v_1s) ->
      steps (t_dot (t_record (l_1v_1s ++ ((l, v) :: l_2v_2s))) l) v
  | UpBool : forall (v : Stlc_t),
      is_v v ->
      steps (t_up v T_Bool) v
  | UpNat : forall (v : Stlc_t),
      is_v v ->
      steps (t_up v T_Nat) v
  | AppUp : forall (v_1 : Stlc_t) (T_1 T_2 : Stlc_T) (v_2 : Stlc_t),
      is_v v_1 ->
      is_v v_2 ->
      steps (t_app (t_up v_1 (T_arrow T_1 T_2)) v_2) (t_up (t_app v_1 (t_up v_2 T_1)) T_2)
  | ProjUp : forall (l_1T_1s : list (Stlc_l * Stlc_T)) (v : Stlc_t) (l : Stlc_l) (T : Stlc_T),
      is_v v ->
      lookup (T_Fields l_1T_1s) l T ->
      steps (t_dot (t_up v (T_Fields l_1T_1s)) l) (t_up (t_dot v l) T)
  | steps_in_2 : forall (t_91 t_1 t_92 : Stlc_t),
      steps t_91 t_92 ->
      steps (t_app t_91 t_1) (t_app t_92 t_1)
  | steps_in_3 : forall (v_1 t_91 t_92 : Stlc_t),
      is_v v_1 ->
      steps t_91 t_92 ->
      steps (t_app v_1 t_91) (t_app v_1 t_92)
  | steps_in_4 : forall (t_91 t_92 : Stlc_t),
      steps t_91 t_92 ->
      steps (t_succ t_91) (t_succ t_92)
  | steps_in_5 : forall (t_91 t_1 t_2 t_92 : Stlc_t),
      steps t_91 t_92 ->
      steps (t_if t_91 t_1 t_2) (t_if t_92 t_1 t_2)
  | steps_in_6 : forall (l_1v_2s l_4t_5s : list (Stlc_l * Stlc_t)) (l_3 : Stlc_l) (t_91 t_92 : Stlc_t),
      Forall (fun e => is_v (snd e)) l_1v_2s ->
      steps t_91 t_92 ->
      steps (t_record (l_1v_2s ++ ((l_3, t_91) :: l_4t_5s))) (t_record (l_1v_2s ++ ((l_3, t_92) :: l_4t_5s)))
  | steps_in_7 : forall (t_91 : Stlc_t) (l_1 : Stlc_l) (t_92 : Stlc_t),
      steps t_91 t_92 ->
      steps (t_dot t_91 l_1) (t_dot t_92 l_1)
  | steps_in_8 : forall (t_91 : Stlc_t) (T_1 : Stlc_T) (t_92 : Stlc_t),
      steps t_91 t_92 ->
      steps (t_up t_91 T_1) (t_up t_92 T_1)
  | steps_alpha : forall (a1 a1' : Stlc_t) (a2 a2' : Stlc_t),
      Stlc_t_aeq a1 a1' ->
      Stlc_t_aeq a2 a2' ->
      steps a1' a2' ->
      steps a1 a2
.

Lemma steps_inv_t_lam : forall a2 p1 p2 p3,
  steps (t_lam p1 p2 p3) a2 ->
  False.
Proof.
  intros a2 p1 p2 p3 H. remember (t_lam p1 p2 p3) as u eqn:E. revert p1 p2 p3 E.
  induction H; intros p1 p2 p3 E; try discriminate.
  all: first
    [ (* a derivation that ends in the rule for bound names *)
      subst;
      match goal with
      | A : Stlc_t_aeq (t_lam _ _ _) _ |- _ =>
          let A0 := fresh "A0" in
          pose proof A as A0; inversion A; subst;
          specialize (IHsteps _ _ _ eq_refl);
          repeat match goal with
                 | D : False |- _ => destruct D
                 | D : _ \/ _ |- _ => destruct D
                 | D : exists _, _ |- _ => destruct D
                 | D : _ /\ _ |- _ => destruct D
                 end;
          first [ fail ]
      end
    | (* a derivation that ends in a rule for this form *)
      inversion E; subst;
      first [ fail ] ].
Qed.

Lemma steps_inv_t_x : forall a2 p1,
  steps (t_x p1) a2 ->
  False.
Proof.
  intros a2 p1 H. remember (t_x p1) as u eqn:E. revert p1 E.
  induction H; intros p1 E; try discriminate.
  all: first
    [ (* a derivation that ends in the rule for bound names *)
      subst;
      match goal with A : Stlc_t_aeq (t_x _) _ |- _ => inversion A; subst; clear A end;
      specialize (IHsteps _ eq_refl);
      repeat match goal with
             | D : False |- _ => destruct D
             | D : _ \/ _ |- _ => destruct D
             | D : exists _, _ |- _ => destruct D
             | D : _ /\ _ |- _ => destruct D
             end;
      subst;
      first [ fail ]
    | (* a derivation that ends in a rule for this form *)
      inversion E; subst;
      first [ fail ] ].
Qed.

Lemma steps_inv_t_true : forall a2,
  steps t_true a2 ->
  False.
Proof.
  intros a2 H. remember t_true as u eqn:E. revert E.
  induction H; intros E; try discriminate.
  all: first
    [ (* a derivation that ends in the rule for bound names *)
      subst;
      match goal with A : Stlc_t_aeq t_true _ |- _ => inversion A; subst; clear A end;
      specialize (IHsteps eq_refl);
      repeat match goal with
             | D : False |- _ => destruct D
             | D : _ \/ _ |- _ => destruct D
             | D : exists _, _ |- _ => destruct D
             | D : _ /\ _ |- _ => destruct D
             end;
      subst;
      first [ fail ]
    | (* a derivation that ends in a rule for this form *)
      inversion E; subst;
      first [ fail ] ].
Qed.

Lemma steps_inv_t_false : forall a2,
  steps t_false a2 ->
  False.
Proof.
  intros a2 H. remember t_false as u eqn:E. revert E.
  induction H; intros E; try discriminate.
  all: first
    [ (* a derivation that ends in the rule for bound names *)
      subst;
      match goal with A : Stlc_t_aeq t_false _ |- _ => inversion A; subst; clear A end;
      specialize (IHsteps eq_refl);
      repeat match goal with
             | D : False |- _ => destruct D
             | D : _ \/ _ |- _ => destruct D
             | D : exists _, _ |- _ => destruct D
             | D : _ /\ _ |- _ => destruct D
             end;
      subst;
      first [ fail ]
    | (* a derivation that ends in a rule for this form *)
      inversion E; subst;
      first [ fail ] ].
Qed.

Lemma steps_inv_t_zero : forall a2,
  steps t_zero a2 ->
  False.
Proof.
  intros a2 H. remember t_zero as u eqn:E. revert E.
  induction H; intros E; try discriminate.
  all: first
    [ (* a derivation that ends in the rule for bound names *)
      subst;
      match goal with A : Stlc_t_aeq t_zero _ |- _ => inversion A; subst; clear A end;
      specialize (IHsteps eq_refl);
      repeat match goal with
             | D : False |- _ => destruct D
             | D : _ \/ _ |- _ => destruct D
             | D : exists _, _ |- _ => destruct D
             | D : _ /\ _ |- _ => destruct D
             end;
      subst;
      first [ fail ]
    | (* a derivation that ends in a rule for this form *)
      inversion E; subst;
      first [ fail ] ].
Qed.

Lemma steps_inv_t_succ : forall a2 p1,
  steps (t_succ p1) a2 ->
  (exists (t_92 : Stlc_t), Stlc_t_aeq a2 (t_succ t_92) /\ steps p1 t_92).
Proof.
  intros a2 p1 H. remember (t_succ p1) as u eqn:E. revert p1 E.
  induction H; intros p1 E; try discriminate.
  all: first
    [ (* a derivation that ends in the rule for bound names *)
      subst;
      match goal with A : Stlc_t_aeq (t_succ _) _ |- _ => inversion A; subst; clear A end;
      specialize (IHsteps _ eq_refl);
      repeat match goal with
             | D : False |- _ => destruct D
             | D : _ \/ _ |- _ => destruct D
             | D : exists _, _ |- _ => destruct D
             | D : _ /\ _ |- _ => destruct D
             end;
      subst;
      first [ idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end;
                      first [ eassumption | reflexivity
                            | solve [ repeat first [ eassumption | reflexivity | symmetry; eassumption
                                                   | etransitivity; [ eassumption | ] ] ]
                              | solve [ eapply subst_rel_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ]
                              | solve [ eapply fv_rel_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ]
                              | solve [ eapply steps_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ]
                              | solve [ eapply evaluates_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ] ] ] ]
    | (* a derivation that ends in a rule for this form *)
      inversion E; subst;
      first [ idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end; first [ eassumption | reflexivity ] ] ] ].
Qed.

Lemma steps_inv_t_if : forall a2 p1 p2 p3,
  steps (t_if p1 p2 p3) a2 ->
  (exists (t_2 : Stlc_t) (t_3 : Stlc_t), Stlc_t_aeq (t_if p1 p2 p3) (t_if t_true t_2 t_3) /\ Stlc_t_aeq a2 t_2)
  \/ (exists (t_2 : Stlc_t) (t_3 : Stlc_t), Stlc_t_aeq (t_if p1 p2 p3) (t_if t_false t_2 t_3) /\ Stlc_t_aeq a2 t_3)
  \/ (exists (t_91 : Stlc_t) (t_1 : Stlc_t) (t_2 : Stlc_t) (t_92 : Stlc_t), Stlc_t_aeq (t_if p1 p2 p3) (t_if t_91 t_1 t_2) /\ Stlc_t_aeq a2 (t_if t_92 t_1 t_2) /\ steps t_91 t_92).
Proof.
  intros a2 p1 p2 p3 H. remember (t_if p1 p2 p3) as u eqn:E. revert p1 p2 p3 E.
  induction H; intros p1 p2 p3 E; try discriminate.
  all: first
    [ (* a derivation that ends in the rule for bound names *)
      subst;
      match goal with
      | A : Stlc_t_aeq (t_if _ _ _) _ |- _ =>
          let A0 := fresh "A0" in
          pose proof A as A0; inversion A; subst;
          specialize (IHsteps _ _ _ eq_refl);
          repeat match goal with
                 | D : False |- _ => destruct D
                 | D : _ \/ _ |- _ => destruct D
                 | D : exists _, _ |- _ => destruct D
                 | D : _ /\ _ |- _ => destruct D
                 end;
          first [ left; idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end;
                    first [ solve [ etransitivity; [ exact A0 | eassumption ] ]
                          | solve [ etransitivity; [ eassumption | eassumption ] ]
                          | eassumption | reflexivity ] ]
                | right; left; idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end;
                    first [ solve [ etransitivity; [ exact A0 | eassumption ] ]
                          | solve [ etransitivity; [ eassumption | eassumption ] ]
                          | eassumption | reflexivity ] ]
                | right; right; idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end;
                    first [ solve [ etransitivity; [ exact A0 | eassumption ] ]
                          | solve [ etransitivity; [ eassumption | eassumption ] ]
                          | eassumption | reflexivity ] ] ]
      end
    | (* a derivation that ends in a rule for this form *)
      inversion E; subst;
      first [ left; idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end; first [ eassumption | reflexivity ] ]
            | right; left; idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end; first [ eassumption | reflexivity ] ]
            | right; right; idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end; first [ eassumption | reflexivity ] ] ] ].
Qed.

Lemma steps_inv_t_app : forall a2 p1 p2,
  steps (t_app p1 p2) a2 ->
  (exists (x : Stlc_x) (T : Stlc_T) (t_12 : Stlc_t) (v_2 : Stlc_t) (r1 : Stlc_t), Stlc_t_aeq (t_app p1 p2) (t_app (t_lam x T t_12) v_2) /\ Stlc_t_aeq a2 r1 /\ is_v v_2 /\ subst_rel x (t_up v_2 T) t_12 r1)
  \/ (exists (v_1 : Stlc_t) (T_1 : Stlc_T) (T_2 : Stlc_T) (v_2 : Stlc_t), Stlc_t_aeq (t_app p1 p2) (t_app (t_up v_1 (T_arrow T_1 T_2)) v_2) /\ Stlc_t_aeq a2 (t_up (t_app v_1 (t_up v_2 T_1)) T_2) /\ is_v v_1 /\ is_v v_2)
  \/ (exists (t_91 : Stlc_t) (t_1 : Stlc_t) (t_92 : Stlc_t), Stlc_t_aeq (t_app p1 p2) (t_app t_91 t_1) /\ Stlc_t_aeq a2 (t_app t_92 t_1) /\ steps t_91 t_92)
  \/ (exists (v_1 : Stlc_t) (t_91 : Stlc_t) (t_92 : Stlc_t), Stlc_t_aeq (t_app p1 p2) (t_app v_1 t_91) /\ Stlc_t_aeq a2 (t_app v_1 t_92) /\ is_v v_1 /\ steps t_91 t_92).
Proof.
  intros a2 p1 p2 H. remember (t_app p1 p2) as u eqn:E. revert p1 p2 E.
  induction H; intros p1 p2 E; try discriminate.
  all: first
    [ (* a derivation that ends in the rule for bound names *)
      subst;
      match goal with
      | A : Stlc_t_aeq (t_app _ _) _ |- _ =>
          let A0 := fresh "A0" in
          pose proof A as A0; inversion A; subst;
          specialize (IHsteps _ _ eq_refl);
          repeat match goal with
                 | D : False |- _ => destruct D
                 | D : _ \/ _ |- _ => destruct D
                 | D : exists _, _ |- _ => destruct D
                 | D : _ /\ _ |- _ => destruct D
                 end;
          first [ left; idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end;
                    first [ solve [ etransitivity; [ exact A0 | eassumption ] ]
                          | solve [ etransitivity; [ eassumption | eassumption ] ]
                          | eassumption | reflexivity ] ]
                | right; left; idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end;
                    first [ solve [ etransitivity; [ exact A0 | eassumption ] ]
                          | solve [ etransitivity; [ eassumption | eassumption ] ]
                          | eassumption | reflexivity ] ]
                | right; right; left; idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end;
                    first [ solve [ etransitivity; [ exact A0 | eassumption ] ]
                          | solve [ etransitivity; [ eassumption | eassumption ] ]
                          | eassumption | reflexivity ] ]
                | right; right; right; idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end;
                    first [ solve [ etransitivity; [ exact A0 | eassumption ] ]
                          | solve [ etransitivity; [ eassumption | eassumption ] ]
                          | eassumption | reflexivity ] ] ]
      end
    | (* a derivation that ends in a rule for this form *)
      inversion E; subst;
      first [ left; idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end; first [ eassumption | reflexivity ] ]
            | right; left; idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end; first [ eassumption | reflexivity ] ]
            | right; right; left; idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end; first [ eassumption | reflexivity ] ]
            | right; right; right; idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end; first [ eassumption | reflexivity ] ] ] ].
Qed.

Lemma steps_inv_t_dot : forall a2 p1 p2,
  steps (t_dot p1 p2) a2 ->
  (exists (l_2v_2s : list (Stlc_l * Stlc_t)) (l_1v_1s : list (Stlc_l * Stlc_t)) (l : Stlc_l) (v : Stlc_t), Stlc_t_aeq (t_dot p1 p2) (t_dot (t_record (l_1v_1s ++ ((l, v) :: l_2v_2s))) l) /\ Stlc_t_aeq a2 v /\ Forall (fun e => is_v (snd e)) l_2v_2s /\ Forall (fun e => is_v (snd e)) l_1v_1s /\ is_v v /\ ~ In l (map fst l_1v_1s))
  \/ (exists (l_1T_1s : list (Stlc_l * Stlc_T)) (v : Stlc_t) (l : Stlc_l) (T : Stlc_T), Stlc_t_aeq (t_dot p1 p2) (t_dot (t_up v (T_Fields l_1T_1s)) l) /\ Stlc_t_aeq a2 (t_up (t_dot v l) T) /\ is_v v /\ lookup (T_Fields l_1T_1s) l T)
  \/ (exists (t_91 : Stlc_t) (l_1 : Stlc_l) (t_92 : Stlc_t), Stlc_t_aeq (t_dot p1 p2) (t_dot t_91 l_1) /\ Stlc_t_aeq a2 (t_dot t_92 l_1) /\ steps t_91 t_92).
Proof.
  intros a2 p1 p2 H. remember (t_dot p1 p2) as u eqn:E. revert p1 p2 E.
  induction H; intros p1 p2 E; try discriminate.
  all: first
    [ (* a derivation that ends in the rule for bound names *)
      subst;
      match goal with
      | A : Stlc_t_aeq (t_dot _ _) _ |- _ =>
          let A0 := fresh "A0" in
          pose proof A as A0; inversion A; subst;
          specialize (IHsteps _ _ eq_refl);
          repeat match goal with
                 | D : False |- _ => destruct D
                 | D : _ \/ _ |- _ => destruct D
                 | D : exists _, _ |- _ => destruct D
                 | D : _ /\ _ |- _ => destruct D
                 end;
          first [ left; idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end;
                    first [ solve [ etransitivity; [ exact A0 | eassumption ] ]
                          | solve [ etransitivity; [ eassumption | eassumption ] ]
                          | eassumption | reflexivity ] ]
                | right; left; idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end;
                    first [ solve [ etransitivity; [ exact A0 | eassumption ] ]
                          | solve [ etransitivity; [ eassumption | eassumption ] ]
                          | eassumption | reflexivity ] ]
                | right; right; idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end;
                    first [ solve [ etransitivity; [ exact A0 | eassumption ] ]
                          | solve [ etransitivity; [ eassumption | eassumption ] ]
                          | eassumption | reflexivity ] ] ]
      end
    | (* a derivation that ends in a rule for this form *)
      inversion E; subst;
      first [ left; idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end; first [ eassumption | reflexivity ] ]
            | right; left; idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end; first [ eassumption | reflexivity ] ]
            | right; right; idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end; first [ eassumption | reflexivity ] ] ] ].
Qed.

Lemma steps_inv_t_up : forall a2 p1 p2,
  steps (t_up p1 p2) a2 ->
  (exists (v : Stlc_t), Stlc_t_aeq (t_up p1 p2) (t_up v T_Bool) /\ Stlc_t_aeq a2 v /\ is_v v)
  \/ (exists (v : Stlc_t), Stlc_t_aeq (t_up p1 p2) (t_up v T_Nat) /\ Stlc_t_aeq a2 v /\ is_v v)
  \/ (exists (t_91 : Stlc_t) (T_1 : Stlc_T) (t_92 : Stlc_t), Stlc_t_aeq (t_up p1 p2) (t_up t_91 T_1) /\ Stlc_t_aeq a2 (t_up t_92 T_1) /\ steps t_91 t_92).
Proof.
  intros a2 p1 p2 H. remember (t_up p1 p2) as u eqn:E. revert p1 p2 E.
  induction H; intros p1 p2 E; try discriminate.
  all: first
    [ (* a derivation that ends in the rule for bound names *)
      subst;
      match goal with
      | A : Stlc_t_aeq (t_up _ _) _ |- _ =>
          let A0 := fresh "A0" in
          pose proof A as A0; inversion A; subst;
          specialize (IHsteps _ _ eq_refl);
          repeat match goal with
                 | D : False |- _ => destruct D
                 | D : _ \/ _ |- _ => destruct D
                 | D : exists _, _ |- _ => destruct D
                 | D : _ /\ _ |- _ => destruct D
                 end;
          first [ left; idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end;
                    first [ solve [ etransitivity; [ exact A0 | eassumption ] ]
                          | solve [ etransitivity; [ eassumption | eassumption ] ]
                          | eassumption | reflexivity ] ]
                | right; left; idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end;
                    first [ solve [ etransitivity; [ exact A0 | eassumption ] ]
                          | solve [ etransitivity; [ eassumption | eassumption ] ]
                          | eassumption | reflexivity ] ]
                | right; right; idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end;
                    first [ solve [ etransitivity; [ exact A0 | eassumption ] ]
                          | solve [ etransitivity; [ eassumption | eassumption ] ]
                          | eassumption | reflexivity ] ] ]
      end
    | (* a derivation that ends in a rule for this form *)
      inversion E; subst;
      first [ left; idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end; first [ eassumption | reflexivity ] ]
            | right; left; idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end; first [ eassumption | reflexivity ] ]
            | right; right; idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end; first [ eassumption | reflexivity ] ] ] ].
Qed.

Lemma steps_inv_t_record : forall a2 p1,
  steps (t_record p1) a2 ->
  (exists (l_1v_2s : list (Stlc_l * Stlc_t)) (l_4t_5s : list (Stlc_l * Stlc_t)) (l_3 : Stlc_l) (t_91 : Stlc_t) (t_92 : Stlc_t), Stlc_t_aeq (t_record p1) (t_record (l_1v_2s ++ ((l_3, t_91) :: l_4t_5s))) /\ Stlc_t_aeq a2 (t_record (l_1v_2s ++ ((l_3, t_92) :: l_4t_5s))) /\ Forall (fun e => is_v (snd e)) l_1v_2s /\ steps t_91 t_92).
Proof.
  intros a2 p1 H. remember (t_record p1) as u eqn:E. revert p1 E.
  induction H; intros p1 E; try discriminate.
  all: first
    [ (* a derivation that ends in the rule for bound names *)
      subst;
      match goal with
      | A : Stlc_t_aeq (t_record _) _ |- _ =>
          let A0 := fresh "A0" in
          pose proof A as A0; inversion A; subst;
          specialize (IHsteps _ eq_refl);
          repeat match goal with
                 | D : False |- _ => destruct D
                 | D : _ \/ _ |- _ => destruct D
                 | D : exists _, _ |- _ => destruct D
                 | D : _ /\ _ |- _ => destruct D
                 end;
          first [ idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end;
                    first [ solve [ etransitivity; [ exact A0 | eassumption ] ]
                          | solve [ etransitivity; [ eassumption | eassumption ] ]
                          | eassumption | reflexivity ] ] ]
      end
    | (* a derivation that ends in a rule for this form *)
      inversion E; subst;
      first [ idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end; first [ eassumption | reflexivity ] ] ] ].
Qed.

Lemma steps_swap : forall swA swB i1 i2,
  steps i1 i2 ->
  steps (Stlc_t_swap swA swB i1) (Stlc_t_swap swA swB i2).
Proof.
  intros swA swB i1 i2 Hrel0. induction Hrel0.
  - repeat match goal with
           | Hx : subst_rel _ _ _ _ |- _ => apply (subst_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_rel _ _ |- _ => apply (fv_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_without_rel _ _ _ |- _ => apply (fv_without_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_v _ |- _ => apply (is_v_swap swA swB) in Hx; revert Hx
           | Hx : dom_rel _ _ |- _ => apply (dom_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_nv _ |- _ => apply (is_nv_swap swA swB) in Hx; revert Hx
           | Hx : evaluates _ _ |- _ => apply (evaluates_swap swA swB) in Hx; revert Hx
           | Hx : extend_rel _ _ _ _ |- _ => apply (extend_rel_swap swA swB) in Hx; revert Hx
           end; intros;
    pose proof (AppAbs (Stlc_x_swap swA swB x) T (Stlc_t_swap swA swB t_12) (Stlc_t_swap swA swB v_2) (Stlc_t_swap swA swB r1)) as K0; redex_maps;
    apply K0; clear K0;
    first [ eassumption
          | rewrite ?Forall_map;
            match goal with
            | HF : Forall _ ?g |- Forall _ ?g =>
                solve [ eapply Forall_impl; [ | exact HF ]; intros e He; first [ exact He | apply (subst_rel_swap swA swB) in He; exact He | apply (fv_rel_swap swA swB) in He; exact He | apply (fv_without_rel_swap swA swB) in He; exact He | apply (is_v_swap swA swB) in He; exact He | apply (dom_rel_swap swA swB) in He; exact He | apply (is_nv_swap swA swB) in He; exact He | apply (evaluates_swap swA swB) in He; exact He | apply (extend_rel_swap swA swB) in He; exact He ] ]
            end
          | intro Kx; apply Stlc_x_swap_inj in Kx; contradiction
          | intro Kx; apply Stlc_x_swap_in_swap in Kx; contradiction
          | match goal with Hx : In ?e ?l |- In _ (map ?F ?l) => exact (in_map F l e Hx) end ].
  - repeat match goal with
           | Hx : subst_rel _ _ _ _ |- _ => apply (subst_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_rel _ _ |- _ => apply (fv_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_without_rel _ _ _ |- _ => apply (fv_without_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_v _ |- _ => apply (is_v_swap swA swB) in Hx; revert Hx
           | Hx : dom_rel _ _ |- _ => apply (dom_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_nv _ |- _ => apply (is_nv_swap swA swB) in Hx; revert Hx
           | Hx : evaluates _ _ |- _ => apply (evaluates_swap swA swB) in Hx; revert Hx
           | Hx : extend_rel _ _ _ _ |- _ => apply (extend_rel_swap swA swB) in Hx; revert Hx
           end; intros;
    pose proof (IfTrue (Stlc_t_swap swA swB t_2) (Stlc_t_swap swA swB t_3)) as K0; redex_maps;
    apply K0; clear K0;
    first [ eassumption
          | rewrite ?Forall_map;
            match goal with
            | HF : Forall _ ?g |- Forall _ ?g =>
                solve [ eapply Forall_impl; [ | exact HF ]; intros e He; first [ exact He | apply (subst_rel_swap swA swB) in He; exact He | apply (fv_rel_swap swA swB) in He; exact He | apply (fv_without_rel_swap swA swB) in He; exact He | apply (is_v_swap swA swB) in He; exact He | apply (dom_rel_swap swA swB) in He; exact He | apply (is_nv_swap swA swB) in He; exact He | apply (evaluates_swap swA swB) in He; exact He | apply (extend_rel_swap swA swB) in He; exact He ] ]
            end
          | intro Kx; apply Stlc_x_swap_inj in Kx; contradiction
          | intro Kx; apply Stlc_x_swap_in_swap in Kx; contradiction
          | match goal with Hx : In ?e ?l |- In _ (map ?F ?l) => exact (in_map F l e Hx) end ].
  - repeat match goal with
           | Hx : subst_rel _ _ _ _ |- _ => apply (subst_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_rel _ _ |- _ => apply (fv_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_without_rel _ _ _ |- _ => apply (fv_without_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_v _ |- _ => apply (is_v_swap swA swB) in Hx; revert Hx
           | Hx : dom_rel _ _ |- _ => apply (dom_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_nv _ |- _ => apply (is_nv_swap swA swB) in Hx; revert Hx
           | Hx : evaluates _ _ |- _ => apply (evaluates_swap swA swB) in Hx; revert Hx
           | Hx : extend_rel _ _ _ _ |- _ => apply (extend_rel_swap swA swB) in Hx; revert Hx
           end; intros;
    pose proof (IfFalse (Stlc_t_swap swA swB t_2) (Stlc_t_swap swA swB t_3)) as K0; redex_maps;
    apply K0; clear K0;
    first [ eassumption
          | rewrite ?Forall_map;
            match goal with
            | HF : Forall _ ?g |- Forall _ ?g =>
                solve [ eapply Forall_impl; [ | exact HF ]; intros e He; first [ exact He | apply (subst_rel_swap swA swB) in He; exact He | apply (fv_rel_swap swA swB) in He; exact He | apply (fv_without_rel_swap swA swB) in He; exact He | apply (is_v_swap swA swB) in He; exact He | apply (dom_rel_swap swA swB) in He; exact He | apply (is_nv_swap swA swB) in He; exact He | apply (evaluates_swap swA swB) in He; exact He | apply (extend_rel_swap swA swB) in He; exact He ] ]
            end
          | intro Kx; apply Stlc_x_swap_inj in Kx; contradiction
          | intro Kx; apply Stlc_x_swap_in_swap in Kx; contradiction
          | match goal with Hx : In ?e ?l |- In _ (map ?F ?l) => exact (in_map F l e Hx) end ].
  - repeat match goal with
           | Hx : subst_rel _ _ _ _ |- _ => apply (subst_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_rel _ _ |- _ => apply (fv_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_without_rel _ _ _ |- _ => apply (fv_without_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_v _ |- _ => apply (is_v_swap swA swB) in Hx; revert Hx
           | Hx : dom_rel _ _ |- _ => apply (dom_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_nv _ |- _ => apply (is_nv_swap swA swB) in Hx; revert Hx
           | Hx : evaluates _ _ |- _ => apply (evaluates_swap swA swB) in Hx; revert Hx
           | Hx : extend_rel _ _ _ _ |- _ => apply (extend_rel_swap swA swB) in Hx; revert Hx
           end; intros;
    pose proof (ProjRcd (map (fun e => ((fst e), (Stlc_t_swap swA swB (snd e)))) l_2v_2s) (map (fun e => ((fst e), (Stlc_t_swap swA swB (snd e)))) l_1v_1s) l (Stlc_t_swap swA swB v)) as K0; redex_maps;
    apply K0; clear K0;
    first [ eassumption
          | rewrite ?Forall_map;
            match goal with
            | HF : Forall _ ?g |- Forall _ ?g =>
                solve [ eapply Forall_impl; [ | exact HF ]; intros e He; first [ exact He | apply (subst_rel_swap swA swB) in He; exact He | apply (fv_rel_swap swA swB) in He; exact He | apply (fv_without_rel_swap swA swB) in He; exact He | apply (is_v_swap swA swB) in He; exact He | apply (dom_rel_swap swA swB) in He; exact He | apply (is_nv_swap swA swB) in He; exact He | apply (evaluates_swap swA swB) in He; exact He | apply (extend_rel_swap swA swB) in He; exact He ] ]
            end
          | intro Kx; apply Stlc_x_swap_inj in Kx; contradiction
          | intro Kx; apply Stlc_x_swap_in_swap in Kx; contradiction
          | match goal with Hx : In ?e ?l |- In _ (map ?F ?l) => exact (in_map F l e Hx) end ].
  - repeat match goal with
           | Hx : subst_rel _ _ _ _ |- _ => apply (subst_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_rel _ _ |- _ => apply (fv_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_without_rel _ _ _ |- _ => apply (fv_without_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_v _ |- _ => apply (is_v_swap swA swB) in Hx; revert Hx
           | Hx : dom_rel _ _ |- _ => apply (dom_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_nv _ |- _ => apply (is_nv_swap swA swB) in Hx; revert Hx
           | Hx : evaluates _ _ |- _ => apply (evaluates_swap swA swB) in Hx; revert Hx
           | Hx : extend_rel _ _ _ _ |- _ => apply (extend_rel_swap swA swB) in Hx; revert Hx
           end; intros;
    pose proof (UpBool (Stlc_t_swap swA swB v)) as K0; redex_maps;
    apply K0; clear K0;
    first [ eassumption
          | rewrite ?Forall_map;
            match goal with
            | HF : Forall _ ?g |- Forall _ ?g =>
                solve [ eapply Forall_impl; [ | exact HF ]; intros e He; first [ exact He | apply (subst_rel_swap swA swB) in He; exact He | apply (fv_rel_swap swA swB) in He; exact He | apply (fv_without_rel_swap swA swB) in He; exact He | apply (is_v_swap swA swB) in He; exact He | apply (dom_rel_swap swA swB) in He; exact He | apply (is_nv_swap swA swB) in He; exact He | apply (evaluates_swap swA swB) in He; exact He | apply (extend_rel_swap swA swB) in He; exact He ] ]
            end
          | intro Kx; apply Stlc_x_swap_inj in Kx; contradiction
          | intro Kx; apply Stlc_x_swap_in_swap in Kx; contradiction
          | match goal with Hx : In ?e ?l |- In _ (map ?F ?l) => exact (in_map F l e Hx) end ].
  - repeat match goal with
           | Hx : subst_rel _ _ _ _ |- _ => apply (subst_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_rel _ _ |- _ => apply (fv_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_without_rel _ _ _ |- _ => apply (fv_without_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_v _ |- _ => apply (is_v_swap swA swB) in Hx; revert Hx
           | Hx : dom_rel _ _ |- _ => apply (dom_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_nv _ |- _ => apply (is_nv_swap swA swB) in Hx; revert Hx
           | Hx : evaluates _ _ |- _ => apply (evaluates_swap swA swB) in Hx; revert Hx
           | Hx : extend_rel _ _ _ _ |- _ => apply (extend_rel_swap swA swB) in Hx; revert Hx
           end; intros;
    pose proof (UpNat (Stlc_t_swap swA swB v)) as K0; redex_maps;
    apply K0; clear K0;
    first [ eassumption
          | rewrite ?Forall_map;
            match goal with
            | HF : Forall _ ?g |- Forall _ ?g =>
                solve [ eapply Forall_impl; [ | exact HF ]; intros e He; first [ exact He | apply (subst_rel_swap swA swB) in He; exact He | apply (fv_rel_swap swA swB) in He; exact He | apply (fv_without_rel_swap swA swB) in He; exact He | apply (is_v_swap swA swB) in He; exact He | apply (dom_rel_swap swA swB) in He; exact He | apply (is_nv_swap swA swB) in He; exact He | apply (evaluates_swap swA swB) in He; exact He | apply (extend_rel_swap swA swB) in He; exact He ] ]
            end
          | intro Kx; apply Stlc_x_swap_inj in Kx; contradiction
          | intro Kx; apply Stlc_x_swap_in_swap in Kx; contradiction
          | match goal with Hx : In ?e ?l |- In _ (map ?F ?l) => exact (in_map F l e Hx) end ].
  - repeat match goal with
           | Hx : subst_rel _ _ _ _ |- _ => apply (subst_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_rel _ _ |- _ => apply (fv_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_without_rel _ _ _ |- _ => apply (fv_without_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_v _ |- _ => apply (is_v_swap swA swB) in Hx; revert Hx
           | Hx : dom_rel _ _ |- _ => apply (dom_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_nv _ |- _ => apply (is_nv_swap swA swB) in Hx; revert Hx
           | Hx : evaluates _ _ |- _ => apply (evaluates_swap swA swB) in Hx; revert Hx
           | Hx : extend_rel _ _ _ _ |- _ => apply (extend_rel_swap swA swB) in Hx; revert Hx
           end; intros;
    pose proof (AppUp (Stlc_t_swap swA swB v_1) T_1 T_2 (Stlc_t_swap swA swB v_2)) as K0; redex_maps;
    apply K0; clear K0;
    first [ eassumption
          | rewrite ?Forall_map;
            match goal with
            | HF : Forall _ ?g |- Forall _ ?g =>
                solve [ eapply Forall_impl; [ | exact HF ]; intros e He; first [ exact He | apply (subst_rel_swap swA swB) in He; exact He | apply (fv_rel_swap swA swB) in He; exact He | apply (fv_without_rel_swap swA swB) in He; exact He | apply (is_v_swap swA swB) in He; exact He | apply (dom_rel_swap swA swB) in He; exact He | apply (is_nv_swap swA swB) in He; exact He | apply (evaluates_swap swA swB) in He; exact He | apply (extend_rel_swap swA swB) in He; exact He ] ]
            end
          | intro Kx; apply Stlc_x_swap_inj in Kx; contradiction
          | intro Kx; apply Stlc_x_swap_in_swap in Kx; contradiction
          | match goal with Hx : In ?e ?l |- In _ (map ?F ?l) => exact (in_map F l e Hx) end ].
  - repeat match goal with
           | Hx : subst_rel _ _ _ _ |- _ => apply (subst_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_rel _ _ |- _ => apply (fv_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_without_rel _ _ _ |- _ => apply (fv_without_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_v _ |- _ => apply (is_v_swap swA swB) in Hx; revert Hx
           | Hx : dom_rel _ _ |- _ => apply (dom_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_nv _ |- _ => apply (is_nv_swap swA swB) in Hx; revert Hx
           | Hx : evaluates _ _ |- _ => apply (evaluates_swap swA swB) in Hx; revert Hx
           | Hx : extend_rel _ _ _ _ |- _ => apply (extend_rel_swap swA swB) in Hx; revert Hx
           end; intros;
    pose proof (ProjUp l_1T_1s (Stlc_t_swap swA swB v) l T) as K0; redex_maps;
    apply K0; clear K0;
    first [ eassumption
          | rewrite ?Forall_map;
            match goal with
            | HF : Forall _ ?g |- Forall _ ?g =>
                solve [ eapply Forall_impl; [ | exact HF ]; intros e He; first [ exact He | apply (subst_rel_swap swA swB) in He; exact He | apply (fv_rel_swap swA swB) in He; exact He | apply (fv_without_rel_swap swA swB) in He; exact He | apply (is_v_swap swA swB) in He; exact He | apply (dom_rel_swap swA swB) in He; exact He | apply (is_nv_swap swA swB) in He; exact He | apply (evaluates_swap swA swB) in He; exact He | apply (extend_rel_swap swA swB) in He; exact He ] ]
            end
          | intro Kx; apply Stlc_x_swap_inj in Kx; contradiction
          | intro Kx; apply Stlc_x_swap_in_swap in Kx; contradiction
          | match goal with Hx : In ?e ?l |- In _ (map ?F ?l) => exact (in_map F l e Hx) end ].
  - repeat match goal with
           | Hx : subst_rel _ _ _ _ |- _ => apply (subst_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_rel _ _ |- _ => apply (fv_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_without_rel _ _ _ |- _ => apply (fv_without_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_v _ |- _ => apply (is_v_swap swA swB) in Hx; revert Hx
           | Hx : dom_rel _ _ |- _ => apply (dom_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_nv _ |- _ => apply (is_nv_swap swA swB) in Hx; revert Hx
           | Hx : evaluates _ _ |- _ => apply (evaluates_swap swA swB) in Hx; revert Hx
           | Hx : extend_rel _ _ _ _ |- _ => apply (extend_rel_swap swA swB) in Hx; revert Hx
           end; intros;
    pose proof (steps_in_2 (Stlc_t_swap swA swB t_91) (Stlc_t_swap swA swB t_1) (Stlc_t_swap swA swB t_92)) as K0; redex_maps;
    apply K0; clear K0;
    first [ eassumption
          | rewrite ?Forall_map;
            match goal with
            | HF : Forall _ ?g |- Forall _ ?g =>
                solve [ eapply Forall_impl; [ | exact HF ]; intros e He; first [ exact He | apply (subst_rel_swap swA swB) in He; exact He | apply (fv_rel_swap swA swB) in He; exact He | apply (fv_without_rel_swap swA swB) in He; exact He | apply (is_v_swap swA swB) in He; exact He | apply (dom_rel_swap swA swB) in He; exact He | apply (is_nv_swap swA swB) in He; exact He | apply (evaluates_swap swA swB) in He; exact He | apply (extend_rel_swap swA swB) in He; exact He ] ]
            end
          | intro Kx; apply Stlc_x_swap_inj in Kx; contradiction
          | intro Kx; apply Stlc_x_swap_in_swap in Kx; contradiction
          | match goal with Hx : In ?e ?l |- In _ (map ?F ?l) => exact (in_map F l e Hx) end ].
  - repeat match goal with
           | Hx : subst_rel _ _ _ _ |- _ => apply (subst_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_rel _ _ |- _ => apply (fv_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_without_rel _ _ _ |- _ => apply (fv_without_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_v _ |- _ => apply (is_v_swap swA swB) in Hx; revert Hx
           | Hx : dom_rel _ _ |- _ => apply (dom_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_nv _ |- _ => apply (is_nv_swap swA swB) in Hx; revert Hx
           | Hx : evaluates _ _ |- _ => apply (evaluates_swap swA swB) in Hx; revert Hx
           | Hx : extend_rel _ _ _ _ |- _ => apply (extend_rel_swap swA swB) in Hx; revert Hx
           end; intros;
    pose proof (steps_in_3 (Stlc_t_swap swA swB v_1) (Stlc_t_swap swA swB t_91) (Stlc_t_swap swA swB t_92)) as K0; redex_maps;
    apply K0; clear K0;
    first [ eassumption
          | rewrite ?Forall_map;
            match goal with
            | HF : Forall _ ?g |- Forall _ ?g =>
                solve [ eapply Forall_impl; [ | exact HF ]; intros e He; first [ exact He | apply (subst_rel_swap swA swB) in He; exact He | apply (fv_rel_swap swA swB) in He; exact He | apply (fv_without_rel_swap swA swB) in He; exact He | apply (is_v_swap swA swB) in He; exact He | apply (dom_rel_swap swA swB) in He; exact He | apply (is_nv_swap swA swB) in He; exact He | apply (evaluates_swap swA swB) in He; exact He | apply (extend_rel_swap swA swB) in He; exact He ] ]
            end
          | intro Kx; apply Stlc_x_swap_inj in Kx; contradiction
          | intro Kx; apply Stlc_x_swap_in_swap in Kx; contradiction
          | match goal with Hx : In ?e ?l |- In _ (map ?F ?l) => exact (in_map F l e Hx) end ].
  - repeat match goal with
           | Hx : subst_rel _ _ _ _ |- _ => apply (subst_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_rel _ _ |- _ => apply (fv_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_without_rel _ _ _ |- _ => apply (fv_without_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_v _ |- _ => apply (is_v_swap swA swB) in Hx; revert Hx
           | Hx : dom_rel _ _ |- _ => apply (dom_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_nv _ |- _ => apply (is_nv_swap swA swB) in Hx; revert Hx
           | Hx : evaluates _ _ |- _ => apply (evaluates_swap swA swB) in Hx; revert Hx
           | Hx : extend_rel _ _ _ _ |- _ => apply (extend_rel_swap swA swB) in Hx; revert Hx
           end; intros;
    pose proof (steps_in_4 (Stlc_t_swap swA swB t_91) (Stlc_t_swap swA swB t_92)) as K0; redex_maps;
    apply K0; clear K0;
    first [ eassumption
          | rewrite ?Forall_map;
            match goal with
            | HF : Forall _ ?g |- Forall _ ?g =>
                solve [ eapply Forall_impl; [ | exact HF ]; intros e He; first [ exact He | apply (subst_rel_swap swA swB) in He; exact He | apply (fv_rel_swap swA swB) in He; exact He | apply (fv_without_rel_swap swA swB) in He; exact He | apply (is_v_swap swA swB) in He; exact He | apply (dom_rel_swap swA swB) in He; exact He | apply (is_nv_swap swA swB) in He; exact He | apply (evaluates_swap swA swB) in He; exact He | apply (extend_rel_swap swA swB) in He; exact He ] ]
            end
          | intro Kx; apply Stlc_x_swap_inj in Kx; contradiction
          | intro Kx; apply Stlc_x_swap_in_swap in Kx; contradiction
          | match goal with Hx : In ?e ?l |- In _ (map ?F ?l) => exact (in_map F l e Hx) end ].
  - repeat match goal with
           | Hx : subst_rel _ _ _ _ |- _ => apply (subst_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_rel _ _ |- _ => apply (fv_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_without_rel _ _ _ |- _ => apply (fv_without_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_v _ |- _ => apply (is_v_swap swA swB) in Hx; revert Hx
           | Hx : dom_rel _ _ |- _ => apply (dom_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_nv _ |- _ => apply (is_nv_swap swA swB) in Hx; revert Hx
           | Hx : evaluates _ _ |- _ => apply (evaluates_swap swA swB) in Hx; revert Hx
           | Hx : extend_rel _ _ _ _ |- _ => apply (extend_rel_swap swA swB) in Hx; revert Hx
           end; intros;
    pose proof (steps_in_5 (Stlc_t_swap swA swB t_91) (Stlc_t_swap swA swB t_1) (Stlc_t_swap swA swB t_2) (Stlc_t_swap swA swB t_92)) as K0; redex_maps;
    apply K0; clear K0;
    first [ eassumption
          | rewrite ?Forall_map;
            match goal with
            | HF : Forall _ ?g |- Forall _ ?g =>
                solve [ eapply Forall_impl; [ | exact HF ]; intros e He; first [ exact He | apply (subst_rel_swap swA swB) in He; exact He | apply (fv_rel_swap swA swB) in He; exact He | apply (fv_without_rel_swap swA swB) in He; exact He | apply (is_v_swap swA swB) in He; exact He | apply (dom_rel_swap swA swB) in He; exact He | apply (is_nv_swap swA swB) in He; exact He | apply (evaluates_swap swA swB) in He; exact He | apply (extend_rel_swap swA swB) in He; exact He ] ]
            end
          | intro Kx; apply Stlc_x_swap_inj in Kx; contradiction
          | intro Kx; apply Stlc_x_swap_in_swap in Kx; contradiction
          | match goal with Hx : In ?e ?l |- In _ (map ?F ?l) => exact (in_map F l e Hx) end ].
  - repeat match goal with
           | Hx : subst_rel _ _ _ _ |- _ => apply (subst_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_rel _ _ |- _ => apply (fv_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_without_rel _ _ _ |- _ => apply (fv_without_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_v _ |- _ => apply (is_v_swap swA swB) in Hx; revert Hx
           | Hx : dom_rel _ _ |- _ => apply (dom_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_nv _ |- _ => apply (is_nv_swap swA swB) in Hx; revert Hx
           | Hx : evaluates _ _ |- _ => apply (evaluates_swap swA swB) in Hx; revert Hx
           | Hx : extend_rel _ _ _ _ |- _ => apply (extend_rel_swap swA swB) in Hx; revert Hx
           end; intros;
    pose proof (steps_in_6 (map (fun e => ((fst e), (Stlc_t_swap swA swB (snd e)))) l_1v_2s) (map (fun e => ((fst e), (Stlc_t_swap swA swB (snd e)))) l_4t_5s) l_3 (Stlc_t_swap swA swB t_91) (Stlc_t_swap swA swB t_92)) as K0; redex_maps;
    apply K0; clear K0;
    first [ eassumption
          | rewrite ?Forall_map;
            match goal with
            | HF : Forall _ ?g |- Forall _ ?g =>
                solve [ eapply Forall_impl; [ | exact HF ]; intros e He; first [ exact He | apply (subst_rel_swap swA swB) in He; exact He | apply (fv_rel_swap swA swB) in He; exact He | apply (fv_without_rel_swap swA swB) in He; exact He | apply (is_v_swap swA swB) in He; exact He | apply (dom_rel_swap swA swB) in He; exact He | apply (is_nv_swap swA swB) in He; exact He | apply (evaluates_swap swA swB) in He; exact He | apply (extend_rel_swap swA swB) in He; exact He ] ]
            end
          | intro Kx; apply Stlc_x_swap_inj in Kx; contradiction
          | intro Kx; apply Stlc_x_swap_in_swap in Kx; contradiction
          | match goal with Hx : In ?e ?l |- In _ (map ?F ?l) => exact (in_map F l e Hx) end ].
  - repeat match goal with
           | Hx : subst_rel _ _ _ _ |- _ => apply (subst_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_rel _ _ |- _ => apply (fv_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_without_rel _ _ _ |- _ => apply (fv_without_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_v _ |- _ => apply (is_v_swap swA swB) in Hx; revert Hx
           | Hx : dom_rel _ _ |- _ => apply (dom_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_nv _ |- _ => apply (is_nv_swap swA swB) in Hx; revert Hx
           | Hx : evaluates _ _ |- _ => apply (evaluates_swap swA swB) in Hx; revert Hx
           | Hx : extend_rel _ _ _ _ |- _ => apply (extend_rel_swap swA swB) in Hx; revert Hx
           end; intros;
    pose proof (steps_in_7 (Stlc_t_swap swA swB t_91) l_1 (Stlc_t_swap swA swB t_92)) as K0; redex_maps;
    apply K0; clear K0;
    first [ eassumption
          | rewrite ?Forall_map;
            match goal with
            | HF : Forall _ ?g |- Forall _ ?g =>
                solve [ eapply Forall_impl; [ | exact HF ]; intros e He; first [ exact He | apply (subst_rel_swap swA swB) in He; exact He | apply (fv_rel_swap swA swB) in He; exact He | apply (fv_without_rel_swap swA swB) in He; exact He | apply (is_v_swap swA swB) in He; exact He | apply (dom_rel_swap swA swB) in He; exact He | apply (is_nv_swap swA swB) in He; exact He | apply (evaluates_swap swA swB) in He; exact He | apply (extend_rel_swap swA swB) in He; exact He ] ]
            end
          | intro Kx; apply Stlc_x_swap_inj in Kx; contradiction
          | intro Kx; apply Stlc_x_swap_in_swap in Kx; contradiction
          | match goal with Hx : In ?e ?l |- In _ (map ?F ?l) => exact (in_map F l e Hx) end ].
  - repeat match goal with
           | Hx : subst_rel _ _ _ _ |- _ => apply (subst_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_rel _ _ |- _ => apply (fv_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_without_rel _ _ _ |- _ => apply (fv_without_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_v _ |- _ => apply (is_v_swap swA swB) in Hx; revert Hx
           | Hx : dom_rel _ _ |- _ => apply (dom_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_nv _ |- _ => apply (is_nv_swap swA swB) in Hx; revert Hx
           | Hx : evaluates _ _ |- _ => apply (evaluates_swap swA swB) in Hx; revert Hx
           | Hx : extend_rel _ _ _ _ |- _ => apply (extend_rel_swap swA swB) in Hx; revert Hx
           end; intros;
    pose proof (steps_in_8 (Stlc_t_swap swA swB t_91) T_1 (Stlc_t_swap swA swB t_92)) as K0; redex_maps;
    apply K0; clear K0;
    first [ eassumption
          | rewrite ?Forall_map;
            match goal with
            | HF : Forall _ ?g |- Forall _ ?g =>
                solve [ eapply Forall_impl; [ | exact HF ]; intros e He; first [ exact He | apply (subst_rel_swap swA swB) in He; exact He | apply (fv_rel_swap swA swB) in He; exact He | apply (fv_without_rel_swap swA swB) in He; exact He | apply (is_v_swap swA swB) in He; exact He | apply (dom_rel_swap swA swB) in He; exact He | apply (is_nv_swap swA swB) in He; exact He | apply (evaluates_swap swA swB) in He; exact He | apply (extend_rel_swap swA swB) in He; exact He ] ]
            end
          | intro Kx; apply Stlc_x_swap_inj in Kx; contradiction
          | intro Kx; apply Stlc_x_swap_in_swap in Kx; contradiction
          | match goal with Hx : In ?e ?l |- In _ (map ?F ?l) => exact (in_map F l e Hx) end ].
  - eapply steps_alpha; [ first [ apply Stlc_t_aeq_swap ]; eassumption .. | eassumption ].
Qed.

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
  | T_App : forall (Γ : Stlc_Γ) (t_1 t_2 : Stlc_t) (T_12 T_11 T_2 : Stlc_T),
      types Γ t_1 (T_arrow T_11 T_12) ->
      types Γ t_2 T_2 ->
      sub T_2 T_11 ->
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
  | T_Rcd : forall (ltTs : list (Stlc_l * Stlc_t * Stlc_T)) (Γ : Stlc_Γ),
      Forall (fun e => types Γ (snd (fst e)) (snd e)) ltTs ->
      types Γ (t_record (map (fun e => ((fst (fst e)), (snd (fst e)))) ltTs)) (T_Fields (map (fun e => ((fst (fst e)), (snd e))) ltTs))
  | T_Proj : forall (Γ : Stlc_Γ) (t : Stlc_t) (l : Stlc_l) (T T_1 : Stlc_T),
      types Γ t T_1 ->
      lookup T_1 l T ->
      types Γ (t_dot t l) T
  | T_Up : forall (Γ : Stlc_Γ) (t : Stlc_t) (T T_1 : Stlc_T),
      types Γ t T_1 ->
      sub T_1 T ->
      types Γ (t_up t T) T
  | types_alpha : forall (a1 : Stlc_Γ) (a2 a2' : Stlc_t) (a3 : Stlc_T),
      Stlc_t_aeq a2 a2' ->
      types a1 a2' a3 ->
      types a1 a2 a3
.

Lemma types_ind' : forall (P : Stlc_Γ -> Stlc_t -> Stlc_T -> Prop),
  (forall (Γ : Stlc_Γ) (x : Stlc_x) (T : Stlc_T), In (x, T) Γ -> P Γ (t_x x) T) ->
  (forall (Γ : Stlc_Γ) (x : Stlc_x) (T_1 : Stlc_T) (t_2 : Stlc_t) (T_2 : Stlc_T) (r1 : Stlc_xs) (r2 : Stlc_Γ), dom_rel Γ r1 -> extend_rel Γ x T_1 r2 -> ~ In x r1 -> types r2 t_2 T_2 -> P r2 t_2 T_2 -> P Γ (t_lam x T_1 t_2) (T_arrow T_1 T_2)) ->
  (forall (Γ : Stlc_Γ) (t_1 t_2 : Stlc_t) (T_12 T_11 T_2 : Stlc_T), types Γ t_1 (T_arrow T_11 T_12) -> P Γ t_1 (T_arrow T_11 T_12) -> types Γ t_2 T_2 -> P Γ t_2 T_2 -> sub T_2 T_11 -> P Γ (t_app t_1 t_2) T_12) ->
  (forall (Γ : Stlc_Γ), P Γ t_true T_Bool) ->
  (forall (Γ : Stlc_Γ), P Γ t_false T_Bool) ->
  (forall (Γ : Stlc_Γ), P Γ t_zero T_Nat) ->
  (forall (Γ : Stlc_Γ) (t_1 : Stlc_t), types Γ t_1 T_Nat -> P Γ t_1 T_Nat -> P Γ (t_succ t_1) T_Nat) ->
  (forall (Γ : Stlc_Γ) (t_1 t_2 t_3 : Stlc_t) (T : Stlc_T), types Γ t_1 T_Bool -> P Γ t_1 T_Bool -> types Γ t_2 T -> P Γ t_2 T -> types Γ t_3 T -> P Γ t_3 T -> P Γ (t_if t_1 t_2 t_3) T) ->
  (forall (ltTs : list (Stlc_l * Stlc_t * Stlc_T)) (Γ : Stlc_Γ), Forall (fun e => types Γ (snd (fst e)) (snd e)) ltTs -> Forall (fun e => P Γ (snd (fst e)) (snd e)) ltTs -> P Γ (t_record (map (fun e => ((fst (fst e)), (snd (fst e)))) ltTs)) (T_Fields (map (fun e => ((fst (fst e)), (snd e))) ltTs))) ->
  (forall (Γ : Stlc_Γ) (t : Stlc_t) (l : Stlc_l) (T T_1 : Stlc_T), types Γ t T_1 -> P Γ t T_1 -> lookup T_1 l T -> P Γ (t_dot t l) T) ->
  (forall (Γ : Stlc_Γ) (t : Stlc_t) (T T_1 : Stlc_T), types Γ t T_1 -> P Γ t T_1 -> sub T_1 T -> P Γ (t_up t T) T) ->
  (forall (a1 : Stlc_Γ) (a2 a2' : Stlc_t) (a3 : Stlc_T), Stlc_t_aeq a2 a2' -> types a1 a2' a3 -> P a1 a2' a3 -> P a1 a2 a3) ->
  forall i1 i2 i3, types i1 i2 i3 -> P i1 i2 i3.
Proof.
  intros P H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12. fix IH 4. intros i1 i2 i3 H. destruct H.
  all: [> eapply H1; first [ eassumption | match goal with HF : Forall _ ?l |- Forall _ ?l => repeat match goal with HO : Forall _ l |- _ => assert_fails (constr_eq HO HF); clear HO end; induction HF; constructor; [ apply IH; assumption | assumption ] end | apply IH; assumption ]
        | eapply H2; first [ eassumption | match goal with HF : Forall _ ?l |- Forall _ ?l => repeat match goal with HO : Forall _ l |- _ => assert_fails (constr_eq HO HF); clear HO end; induction HF; constructor; [ apply IH; assumption | assumption ] end | apply IH; assumption ]
        | eapply H3; first [ eassumption | match goal with HF : Forall _ ?l |- Forall _ ?l => repeat match goal with HO : Forall _ l |- _ => assert_fails (constr_eq HO HF); clear HO end; induction HF; constructor; [ apply IH; assumption | assumption ] end | apply IH; assumption ]
        | eapply H4; first [ eassumption | match goal with HF : Forall _ ?l |- Forall _ ?l => repeat match goal with HO : Forall _ l |- _ => assert_fails (constr_eq HO HF); clear HO end; induction HF; constructor; [ apply IH; assumption | assumption ] end | apply IH; assumption ]
        | eapply H5; first [ eassumption | match goal with HF : Forall _ ?l |- Forall _ ?l => repeat match goal with HO : Forall _ l |- _ => assert_fails (constr_eq HO HF); clear HO end; induction HF; constructor; [ apply IH; assumption | assumption ] end | apply IH; assumption ]
        | eapply H6; first [ eassumption | match goal with HF : Forall _ ?l |- Forall _ ?l => repeat match goal with HO : Forall _ l |- _ => assert_fails (constr_eq HO HF); clear HO end; induction HF; constructor; [ apply IH; assumption | assumption ] end | apply IH; assumption ]
        | eapply H7; first [ eassumption | match goal with HF : Forall _ ?l |- Forall _ ?l => repeat match goal with HO : Forall _ l |- _ => assert_fails (constr_eq HO HF); clear HO end; induction HF; constructor; [ apply IH; assumption | assumption ] end | apply IH; assumption ]
        | eapply H8; first [ eassumption | match goal with HF : Forall _ ?l |- Forall _ ?l => repeat match goal with HO : Forall _ l |- _ => assert_fails (constr_eq HO HF); clear HO end; induction HF; constructor; [ apply IH; assumption | assumption ] end | apply IH; assumption ]
        | eapply H9; first [ eassumption | match goal with HF : Forall _ ?l |- Forall _ ?l => repeat match goal with HO : Forall _ l |- _ => assert_fails (constr_eq HO HF); clear HO end; induction HF; constructor; [ apply IH; assumption | assumption ] end | apply IH; assumption ]
        | eapply H10; first [ eassumption | match goal with HF : Forall _ ?l |- Forall _ ?l => repeat match goal with HO : Forall _ l |- _ => assert_fails (constr_eq HO HF); clear HO end; induction HF; constructor; [ apply IH; assumption | assumption ] end | apply IH; assumption ]
        | eapply H11; first [ eassumption | match goal with HF : Forall _ ?l |- Forall _ ?l => repeat match goal with HO : Forall _ l |- _ => assert_fails (constr_eq HO HF); clear HO end; induction HF; constructor; [ apply IH; assumption | assumption ] end | apply IH; assumption ]
        | eapply H12; first [ eassumption | match goal with HF : Forall _ ?l |- Forall _ ?l => repeat match goal with HO : Forall _ l |- _ => assert_fails (constr_eq HO HF); clear HO end; induction HF; constructor; [ apply IH; assumption | assumption ] end | apply IH; assumption ] ].
Qed.

Lemma types_inv_t_lam : forall a1 a3 p1 p2 p3,
  types a1 (t_lam p1 p2 p3) a3 ->
  (exists (x : Stlc_x) (T_1 : Stlc_T) (t_2 : Stlc_t) (T_2 : Stlc_T) (r1 : Stlc_xs) (r2 : Stlc_Γ), Stlc_t_aeq (t_lam p1 p2 p3) (t_lam x T_1 t_2) /\ a3 = (T_arrow T_1 T_2) /\ dom_rel a1 r1 /\ extend_rel a1 x T_1 r2 /\ ~ In x r1 /\ types r2 t_2 T_2).
Proof.
  intros a1 a3 p1 p2 p3 H. remember (t_lam p1 p2 p3) as u eqn:E. revert p1 p2 p3 E.
  induction H; intros p1 p2 p3 E; try discriminate.
  all: first
    [ (* a derivation that ends in the rule for bound names *)
      subst;
      match goal with
      | A : Stlc_t_aeq (t_lam _ _ _) _ |- _ =>
          let A0 := fresh "A0" in
          pose proof A as A0; inversion A; subst;
          specialize (IHtypes _ _ _ eq_refl);
          repeat match goal with
                 | D : False |- _ => destruct D
                 | D : _ \/ _ |- _ => destruct D
                 | D : exists _, _ |- _ => destruct D
                 | D : _ /\ _ |- _ => destruct D
                 end;
          first [ idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end;
                    first [ solve [ etransitivity; [ exact A0 | eassumption ] ]
                          | solve [ etransitivity; [ eassumption | eassumption ] ]
                          | eassumption | reflexivity ] ] ]
      end
    | (* a derivation that ends in a rule for this form *)
      inversion E; subst;
      first [ idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end; first [ eassumption | reflexivity ] ] ] ].
Qed.

Lemma types_inv_t_x : forall a1 a3 p1,
  types a1 (t_x p1) a3 ->
  (In (p1, a3) a1).
Proof.
  intros a1 a3 p1 H. remember (t_x p1) as u eqn:E. revert p1 E.
  induction H; intros p1 E; try discriminate.
  all: first
    [ (* a derivation that ends in the rule for bound names *)
      subst;
      match goal with A : Stlc_t_aeq (t_x _) _ |- _ => inversion A; subst; clear A end;
      specialize (IHtypes _ eq_refl);
      repeat match goal with
             | D : False |- _ => destruct D
             | D : _ \/ _ |- _ => destruct D
             | D : exists _, _ |- _ => destruct D
             | D : _ /\ _ |- _ => destruct D
             end;
      subst;
      first [ idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end;
                      first [ eassumption | reflexivity
                            | solve [ repeat first [ eassumption | reflexivity | symmetry; eassumption
                                                   | etransitivity; [ eassumption | ] ] ]
                              | solve [ eapply subst_rel_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ]
                              | solve [ eapply fv_rel_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ]
                              | solve [ eapply steps_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ]
                              | solve [ eapply types_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ]
                              | solve [ eapply evaluates_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ] ] ] ]
    | (* a derivation that ends in a rule for this form *)
      inversion E; subst;
      first [ idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end; first [ eassumption | reflexivity ] ] ] ].
Qed.

Lemma types_inv_t_true : forall a1 a3,
  types a1 t_true a3 ->
  (a3 = T_Bool).
Proof.
  intros a1 a3 H. remember t_true as u eqn:E. revert E.
  induction H; intros E; try discriminate.
  all: first
    [ (* a derivation that ends in the rule for bound names *)
      subst;
      match goal with A : Stlc_t_aeq t_true _ |- _ => inversion A; subst; clear A end;
      specialize (IHtypes eq_refl);
      repeat match goal with
             | D : False |- _ => destruct D
             | D : _ \/ _ |- _ => destruct D
             | D : exists _, _ |- _ => destruct D
             | D : _ /\ _ |- _ => destruct D
             end;
      subst;
      first [ idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end;
                      first [ eassumption | reflexivity
                            | solve [ repeat first [ eassumption | reflexivity | symmetry; eassumption
                                                   | etransitivity; [ eassumption | ] ] ]
                              | solve [ eapply subst_rel_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ]
                              | solve [ eapply fv_rel_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ]
                              | solve [ eapply steps_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ]
                              | solve [ eapply types_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ]
                              | solve [ eapply evaluates_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ] ] ] ]
    | (* a derivation that ends in a rule for this form *)
      inversion E; subst;
      first [ idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end; first [ eassumption | reflexivity ] ] ] ].
Qed.

Lemma types_inv_t_false : forall a1 a3,
  types a1 t_false a3 ->
  (a3 = T_Bool).
Proof.
  intros a1 a3 H. remember t_false as u eqn:E. revert E.
  induction H; intros E; try discriminate.
  all: first
    [ (* a derivation that ends in the rule for bound names *)
      subst;
      match goal with A : Stlc_t_aeq t_false _ |- _ => inversion A; subst; clear A end;
      specialize (IHtypes eq_refl);
      repeat match goal with
             | D : False |- _ => destruct D
             | D : _ \/ _ |- _ => destruct D
             | D : exists _, _ |- _ => destruct D
             | D : _ /\ _ |- _ => destruct D
             end;
      subst;
      first [ idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end;
                      first [ eassumption | reflexivity
                            | solve [ repeat first [ eassumption | reflexivity | symmetry; eassumption
                                                   | etransitivity; [ eassumption | ] ] ]
                              | solve [ eapply subst_rel_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ]
                              | solve [ eapply fv_rel_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ]
                              | solve [ eapply steps_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ]
                              | solve [ eapply types_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ]
                              | solve [ eapply evaluates_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ] ] ] ]
    | (* a derivation that ends in a rule for this form *)
      inversion E; subst;
      first [ idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end; first [ eassumption | reflexivity ] ] ] ].
Qed.

Lemma types_inv_t_zero : forall a1 a3,
  types a1 t_zero a3 ->
  (a3 = T_Nat).
Proof.
  intros a1 a3 H. remember t_zero as u eqn:E. revert E.
  induction H; intros E; try discriminate.
  all: first
    [ (* a derivation that ends in the rule for bound names *)
      subst;
      match goal with A : Stlc_t_aeq t_zero _ |- _ => inversion A; subst; clear A end;
      specialize (IHtypes eq_refl);
      repeat match goal with
             | D : False |- _ => destruct D
             | D : _ \/ _ |- _ => destruct D
             | D : exists _, _ |- _ => destruct D
             | D : _ /\ _ |- _ => destruct D
             end;
      subst;
      first [ idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end;
                      first [ eassumption | reflexivity
                            | solve [ repeat first [ eassumption | reflexivity | symmetry; eassumption
                                                   | etransitivity; [ eassumption | ] ] ]
                              | solve [ eapply subst_rel_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ]
                              | solve [ eapply fv_rel_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ]
                              | solve [ eapply steps_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ]
                              | solve [ eapply types_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ]
                              | solve [ eapply evaluates_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ] ] ] ]
    | (* a derivation that ends in a rule for this form *)
      inversion E; subst;
      first [ idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end; first [ eassumption | reflexivity ] ] ] ].
Qed.

Lemma types_inv_t_succ : forall a1 a3 p1,
  types a1 (t_succ p1) a3 ->
  (a3 = T_Nat /\ types a1 p1 T_Nat).
Proof.
  intros a1 a3 p1 H. remember (t_succ p1) as u eqn:E. revert p1 E.
  induction H; intros p1 E; try discriminate.
  all: first
    [ (* a derivation that ends in the rule for bound names *)
      subst;
      match goal with A : Stlc_t_aeq (t_succ _) _ |- _ => inversion A; subst; clear A end;
      specialize (IHtypes _ eq_refl);
      repeat match goal with
             | D : False |- _ => destruct D
             | D : _ \/ _ |- _ => destruct D
             | D : exists _, _ |- _ => destruct D
             | D : _ /\ _ |- _ => destruct D
             end;
      subst;
      first [ idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end;
                      first [ eassumption | reflexivity
                            | solve [ repeat first [ eassumption | reflexivity | symmetry; eassumption
                                                   | etransitivity; [ eassumption | ] ] ]
                              | solve [ eapply subst_rel_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ]
                              | solve [ eapply fv_rel_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ]
                              | solve [ eapply steps_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ]
                              | solve [ eapply types_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ]
                              | solve [ eapply evaluates_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ] ] ] ]
    | (* a derivation that ends in a rule for this form *)
      inversion E; subst;
      first [ idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end; first [ eassumption | reflexivity ] ] ] ].
Qed.

Lemma types_inv_t_if : forall a1 a3 p1 p2 p3,
  types a1 (t_if p1 p2 p3) a3 ->
  (types a1 p1 T_Bool /\ types a1 p2 a3 /\ types a1 p3 a3).
Proof.
  intros a1 a3 p1 p2 p3 H. remember (t_if p1 p2 p3) as u eqn:E. revert p1 p2 p3 E.
  induction H; intros p1 p2 p3 E; try discriminate.
  all: first
    [ (* a derivation that ends in the rule for bound names *)
      subst;
      match goal with A : Stlc_t_aeq (t_if _ _ _) _ |- _ => inversion A; subst; clear A end;
      specialize (IHtypes _ _ _ eq_refl);
      repeat match goal with
             | D : False |- _ => destruct D
             | D : _ \/ _ |- _ => destruct D
             | D : exists _, _ |- _ => destruct D
             | D : _ /\ _ |- _ => destruct D
             end;
      subst;
      first [ idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end;
                      first [ eassumption | reflexivity
                            | solve [ repeat first [ eassumption | reflexivity | symmetry; eassumption
                                                   | etransitivity; [ eassumption | ] ] ]
                              | solve [ eapply subst_rel_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ]
                              | solve [ eapply fv_rel_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ]
                              | solve [ eapply steps_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ]
                              | solve [ eapply types_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ]
                              | solve [ eapply evaluates_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ] ] ] ]
    | (* a derivation that ends in a rule for this form *)
      inversion E; subst;
      first [ idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end; first [ eassumption | reflexivity ] ] ] ].
Qed.

Lemma types_inv_t_app : forall a1 a3 p1 p2,
  types a1 (t_app p1 p2) a3 ->
  (exists (T_11 : Stlc_T) (T_2 : Stlc_T), types a1 p1 (T_arrow T_11 a3) /\ types a1 p2 T_2 /\ sub T_2 T_11).
Proof.
  intros a1 a3 p1 p2 H. remember (t_app p1 p2) as u eqn:E. revert p1 p2 E.
  induction H; intros p1 p2 E; try discriminate.
  all: first
    [ (* a derivation that ends in the rule for bound names *)
      subst;
      match goal with A : Stlc_t_aeq (t_app _ _) _ |- _ => inversion A; subst; clear A end;
      specialize (IHtypes _ _ eq_refl);
      repeat match goal with
             | D : False |- _ => destruct D
             | D : _ \/ _ |- _ => destruct D
             | D : exists _, _ |- _ => destruct D
             | D : _ /\ _ |- _ => destruct D
             end;
      subst;
      first [ idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end;
                      first [ eassumption | reflexivity
                            | solve [ repeat first [ eassumption | reflexivity | symmetry; eassumption
                                                   | etransitivity; [ eassumption | ] ] ]
                              | solve [ eapply subst_rel_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ]
                              | solve [ eapply fv_rel_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ]
                              | solve [ eapply steps_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ]
                              | solve [ eapply types_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ]
                              | solve [ eapply evaluates_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ] ] ] ]
    | (* a derivation that ends in a rule for this form *)
      inversion E; subst;
      first [ idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end; first [ eassumption | reflexivity ] ] ] ].
Qed.

Lemma types_inv_t_dot : forall a1 a3 p1 p2,
  types a1 (t_dot p1 p2) a3 ->
  (exists (T_1 : Stlc_T), types a1 p1 T_1 /\ lookup T_1 p2 a3).
Proof.
  intros a1 a3 p1 p2 H. remember (t_dot p1 p2) as u eqn:E. revert p1 p2 E.
  induction H; intros p1 p2 E; try discriminate.
  all: first
    [ (* a derivation that ends in the rule for bound names *)
      subst;
      match goal with A : Stlc_t_aeq (t_dot _ _) _ |- _ => inversion A; subst; clear A end;
      specialize (IHtypes _ _ eq_refl);
      repeat match goal with
             | D : False |- _ => destruct D
             | D : _ \/ _ |- _ => destruct D
             | D : exists _, _ |- _ => destruct D
             | D : _ /\ _ |- _ => destruct D
             end;
      subst;
      first [ idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end;
                      first [ eassumption | reflexivity
                            | solve [ repeat first [ eassumption | reflexivity | symmetry; eassumption
                                                   | etransitivity; [ eassumption | ] ] ]
                              | solve [ eapply subst_rel_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ]
                              | solve [ eapply fv_rel_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ]
                              | solve [ eapply steps_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ]
                              | solve [ eapply types_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ]
                              | solve [ eapply evaluates_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ] ] ] ]
    | (* a derivation that ends in a rule for this form *)
      inversion E; subst;
      first [ idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end; first [ eassumption | reflexivity ] ] ] ].
Qed.

Lemma types_inv_t_up : forall a1 a3 p1 p2,
  types a1 (t_up p1 p2) a3 ->
  (exists (T_1 : Stlc_T), a3 = p2 /\ types a1 p1 T_1 /\ sub T_1 p2).
Proof.
  intros a1 a3 p1 p2 H. remember (t_up p1 p2) as u eqn:E. revert p1 p2 E.
  induction H; intros p1 p2 E; try discriminate.
  all: first
    [ (* a derivation that ends in the rule for bound names *)
      subst;
      match goal with A : Stlc_t_aeq (t_up _ _) _ |- _ => inversion A; subst; clear A end;
      specialize (IHtypes _ _ eq_refl);
      repeat match goal with
             | D : False |- _ => destruct D
             | D : _ \/ _ |- _ => destruct D
             | D : exists _, _ |- _ => destruct D
             | D : _ /\ _ |- _ => destruct D
             end;
      subst;
      first [ idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end;
                      first [ eassumption | reflexivity
                            | solve [ repeat first [ eassumption | reflexivity | symmetry; eassumption
                                                   | etransitivity; [ eassumption | ] ] ]
                              | solve [ eapply subst_rel_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ]
                              | solve [ eapply fv_rel_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ]
                              | solve [ eapply steps_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ]
                              | solve [ eapply types_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ]
                              | solve [ eapply evaluates_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ] ] ] ]
    | (* a derivation that ends in a rule for this form *)
      inversion E; subst;
      first [ idtac; solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end; first [ eassumption | reflexivity ] ] ] ].
Qed.

Lemma types_inv_t_record : forall a1 a3 fields0,
  types a1 (t_record fields0) a3 ->
  (exists (ltTs : list (Stlc_l * Stlc_t * Stlc_T)), fields0 = (map (fun e => ((fst (fst e)), (snd (fst e)))) ltTs) /\ a3 = (T_Fields (map (fun e => ((fst (fst e)), (snd e))) ltTs)) /\ Forall (fun e => types a1 (snd (fst e)) (snd e)) ltTs).
Proof.
  intros a1 a3 fields0 H. remember (t_record fields0) as u eqn:E. revert fields0 E.
  induction H; intros fields0 E; try discriminate.
  - inversion E; subst; idtac;
    solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end;
            first [ eassumption | reflexivity | exact I ] ].
  - (* a derivation that ends in the rule for bound names: it is about another
       list, and this one's is rebuilt from it *)
    subst.
    match goal with A : Stlc_t_aeq (t_record _) _ |- _ => inversion A; subst; clear A end.
    specialize (IHtypes _ eq_refl).
    repeat match goal with
           | D : False |- _ => destruct D
           | D : _ \/ _ |- _ => destruct D
           | D : exists _, _ |- _ => destruct D
           | D : _ /\ _ |- _ => destruct D
           end;
    subst;
    first
      [ match goal with
        | HF2 : Forall2 _ ?lst (map _ ?gold) |- _ =>
            match goal with
            | HA : Forall ?Pold gold |- _ =>
                assert (L1 : forall k (e : Stlc_l * Stlc_t * Stlc_T), (fun e f => (fst e) = (fst f) /\ Stlc_t_aeq (snd e) (snd f)) k ((fun e => ((fst (fst e)), (snd (fst e)))) e) -> (fun e => ((fst (fst e)), (snd (fst e)))) ((fun k e => ((fst k), (snd k), (snd e))) k e) = k)
                  by (intros k e _; repeat match goal with x : (_ * _)%type |- _ => destruct x end; reflexivity);
                assert (L2 : forall k (e : Stlc_l * Stlc_t * Stlc_T), (fun e f => (fst e) = (fst f) /\ Stlc_t_aeq (snd e) (snd f)) k ((fun e => ((fst (fst e)), (snd (fst e)))) e) -> Pold e -> (fun e => types a1 (snd (fst e)) (snd e)) ((fun k e => ((fst k), (snd k), (snd e))) k e))
                  by (intros k e HQ HP; repeat match goal with x : (_ * _)%type |- _ => destruct x end; simpl in *; repeat match goal with D : _ /\ _ |- _ => destruct D end; subst;
                      repeat match goal with |- _ /\ _ => split end;
                      first [ eassumption | exact I | solve [ eapply subst_rel_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ] | solve [ eapply fv_rel_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ] | solve [ eapply steps_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ] | solve [ eapply types_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ] | solve [ eapply evaluates_alpha; [ first [ eassumption | reflexivity ] .. | eassumption ] ] ]);
                destruct (redex_rebuild gold lst (fun e => ((fst (fst e)), (snd (fst e)))) (fun k e => ((fst k), (snd k), (snd e)))
                            (fun e f => (fst e) = (fst f) /\ Stlc_t_aeq (snd e) (snd f))
                            Pold (fun e => types a1 (snd (fst e)) (snd e)) L1 L2 HF2 HA) as [gnew [El [HPg Hrel]]];
                assert (Hm1 : (map (fun e => ((fst (fst e)), (snd e))) gnew) = (map (fun e => ((fst (fst e)), (snd e))) gold))
                  by (clear - Hrel; induction Hrel as [| e1 e2 r1 r2 [k [HQ He]] _ IHr]; simpl;
                      [ reflexivity | subst; repeat match goal with x : (_ * _)%type |- _ => destruct x end; simpl in *; repeat match goal with D : _ /\ _ |- _ => destruct D end; subst; congruence ]);
                idtac;
                solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end;
                        first [ exact El | exact HPg | eassumption | reflexivity | exact I | congruence
                              | solve [ rewrite ?Hm1; repeat first [ eassumption | reflexivity | symmetry; eassumption | etransitivity; [ eassumption | ] ] ] ] ]
            end
        end
      ].
Qed.

Lemma types_swap : forall swA swB i1 i2 i3,
  types i1 i2 i3 ->
  types (map (fun e => ((Stlc_x_swap swA swB (fst e)), (snd e))) i1) (Stlc_t_swap swA swB i2) i3.
Proof.
  intros swA swB i1 i2 i3 Hrel0. induction Hrel0 using types_ind'.
  - repeat match goal with
           | Hx : fv_without_rel _ _ _ |- _ => apply (fv_without_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_rel _ _ |- _ => apply (fv_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_v _ |- _ => apply (is_v_swap swA swB) in Hx; revert Hx
           | Hx : steps _ _ |- _ => apply (steps_swap swA swB) in Hx; revert Hx
           | Hx : is_nv _ |- _ => apply (is_nv_swap swA swB) in Hx; revert Hx
           | Hx : dom_rel _ _ |- _ => apply (dom_rel_swap swA swB) in Hx; revert Hx
           | Hx : evaluates _ _ |- _ => apply (evaluates_swap swA swB) in Hx; revert Hx
           | Hx : subst_rel _ _ _ _ |- _ => apply (subst_rel_swap swA swB) in Hx; revert Hx
           | Hx : extend_rel _ _ _ _ |- _ => apply (extend_rel_swap swA swB) in Hx; revert Hx
           end; intros;
    pose proof (T_Var (map (fun e => ((Stlc_x_swap swA swB (fst e)), (snd e))) Γ) (Stlc_x_swap swA swB x) T) as K0; redex_maps;
    apply K0; clear K0;
    first [ eassumption
          | rewrite ?Forall_map;
            match goal with
            | HF : Forall _ ?g |- Forall _ ?g =>
                solve [ eapply Forall_impl; [ | exact HF ]; intros e He; first [ exact He | apply (fv_without_rel_swap swA swB) in He; exact He | apply (fv_rel_swap swA swB) in He; exact He | apply (is_v_swap swA swB) in He; exact He | apply (steps_swap swA swB) in He; exact He | apply (is_nv_swap swA swB) in He; exact He | apply (dom_rel_swap swA swB) in He; exact He | apply (evaluates_swap swA swB) in He; exact He | apply (subst_rel_swap swA swB) in He; exact He | apply (extend_rel_swap swA swB) in He; exact He ] ]
            end
          | intro Kx; apply Stlc_x_swap_inj in Kx; contradiction
          | intro Kx; apply Stlc_x_swap_in_swap in Kx; contradiction
          | match goal with Hx : In ?e ?l |- In _ (map ?F ?l) => exact (in_map F l e Hx) end ].
  - repeat match goal with
           | Hx : fv_without_rel _ _ _ |- _ => apply (fv_without_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_rel _ _ |- _ => apply (fv_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_v _ |- _ => apply (is_v_swap swA swB) in Hx; revert Hx
           | Hx : steps _ _ |- _ => apply (steps_swap swA swB) in Hx; revert Hx
           | Hx : is_nv _ |- _ => apply (is_nv_swap swA swB) in Hx; revert Hx
           | Hx : dom_rel _ _ |- _ => apply (dom_rel_swap swA swB) in Hx; revert Hx
           | Hx : evaluates _ _ |- _ => apply (evaluates_swap swA swB) in Hx; revert Hx
           | Hx : subst_rel _ _ _ _ |- _ => apply (subst_rel_swap swA swB) in Hx; revert Hx
           | Hx : extend_rel _ _ _ _ |- _ => apply (extend_rel_swap swA swB) in Hx; revert Hx
           end; intros;
    pose proof (T_Abs (map (fun e => ((Stlc_x_swap swA swB (fst e)), (snd e))) Γ) (Stlc_x_swap swA swB x) T_1 (Stlc_t_swap swA swB t_2) T_2 (map (Stlc_x_swap swA swB) r1) (map (fun e => ((Stlc_x_swap swA swB (fst e)), (snd e))) r2)) as K0; redex_maps;
    apply K0; clear K0;
    first [ eassumption
          | rewrite ?Forall_map;
            match goal with
            | HF : Forall _ ?g |- Forall _ ?g =>
                solve [ eapply Forall_impl; [ | exact HF ]; intros e He; first [ exact He | apply (fv_without_rel_swap swA swB) in He; exact He | apply (fv_rel_swap swA swB) in He; exact He | apply (is_v_swap swA swB) in He; exact He | apply (steps_swap swA swB) in He; exact He | apply (is_nv_swap swA swB) in He; exact He | apply (dom_rel_swap swA swB) in He; exact He | apply (evaluates_swap swA swB) in He; exact He | apply (subst_rel_swap swA swB) in He; exact He | apply (extend_rel_swap swA swB) in He; exact He ] ]
            end
          | intro Kx; apply Stlc_x_swap_inj in Kx; contradiction
          | intro Kx; apply Stlc_x_swap_in_swap in Kx; contradiction
          | match goal with Hx : In ?e ?l |- In _ (map ?F ?l) => exact (in_map F l e Hx) end ].
  - repeat match goal with
           | Hx : fv_without_rel _ _ _ |- _ => apply (fv_without_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_rel _ _ |- _ => apply (fv_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_v _ |- _ => apply (is_v_swap swA swB) in Hx; revert Hx
           | Hx : steps _ _ |- _ => apply (steps_swap swA swB) in Hx; revert Hx
           | Hx : is_nv _ |- _ => apply (is_nv_swap swA swB) in Hx; revert Hx
           | Hx : dom_rel _ _ |- _ => apply (dom_rel_swap swA swB) in Hx; revert Hx
           | Hx : evaluates _ _ |- _ => apply (evaluates_swap swA swB) in Hx; revert Hx
           | Hx : subst_rel _ _ _ _ |- _ => apply (subst_rel_swap swA swB) in Hx; revert Hx
           | Hx : extend_rel _ _ _ _ |- _ => apply (extend_rel_swap swA swB) in Hx; revert Hx
           end; intros;
    pose proof (T_App (map (fun e => ((Stlc_x_swap swA swB (fst e)), (snd e))) Γ) (Stlc_t_swap swA swB t_1) (Stlc_t_swap swA swB t_2) T_12 T_11 T_2) as K0; redex_maps;
    apply K0; clear K0;
    first [ eassumption
          | rewrite ?Forall_map;
            match goal with
            | HF : Forall _ ?g |- Forall _ ?g =>
                solve [ eapply Forall_impl; [ | exact HF ]; intros e He; first [ exact He | apply (fv_without_rel_swap swA swB) in He; exact He | apply (fv_rel_swap swA swB) in He; exact He | apply (is_v_swap swA swB) in He; exact He | apply (steps_swap swA swB) in He; exact He | apply (is_nv_swap swA swB) in He; exact He | apply (dom_rel_swap swA swB) in He; exact He | apply (evaluates_swap swA swB) in He; exact He | apply (subst_rel_swap swA swB) in He; exact He | apply (extend_rel_swap swA swB) in He; exact He ] ]
            end
          | intro Kx; apply Stlc_x_swap_inj in Kx; contradiction
          | intro Kx; apply Stlc_x_swap_in_swap in Kx; contradiction
          | match goal with Hx : In ?e ?l |- In _ (map ?F ?l) => exact (in_map F l e Hx) end ].
  - repeat match goal with
           | Hx : fv_without_rel _ _ _ |- _ => apply (fv_without_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_rel _ _ |- _ => apply (fv_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_v _ |- _ => apply (is_v_swap swA swB) in Hx; revert Hx
           | Hx : steps _ _ |- _ => apply (steps_swap swA swB) in Hx; revert Hx
           | Hx : is_nv _ |- _ => apply (is_nv_swap swA swB) in Hx; revert Hx
           | Hx : dom_rel _ _ |- _ => apply (dom_rel_swap swA swB) in Hx; revert Hx
           | Hx : evaluates _ _ |- _ => apply (evaluates_swap swA swB) in Hx; revert Hx
           | Hx : subst_rel _ _ _ _ |- _ => apply (subst_rel_swap swA swB) in Hx; revert Hx
           | Hx : extend_rel _ _ _ _ |- _ => apply (extend_rel_swap swA swB) in Hx; revert Hx
           end; intros;
    pose proof (T_True (map (fun e => ((Stlc_x_swap swA swB (fst e)), (snd e))) Γ)) as K0; redex_maps;
    apply K0; clear K0;
    first [ eassumption
          | rewrite ?Forall_map;
            match goal with
            | HF : Forall _ ?g |- Forall _ ?g =>
                solve [ eapply Forall_impl; [ | exact HF ]; intros e He; first [ exact He | apply (fv_without_rel_swap swA swB) in He; exact He | apply (fv_rel_swap swA swB) in He; exact He | apply (is_v_swap swA swB) in He; exact He | apply (steps_swap swA swB) in He; exact He | apply (is_nv_swap swA swB) in He; exact He | apply (dom_rel_swap swA swB) in He; exact He | apply (evaluates_swap swA swB) in He; exact He | apply (subst_rel_swap swA swB) in He; exact He | apply (extend_rel_swap swA swB) in He; exact He ] ]
            end
          | intro Kx; apply Stlc_x_swap_inj in Kx; contradiction
          | intro Kx; apply Stlc_x_swap_in_swap in Kx; contradiction
          | match goal with Hx : In ?e ?l |- In _ (map ?F ?l) => exact (in_map F l e Hx) end ].
  - repeat match goal with
           | Hx : fv_without_rel _ _ _ |- _ => apply (fv_without_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_rel _ _ |- _ => apply (fv_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_v _ |- _ => apply (is_v_swap swA swB) in Hx; revert Hx
           | Hx : steps _ _ |- _ => apply (steps_swap swA swB) in Hx; revert Hx
           | Hx : is_nv _ |- _ => apply (is_nv_swap swA swB) in Hx; revert Hx
           | Hx : dom_rel _ _ |- _ => apply (dom_rel_swap swA swB) in Hx; revert Hx
           | Hx : evaluates _ _ |- _ => apply (evaluates_swap swA swB) in Hx; revert Hx
           | Hx : subst_rel _ _ _ _ |- _ => apply (subst_rel_swap swA swB) in Hx; revert Hx
           | Hx : extend_rel _ _ _ _ |- _ => apply (extend_rel_swap swA swB) in Hx; revert Hx
           end; intros;
    pose proof (T_False (map (fun e => ((Stlc_x_swap swA swB (fst e)), (snd e))) Γ)) as K0; redex_maps;
    apply K0; clear K0;
    first [ eassumption
          | rewrite ?Forall_map;
            match goal with
            | HF : Forall _ ?g |- Forall _ ?g =>
                solve [ eapply Forall_impl; [ | exact HF ]; intros e He; first [ exact He | apply (fv_without_rel_swap swA swB) in He; exact He | apply (fv_rel_swap swA swB) in He; exact He | apply (is_v_swap swA swB) in He; exact He | apply (steps_swap swA swB) in He; exact He | apply (is_nv_swap swA swB) in He; exact He | apply (dom_rel_swap swA swB) in He; exact He | apply (evaluates_swap swA swB) in He; exact He | apply (subst_rel_swap swA swB) in He; exact He | apply (extend_rel_swap swA swB) in He; exact He ] ]
            end
          | intro Kx; apply Stlc_x_swap_inj in Kx; contradiction
          | intro Kx; apply Stlc_x_swap_in_swap in Kx; contradiction
          | match goal with Hx : In ?e ?l |- In _ (map ?F ?l) => exact (in_map F l e Hx) end ].
  - repeat match goal with
           | Hx : fv_without_rel _ _ _ |- _ => apply (fv_without_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_rel _ _ |- _ => apply (fv_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_v _ |- _ => apply (is_v_swap swA swB) in Hx; revert Hx
           | Hx : steps _ _ |- _ => apply (steps_swap swA swB) in Hx; revert Hx
           | Hx : is_nv _ |- _ => apply (is_nv_swap swA swB) in Hx; revert Hx
           | Hx : dom_rel _ _ |- _ => apply (dom_rel_swap swA swB) in Hx; revert Hx
           | Hx : evaluates _ _ |- _ => apply (evaluates_swap swA swB) in Hx; revert Hx
           | Hx : subst_rel _ _ _ _ |- _ => apply (subst_rel_swap swA swB) in Hx; revert Hx
           | Hx : extend_rel _ _ _ _ |- _ => apply (extend_rel_swap swA swB) in Hx; revert Hx
           end; intros;
    pose proof (T_Zero (map (fun e => ((Stlc_x_swap swA swB (fst e)), (snd e))) Γ)) as K0; redex_maps;
    apply K0; clear K0;
    first [ eassumption
          | rewrite ?Forall_map;
            match goal with
            | HF : Forall _ ?g |- Forall _ ?g =>
                solve [ eapply Forall_impl; [ | exact HF ]; intros e He; first [ exact He | apply (fv_without_rel_swap swA swB) in He; exact He | apply (fv_rel_swap swA swB) in He; exact He | apply (is_v_swap swA swB) in He; exact He | apply (steps_swap swA swB) in He; exact He | apply (is_nv_swap swA swB) in He; exact He | apply (dom_rel_swap swA swB) in He; exact He | apply (evaluates_swap swA swB) in He; exact He | apply (subst_rel_swap swA swB) in He; exact He | apply (extend_rel_swap swA swB) in He; exact He ] ]
            end
          | intro Kx; apply Stlc_x_swap_inj in Kx; contradiction
          | intro Kx; apply Stlc_x_swap_in_swap in Kx; contradiction
          | match goal with Hx : In ?e ?l |- In _ (map ?F ?l) => exact (in_map F l e Hx) end ].
  - repeat match goal with
           | Hx : fv_without_rel _ _ _ |- _ => apply (fv_without_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_rel _ _ |- _ => apply (fv_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_v _ |- _ => apply (is_v_swap swA swB) in Hx; revert Hx
           | Hx : steps _ _ |- _ => apply (steps_swap swA swB) in Hx; revert Hx
           | Hx : is_nv _ |- _ => apply (is_nv_swap swA swB) in Hx; revert Hx
           | Hx : dom_rel _ _ |- _ => apply (dom_rel_swap swA swB) in Hx; revert Hx
           | Hx : evaluates _ _ |- _ => apply (evaluates_swap swA swB) in Hx; revert Hx
           | Hx : subst_rel _ _ _ _ |- _ => apply (subst_rel_swap swA swB) in Hx; revert Hx
           | Hx : extend_rel _ _ _ _ |- _ => apply (extend_rel_swap swA swB) in Hx; revert Hx
           end; intros;
    pose proof (T_Succ (map (fun e => ((Stlc_x_swap swA swB (fst e)), (snd e))) Γ) (Stlc_t_swap swA swB t_1)) as K0; redex_maps;
    apply K0; clear K0;
    first [ eassumption
          | rewrite ?Forall_map;
            match goal with
            | HF : Forall _ ?g |- Forall _ ?g =>
                solve [ eapply Forall_impl; [ | exact HF ]; intros e He; first [ exact He | apply (fv_without_rel_swap swA swB) in He; exact He | apply (fv_rel_swap swA swB) in He; exact He | apply (is_v_swap swA swB) in He; exact He | apply (steps_swap swA swB) in He; exact He | apply (is_nv_swap swA swB) in He; exact He | apply (dom_rel_swap swA swB) in He; exact He | apply (evaluates_swap swA swB) in He; exact He | apply (subst_rel_swap swA swB) in He; exact He | apply (extend_rel_swap swA swB) in He; exact He ] ]
            end
          | intro Kx; apply Stlc_x_swap_inj in Kx; contradiction
          | intro Kx; apply Stlc_x_swap_in_swap in Kx; contradiction
          | match goal with Hx : In ?e ?l |- In _ (map ?F ?l) => exact (in_map F l e Hx) end ].
  - repeat match goal with
           | Hx : fv_without_rel _ _ _ |- _ => apply (fv_without_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_rel _ _ |- _ => apply (fv_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_v _ |- _ => apply (is_v_swap swA swB) in Hx; revert Hx
           | Hx : steps _ _ |- _ => apply (steps_swap swA swB) in Hx; revert Hx
           | Hx : is_nv _ |- _ => apply (is_nv_swap swA swB) in Hx; revert Hx
           | Hx : dom_rel _ _ |- _ => apply (dom_rel_swap swA swB) in Hx; revert Hx
           | Hx : evaluates _ _ |- _ => apply (evaluates_swap swA swB) in Hx; revert Hx
           | Hx : subst_rel _ _ _ _ |- _ => apply (subst_rel_swap swA swB) in Hx; revert Hx
           | Hx : extend_rel _ _ _ _ |- _ => apply (extend_rel_swap swA swB) in Hx; revert Hx
           end; intros;
    pose proof (T_If (map (fun e => ((Stlc_x_swap swA swB (fst e)), (snd e))) Γ) (Stlc_t_swap swA swB t_1) (Stlc_t_swap swA swB t_2) (Stlc_t_swap swA swB t_3) T) as K0; redex_maps;
    apply K0; clear K0;
    first [ eassumption
          | rewrite ?Forall_map;
            match goal with
            | HF : Forall _ ?g |- Forall _ ?g =>
                solve [ eapply Forall_impl; [ | exact HF ]; intros e He; first [ exact He | apply (fv_without_rel_swap swA swB) in He; exact He | apply (fv_rel_swap swA swB) in He; exact He | apply (is_v_swap swA swB) in He; exact He | apply (steps_swap swA swB) in He; exact He | apply (is_nv_swap swA swB) in He; exact He | apply (dom_rel_swap swA swB) in He; exact He | apply (evaluates_swap swA swB) in He; exact He | apply (subst_rel_swap swA swB) in He; exact He | apply (extend_rel_swap swA swB) in He; exact He ] ]
            end
          | intro Kx; apply Stlc_x_swap_inj in Kx; contradiction
          | intro Kx; apply Stlc_x_swap_in_swap in Kx; contradiction
          | match goal with Hx : In ?e ?l |- In _ (map ?F ?l) => exact (in_map F l e Hx) end ].
  - repeat match goal with
           | Hx : fv_without_rel _ _ _ |- _ => apply (fv_without_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_rel _ _ |- _ => apply (fv_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_v _ |- _ => apply (is_v_swap swA swB) in Hx; revert Hx
           | Hx : steps _ _ |- _ => apply (steps_swap swA swB) in Hx; revert Hx
           | Hx : is_nv _ |- _ => apply (is_nv_swap swA swB) in Hx; revert Hx
           | Hx : dom_rel _ _ |- _ => apply (dom_rel_swap swA swB) in Hx; revert Hx
           | Hx : evaluates _ _ |- _ => apply (evaluates_swap swA swB) in Hx; revert Hx
           | Hx : subst_rel _ _ _ _ |- _ => apply (subst_rel_swap swA swB) in Hx; revert Hx
           | Hx : extend_rel _ _ _ _ |- _ => apply (extend_rel_swap swA swB) in Hx; revert Hx
           end; intros;
    pose proof (T_Rcd (map (fun e => ((fst (fst e)), (Stlc_t_swap swA swB (snd (fst e))), (snd e))) ltTs) (map (fun e => ((Stlc_x_swap swA swB (fst e)), (snd e))) Γ)) as K0; redex_maps;
    apply K0; clear K0;
    first [ eassumption
          | rewrite ?Forall_map;
            match goal with
            | HF : Forall _ ?g |- Forall _ ?g =>
                solve [ eapply Forall_impl; [ | exact HF ]; intros e He; first [ exact He | apply (fv_without_rel_swap swA swB) in He; exact He | apply (fv_rel_swap swA swB) in He; exact He | apply (is_v_swap swA swB) in He; exact He | apply (steps_swap swA swB) in He; exact He | apply (is_nv_swap swA swB) in He; exact He | apply (dom_rel_swap swA swB) in He; exact He | apply (evaluates_swap swA swB) in He; exact He | apply (subst_rel_swap swA swB) in He; exact He | apply (extend_rel_swap swA swB) in He; exact He ] ]
            end
          | intro Kx; apply Stlc_x_swap_inj in Kx; contradiction
          | intro Kx; apply Stlc_x_swap_in_swap in Kx; contradiction
          | match goal with Hx : In ?e ?l |- In _ (map ?F ?l) => exact (in_map F l e Hx) end ].
  - repeat match goal with
           | Hx : fv_without_rel _ _ _ |- _ => apply (fv_without_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_rel _ _ |- _ => apply (fv_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_v _ |- _ => apply (is_v_swap swA swB) in Hx; revert Hx
           | Hx : steps _ _ |- _ => apply (steps_swap swA swB) in Hx; revert Hx
           | Hx : is_nv _ |- _ => apply (is_nv_swap swA swB) in Hx; revert Hx
           | Hx : dom_rel _ _ |- _ => apply (dom_rel_swap swA swB) in Hx; revert Hx
           | Hx : evaluates _ _ |- _ => apply (evaluates_swap swA swB) in Hx; revert Hx
           | Hx : subst_rel _ _ _ _ |- _ => apply (subst_rel_swap swA swB) in Hx; revert Hx
           | Hx : extend_rel _ _ _ _ |- _ => apply (extend_rel_swap swA swB) in Hx; revert Hx
           end; intros;
    pose proof (T_Proj (map (fun e => ((Stlc_x_swap swA swB (fst e)), (snd e))) Γ) (Stlc_t_swap swA swB t) l T T_1) as K0; redex_maps;
    apply K0; clear K0;
    first [ eassumption
          | rewrite ?Forall_map;
            match goal with
            | HF : Forall _ ?g |- Forall _ ?g =>
                solve [ eapply Forall_impl; [ | exact HF ]; intros e He; first [ exact He | apply (fv_without_rel_swap swA swB) in He; exact He | apply (fv_rel_swap swA swB) in He; exact He | apply (is_v_swap swA swB) in He; exact He | apply (steps_swap swA swB) in He; exact He | apply (is_nv_swap swA swB) in He; exact He | apply (dom_rel_swap swA swB) in He; exact He | apply (evaluates_swap swA swB) in He; exact He | apply (subst_rel_swap swA swB) in He; exact He | apply (extend_rel_swap swA swB) in He; exact He ] ]
            end
          | intro Kx; apply Stlc_x_swap_inj in Kx; contradiction
          | intro Kx; apply Stlc_x_swap_in_swap in Kx; contradiction
          | match goal with Hx : In ?e ?l |- In _ (map ?F ?l) => exact (in_map F l e Hx) end ].
  - repeat match goal with
           | Hx : fv_without_rel _ _ _ |- _ => apply (fv_without_rel_swap swA swB) in Hx; revert Hx
           | Hx : fv_rel _ _ |- _ => apply (fv_rel_swap swA swB) in Hx; revert Hx
           | Hx : is_v _ |- _ => apply (is_v_swap swA swB) in Hx; revert Hx
           | Hx : steps _ _ |- _ => apply (steps_swap swA swB) in Hx; revert Hx
           | Hx : is_nv _ |- _ => apply (is_nv_swap swA swB) in Hx; revert Hx
           | Hx : dom_rel _ _ |- _ => apply (dom_rel_swap swA swB) in Hx; revert Hx
           | Hx : evaluates _ _ |- _ => apply (evaluates_swap swA swB) in Hx; revert Hx
           | Hx : subst_rel _ _ _ _ |- _ => apply (subst_rel_swap swA swB) in Hx; revert Hx
           | Hx : extend_rel _ _ _ _ |- _ => apply (extend_rel_swap swA swB) in Hx; revert Hx
           end; intros;
    pose proof (T_Up (map (fun e => ((Stlc_x_swap swA swB (fst e)), (snd e))) Γ) (Stlc_t_swap swA swB t) T T_1) as K0; redex_maps;
    apply K0; clear K0;
    first [ eassumption
          | rewrite ?Forall_map;
            match goal with
            | HF : Forall _ ?g |- Forall _ ?g =>
                solve [ eapply Forall_impl; [ | exact HF ]; intros e He; first [ exact He | apply (fv_without_rel_swap swA swB) in He; exact He | apply (fv_rel_swap swA swB) in He; exact He | apply (is_v_swap swA swB) in He; exact He | apply (steps_swap swA swB) in He; exact He | apply (is_nv_swap swA swB) in He; exact He | apply (dom_rel_swap swA swB) in He; exact He | apply (evaluates_swap swA swB) in He; exact He | apply (subst_rel_swap swA swB) in He; exact He | apply (extend_rel_swap swA swB) in He; exact He ] ]
            end
          | intro Kx; apply Stlc_x_swap_inj in Kx; contradiction
          | intro Kx; apply Stlc_x_swap_in_swap in Kx; contradiction
          | match goal with Hx : In ?e ?l |- In _ (map ?F ?l) => exact (in_map F l e Hx) end ].
  - eapply types_alpha; [ first [ apply Stlc_t_aeq_swap ]; eassumption .. | eassumption ].
Qed.

