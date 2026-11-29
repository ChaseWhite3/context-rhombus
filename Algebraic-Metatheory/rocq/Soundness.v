(* Progress and preservation for the calculus of Stlc.v, proved.

   The definitions are the ones the export wrote: terms have names, every
   judgment holds up to bound names by a rule of its own, and substitution
   is a relation with the book's side conditions. So the proofs are about
   the model as it is run in Redex, and what they need beyond the usual
   argument is the bookkeeping of names: which are free, what exchanging
   two of them does, and that typing does not mind.

   Nothing here is assumed: see the `Print Assumptions` at the end. *)
From Stdlib Require Import String List Lia Setoid.
Import ListNotations.
From AM Require Import Relations Stlc Families.

(* exchanging names is reasoned about by its lemmas, not unfolded *)
Arguments Stlc_x_swap : simpl never.

Local Notation sx := Stlc_x_swap.
Local Notation sw := Stlc_t_swap.
Local Notation names := Stlc_t_names.
Local Notation aeq := Stlc_t_aeq.

(* ---------------------------------------------------------------------- *)
(* Names *)

Lemma sx_inj a c y1 y2 : sx a c y1 = sx a c y2 -> y1 = y2.
Proof. intro H. rewrite <- (Stlc_x_swap_invol a c y1), H. apply Stlc_x_swap_invol. Qed.

Lemma sx_right a c : sx a c c = a.
Proof. rewrite Stlc_x_swap_comm. apply Stlc_x_swap_left. Qed.

Lemma sx_flip a c x y : sx a c x = y <-> x = sx a c y.
Proof.
  split; intro H; [ rewrite <- H | rewrite H ]; rewrite Stlc_x_swap_invol; reflexivity.
Qed.

(* exchanging two names sends a name to one of the two, or leaves it *)
Lemma sx_cases a c y : sx a c y = c /\ y = a \/ sx a c y = a /\ y = c \/ sx a c y = y /\ y <> a /\ y <> c.
Proof.
  unfold Stlc_x_swap.
  destruct (String.eqb_spec y a); [ left; auto | ].
  destruct (String.eqb_spec y c); [ right; left; auto | right; right; auto ].
Qed.

Lemma in_map_sx a c w l : In w (map (sx a c) l) -> w = a \/ w = c \/ In w l.
Proof.
  intro H. apply in_map_iff in H. destruct H as [y [E Hy]]. subst.
  destruct (sx_cases a c y) as [[E _] | [[E _] | [E _]]]; rewrite E; auto.
Qed.

Lemma sw_same a t : sw a a t = t.
Proof.
  assert (S : forall y, sx a a y = y).
  { intro y. destruct (sx_cases a a y) as [[E F] | [[E F] | [E _]]]; congruence. }
  induction t using Stlc_t_ind'; simpl; rewrite ?S; try congruence.
  f_equal. match goal with IH : Forall _ _ |- _ => induction IH as [| [l u] r Hu _ IHr] end;
    simpl in *; congruence.
Qed.

(* ---------------------------------------------------------------------- *)
(* Lists of fields *)

(* a field is its label and its term *)
Lemma map_fields {L X Y : Type} (l : list (L * X * Y)) :
  map (fun e => (fst (fst e), snd (fst e))) l = map fst l.
Proof. apply map_ext. intros [[a b] c]. reflexivity. Qed.

(* a choice for each element of a list is a list of choices *)
Lemma forall_exists {A B : Type} (P : A -> B -> Prop) (l : list A) :
  Forall (fun a => exists b, P a b) l ->
  exists l' : list (A * B), map fst l' = l /\ Forall (fun e => P (fst e) (snd e)) l'.
Proof.
  induction 1 as [| a l [b Hb] _ [l' [E F]]].
  - exists []. split; constructor.
  - exists ((a, b) :: l'). split; [ simpl; congruence | constructor; assumption ].
Qed.

Fixpoint size (t : Stlc_t) : nat :=
  match t with
  | t_succ a => S (size a)
  | t_if a b c => S (size a + size b + size c)
  | t_app a b => S (size a + size b)
  | t_lam _ _ b => S (size b)
  | t_record l => S (list_sum (map (fun e => size (snd e)) l))
  | t_dot a _ => S (size a)
  | t_up a _ => S (size a)
  | _ => 1
  end.

Lemma size_swap a c t : size (sw a c t) = size t.
Proof.
  induction t using Stlc_t_ind'; simpl; try congruence.
  f_equal. match goal with IH : Forall _ _ |- _ => induction IH as [| [l u] r Hu _ IHr] end;
    simpl in *; congruence.
Qed.

(* a field of a record is smaller than the record *)
Lemma size_field (e : Stlc_l * Stlc_t) l : In e l -> size (snd e) < size (t_record l).
Proof.
  simpl. induction l as [| h l IH]; simpl; [ intros [] | ].
  intros [E | H]; [ subst; lia | apply IH in H; lia ].
Qed.

(* ---------------------------------------------------------------------- *)
(* Free names *)

Fixpoint remove_x (x : Stlc_x) (l : list Stlc_x) : list Stlc_x :=
  match l with
  | [] => []
  | y :: l => if String.eqb y x then remove_x x l else y :: remove_x x l
  end.

Lemma in_remove_x y x l : In y (remove_x x l) <-> In y l /\ y <> x.
Proof.
  induction l as [| h l IH]; simpl; [ tauto | ].
  destruct (String.eqb_spec h x); simpl; rewrite IH; intuition congruence.
Qed.

Fixpoint fvs (t : Stlc_t) : list Stlc_x :=
  match t with
  | t_x x => [x]
  | t_succ a => fvs a
  | t_if a b c => fvs a ++ fvs b ++ fvs c
  | t_app a b => fvs a ++ fvs b
  | t_lam x _ b => remove_x x (fvs b)
  | t_record l => flat_map (fun e => fvs (snd e)) l
  | t_dot a _ => fvs a
  | t_up a _ => fvs a
  | _ => []
  end.

Lemma fvs_names t y : In y (fvs t) -> In y (names t).
Proof.
  induction t using Stlc_t_ind'; simpl; rewrite ?in_app_iff; try (intuition; fail).
  - intro H. apply in_remove_x in H. right. apply IHt. tauto.
  - match goal with IH : Forall _ _ |- _ => rewrite Forall_forall in IH; rename IH into IH' end.
    rewrite !in_flat_map. intros [e [He Hy]]. exists e. auto.
Qed.

Lemma fvs_swap a c t y : In y (fvs (sw a c t)) <-> In (sx a c y) (fvs t).
Proof.
  revert y. induction t using Stlc_t_ind'; intro y; simpl; rewrite ?in_app_iff; try tauto.
  - pose proof (sx_flip a c p1 y). intuition.
  - apply IHt.
  - rewrite IHt1, IHt2, IHt3. tauto.
  - rewrite IHt1, IHt2. tauto.
  - rewrite !in_remove_x, IHt.
    assert (K : y = sx a c p1 <-> sx a c y = p1).
    { split; intro E; subst; rewrite Stlc_x_swap_invol; reflexivity. }
    tauto.
  - match goal with IH : Forall _ _ |- _ => rewrite Forall_forall in IH; rename IH into IH' end.
    rewrite !in_flat_map. split.
    + intros [e [He Hy]]. apply in_map_iff in He. destruct He as [e0 [E He0]]. subst e.
      exists e0. split; [ exact He0 | ]. apply IH'; assumption.
    + intros [e [He Hy]]. exists (fst e, sw a c (snd e)). split.
      * apply in_map_iff. exists e. auto.
      * apply IH'; assumption.
  - apply IHt.
  - apply IHt.
Qed.

(* the free names of a body, seen through a fresh name for its binder *)
Lemma fvs_open p z U b y :
  ~ In z (names (t_lam p U b)) ->
  (In y (remove_x p (fvs b)) <-> In y (fvs (sw p z b)) /\ y <> z).
Proof.
  simpl. intro Hz. rewrite in_remove_x, fvs_swap.
  assert (Hzb : ~ In z (fvs b)) by (intro H; apply Hz; right; apply fvs_names; exact H).
  split.
  - intros [Hy Hp]. assert (y <> z) by congruence.
    rewrite Stlc_x_swap_fresh; auto.
  - intros [Hy Hyz].
    destruct (sx_cases p z y) as [[E F] | [[E F] | [E [F G]]]]; rewrite E in Hy; tauto.
Qed.

(* terms that differ only in bound names have the same free names *)
Lemma aeq_fvs t u : aeq t u -> forall y, In y (fvs t) <-> In y (fvs u).
Proof.
  intro H. induction H using Stlc_t_aeq_ind'; intro y; simpl; rewrite ?in_app_iff;
    try (repeat match goal with IH : forall y : Stlc_x, _ <-> _ |- _ => specialize (IH y) end;
         tauto).
  - (* an abstraction: through the fresh name the two bodies were compared at *)
    match goal with
    | F1 : ~ In ?z (names (t_lam ?p1 ?U ?p3)), F2 : ~ In ?z (names (t_lam ?q1 ?U ?q3)) |- _ =>
        rewrite (fvs_open p1 z U p3 y F1), (fvs_open q1 z U q3 y F2)
    end.
    match goal with IH : forall y : Stlc_x, _ <-> _ |- _ => rewrite IH end. tauto.
  - (* a record: field by field *)
    match goal with H0 : Forall2 (fun e f => _ /\ Stlc_t_aeq _ _) _ _ |- _ => clear H0 end.
    match goal with HF : Forall2 _ _ _ |- _ => induction HF as [| e f l1 l2 [_ Hh] _ IHl] end;
      simpl; [ tauto | rewrite !in_app_iff, (Hh y), IHl; tauto ].
Qed.

(* ---------------------------------------------------------------------- *)
(* Equality up to bound names *)

Lemma aeq_lam_cong p U b b' : aeq b b' -> aeq (t_lam p U b) (t_lam p U b').
Proof.
  intro H.
  destruct (Stlc_x_fresh (names (t_lam p U b) ++ names (t_lam p U b'))) as [z Hz].
  rewrite in_app_iff in Hz.
  apply aeq_t_lam with (z := z); [ tauto | tauto | apply Stlc_t_aeq_swap; exact H ].
Qed.

(* a bound name can be any name the term does not use *)
Lemma aeq_rename_bound p z U b :
  ~ In z (names (t_lam p U b)) -> aeq (t_lam p U b) (t_lam z U (sw p z b)).
Proof.
  intro Hz. simpl in Hz.
  destruct (Stlc_x_fresh (z :: p :: names b)) as [w Hw]. simpl in Hw.
  apply aeq_t_lam with (z := w).
  - simpl. intuition congruence.
  - simpl. rewrite Stlc_t_names_swap. intros [E | H]; [ intuition congruence | ].
    apply in_map_sx in H. intuition congruence.
  - rewrite Stlc_t_swap_cancel; [ reflexivity | | | | ]; intuition congruence.
Qed.

(* exchanging a name that is not free for one that does not occur changes
   only bound names *)
Lemma aeq_swap_notfree a c t : ~ In a (fvs t) -> ~ In c (names t) -> aeq (sw a c t) t.
Proof.
  induction t using Stlc_t_ind'; simpl; rewrite ?in_app_iff; intros Ha Hc.
  - rewrite Stlc_x_swap_fresh; [ reflexivity | | ]; intuition congruence.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - constructor. auto.
  - constructor; [ apply IHt1 | apply IHt2 | apply IHt3 ]; intuition congruence.
  - constructor; [ apply IHt1 | apply IHt2 ]; intuition congruence.
  - rewrite in_remove_x in Ha.
    destruct (string_dec p1 a) as [E | N].
    + subst p1. rewrite Stlc_x_swap_left. symmetry. apply aeq_rename_bound. simpl. intuition congruence.
    + rewrite Stlc_x_swap_fresh; [ | congruence | intuition congruence ].
      apply aeq_lam_cong. apply IHt; [ intro Hin; apply Ha; split; [ exact Hin | congruence ] | intuition congruence ].
  - (* a record: field by field *)
    constructor.
    match goal with IH : Forall _ _ |- _ => induction IH as [| [l u] r Hu _ IHr] end;
      simpl in *; [ constructor | ].
    rewrite in_app_iff in Ha, Hc.
    constructor; [ split; [ reflexivity | apply Hu; tauto ] | apply IHr; tauto ].
  - constructor. auto.
  - constructor. auto.
Qed.

(* and so a bound name can be any name that is not free in the term *)
Lemma aeq_rename_bound_fv p z U b :
  ~ In z (fvs (t_lam p U b)) -> aeq (t_lam p U b) (t_lam z U (sw p z b)).
Proof.
  simpl. rewrite in_remove_x. intro Hz.
  destruct (string_dec z p) as [E | N]; [ subst; rewrite sw_same; reflexivity | ].
  assert (Hzb : ~ In z (fvs b)) by intuition congruence.
  destruct (Stlc_x_fresh (z :: p :: names b)) as [w Hw]. simpl in Hw.
  apply aeq_t_lam with (z := w).
  - simpl. intuition congruence.
  - simpl. rewrite Stlc_t_names_swap. intros [E | H]; [ intuition congruence | ].
    apply in_map_sx in H. intuition congruence.
  - rewrite Stlc_t_swap_swap.
    rewrite (Stlc_x_swap_fresh z w p), Stlc_x_swap_left; [ | congruence | intuition congruence ].
    symmetry. apply Stlc_t_aeq_swap. apply aeq_swap_notfree; intuition congruence.
Qed.

(* ---------------------------------------------------------------------- *)
(* Values *)

Lemma is_nv_aeq u : is_nv u -> forall t, aeq t u -> is_nv t.
Proof. induction 1; intros t A; inversion A; subst; constructor; auto. Qed.

(* what holds of the fields of one record holds of the fields of another
   that is related to it field by field *)
Lemma fields_transfer {A B : Type} (R : A -> B -> Prop) (P : A -> Prop) (Q : B -> Prop) l0 l :
  Forall2 R l0 l -> Forall Q l -> Forall (fun e => Q e -> forall d, R d e -> P d) l -> Forall P l0.
Proof.
  induction 1; intros HQ HI; inversion HQ; inversion HI; subst; constructor; eauto.
Qed.

Lemma is_v_aeq_n n : forall u, size u <= n -> is_v u -> forall t, aeq t u -> is_v t.
Proof.
  induction n as [| n IH]; intros u Hs Hv t A.
  - destruct u; simpl in Hs; lia.
  - destruct Hv as [ | | m Hm | x U b | l Hl | v0 W Hv0 HW ].
    + inversion A; subst. constructor.
    + inversion A; subst. constructor.
    + apply v_nv. eapply is_nv_aeq; eauto.
    + inversion A; subst. apply v_lam.
    + inversion A; subst. apply v_record.
      match goal with HF : Forall2 _ _ l |- _ => eapply (fields_transfer _ _ _ _ _ HF Hl) end.
      apply Forall_forall. intros e He Hve d [_ Ad]. eapply (IH (snd e)); eauto.
      pose proof (size_field e l He). simpl in *. lia.
    + inversion A; subst. apply v_up; [ | assumption ].
      eapply (IH v0); eauto. simpl in Hs. lia.
Qed.

Lemma is_v_aeq u t : is_v u -> aeq t u -> is_v t.
Proof. intros Hv A. eapply (is_v_aeq_n (size u)); eauto. Qed.

(* ---------------------------------------------------------------------- *)
(* Substitution has a value: the relation is total *)

Lemma without_total xs x : exists r, without_rel xs x r /\ forall y, In y r -> In y xs.
Proof.
  induction xs as [| h xs [r [Hr Hin]]].
  - exists []. split; [ constructor | auto ].
  - destruct (string_dec h x) as [E | N].
    + subst. exists r. split; [ apply without_2; exact Hr | intros y Hy; right; auto ].
    + exists (h :: r). split; [ apply without_3; assumption | ].
      intros y [Hy | Hy]; [ left | right ]; auto.
Qed.

Lemma fv_total t : exists xs, fv_rel t xs /\ forall y, In y xs -> In y (names t).
Proof.
  induction t as [y | | | | a [xa [Ha Ia]] | a b c [xa [Ha Ia]] [xb [Hb Ib]] [xc [Hc Ic]]
                 | a b [xa [Ha Ia]] [xb [Hb Ib]] | p U b [xb [Hb Ib]] | l IHl | a lb [xa [Ha Ia]]
                 | a U [xa [Ha Ia]]]
    using Stlc_t_ind'; simpl.
  - exists [y]. split; [ constructor | auto ].
  - exists []. split; [ constructor | intros ? [] ].
  - exists []. split; [ constructor | intros ? [] ].
  - exists []. split; [ constructor | intros ? [] ].
  - exists xa. split; [ apply fv_5; auto | auto ].
  - exists (xa ++ (xb ++ xc)). split; [ apply fv_7; auto | ].
    intro y. rewrite !in_app_iff. intuition.
  - exists (xa ++ xb). split; [ apply fv_6; auto | ].
    intro y. rewrite !in_app_iff. intuition.
  - destruct (without_total xb p) as [r [Hr J]]. exists r.
    split; [ eapply fv_8; eauto | intros y Hy; right; auto ].
  - (* a record: the free names of each field, end to end *)
    destruct (forall_exists _ _ IHl) as [ltxs [E F]]. subst l.
    exists (flat_map (fun e => snd e) ltxs). split.
    + rewrite <- map_fields. apply fv_11.
      eapply Forall_impl; [ | exact F ]. intros e [He _]. exact He.
    + intros y Hy. apply in_flat_map in Hy. destruct Hy as [e [He Hy]].
      apply in_flat_map. exists (fst e). split; [ apply in_map; exact He | ].
      rewrite Forall_forall in F. apply (F e He). exact Hy.
  - exists xa. split; [ apply fv_9; auto | auto ].
  - exists xa. split; [ apply fv_10; auto | auto ].
Qed.

Lemma subst_total_n n : forall t, size t <= n -> forall x v, exists r, subst_rel x v t r.
Proof.
  induction n as [| n IH]; intros t Hs x v.
  - destruct t; simpl in Hs; lia.
  - destruct t as [y | | | | a | a b c | a b | p U b | l | a lb | a U]; simpl in Hs.
    + destruct (string_dec y x) as [E | N];
        [ subst; exists v; constructor | exists (t_x y); apply subst_2; auto ].
    + exists t_true. constructor.
    + exists t_false. constructor.
    + exists t_zero. constructor.
    + destruct (IH a ltac:(lia) x v) as [r Hr]. exists (t_succ r). apply subst_6; auto.
    + destruct (IH a ltac:(lia) x v) as [ra Hra].
      destruct (IH b ltac:(lia) x v) as [rb Hrb].
      destruct (IH c ltac:(lia) x v) as [rc Hrc].
      exists (t_if ra rb rc). apply subst_7; auto.
    + destruct (IH a ltac:(lia) x v) as [ra Hra].
      destruct (IH b ltac:(lia) x v) as [rb Hrb].
      exists (t_app ra rb). apply subst_8; auto.
    + (* under a binder: rename it to a name that is in nobody's way *)
      destruct (fv_total v) as [r2 [Hfv Hin]].
      destruct (Stlc_x_fresh (x :: names v ++ names (t_lam p U b))) as [z Hz].
      simpl in Hz. rewrite in_app_iff in Hz. simpl in Hz.
      destruct (IH (sw p z b) ltac:(rewrite size_swap; lia) x v) as [r1 Hr1].
      exists (t_lam z U r1).
      apply subst_rel_alpha with (a2' := v) (a3' := t_lam z U (sw p z b)) (a4' := t_lam z U r1).
      * reflexivity.
      * apply aeq_rename_bound. simpl. intuition congruence.
      * reflexivity.
      * apply subst_9 with (r2 := r2).
        -- exact Hr1.
        -- exact Hfv.
        -- intuition congruence.
        -- intro H. apply Hin in H. intuition.
    + (* a record: substitute in each field *)
      assert (F : Forall (fun e => exists r, subst_rel x v (snd e) r) l).
      { apply Forall_forall. intros e He. apply IH.
        pose proof (size_field e l He). simpl in *. lia. }
      destruct (forall_exists _ _ F) as [lts [E G]]. subst l.
      exists (t_record (map (fun e => (fst (fst e), snd e)) lts)).
      rewrite <- map_fields. apply subst_12. exact G.
    + destruct (IH a ltac:(lia) x v) as [r Hr]. exists (t_dot r lb). apply subst_10; auto.
    + destruct (IH a ltac:(lia) x v) as [r Hr]. exists (t_up r U). apply subst_11; auto.
Qed.

Lemma subst_total x v t : exists r, subst_rel x v t r.
Proof. apply (subst_total_n (size t)). lia. Qed.

(* ---------------------------------------------------------------------- *)
(* What a typing derivation says about a term of a given form.

   A derivation need not end in the rule for the term's form: it can end
   in the rule that typing holds up to bound names. So each of these goes
   through the whole derivation. *)

Ltac alpha_case :=
  subst;
  match goal with
  | A : Stlc_t_aeq _ _ |- _ => inversion A; subst
  end.

Lemma inv_true Γ T : types Γ t_true T -> T = T_Bool.
Proof.
  intro H. remember t_true as t eqn:E. induction H; try discriminate; auto. alpha_case. auto.
Qed.

Lemma inv_false Γ T : types Γ t_false T -> T = T_Bool.
Proof.
  intro H. remember t_false as t eqn:E. induction H; try discriminate; auto. alpha_case. auto.
Qed.

Lemma inv_zero Γ T : types Γ t_zero T -> T = T_Nat.
Proof.
  intro H. remember t_zero as t eqn:E. induction H; try discriminate; auto. alpha_case. auto.
Qed.

Lemma inv_var Γ x T : types Γ (t_x x) T -> In (x, T) Γ.
Proof.
  intro H. remember (t_x x) as t eqn:E. induction H; try discriminate.
  - injection E as E. subst. assumption.
  - alpha_case. auto.
Qed.

Lemma inv_succ Γ t T : types Γ (t_succ t) T -> T = T_Nat /\ types Γ t T_Nat.
Proof.
  intro H. remember (t_succ t) as u eqn:E. revert t E.
  induction H; intros t0 E; try discriminate.
  - injection E as E. subst. auto.
  - alpha_case.
    match goal with IH : forall t, _ = t_succ t -> _ |- _ => destruct (IH _ eq_refl) as [E Ht] end.
    split; [ exact E | eapply types_alpha; eauto ].
Qed.

Lemma inv_if Γ t1 t2 t3 T :
  types Γ (t_if t1 t2 t3) T -> types Γ t1 T_Bool /\ types Γ t2 T /\ types Γ t3 T.
Proof.
  intro H. remember (t_if t1 t2 t3) as u eqn:E. revert t1 t2 t3 E.
  induction H; intros u1 u2 u3 E; try discriminate.
  - injection E as E1 E2 E3. subst. auto.
  - alpha_case.
    match goal with IH : forall a b c, _ = t_if a b c -> _ |- _ =>
      destruct (IH _ _ _ eq_refl) as [H1 [H2 H3]] end.
    repeat split; eapply types_alpha; eauto.
Qed.

(* an application: the function's type, and the argument at a subtype of
   what it takes *)
Lemma inv_app Γ t1 t2 T :
  types Γ (t_app t1 t2) T ->
  exists A U, types Γ t1 (T_arrow A T) /\ types Γ t2 U /\ sub U A.
Proof.
  intro H. remember (t_app t1 t2) as u eqn:E. revert t1 t2 E.
  induction H; intros u1 u2 E; try discriminate.
  - injection E as E1 E2. subst. eauto.
  - alpha_case.
    match goal with IH : forall a b, _ = t_app a b -> _ |- _ =>
      destruct (IH _ _ eq_refl) as [A [U [H1 [H2 Hs]]]] end.
    exists A, U. repeat split; [ eapply types_alpha; eauto | eapply types_alpha; eauto | exact Hs ].
Qed.

(* an upcast has the type it is upcast to, from a subtype *)
Lemma inv_up Γ t U T :
  types Γ (t_up t U) T -> T = U /\ exists S, types Γ t S /\ sub S U.
Proof.
  intro H. remember (t_up t U) as u eqn:E. revert t U E.
  induction H; intros t0 U0 E; try discriminate.
  - injection E as E1 E2. subst. eauto.
  - alpha_case.
    match goal with IH : forall a b, _ = t_up a b -> _ |- _ =>
      destruct (IH _ _ eq_refl) as [E [S [H1 Hs]]] end.
    split; [ exact E | ]. exists S. split; [ eapply types_alpha; eauto | exact Hs ].
Qed.

(* an abstraction has an arrow type from its annotation *)
Lemma inv_lam_type Γ x U b T : types Γ (t_lam x U b) T -> exists B, T = T_arrow U B.
Proof.
  intro H. remember (t_lam x U b) as u eqn:E. revert x U b E.
  induction H; intros x0 U0 b0 E; try discriminate.
  - injection E as E1 E2 E3. subst. eauto.
  - alpha_case. eauto.
Qed.

(* A record's typing gives each field a type. If the derivation went
   through another record, equal up to bound names, the types are that
   record's and the terms are this one's. *)
Lemma rcd_transfer Γ : forall (ltTs' : list (Stlc_l * Stlc_t * Stlc_T)) (l0 : list (Stlc_l * Stlc_t)),
  Forall2 (fun e f => fst e = fst f /\ aeq (snd e) (snd f)) l0
          (map (fun e => (fst (fst e), snd (fst e))) ltTs') ->
  Forall (fun e => types Γ (snd (fst e)) (snd e)) ltTs' ->
  exists ltTs : list (Stlc_l * Stlc_t * Stlc_T),
    l0 = map (fun e => (fst (fst e), snd (fst e))) ltTs /\
    map (fun e => (fst (fst e), snd e)) ltTs = map (fun e => (fst (fst e), snd e)) ltTs' /\
    Forall (fun e => types Γ (snd (fst e)) (snd e)) ltTs.
Proof.
  induction ltTs' as [| [[lb t] T] rest IH]; intros l0 H2 HF; simpl in *.
  - inversion H2; subst. exists []. repeat split; constructor.
  - inversion H2 as [| e f l0' fs [El Ae] H2' ]; subst. inversion HF; subst.
    destruct (IH _ H2' ltac:(assumption)) as [ltTs [E1 [E2 F]]].
    destruct e as [lb' t']. simpl in *. subst.
    exists ((lb, t', T) :: ltTs). simpl. repeat split.
    + congruence.
    + constructor; [ simpl; eapply types_alpha; eauto | assumption ].
Qed.

Lemma inv_rcd Γ l T : types Γ (t_record l) T ->
  exists ltTs : list (Stlc_l * Stlc_t * Stlc_T),
    l = map (fun e => (fst (fst e), snd (fst e))) ltTs /\
    T = T_Fields (map (fun e => (fst (fst e), snd e)) ltTs) /\
    Forall (fun e => types Γ (snd (fst e)) (snd e)) ltTs.
Proof.
  intro H. remember (t_record l) as u eqn:E. revert l E.
  induction H; intros l0 E; try discriminate.
  - injection E as E. subst. eauto.
  - alpha_case.
    match goal with IH : forall l, _ = t_record l -> _ |- _ =>
      destruct (IH _ eq_refl) as [ltTs' [E1 [E2 F]]] end.
    subst.
    match goal with HF : Forall2 _ l0 _ |- _ => destruct (rcd_transfer _ _ _ HF F) as [ltTs [E1 [E2 F']]] end.
    exists ltTs. repeat split; [ assumption | congruence | assumption ].
Qed.

(* a projection: its type is the type of the first field with the label *)
Lemma inv_dot Γ t l T : types Γ (t_dot t l) T ->
  exists R0, types Γ t R0 /\ lookup R0 l T.
Proof.
  intro H. remember (t_dot t l) as u eqn:E. revert t l E.
  induction H; intros t0 l0 E; try discriminate.
  - injection E as E1 E2. subst. eauto.
  - alpha_case.
    match goal with IH : forall a b, _ = t_dot a b -> _ |- _ =>
      destruct (IH _ _ eq_refl) as [R0 [H1 H2]] end.
    exists R0. split; [ eapply types_alpha; eauto | assumption ].
Qed.

(* ---------------------------------------------------------------------- *)
(* Looking a label up in a record type *)

Lemma lookup_det R l T1 T2 : lookup R l T1 -> lookup R l T2 -> T1 = T2.
Proof.
  intro H. revert T2. induction H; intros T2' H2; inversion H2; subst; auto; congruence.
Qed.

(* it finds the first field with the label *)
Lemma lookup_split F l T : lookup (T_Fields F) l T ->
  exists pre post, (F = pre ++ (l, T) :: post)%list /\ ~ In l (map fst pre).
Proof.
  intro H. remember (T_Fields F) as R eqn:E. revert F E.
  induction H; intros F E; injection E as E; subst.
  - exists [], l_1T_1s. split; [ reflexivity | intros [] ].
  - destruct (IHlookup _ eq_refl) as [pre [post [E N]]]. subst.
    exists ((l_1, T_1) :: pre), post. split; [ reflexivity | ].
    simpl. intros [E | H1]; [ congruence | contradiction ].
Qed.

Lemma lookup_in F l T : lookup (T_Fields F) l T -> In (l, T) F.
Proof.
  intro H. destruct (lookup_split _ _ _ H) as [pre [post [E _]]]. subst.
  apply in_or_app. right. left. reflexivity.
Qed.

(* ---------------------------------------------------------------------- *)
(* Subtyping, read backwards. S <: T has no rule that guesses, so what is
   below a type of a given form is found by looking at the rules. *)

Lemma sub_bool S : sub S T_Bool -> S = T_Bool.
Proof. intro H. inversion H; subst; reflexivity. Qed.

Lemma sub_nat S : sub S T_Nat -> S = T_Nat.
Proof. intro H. inversion H; subst; reflexivity. Qed.

Lemma sub_arrow S T1 T2 : sub S (T_arrow T1 T2) ->
  exists S1 S2, S = T_arrow S1 S2 /\ sub T1 S1 /\ sub S2 T2.
Proof. intro H. inversion H; subst. eauto. Qed.

(* below a record type: every field it has is there, at a subtype *)
Lemma sub_fields S F l T : sub S (T_Fields F) -> lookup (T_Fields F) l T ->
  exists Sl, lookup S l Sl /\ sub Sl T.
Proof.
  intros H HL. apply lookup_in in HL. inversion H; subst.
  apply in_map_iff in HL. destruct HL as [e [E He]]. injection E as E1 E2. subst.
  match goal with
  | F1 : Forall (fun e => lookup _ _ _) _, F2 : Forall (fun e => sub _ _) _ |- _ =>
      rewrite Forall_forall in F1, F2; exists (snd e); split; [ apply (F1 e He) | apply (F2 e He) ]
  end.
Qed.

(* ---------------------------------------------------------------------- *)
(* Canonical forms (TAPL 9.3.4) *)

Lemma canonical_bool Γ t : is_v t -> types Γ t T_Bool -> t = t_true \/ t = t_false.
Proof.
  intros Hv Ht. destruct Hv as [ | | n Hn | x U b | l Hl | v0 W Hv0 HW ]; auto.
  - destruct Hn.
    + apply inv_zero in Ht. discriminate.
    + apply inv_succ in Ht. destruct Ht. discriminate.
  - apply inv_lam_type in Ht. destruct Ht. discriminate.
  - apply inv_rcd in Ht. destruct Ht as [? [_ [E _]]]. discriminate.
  - apply inv_up in Ht. destruct Ht as [E _]. subst. inversion HW.
Qed.

Lemma canonical_nat Γ t : is_v t -> types Γ t T_Nat -> is_nv t.
Proof.
  intros Hv Ht. destruct Hv as [ | | n Hn | x U b | l Hl | v0 W Hv0 HW ]; auto.
  - apply inv_true in Ht. discriminate.
  - apply inv_false in Ht. discriminate.
  - apply inv_lam_type in Ht. destruct Ht. discriminate.
  - apply inv_rcd in Ht. destruct Ht as [? [_ [E _]]]. discriminate.
  - apply inv_up in Ht. destruct Ht as [E _]. subst. inversion HW.
Qed.

(* a value of a function type is an abstraction, or a value upcast to that type *)
Lemma canonical_arrow Γ t A B :
  is_v t -> types Γ t (T_arrow A B) ->
  (exists x U b, t = t_lam x U b) \/ (exists v0, t = t_up v0 (T_arrow A B) /\ is_v v0).
Proof.
  intros Hv Ht. destruct Hv as [ | | n Hn | x U b | l Hl | v0 W Hv0 HW ].
  - apply inv_true in Ht. discriminate.
  - apply inv_false in Ht. discriminate.
  - destruct Hn.
    + apply inv_zero in Ht. discriminate.
    + apply inv_succ in Ht. destruct Ht. discriminate.
  - left. exists x, U, b. reflexivity.
  - apply inv_rcd in Ht. destruct Ht as [? [_ [E _]]]. discriminate.
  - apply inv_up in Ht. destruct Ht as [E _]. subst. right. exists v0. auto.
Qed.

(* a value of a record type is a record of values, or a value upcast to that type *)
Lemma canonical_record Γ t F :
  is_v t -> types Γ t (T_Fields F) ->
  (exists l, t = t_record l /\ Forall (fun e => is_v (snd e)) l)
  \/ (exists v0, t = t_up v0 (T_Fields F) /\ is_v v0).
Proof.
  intros Hv Ht. destruct Hv as [ | | n Hn | x U b | l Hl | v0 W Hv0 HW ].
  - apply inv_true in Ht. discriminate.
  - apply inv_false in Ht. discriminate.
  - destruct Hn.
    + apply inv_zero in Ht. discriminate.
    + apply inv_succ in Ht. destruct Ht. discriminate.
  - apply inv_lam_type in Ht. destruct Ht. discriminate.
  - left. exists l. auto.
  - apply inv_up in Ht. destruct Ht as [E _]. subst. right. exists v0. auto.
Qed.

(* the labels of a record's fields and of its type's fields are the same *)
Lemma labels_same {L X Y : Type} (l : list (L * X * Y)) :
  map fst (map (fun e => (fst (fst e), snd (fst e))) l)
  = map fst (map (fun e => (fst (fst e), snd e)) l).
Proof. rewrite !map_map. reflexivity. Qed.

(* the field of a record's type, found in the record *)
Lemma split_fields {L X Y : Type} (ltTs : list (L * X * Y)) pre (lb : L) (T : Y) post :
  map (fun e => (fst (fst e), snd e)) ltTs = pre ++ (lb, T) :: post ->
  exists A t B, ltTs = A ++ (lb, t, T) :: B /\
                map (fun e => (fst (fst e), snd e)) A = pre /\
                map (fun e => (fst (fst e), snd e)) B = post.
Proof.
  intro E. apply map_eq_app in E. destruct E as [A [R [E1 [E2 E3]]]].
  destruct R as [| [[lb' t] T'] B]; simpl in E3; [ discriminate | ].
  injection E3 as E3a E3b E3c. subst.
  exists A, t, B. auto.
Qed.

(* either every field is a value, or there is a first one that steps *)
Lemma first_step (l : list (Stlc_l * Stlc_t)) :
  Forall (fun e => is_v (snd e) \/ exists t', evaluates (snd e) t') l ->
  Forall (fun e => is_v (snd e)) l \/
  exists pre lb t t' post, l = pre ++ (lb, t) :: post /\
                           Forall (fun e => is_v (snd e)) pre /\ evaluates t t'.
Proof.
  induction 1 as [| [lb t] l Hh _ IH]; simpl in *.
  - left. constructor.
  - destruct Hh as [V | [t' S]].
    + destruct IH as [Vs | [pre [lb' [u [u' [post [E [Vs S]]]]]]]].
      * left. constructor; assumption.
      * right. exists ((lb, t) :: pre), lb', u, u', post. subst. repeat split; auto.
    + right. exists [], lb, t, t', l. repeat split; auto.
Qed.

(* ---------------------------------------------------------------------- *)
(* Progress (TAPL 9.3.5): a closed, well-typed term is a value or steps *)

Theorem progress_holds : forall t T, types [] t T -> is_v t \/ exists t', evaluates t t'.
Proof.
  intros t T H. remember (@nil (Stlc_x * Stlc_T)) as G eqn:EG. revert EG.
  induction H as [Γ x T Hin | Γ x T1 t2 T2 r1 r2 Hd He Hn Ht IHt
                 | Γ t1 t2 T12 T11 U H1 IH1 H2 IH2 Hs | Γ | Γ | Γ | Γ t1 H1 IH1
                 | Γ t1 t2 t3 T H1 IH1 H2 IH2 H3 IH3 | ltTs Γ HF IHF
                 | Γ t l T R0 H1 IH1 HL | Γ t T S H1 IH1 Hs | Γ a2 a2' T A H1 IH1]
    using types_ind'; intro EG; subst.
  - (* T-Var *) contradiction.
  - (* T-Abs *) left. apply v_lam.
  - (* T-App *)
    right.
    destruct (IH1 eq_refl) as [V1 | [u1 S1]]; [ | eexists; apply E_App1; eauto ].
    destruct (IH2 eq_refl) as [V2 | [u2 S2]]; [ | eexists; apply E_App2; eauto ].
    destruct (canonical_arrow _ _ _ _ V1 H1) as [[x [U0 [b ->]]] | [v0 [-> V0]]].
    + destruct (subst_total x (t_up t2 U0) b) as [r Hr].
      exists r. apply E_AppAbs; assumption.
    + eexists. apply E_AppUp; assumption.
  - left. apply v_true.
  - left. apply v_false.
  - left. apply v_nv. apply nv_zero.
  - (* T-Succ *)
    destruct (IH1 eq_refl) as [V | [u S]].
    + left. apply v_nv. apply nv_succ. eapply canonical_nat; eauto.
    + right. eexists. apply E_Succ. eauto.
  - (* T-If *)
    right.
    destruct (IH1 eq_refl) as [V | [u S]]; [ | eexists; apply E_If; eauto ].
    destruct (canonical_bool _ _ V H1) as [-> | ->]; eexists; [ apply E_IfTrue | apply E_IfFalse ].
  - (* T-Rcd: all its fields are values, or the first that is not steps *)
    rewrite map_fields.
    assert (F : Forall (fun e => is_v (snd e) \/ exists t', evaluates (snd e) t') (map fst ltTs)).
    { apply Forall_map. eapply Forall_impl; [ | exact IHF ]. intros e He. apply He. reflexivity. }
    destruct (first_step _ F) as [Vs | [pre [lb [u [u' [post [E [Vs S]]]]]]]].
    + left. apply v_record. exact Vs.
    + right. rewrite E. eexists. apply E_Rcd; eassumption.
  - (* T-Proj *)
    right.
    destruct (IH1 eq_refl) as [V | [u S]]; [ | eexists; apply E_Proj; eauto ].
    assert (EF : exists F, R0 = T_Fields F) by (inversion HL; subst; eauto).
    destruct EF as [F ->].
    destruct (canonical_record _ _ _ V H1) as [[fl [-> Vs]] | [v0 [-> V0]]].
    + (* a record: the field is there *)
      destruct (inv_rcd _ _ _ H1) as [ltTs [E1 [E2 _]]]. injection E2 as E2. subst.
      destruct (lookup_split _ _ _ HL) as [pre [post [E3 Hn]]].
      destruct (split_fields _ _ _ _ _ E3) as [A [u [B [E4 [E5 E6]]]]].
      subst. rewrite map_app in *. simpl in *.
      apply Forall_app in Vs. destruct Vs as [Va Vb]. inversion Vb; subst.
      exists u. apply E_ProjRcd; try assumption.
      rewrite labels_same. exact Hn.
    + (* an upcast record: the upcast passes to the field *)
      eexists. apply E_ProjUp; eassumption.
  - (* T-Up: kept where it is to a function, a record or Top; gone at Bool and Nat *)
    destruct (IH1 eq_refl) as [V | [u S']]; [ | right; eexists; apply E_Up; eauto ].
    destruct T.
    + right. eexists. apply E_UpBool. exact V.
    + right. eexists. apply E_UpNat. exact V.
    + left. apply v_up; [ exact V | constructor ].
    + left. apply v_up; [ exact V | constructor ].
    + left. apply v_up; [ exact V | constructor ].
  - (* up to bound names *)
    destruct (IH1 eq_refl) as [V | [u S]].
    + left. eapply is_v_aeq; eauto.
    + right. exists u. eapply evaluates_alpha; [ eassumption | reflexivity | exact S ].
Qed.

(* ---------------------------------------------------------------------- *)
(* Typing under a change of names and of context

   One lemma that is weakening, strengthening and renaming at once: a
   typing survives any sequence of exchanges of names, in any context that
   gives the term's free names, as renamed, the types they had. It is
   proved in this generality because of the binder: going under a `λ x`
   into a context that already uses x, the bound name has to be exchanged
   for a fresh one first, and the induction has to allow for that. *)

Definition perm : Type := list (Stlc_x * Stlc_x).

Fixpoint pm (p : perm) (y : Stlc_x) : Stlc_x :=
  match p with
  | [] => y
  | (a, c) :: p' => sx a c (pm p' y)
  end.

Fixpoint pmt (p : perm) (t : Stlc_t) : Stlc_t :=
  match p with
  | [] => t
  | (a, c) :: p' => sw a c (pmt p' t)
  end.

Lemma pm_inj p y1 y2 : pm p y1 = pm p y2 -> y1 = y2.
Proof.
  induction p as [| [a c] p IH]; simpl; auto.
  intro H. apply IH. eapply sx_inj; eauto.
Qed.

Lemma pmt_x p x : pmt p (t_x x) = t_x (pm p x).
Proof. induction p as [| [a c] p IH]; simpl; [ | rewrite IH ]; reflexivity. Qed.
Lemma pmt_true p : pmt p t_true = t_true.
Proof. induction p as [| [a c] p IH]; simpl; [ | rewrite IH ]; reflexivity. Qed.
Lemma pmt_false p : pmt p t_false = t_false.
Proof. induction p as [| [a c] p IH]; simpl; [ | rewrite IH ]; reflexivity. Qed.
Lemma pmt_zero p : pmt p t_zero = t_zero.
Proof. induction p as [| [a c] p IH]; simpl; [ | rewrite IH ]; reflexivity. Qed.
Lemma pmt_succ p t : pmt p (t_succ t) = t_succ (pmt p t).
Proof. induction p as [| [a c] p IH]; simpl; [ | rewrite IH ]; reflexivity. Qed.
Lemma pmt_if p t1 t2 t3 : pmt p (t_if t1 t2 t3) = t_if (pmt p t1) (pmt p t2) (pmt p t3).
Proof. induction p as [| [a c] p IH]; simpl; [ | rewrite IH ]; reflexivity. Qed.
Lemma pmt_app p t1 t2 : pmt p (t_app t1 t2) = t_app (pmt p t1) (pmt p t2).
Proof. induction p as [| [a c] p IH]; simpl; [ | rewrite IH ]; reflexivity. Qed.
Lemma pmt_lam p x U b : pmt p (t_lam x U b) = t_lam (pm p x) U (pmt p b).
Proof. induction p as [| [a c] p IH]; simpl; [ | rewrite IH ]; reflexivity. Qed.

Lemma pmt_record p l :
  pmt p (t_record l) = t_record (map (fun e => (fst e, pmt p (snd e))) l).
Proof.
  induction p as [| [a c] p IH]; simpl.
  - f_equal. induction l as [| [lb u] l IHl]; simpl; congruence.
  - rewrite IH. simpl. rewrite map_map. reflexivity.
Qed.
Lemma pmt_dot p t l : pmt p (t_dot t l) = t_dot (pmt p t) l.
Proof. induction p as [| [a c] p IH]; simpl; [ | rewrite IH ]; reflexivity. Qed.
Lemma pmt_up p t U : pmt p (t_up t U) = t_up (pmt p t) U.
Proof. induction p as [| [a c] p IH]; simpl; [ | rewrite IH ]; reflexivity. Qed.

Lemma aeq_pmt p t u : aeq t u -> aeq (pmt p t) (pmt p u).
Proof.
  intro H. induction p as [| [a c] p IH]; simpl; [ exact H | apply Stlc_t_aeq_swap; exact IH ].
Qed.

Lemma in_dom (Γ : Stlc_Γ) y U : In (y, U) Γ -> In y (map fst Γ).
Proof. intro H. apply in_map_iff. exists (y, U). auto. Qed.

Lemma typing_perm : forall Γ t T, types Γ t T ->
  forall p Γ', (forall y U, In (y, U) Γ -> In y (fvs t) -> In (pm p y, U) Γ') ->
  types Γ' (pmt p t) T.
Proof.
  intros Γ t T H.
  induction H as [Γ x T Hin | Γ x T1 t2 T2 r1 r2 Hd He Hn Ht IHt
                 | Γ t1 t2 T12 T11 U H1 IH1 H2 IH2 Hs | Γ | Γ | Γ | Γ t1 H1 IH1
                 | Γ t1 t2 t3 T H1 IH1 H2 IH2 H3 IH3 | ltTs Γ HF IHF
                 | Γ t l T R0 H1 IH1 HL | Γ t T S H1 IH1 Hs | Γ a2 a2' T A H1 IH1]
    using types_ind'; intros p Γ' Hc.
  - (* T-Var *)
    rewrite pmt_x. apply T_Var. apply Hc; [ assumption | simpl; auto ].
  - (* T-Abs: the bound name is exchanged for one fresh for the new context *)
    inversion Hd; subst. inversion He; subst.
    rewrite pmt_lam.
    destruct (Stlc_x_fresh (map fst Γ' ++ names (t_lam (pm p x) T1 (pmt p t2)))) as [z Hz].
    rewrite in_app_iff in Hz.
    eapply types_alpha; [ apply aeq_rename_bound with (z := z); tauto | ].
    eapply T_Abs; [ apply dom_1 | apply extend_1 | tauto | ].
    change (sw (pm p x) z (pmt p t2)) with (pmt ((pm p x, z) :: p) t2).
    apply IHt. intros y V Hin Hfv. simpl.
    destruct Hin as [E | Hin].
    + injection E as E1 E2. subst. rewrite Stlc_x_swap_left. left. reflexivity.
    + right.
      assert (Hyx : y <> x).
      { intro E. subst. apply Hn. eapply in_dom; eauto. }
      assert (Hy : In (pm p y, V) Γ').
      { apply Hc; [ assumption | ]. simpl. apply in_remove_x. auto. }
      rewrite Stlc_x_swap_fresh; [ assumption | | ].
      * intro E. apply pm_inj in E. contradiction.
      * intro E. apply Hz. left. rewrite <- E. eapply in_dom; eauto.
  - (* T-App *)
    rewrite pmt_app. eapply T_App; [ apply IH1 | apply IH2 | exact Hs ];
      intros; apply Hc; auto; simpl; rewrite in_app_iff; auto.
  - rewrite pmt_true. constructor.
  - rewrite pmt_false. constructor.
  - rewrite pmt_zero. constructor.
  - rewrite pmt_succ. constructor. apply IH1. intros. apply Hc; auto.
  - rewrite pmt_if. constructor; [ apply IH1 | apply IH2 | apply IH3 ];
      intros; apply Hc; auto; simpl; rewrite !in_app_iff; auto.
  - (* T-Rcd: field by field *)
    rewrite pmt_record.
    set (ltTs2 := map (fun e => (fst (fst e), pmt p (snd (fst e)), snd e)) ltTs).
    assert (E1 : map (fun e => (fst e, pmt p (snd e))) (map (fun e => (fst (fst e), snd (fst e))) ltTs)
                 = map (fun e => (fst (fst e), snd (fst e))) ltTs2)
      by (unfold ltTs2; rewrite !map_map; reflexivity).
    assert (E2 : map (fun e => (fst (fst e), snd e)) ltTs = map (fun e => (fst (fst e), snd e)) ltTs2)
      by (unfold ltTs2; rewrite map_map; reflexivity).
    rewrite E1, E2. apply T_Rcd.
    apply Forall_forall. intros e2 He2. unfold ltTs2 in He2.
    apply in_map_iff in He2. destruct He2 as [e [Ee He]]. subst e2. simpl.
    rewrite Forall_forall in IHF. apply (IHF e He). intros y U Hin Hfv.
    apply Hc; [ assumption | ]. simpl. apply in_flat_map.
    exists (fst (fst e), snd (fst e)). split; [ | exact Hfv ].
    apply in_map_iff. exists e. auto.
  - (* T-Proj *)
    rewrite pmt_dot. eapply T_Proj; [ | exact HL ].
    apply IH1. intros. apply Hc; auto.
  - (* T-Up *)
    rewrite pmt_up. eapply T_Up; [ | exact Hs ].
    apply IH1. intros. apply Hc; auto.
  - (* up to bound names *)
    eapply types_alpha; [ apply aeq_pmt; exact A | ].
    apply IH1. intros y U Hin Hfv. apply Hc; [ assumption | ].
    apply (proj2 (aeq_fvs _ _ A y)). exact Hfv.
Qed.

(* weakening, and more: any context that agrees on the free names *)
Lemma typing_context Γ Γ' t T :
  types Γ t T -> (forall y U, In (y, U) Γ -> In y (fvs t) -> In (y, U) Γ') -> types Γ' t T.
Proof. intros H Hc. apply (typing_perm _ _ _ H [] Γ'). exact Hc. Qed.

(* one exchange of names *)
Lemma typing_swap Γ Γ' a c t T :
  types Γ t T -> (forall y U, In (y, U) Γ -> In y (fvs t) -> In (sx a c y, U) Γ') ->
  types Γ' (sw a c t) T.
Proof. intros H Hc. apply (typing_perm _ _ _ H [(a, c)] Γ'). exact Hc. Qed.

(* facts about which names are apart, from what is in the context *)
Ltac apart :=
  repeat (progress (simpl in *; rewrite ?in_app_iff in * ));
  intuition congruence.

(* An abstraction has an arrow type, and its body has the result type with
   the bound name exchanged for any name that is fresh. The bound name
   itself may be in the context already, which is why it is stated for a
   fresh one. *)
Lemma inv_lam Γ x U b T : types Γ (t_lam x U b) T ->
  exists B, T = T_arrow U B /\
    forall z, ~ In z (map fst Γ) -> ~ In z (names (t_lam x U b)) ->
              types ((z, U) :: Γ) (sw x z b) B.
Proof.
  intro H. remember (t_lam x U b) as u eqn:E. revert x U b E.
  induction H; intros x0 U0 b0 E; try discriminate.
  - (* T-Abs *)
    injection E as E1 E2 E3. subst.
    match goal with D : dom_rel _ _ |- _ => inversion D; subst end.
    match goal with X : extend_rel _ _ _ _ |- _ => inversion X; subst end.
    exists T_2. split; [ reflexivity | ].
    intros z Hz1 Hz2. eapply typing_swap; [ eassumption | ].
    intros y V [Eq | Hin] _.
    + injection Eq as E1 E2. subst. rewrite Stlc_x_swap_left. left. reflexivity.
    + right. rewrite Stlc_x_swap_fresh; [ assumption | | ].
      * intro Eq. rewrite Eq in Hin.
        match goal with N : ~ In x0 (map fst _) |- _ => apply N end.
        eapply in_dom; eauto.
      * intro Eq. rewrite Eq in Hin. apply Hz1. eapply in_dom; eauto.
  - (* up to bound names *)
    subst.
    match goal with A : Stlc_t_aeq (t_lam _ _ _) _ |- _ => inversion A; subst end.
    match goal with
    | Hb : Stlc_t_aeq (sw x0 ?w b0) (sw ?q1 ?w ?q3) |- _ =>
        destruct (IHtypes _ _ _ eq_refl) as [B [EB Hall]];
        exists B; split; [ exact EB | ];
        intros zn Hn1 Hn2;
        destruct (Stlc_x_fresh (zn :: w :: x0 :: q1 :: map fst a1 ++ names b0 ++ names q3))
          as [z2 Hz2];
        assert (T2 : types ((z2, U0) :: a1) (sw q1 z2 q3) B) by (apply Hall; apart);
        assert (A2 : Stlc_t_aeq (sw x0 z2 b0) (sw q1 z2 q3))
          by (apply (Stlc_t_aeq_rename w z2); solve [ exact Hb | apart ]);
        assert (T3 : types ((z2, U0) :: a1) (sw x0 z2 b0) B) by (eapply types_alpha; eauto);
        rewrite <- (Stlc_t_swap_cancel z2 zn x0 b0) by apart;
        eapply typing_swap; [ exact T3 | ];
        intros y V [Eq | Hin] _;
        [ injection Eq as E1 E2; subst; rewrite Stlc_x_swap_left; left; reflexivity
        | right; rewrite Stlc_x_swap_fresh;
          [ assumption
          | intro Eq; rewrite Eq in Hin; apply Hz2; right; right; right; right;
            apply in_or_app; left; eapply in_dom; eauto
          | intro Eq; rewrite Eq in Hin; apply Hn1; eapply in_dom; eauto ] ]
    end.
Qed.

(* ---------------------------------------------------------------------- *)
(* The free-names metafunction is the free names *)

Lemma without_in xs x r : without_rel xs x r -> forall y, In y r <-> In y xs /\ y <> x.
Proof.
  induction 1; intro y; simpl; [ tauto | | ]; rewrite IHwithout_rel; intuition congruence.
Qed.

Lemma fv_rel_fvs t xs : fv_rel t xs -> forall y, In y xs <-> In y (fvs t).
Proof.
  intro H.
  induction H as [x | | | | t xs H IH | x1 x2 t1 t2 H1 IH1 H2 IH2
                 | x1 x2 x3 t1 t2 t3 H1 IH1 H2 IH2 H3 IH3 | x T t1 r r1 H IH W
                 | t l xs H IH | t U xs H IH | ltxs HF IHF | a1 a1' a2 A H IH]
    using fv_rel_ind'; intro y; simpl; rewrite ?in_app_iff; try tauto.
  - apply IH.
  - rewrite IH1, IH2. tauto.
  - rewrite IH1, IH2, IH3. tauto.
  - rewrite (without_in _ _ _ W), in_remove_x, IH. tauto.
  - apply IH.
  - apply IH.
  - (* a record *)
    rewrite Forall_forall in IHF. rewrite !in_flat_map. split.
    + intros [e [He Hy]]. exists (fst (fst e), snd (fst e)). split.
      * apply in_map_iff. exists e. auto.
      * simpl. apply (IHF e He). exact Hy.
    + intros [e2 [He2 Hy]]. apply in_map_iff in He2. destruct He2 as [e [Ee He]]. subst e2.
      exists e. split; [ exact He | ]. apply (IHF e He). exact Hy.
  - rewrite IH. symmetry. apply aeq_fvs. exact A.
Qed.

(* ---------------------------------------------------------------------- *)
(* Substitution *)

(* the free names of [x ↦ v] b are free in v, or free in b and not x *)
Lemma subst_fvs x v b r : subst_rel x v b r ->
  forall y, In y (fvs r) -> In y (fvs v) \/ (In y (fvs b) /\ y <> x).
Proof.
  intro H.
  induction H as [x t_1 | x t_1 x_1 N | x t_1 | x t_1 | x t_1 | x t_1 t_2 r1 H IH
                 | x t_1 t_2 t_3 t_4 r1 r2 r3 H1 IH1 H2 IH2 H3 IH3
                 | x t_1 t_2 t_3 r1 r2 H1 IH1 H2 IH2 | x t_1 x_1 T t_2 r1 r2 H IH F N1 N2
                 | x t_1 t_2 l r1 H IH | x t_1 t_2 U r1 H IH | lts x t_1 HF IHF
                 | a1 a2 a2' a3 a3' a4 a4' A2 A3 A4 H IH]
    using subst_rel_ind'; intro y; simpl; rewrite ?in_app_iff, ?in_remove_x;
    repeat match goal with IH : forall y, In y _ -> _ |- _ => specialize (IH y) end;
    try (intuition congruence; fail).
  - (* a record *)
    rewrite Forall_forall in IHF. rewrite !in_flat_map.
    intros [e2 [He2 Hy]]. apply in_map_iff in He2. destruct He2 as [e [Ee He]]. subst e2.
    simpl in Hy. destruct (IHF e He y Hy) as [L | [R N]]; [ left; exact L | right ].
    split; [ | exact N ]. exists (fst (fst e), snd (fst e)). split; [ | exact R ].
    apply in_map_iff. exists e. auto.
  - (* up to bound names *)
    rewrite (aeq_fvs _ _ A2 y), (aeq_fvs _ _ A3 y), (aeq_fvs _ _ A4 y). tauto.
Qed.

(* substitution commutes with an exchange of names *)
Lemma subst_swap x v b r : subst_rel x v b r ->
  forall a c, subst_rel (sx a c x) (sw a c v) (sw a c b) (sw a c r).
Proof.
  intro H.
  induction H as [x t_1 | x t_1 x_1 N | x t_1 | x t_1 | x t_1 | x t_1 t_2 r1 H IH
                 | x t_1 t_2 t_3 t_4 r1 r2 r3 H1 IH1 H2 IH2 H3 IH3
                 | x t_1 t_2 t_3 r1 r2 H1 IH1 H2 IH2 | x t_1 x_1 T t_2 r1 r2 H IH F N1 N2
                 | x t_1 t_2 l r1 H IH | x t_1 t_2 U r1 H IH | lts x t_1 HF IHF
                 | a1 a2 a2' a3 a3' a4 a4' A2 A3 A4 H IH]
    using subst_rel_ind'; intros a c; simpl.
  - apply subst_1.
  - apply subst_2. intro E. apply sx_inj in E. contradiction.
  - apply subst_3.
  - apply subst_4.
  - apply subst_5.
  - apply subst_6. auto.
  - apply subst_7; auto.
  - apply subst_8; auto.
  - destruct (fv_total (sw a c t_1)) as [r2' [F' _]].
    apply subst_9 with (r2 := r2'); auto.
    + intro E. apply sx_inj in E. contradiction.
    + intro Hin. apply (fv_rel_fvs _ _ F') in Hin.
      apply (proj1 (fvs_swap a c t_1 (sx a c x_1))) in Hin.
      rewrite Stlc_x_swap_invol in Hin.
      apply N2. apply (fv_rel_fvs _ _ F). exact Hin.
  - apply subst_10. auto.
  - apply subst_11. auto.
  - (* a record: field by field *)
    set (lts2 := map (fun e => (fst (fst e), sw a c (snd (fst e)), sw a c (snd e))) lts).
    assert (E1 : map (fun e => (fst e, sw a c (snd e))) (map (fun e => (fst (fst e), snd (fst e))) lts)
                 = map (fun e => (fst (fst e), snd (fst e))) lts2)
      by (unfold lts2; rewrite !map_map; reflexivity).
    assert (E2 : map (fun e => (fst e, sw a c (snd e))) (map (fun e => (fst (fst e), snd e)) lts)
                 = map (fun e => (fst (fst e), snd e)) lts2)
      by (unfold lts2; rewrite !map_map; reflexivity).
    rewrite E1, E2. apply subst_12.
    apply Forall_forall. intros e2 He2. unfold lts2 in He2.
    apply in_map_iff in He2. destruct He2 as [e [Ee He]]. subst e2. simpl.
    rewrite Forall_forall in IHF. apply (IHF e He).
  - eapply subst_rel_alpha; [ apply Stlc_t_aeq_swap; eassumption
                            | apply Stlc_t_aeq_swap; eassumption
                            | apply Stlc_t_aeq_swap; eassumption
                            | apply IH ].
Qed.

(* What a substitution says about a term of a given form. As with typing,
   a derivation can end in the rule for bound names, so each goes through
   the whole derivation. *)

Lemma sinv_var x v y r : subst_rel x v (t_x y) r ->
  (y = x /\ aeq r v) \/ (y <> x /\ r = t_x y).
Proof.
  intro H. remember (t_x y) as b eqn:E. revert y E.
  induction H; intros y0 E; try discriminate.
  - injection E as E. subst. left. split; reflexivity.
  - injection E as E. subst. right. auto.
  - subst.
    match goal with A : Stlc_t_aeq (t_x y0) _ |- _ => inversion A; subst end.
    destruct (IHsubst_rel _ eq_refl) as [[E Hr] | [N Er]].
    + left. split; [ exact E | ].
      etransitivity; [ eassumption | ]. etransitivity; [ exact Hr | ]. symmetry. assumption.
    + right. split; [ exact N | ]. subst.
      match goal with A : Stlc_t_aeq _ (t_x y0) |- _ => inversion A; subst end. reflexivity.
Qed.

Ltac sinv_const :=
  let H := fresh "H" in
  intro H;
  match type of H with subst_rel _ _ ?c _ => remember c as b eqn:E end;
  induction H; try discriminate; auto;
  subst;
  match goal with A : Stlc_t_aeq ?c _ |- _ => is_constructor c; inversion A; subst end;
  match goal with IH : ?c = ?c -> _ |- _ => specialize (IH eq_refl); subst end;
  match goal with A : Stlc_t_aeq _ _ |- _ => inversion A; subst end; reflexivity.

Lemma sinv_true x v r : subst_rel x v t_true r -> r = t_true.
Proof. sinv_const. Qed.
Lemma sinv_false x v r : subst_rel x v t_false r -> r = t_false.
Proof. sinv_const. Qed.
Lemma sinv_zero x v r : subst_rel x v t_zero r -> r = t_zero.
Proof. sinv_const. Qed.

Lemma sinv_succ x v b r : subst_rel x v (t_succ b) r ->
  exists r1, r = t_succ r1 /\ subst_rel x v b r1.
Proof.
  intro H. remember (t_succ b) as u eqn:E. revert b E.
  induction H; intros b0 E; try discriminate.
  - injection E as E. subst. eauto.
  - subst.
    match goal with A : Stlc_t_aeq (t_succ b0) _ |- _ => inversion A; subst end.
    destruct (IHsubst_rel _ eq_refl) as [r1 [Er D1]]. subst.
    match goal with A : Stlc_t_aeq _ (t_succ r1) |- _ => inversion A; subst end.
    eexists. split; [ reflexivity | ].
    eapply subst_rel_alpha; eauto.
Qed.

Lemma sinv_if x v b1 b2 b3 r : subst_rel x v (t_if b1 b2 b3) r ->
  exists r1 r2 r3, r = t_if r1 r2 r3 /\
    subst_rel x v b1 r1 /\ subst_rel x v b2 r2 /\ subst_rel x v b3 r3.
Proof.
  intro H. remember (t_if b1 b2 b3) as u eqn:E. revert b1 b2 b3 E.
  induction H; intros c1 c2 c3 E; try discriminate.
  - injection E as E1 E2 E3. subst. eauto 8.
  - subst.
    match goal with A : Stlc_t_aeq (t_if c1 c2 c3) _ |- _ => inversion A; subst end.
    destruct (IHsubst_rel _ _ _ eq_refl) as [r1 [r2 [r3 [Er [D1 [D2 D3]]]]]]. subst.
    match goal with A : Stlc_t_aeq _ (t_if r1 r2 r3) |- _ => inversion A; subst end.
    do 3 eexists. split; [ reflexivity | ].
    repeat split; eapply subst_rel_alpha; eauto.
Qed.

Lemma sinv_app x v b1 b2 r : subst_rel x v (t_app b1 b2) r ->
  exists r1 r2, r = t_app r1 r2 /\ subst_rel x v b1 r1 /\ subst_rel x v b2 r2.
Proof.
  intro H. remember (t_app b1 b2) as u eqn:E. revert b1 b2 E.
  induction H; intros c1 c2 E; try discriminate.
  - injection E as E1 E2. subst. eauto 6.
  - subst.
    match goal with A : Stlc_t_aeq (t_app c1 c2) _ |- _ => inversion A; subst end.
    destruct (IHsubst_rel _ _ eq_refl) as [r1 [r2 [Er [D1 D2]]]]. subst.
    match goal with A : Stlc_t_aeq _ (t_app r1 r2) |- _ => inversion A; subst end.
    do 2 eexists. split; [ reflexivity | ].
    split; eapply subst_rel_alpha; eauto.
Qed.

Lemma sinv_dot x v b l r : subst_rel x v (t_dot b l) r ->
  exists r1, r = t_dot r1 l /\ subst_rel x v b r1.
Proof.
  intro H. remember (t_dot b l) as u eqn:E. revert b l E.
  induction H; intros b0 l0 E; try discriminate.
  - injection E as E1 E2. subst. eauto.
  - subst.
    match goal with A : Stlc_t_aeq (t_dot b0 l0) _ |- _ => inversion A; subst end.
    destruct (IHsubst_rel _ _ eq_refl) as [r1 [Er D1]]. subst.
    match goal with A : Stlc_t_aeq _ (t_dot r1 l0) |- _ => inversion A; subst end.
    eexists. split; [ reflexivity | ].
    eapply subst_rel_alpha; eauto.
Qed.

Lemma sinv_up x v b U r : subst_rel x v (t_up b U) r ->
  exists r1, r = t_up r1 U /\ subst_rel x v b r1.
Proof.
  intro H. remember (t_up b U) as u eqn:E. revert b U E.
  induction H; intros b0 U0 E; try discriminate.
  - injection E as E1 E2. subst. eauto.
  - subst.
    match goal with A : Stlc_t_aeq (t_up b0 U0) _ |- _ => inversion A; subst end.
    destruct (IHsubst_rel _ _ eq_refl) as [r1 [Er D1]]. subst.
    match goal with A : Stlc_t_aeq _ (t_up r1 U0) |- _ => inversion A; subst end.
    eexists. split; [ reflexivity | ].
    eapply subst_rel_alpha; eauto.
Qed.

(* A record's substitution goes field by field. If the derivation went
   through other records, equal up to bound names, the fields are these. *)
Lemma srcd_transfer x v v' : aeq v v' ->
  forall (lts' : list (Stlc_l * Stlc_t * Stlc_t)) (l0 lr : list (Stlc_l * Stlc_t)),
  Forall2 (fun e f => fst e = fst f /\ aeq (snd e) (snd f)) l0
          (map (fun e => (fst (fst e), snd (fst e))) lts') ->
  Forall2 (fun e f => fst e = fst f /\ aeq (snd e) (snd f)) lr
          (map (fun e => (fst (fst e), snd e)) lts') ->
  Forall (fun e => subst_rel x v' (snd (fst e)) (snd e)) lts' ->
  exists lts : list (Stlc_l * Stlc_t * Stlc_t),
    l0 = map (fun e => (fst (fst e), snd (fst e))) lts /\
    lr = map (fun e => (fst (fst e), snd e)) lts /\
    Forall (fun e => subst_rel x v (snd (fst e)) (snd e)) lts.
Proof.
  intro Av. induction lts' as [| [[lb t] r] rest IH]; intros l0 lr H2 H4 HF; simpl in *.
  - inversion H2; inversion H4; subst. exists []. repeat split; constructor.
  - inversion H2 as [| e f l0' fs [El Ae] H2' ]; subst.
    inversion H4 as [| e4 f4 lr' fs4 [El4 Ae4] H4' ]; subst.
    inversion HF; subst.
    destruct (IH _ _ H2' H4' ltac:(assumption)) as [lts [E1 [E2 F]]].
    destruct e as [lb1 t1]. destruct e4 as [lb4 r4]. simpl in *. subst.
    exists ((lb, t1, r4) :: lts). simpl. repeat split.
    constructor; [ simpl; eapply subst_rel_alpha; [ exact Av | exact Ae | exact Ae4 | assumption ]
                 | assumption ].
Qed.

Lemma sinv_record x v l r : subst_rel x v (t_record l) r ->
  exists lts : list (Stlc_l * Stlc_t * Stlc_t),
    l = map (fun e => (fst (fst e), snd (fst e))) lts /\
    r = t_record (map (fun e => (fst (fst e), snd e)) lts) /\
    Forall (fun e => subst_rel x v (snd (fst e)) (snd e)) lts.
Proof.
  intro H. remember (t_record l) as u eqn:E. revert l E.
  induction H; intros l0 E; try discriminate.
  - injection E as E. subst. eauto.
  - subst.
    match goal with A : Stlc_t_aeq (t_record l0) _ |- _ => inversion A; subst end.
    destruct (IHsubst_rel _ eq_refl) as [lts' [E1 [E2 F]]]. subst.
    match goal with A : Stlc_t_aeq _ (t_record _) |- _ => inversion A; subst end.
    match goal with
    | Av : Stlc_t_aeq a2 a2', H2 : Forall2 _ l0 _, H4 : Forall2 _ ?lr (map _ lts') |- _ =>
        destruct (srcd_transfer _ _ _ Av _ _ _ H2 H4 F) as [lts [E1 [E2 F']]]
    end.
    subst. eauto.
Qed.

(* Under a binder: for any fresh name z, the result is an abstraction over
   z of the substitution into the body with its bound name exchanged for z. *)
Lemma sinv_lam x v q U b r : subst_rel x v (t_lam q U b) r ->
  forall z, z <> x -> ~ In z (names v) -> ~ In z (names (t_lam q U b)) ->
  exists r1, aeq r (t_lam z U r1) /\ subst_rel x v (sw q z b) r1.
Proof.
  intro H. remember (t_lam q U b) as u eqn:E. revert q U b E.
  induction H; intros q0 U0 b0 E; try discriminate.
  - (* the clause for an abstraction *)
    injection E as E1 E2 E3. subst. intros z Hzx Hzv Hzb.
    exists (sw q0 z r1). split.
    + apply aeq_rename_bound_fv. simpl. rewrite in_remove_x. intros [Hz _].
      apply (subst_fvs _ _ _ _ H) in Hz. destruct Hz as [Hz | [Hz _]].
      * apply Hzv. apply fvs_names. exact Hz.
      * apply Hzb. simpl. right. apply fvs_names. exact Hz.
    + pose proof (subst_swap _ _ _ _ H q0 z) as S.
      rewrite (Stlc_x_swap_fresh q0 z x) in S by (simpl in Hzb; intuition congruence).
      eapply subst_rel_alpha; [ | reflexivity | reflexivity | exact S ].
      symmetry. apply aeq_swap_notfree; [ | exact Hzv ].
      intro Hq. match goal with F : fv_rel t_1 ?r2, N : ~ In q0 ?r2 |- _ =>
        apply N; apply (fv_rel_fvs _ _ F); exact Hq end.
  - (* up to bound names *)
    subst. intros zn Hnx Hnv Hnb.
    match goal with A : Stlc_t_aeq (t_lam q0 U0 b0) _ |- _ => inversion A; subst end.
    match goal with
    | Hb : Stlc_t_aeq (sw q0 ?w b0) (sw ?q1 ?w ?q3) |- _ =>
        destruct (Stlc_x_fresh (zn :: w :: a1 :: q0 :: q1 ::
                                  names a2 ++ names a2' ++ names b0 ++ names q3)) as [z2 Hz2];
        destruct (IHsubst_rel _ _ _ eq_refl z2) as [r1 [Ar S]]; [ apart | apart | apart | ];
        assert (A' : Stlc_t_aeq (sw q0 z2 b0) (sw q1 z2 q3))
          by (apply (Stlc_t_aeq_rename w z2); solve [ exact Hb | apart ]);
        assert (S2 : subst_rel a1 a2 (sw q0 z2 b0) r1)
          by (eapply subst_rel_alpha; [ eassumption | exact A' | reflexivity | exact S ]);
        pose proof (subst_swap _ _ _ _ S2 z2 zn) as S3;
        rewrite (Stlc_x_swap_fresh z2 zn a1) in S3 by apart;
        rewrite (Stlc_t_swap_fresh z2 zn a2) in S3 by apart;
        rewrite (Stlc_t_swap_cancel z2 zn q0 b0) in S3 by apart;
        exists (sw z2 zn r1); split; [ | exact S3 ];
        etransitivity; [ eassumption | ];
        etransitivity; [ exact Ar | ];
        apply aeq_rename_bound_fv; simpl; rewrite in_remove_x; intros [Hz _];
        apply (subst_fvs _ _ _ _ S2) in Hz; destruct Hz as [Hz | [Hz _]];
        [ apply fvs_names in Hz; apart
        | apply (proj1 (fvs_swap q0 z2 b0 zn)) in Hz;
          destruct (sx_cases q0 z2 zn) as [[Es _] | [[Es Ez] | [Es _]]];
          rewrite Es in Hz; apply fvs_names in Hz; apart ]
    end.
Qed.

(* ---------------------------------------------------------------------- *)
(* The substitution lemma (TAPL 9.3.8)

   Δ is Γ with x given the type A: it gives x only that type, and any
   other name only what Γ gives it. This says "Γ, x:A" where Γ may already
   have an x, which the new assumption hides. *)

Definition extends (Δ Γ : Stlc_Γ) (x : Stlc_x) (A : Stlc_T) : Prop :=
  forall y U, In (y, U) Δ -> (y = x /\ U = A) \/ (y <> x /\ In (y, U) Γ).

(* the fields of a record, substituted into and typed one by one *)
Lemma subst_fields (Γ Δ : Stlc_Γ) x v n :
  (forall b, size b <= n -> forall r T, subst_rel x v b r -> types Δ b T -> types Γ r T) ->
  forall (lts : list (Stlc_l * Stlc_t * Stlc_t)) (ltTs : list (Stlc_l * Stlc_t * Stlc_T)),
    map (fun e => (fst (fst e), snd (fst e))) lts = map (fun e => (fst (fst e), snd (fst e))) ltTs ->
    Forall (fun e => size (snd (fst e)) <= n) lts ->
    Forall (fun e => subst_rel x v (snd (fst e)) (snd e)) lts ->
    Forall (fun e => types Δ (snd (fst e)) (snd e)) ltTs ->
    exists lrT : list (Stlc_l * Stlc_t * Stlc_T),
      map (fun e => (fst (fst e), snd (fst e))) lrT = map (fun e => (fst (fst e), snd e)) lts /\
      map (fun e => (fst (fst e), snd e)) lrT = map (fun e => (fst (fst e), snd e)) ltTs /\
      Forall (fun e => types Γ (snd (fst e)) (snd e)) lrT.
Proof.
  intro H. induction lts as [| [[lb t] r] lts IH]; intros [| [[lb' t'] T] ltTs] E Hsz HS HT;
    simpl in E; try discriminate.
  - exists []. repeat split; constructor.
  - injection E as E1 E2 E3. subst. inversion Hsz; inversion HS; inversion HT; subst.
    destruct (IH ltTs E3) as [lrT [Ea [Eb F]]]; try assumption.
    exists ((lb', r, T) :: lrT). simpl in *. repeat split; [ congruence | congruence | ].
    constructor; [ simpl; eapply H; eauto | assumption ].
Qed.

Lemma subst_typing_n n : forall b, size b <= n ->
  forall x v r Γ Δ A T,
    subst_rel x v b r -> types Γ v A -> types Δ b T -> extends Δ Γ x A -> types Γ r T.
Proof.
  induction n as [| n IH]; intros b Hs x v r Γ Δ A T D Hv Hb He.
  - destruct b; simpl in Hs; lia.
  - destruct b as [y | | | | a | a1 a2 a3 | a1 a2 | p U b | l | a lb | a U]; simpl in Hs.
    + (* a variable *)
      apply inv_var in Hb. destruct (He _ _ Hb) as [[E1 E2] | [N Hin]];
        destruct (sinv_var _ _ _ _ D) as [[E Hr] | [N' Er]]; subst; try contradiction.
      * eapply types_alpha; eauto.
      * apply T_Var. assumption.
    + apply sinv_true in D. apply inv_true in Hb. subst. constructor.
    + apply sinv_false in D. apply inv_false in Hb. subst. constructor.
    + apply sinv_zero in D. apply inv_zero in Hb. subst. constructor.
    + destruct (sinv_succ _ _ _ _ D) as [r1 [-> D1]].
      destruct (inv_succ _ _ _ Hb) as [-> Hb1].
      constructor. eapply (IH a); eauto. lia.
    + destruct (sinv_if _ _ _ _ _ _ D) as [r1 [r2 [r3 [-> [D1 [D2 D3]]]]]].
      destruct (inv_if _ _ _ _ _ Hb) as [H1 [H2 H3]].
      constructor; [ eapply (IH a1) | eapply (IH a2) | eapply (IH a3) ]; eauto; lia.
    + destruct (sinv_app _ _ _ _ _ D) as [r1 [r2 [-> [D1 D2]]]].
      destruct (inv_app _ _ _ _ Hb) as [B [U [H1 [H2 Hsub]]]].
      eapply T_App; [ eapply (IH a1) | eapply (IH a2) | exact Hsub ]; eauto; lia.
    + (* under a binder, by way of a name fresh for everything *)
      destruct (Stlc_x_fresh (x :: names v ++ names (t_lam p U b) ++ map fst Δ ++ map fst Γ))
        as [z Hz].
      destruct (sinv_lam _ _ _ _ _ _ D z) as [r1 [Ar D1]]; [ apart | apart | apart | ].
      destruct (inv_lam _ _ _ _ _ Hb) as [B [-> Hall]].
      assert (T1 : types ((z, U) :: Δ) (sw p z b) B) by (apply Hall; apart).
      eapply types_alpha; [ exact Ar | ].
      eapply T_Abs; [ apply dom_1 | apply extend_1 | apart | ].
      eapply (IH (sw p z b)); [ rewrite size_swap; lia | exact D1 | | exact T1 | ].
      * eapply typing_context; [ exact Hv | ]. intros y V Hin _. right. exact Hin.
      * intros y V [Eq | Hin].
        -- injection Eq as E1 E2. subst. right. split; [ apart | left; reflexivity ].
        -- destruct (He _ _ Hin) as [L | [N Hin']]; [ left; exact L | right; split; [ exact N | right; exact Hin' ] ].
    + (* a record: each field *)
      destruct (sinv_record _ _ _ _ D) as [lts [E1 [-> HS]]].
      destruct (inv_rcd _ _ _ Hb) as [ltTs [E2 [-> HT]]]. subst l.
      assert (Hsz : Forall (fun e => size (snd (fst e)) <= n) lts).
      { apply Forall_forall. intros e He'.
        pose proof (size_field (fst (fst e), snd (fst e)) _
                               (in_map (fun e => (fst (fst e), snd (fst e))) _ _ He')).
        simpl in *. lia. }
      destruct (subst_fields Γ Δ x v n
                  (fun b Hb' r T D' T' => IH b Hb' x v r Γ Δ A T D' Hv T' He)
                  lts ltTs E2 Hsz HS HT) as [lrT [Ea [Eb F]]].
      rewrite <- Ea, <- Eb. apply T_Rcd. exact F.
    + (* a projection *)
      destruct (sinv_dot _ _ _ _ _ D) as [r1 [-> D1]].
      destruct (inv_dot _ _ _ _ Hb) as [R0 [H1 HL]].
      eapply T_Proj; [ | exact HL ]. eapply (IH a); eauto. lia.
    + (* an upcast *)
      destruct (sinv_up _ _ _ _ _ D) as [r1 [-> D1]].
      destruct (inv_up _ _ _ _ Hb) as [-> [S [H1 Hsub]]].
      eapply T_Up; [ | exact Hsub ]. eapply (IH a); eauto. lia.
Qed.

Lemma subst_typing x v b r Γ Δ A T :
  subst_rel x v b r -> types Γ v A -> types Δ b T -> extends Δ Γ x A -> types Γ r T.
Proof. apply (subst_typing_n (size b)). lia. Qed.

(* ---------------------------------------------------------------------- *)
(* Preservation (TAPL 9.3.9): a step keeps a term's type *)

(* the first field with a label, in a record and in its type, is one field *)
Lemma first_field {X Y : Type} : forall (ltTs : list (Stlc_l * X * Y)) l1 (l : Stlc_l) v l2 pre T post,
  l1 ++ (l, v) :: l2 = map (fun e => (fst (fst e), snd (fst e))) ltTs ->
  pre ++ (l, T) :: post = map (fun e => (fst (fst e), snd e)) ltTs ->
  ~ In l (map fst l1) -> ~ In l (map fst pre) -> In (l, v, T) ltTs.
Proof.
  induction ltTs as [| [[lb t] U] rest IH]; intros l1 l v l2 pre T post E1 E2 N1 N2.
  - destruct l1; discriminate.
  - destruct l1 as [| e l1]; destruct pre as [| p pre]; simpl in *.
    + injection E1 as E1a E1b E1c. injection E2 as E2a E2b E2c. subst. left. reflexivity.
    + injection E1 as E1a E1b E1c. injection E2 as E2a E2b. subst. simpl in N2. tauto.
    + injection E1 as E1a E1b. injection E2 as E2a E2b E2c. subst. simpl in N1. tauto.
    + injection E1 as E1a E1b. injection E2 as E2a E2b. subst. right.
      eapply IH; eauto.
Qed.

Theorem preservation_holds : forall t t', evaluates t t' ->
  forall Γ T, types Γ t T -> types Γ t' T.
Proof.
  intros t t' H.
  induction H as [t_1 t_2 t_1' H IH | v_1 t_2 t_2' V H IH | x T t_12 v_2 r1 V S
                 | t_1 t_1' H IH | t_2 t_3 | t_2 t_3 | t_1 t_2 t_3 t_1' H IH
                 | l2 l1 l v V2 V1 V Hn | t_1 l t_1' H IH | l1 l2 l t t_' V1 H IH
                 | t U t_' H IH | v V | v V | v_1 T_1 T_2 v_2 V1 V2 | F v l T V HLr
                 | a1 a1' a2 a2' A1 A2 H IH];
    intros Γ T0 Ht.
  - (* E-App1 *)
    destruct (inv_app _ _ _ _ Ht) as [A [U [H1 [H2 Hs]]]]. eapply T_App; eauto.
  - (* E-App2 *)
    destruct (inv_app _ _ _ _ Ht) as [A [U [H1 [H2 Hs]]]]. eapply T_App; eauto.
  - (* E-AppAbs: the argument goes in upcast to the parameter's type, so
       what replaces x has exactly the type x had *)
    destruct (inv_app _ _ _ _ Ht) as [A [U [Hl [Hv Hs]]]].
    destruct (inv_lam _ _ _ _ _ Hl) as [B [Earr Hall]].
    injection Earr as E1 E2. subst.
    assert (Hup : types Γ (t_up v_2 T) T) by (eapply T_Up; eauto).
    destruct (Stlc_x_fresh (map fst Γ ++ names (t_lam x T t_12))) as [z Hz].
    assert (Tz : types ((z, T) :: Γ) (sw x z t_12) B) by (apply Hall; apart).
    (* the context for the body itself: x at its type, and Γ without x *)
    set (Δ := (x, T) :: filter (fun e => negb (String.eqb (fst e) x)) Γ).
    assert (Tb : types Δ t_12 B).
    { rewrite <- (Stlc_t_swap_invol x z t_12).
      eapply typing_swap; [ exact Tz | ].
      intros y V' [Eq | Hin] Hfv.
      - injection Eq as E1 E2. subst. rewrite sx_right. left. reflexivity.
      - apply (proj1 (fvs_swap x z t_12 y)) in Hfv.
        assert (Hyz : y <> z).
        { intro E. subst. apply Hz. apply in_or_app. left. eapply in_dom; eauto. }
        assert (Hyx : y <> x).
        { intro E. subst. rewrite Stlc_x_swap_left in Hfv. apply fvs_names in Hfv. apart. }
        rewrite Stlc_x_swap_fresh by assumption.
        right. apply filter_In. split; [ exact Hin | ].
        simpl. apply Bool.negb_true_iff. apply String.eqb_neq. exact Hyx. }
    eapply subst_typing; [ eassumption | exact Hup | exact Tb | ].
    intros y V' [Eq | Hin].
    + injection Eq as E1 E2. subst. left. auto.
    + apply filter_In in Hin. destruct Hin as [Hin Hneq]. simpl in Hneq.
      apply Bool.negb_true_iff in Hneq. apply String.eqb_neq in Hneq.
      right. auto.
  - (* E-Succ *)
    destruct (inv_succ _ _ _ Ht) as [-> H1]. constructor. auto.
  - (* E-IfTrue *)
    destruct (inv_if _ _ _ _ _ Ht) as [H1 [H2 H3]]. assumption.
  - (* E-IfFalse *)
    destruct (inv_if _ _ _ _ _ Ht) as [H1 [H2 H3]]. assumption.
  - (* E-If *)
    destruct (inv_if _ _ _ _ _ Ht) as [H1 [H2 H3]]. constructor; auto.
  - (* E-ProjRcd: the field taken has the type the record's type gives it *)
    destruct (inv_dot _ _ _ _ Ht) as [R0 [H1 HL]].
    destruct (inv_rcd _ _ _ H1) as [ltTs [E1 [-> F]]].
    destruct (lookup_split _ _ _ HL) as [pre [post [E2 Hp]]].
    pose proof (first_field _ _ _ _ _ _ _ _ E1 (eq_sym E2) Hn Hp) as Hin.
    rewrite Forall_forall in F. apply (F _ Hin).
  - (* E-Proj *)
    destruct (inv_dot _ _ _ _ Ht) as [R0 [H1 HL]].
    eapply T_Proj; [ apply IH; exact H1 | exact HL ].
  - (* E-Rcd: one field steps, and keeps its type *)
    destruct (inv_rcd _ _ _ Ht) as [ltTs [E1 [-> F]]].
    symmetry in E1. apply map_eq_app in E1. destruct E1 as [A [R [-> [Ea Er]]]].
    destruct R as [| [[lb u] U] B]; simpl in Er; [ discriminate | ].
    injection Er as Er1 Er2 Er3. subst.
    apply Forall_app in F. destruct F as [Fa Fr]. inversion Fr; subst. simpl in *.
    replace (map (fun e => (fst (fst e), snd (fst e))) A ++ (l, t_') :: map (fun e => (fst (fst e), snd (fst e))) B)
      with (map (fun e => (fst (fst e), snd (fst e))) (A ++ (l, t_', U) :: B))
      by (rewrite map_app; reflexivity).
    replace (map (fun e => (fst (fst e), snd e)) (A ++ (l, t, U) :: B))
      with (map (fun e => (fst (fst e), snd e)) (A ++ (l, t_', U) :: B))
      by (rewrite !map_app; reflexivity).
    apply T_Rcd. apply Forall_app. split; [ assumption | ].
    constructor; [ simpl; auto | assumption ].
  - (* E-Up *)
    destruct (inv_up _ _ _ _ Ht) as [-> [S0 [H1 Hs]]].
    eapply T_Up; [ apply IH; exact H1 | exact Hs ].
  - (* E-UpBool: nothing is below Bool but Bool *)
    destruct (inv_up _ _ _ _ Ht) as [-> [S0 [H1 Hs]]].
    apply sub_bool in Hs. subst. exact H1.
  - (* E-UpNat *)
    destruct (inv_up _ _ _ _ Ht) as [-> [S0 [H1 Hs]]].
    apply sub_nat in Hs. subst. exact H1.
  - (* E-AppUp: the argument is upcast to what the function takes, and
       the result to what the upcast promised *)
    destruct (inv_app _ _ _ _ Ht) as [A [U [Hf [Hv Hs]]]].
    destruct (inv_up _ _ _ _ Hf) as [Earr [S0 [H1 Hs1]]].
    injection Earr as E1 E2. subst.
    destruct (sub_arrow _ _ _ Hs1) as [S1 [S2 [-> [Hdom Hcod]]]].
    eapply T_Up; [ | exact Hcod ].
    eapply T_App; [ exact H1 | eapply T_Up; [ exact Hv | exact Hs ] | exact Hdom ].
  - (* E-ProjUp: the field, at the type the upcast gave it *)
    destruct (inv_dot _ _ _ _ Ht) as [R0 [H1 HL]].
    destruct (inv_up _ _ _ _ H1) as [-> [S0 [Hv Hs]]].
    pose proof (lookup_det _ _ _ _ HL HLr) as E. subst.
    destruct (sub_fields _ _ _ _ Hs HLr) as [Sl [HLs Hsl]].
    eapply T_Up; [ | exact Hsl ]. eapply T_Proj; eassumption.
  - (* up to bound names *)
    eapply types_alpha; [ exact A2 | ].
    apply IH. eapply types_alpha; [ symmetry; exact A1 | exact Ht ].
Qed.

(* ---------------------------------------------------------------------- *)
(* The statements of Metatheory.v, in the algebra of relations *)

From AM Require Import Metatheory.

(* ⟶° ; φ(Γ) ≤ φ(Γ) *)
Theorem preservation_proved : preservation.
Proof.
  intros Γ t' T [t [Hs Ht]]. unfold conv, reduces in Hs. unfold phi in *.
  eapply preservation_holds; eauto.
Qed.

(* φ(Γ) ≤ ⟶° → φ(Γ) *)
Theorem preservation_residual_proved : preservation_residual.
Proof. apply preservation_forms. exact preservation_proved. Qed.

(* (⟶* )° ; φ(Γ) ≤ φ(Γ) *)
Theorem preservation_star_proved : preservation_star.
Proof. apply preservation_many. exact preservation_proved. Qed.

(* typed ≤ value ∨ steps, as coreflexives *)
Theorem progress_proved : progress.
Proof.
  intros t u [E [T HT]]. subst.
  destruct (progress_holds _ _ HT) as [V | S]; [ left | right ]; split; auto.
Qed.

(* Safety: a closed, well-typed term never gets stuck. However far it is
   evaluated, what it has become is a value or takes another step. *)
Theorem type_safety : forall t t' T,
  phi [] t T -> star reduces t t' -> is_v t' \/ exists t'', reduces t' t''.
Proof.
  intros t t' T Ht Hs.
  assert (Ht' : phi [] t' T).
  { apply (preservation_star_proved []). exists t. split; assumption. }
  exact (progress_holds _ _ Ht').
Qed.

(* ---------------------------------------------------------------------- *)
(* Uniqueness of types (TAPL 9.3.3) *)

Lemma functional_extend (Γ : Stlc_Γ) x U :
  functional Γ -> ~ In x (map fst Γ) -> functional ((x, U) :: Γ).
Proof.
  intros F N y A B [E1 | H1] [E2 | H2].
  - congruence.
  - injection E1 as E1 E1'. subst. exfalso. apply N. eapply in_dom; eauto.
  - injection E2 as E2 E2'. subst. exfalso. apply N. eapply in_dom; eauto.
  - eapply F; eauto.
Qed.

(* In a context that gives each name one type, a term has at most one type. *)
Lemma unique_types_holds : forall Γ t T1, types Γ t T1 ->
  functional Γ -> forall T2, types Γ t T2 -> T1 = T2.
Proof.
  intros Γ t T1 H.
  induction H as [Γ x T Hin | Γ x T1 t2 T2 r1 r2 Hd He Hn Ht IHt
                 | Γ t1 t2 T12 T11 U H1 IH1 H2 IH2 Hs | Γ | Γ | Γ | Γ t1 H1 IH1
                 | Γ t1 t2 t3 T H1 IH1 H2 IH2 H3 IH3 | ltTs Γ HF IHF
                 | Γ t l T R0 H1 IH1 HL | Γ t T S H1 IH1 Hs | Γ a2 a2' T A H1 IH1]
    using types_ind'; intros F T2' Hsnd.
  - (* T-Var *)
    apply inv_var in Hsnd. eapply F; eauto.
  - (* T-Abs: the other derivation's body, read back at the same bound name *)
    inversion Hd; subst. inversion He; subst.
    destruct (inv_lam _ _ _ _ _ Hsnd) as [B [-> Hall]]. f_equal.
    match goal with N : ~ In x (map fst ?G) |- _ => set (G0 := G) in * end.
    destruct (Stlc_x_fresh (map fst G0 ++ names (t_lam x T1 t2))) as [z Hz].
    assert (Tz : types ((z, T1) :: G0) (sw x z t2) B) by (apply Hall; apart).
    apply IHt; [ apply functional_extend; assumption | ].
    rewrite <- (Stlc_t_swap_invol x z t2).
    eapply typing_swap; [ exact Tz | ].
    intros y V [Eq | Hin] _.
    + injection Eq as E1 E2. subst. rewrite sx_right. left. reflexivity.
    + right. rewrite Stlc_x_swap_fresh; [ assumption | | ].
      * intro Eq. rewrite Eq in Hin. apply Hn. eapply in_dom; eauto.
      * intro Eq. rewrite Eq in Hin. apply Hz. apply in_or_app. left. eapply in_dom; eauto.
  - (* T-App *)
    destruct (inv_app _ _ _ _ Hsnd) as [A [U' [H1' [H2'' _]]]].
    specialize (IH1 F _ H1'). injection IH1 as E1 E2. assumption.
  - symmetry. eapply inv_true; eauto.
  - symmetry. eapply inv_false; eauto.
  - symmetry. eapply inv_zero; eauto.
  - destruct (inv_succ _ _ _ Hsnd) as [E _]. auto.
  - destruct (inv_if _ _ _ _ _ Hsnd) as [_ [H2a _]]. auto.
  - (* T-Rcd: field by field *)
    destruct (inv_rcd _ _ _ Hsnd) as [ltTs2 [E1 [-> F2]]]. f_equal.
    clear HF Hsnd. revert ltTs2 E1 F2.
    induction IHF as [| [[lb u] U] rest Hh _ IHr]; intros [| [[lb2 u2] U2] rest2] E1 F2;
      simpl in *; try discriminate; [ reflexivity | ].
    injection E1 as Ea Eb Ec. subst. inversion F2; subst. simpl in *.
    f_equal; [ f_equal; apply Hh; assumption | apply IHr; assumption ].
  - (* T-Proj: the record's type is unique, and so is its first field with the label *)
    destruct (inv_dot _ _ _ _ Hsnd) as [R2 [H2 HL2]].
    specialize (IH1 F _ H2). subst. eapply lookup_det; eauto.
  - (* T-Up: the type it is upcast to *)
    destruct (inv_up _ _ _ _ Hsnd) as [E _]. auto.
  - (* up to bound names *)
    apply IH1; [ assumption | ].
    eapply types_alpha; [ symmetry; exact A | exact Hsnd ].
Qed.

(* φ(Γ)° ; φ(Γ) ≤ Δ, where Γ is a function *)
Theorem unique_types_proved : unique_types.
Proof.
  intros Γ F T1 T2 [t [H1 H2]]. unfold conv, phi in *. unfold id.
  eapply unique_types_holds; eauto.
Qed.

(* And the condition is needed: with x at two types, x has both. *)
Theorem unique_types_everywhere_fails : ~ unique_types_everywhere.
Proof.
  intro U.
  assert (E : T_Nat = T_Bool).
  { apply (U [("x"%string, T_Nat); ("x"%string, T_Bool)]).
    exists (t_x "x"%string). unfold conv, phi.
    split; apply T_Var; simpl; auto. }
  discriminate.
Qed.

(* ---------------------------------------------------------------------- *)
(* Weakening (TAPL 9.3.7), as φ respecting a change of context *)

(* φ respects adding an assumption for a name the context does not have:
   the relational statement, from the lemma about contexts. *)
Theorem weakening_proved : weakening.
Proof.
  intros x T Γ t T' _ H. unfold phi in *.
  eapply typing_context; [ exact H | ].
  intros y V Hin _. right. exact Hin.
Qed.

(* It respects renaming too: exchanging two names in the context and in
   the term together, wherever that is done. *)
Theorem renaming_proved : forall a c,
  respects phi (fun _ => True)
           (map (fun e => (sx a c (fst e), snd e))) (sw a c) (fun T => T).
Proof.
  intros a c Γ t T _ H. unfold phi in *.
  eapply typing_swap; [ exact H | ].
  intros y V Hin _. apply in_map_iff. exists (y, V). auto.
Qed.

Print Assumptions preservation_proved.
Print Assumptions progress_proved.
Print Assumptions type_safety.
Print Assumptions unique_types_proved.
Print Assumptions weakening_proved.
