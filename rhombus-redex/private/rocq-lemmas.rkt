#lang racket/base
;; The lemmas the export to Rocq states and proves about a binding form:
;; that exchanging names behaves, that a fresh name always exists, and that
;; equality up to bound names is an equivalence. Each is text with «NAME»
;; where a generated name goes; "rocq.rkt" fills them in.
;;
;; The proofs are written to go through whatever the constructors of the
;; type are. They name no constructor: «BIND» is a tactic, defined by
;; "rocq.rkt" in place of «BINDDEF», that applies whichever binder's rule
;; fits the goal, and hypotheses are found by their shape.
;;
;; `lemmas-names` is about names alone and is stated once for each kind of
;; name; `lemmas-terms` once for each type with binding forms.
(provide lemmas-fresh-string lemmas-fresh-nat lemmas-names lemmas-terms lemmas-lists)

(define lemmas-fresh-string #<<EOT
Fixpoint «PAD» (n : nat) : string :=
  match n with 0 => EmptyString | S n => String "a"%char («PAD» n) end.
Fixpoint «BOUND» (l : list «X») : nat :=
  match l with [] => 0 | s :: l => S (String.length s + «BOUND» l) end.
Lemma «FRESH» : forall l : list «X», exists z, ~ In z l.
Proof.
  assert (L : forall n, String.length («PAD» n) = n) by (induction n; simpl; auto).
  assert (B : forall l s, In s l -> String.length s < «BOUND» l).
  { induction l; simpl; intros s H; [contradiction|].
    destruct H as [H|H]; [subst; lia | apply IHl in H; lia]. }
  intros l. exists («PAD» («BOUND» l)). intro H. apply B in H. rewrite L in H. lia.
Qed.

EOT
  )

(define lemmas-fresh-nat #<<EOT
Fixpoint «BOUND» (l : list «X») : nat :=
  match l with [] => 0 | n :: l => S (n + «BOUND» l) end.
Lemma «FRESH» : forall l : list «X», exists z, ~ In z l.
Proof.
  assert (B : forall l n, In n l -> n < «BOUND» l).
  { induction l; simpl; intros n H; [contradiction|].
    destruct H as [H|H]; [subst; lia | apply IHl in H; lia]. }
  intros l. exists («BOUND» l). intro H. apply B in H. lia.
Qed.

EOT
  )

(define lemmas-names #<<EOT
Ltac «CASES» :=
  unfold «SX»;
  repeat match goal with
         | |- context [«EQB» ?x ?y] =>
             is_var x; is_var y; destruct («EQB»_spec x y); subst; simpl
         end;
  congruence.
Lemma «SX»_invol : forall a b c, «SX» a b («SX» a b c) = c.
Proof. intros. «CASES». Qed.
Lemma «SX»_comm : forall a b c, «SX» a b c = «SX» b a c.
Proof. intros. «CASES». Qed.
Lemma «SX»_swap : forall a b c d e,
  «SX» a b («SX» c d e) = «SX» («SX» a b c) («SX» a b d) («SX» a b e).
Proof. intros. «CASES». Qed.
Lemma «SX»_fresh : forall a b c, c <> a -> c <> b -> «SX» a b c = c.
Proof. intros. «CASES». Qed.
Lemma «SX»_left : forall a b, «SX» a b a = b.
Proof. intros. «CASES». Qed.

EOT
  )

(define lemmas-terms #<<EOT
(* For a constructor that holds a list: the fact about the list from the
   fact about each of its elements. An element is a term, or a tuple with
   terms among its parts. *)
Ltac «T»_pairs :=
  repeat match goal with
         | e : (_ * _)%type |- _ => destruct e
         end.
Ltac «T»_list_eq :=
  match goal with
  | IH : Forall _ _ |- _ =>
      induction IH; «T»_pairs; simpl in *; rewrite ?map_app; simpl;
      first [ congruence
            | repeat match goal with
                     | |- _ :: _ = _ :: _ => f_equal
                     | |- (_, _) = (_, _) => f_equal
                     end;
              solve [ congruence | auto using «SX»_invol, «SX»_comm, «SX»_swap ] ]
  end.
Ltac «T»_list_fresh a b :=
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
              | «T»_pairs; simpl in *; rewrite ?in_app_iff in *; simpl in *;
                repeat match goal with
                       | |- (_, _) = (_, _) => f_equal
                       end;
                solve [ apply «SX»_fresh; intuition congruence
                      | apply He; intuition congruence
                      | intuition congruence ] ]
      | intuition congruence
      | intuition congruence ]
  end.
Ltac «T»_lists :=
  match goal with
  | IH : Forall _ ?l |- Forall2 _ ?l ?l =>
      induction IH; constructor; solve [ auto | simpl in *; intuition (auto; congruence) ]
  | IH : Forall2 _ ?l ?m, H2 : Forall2 ?R ?m ?n |- Forall2 ?R ?l ?n =>
      apply (redex_Forall2_trans R l m); [ | exact H2 ];
      first [ exact IH
            | eapply Forall2_impl; [ | exact IH ];
              simpl; intros; solve [ intuition (eauto; congruence) ] ]
  (* the hypothesis about the two lists themselves is set aside first, so
     that the induction is on the fact about their elements alone *)
  | IH : Forall2 _ ?l ?m, H : Forall2 _ ?l ?m |- Forall2 _ _ _ =>
      clear H; induction IH; simpl; constructor;
      solve [ auto | simpl in *; intuition (auto; congruence) ]
  end.

Lemma «SW»_invol : forall a b u, «SW» a b («SW» a b u) = u.
Proof. intros a b u. induction u«TIND»; simpl; f_equal; first [ «T»_list_eq | auto using «SX»_invol ]. Qed.
Lemma «SW»_comm : forall a b u, «SW» a b u = «SW» b a u.
Proof. intros a b u. induction u«TIND»; simpl; f_equal; first [ «T»_list_eq | auto using «SX»_comm ]. Qed.
Lemma «SW»_swap : forall a b c d u,
  «SW» a b («SW» c d u) = «SW» («SX» a b c) («SX» a b d) («SW» a b u).
Proof. intros a b c d u. induction u«TIND»; simpl; f_equal; first [ «T»_list_eq | auto using «SX»_swap ]. Qed.
Lemma «SW»_fresh : forall a b u,
  ~ In a («NM» u) -> ~ In b («NM» u) -> «SW» a b u = u.
Proof.
  intros a b u. induction u«TIND»; simpl; intros Ha Hb; rewrite ?in_app_iff in Ha, Hb; simpl in Ha, Hb;
    f_equal; first [ «T»_list_fresh a b | apply «SX»_fresh | auto ]; intuition congruence.
Qed.
Lemma «NM»_swap : forall a b u,
  «NM» («SW» a b u) = map («SX» a b) («NM» u).
Proof.
  intros a b u. induction u«TIND»; simpl; rewrite ?map_app; simpl;
    first [ congruence | repeat f_equal; first [ «T»_list_eq | congruence | auto ] ].
Qed.
Lemma «NM»_swap_in : forall a b z u,
  In («SX» a b z) («NM» («SW» a b u)) -> In z («NM» u).
Proof.
  intros a b z u H. rewrite «NM»_swap in H. apply in_map_iff in H.
  destruct H as [y [E Hy]].
  assert (y = z) by (rewrite <- («SX»_invol a b y), E; apply «SX»_invol).
  subst. assumption.
Qed.
Lemma «SW»_cancel : forall z z' x u,
  x <> z -> x <> z' -> ~ In z («NM» u) -> ~ In z' («NM» u) ->
  «SW» z z' («SW» x z u) = «SW» x z' u.
Proof.
  intros z z' x u ? ? ? ?.
  rewrite «SW»_swap, («SX»_fresh z z' x), «SX»_left, («SW»_fresh z z' u); auto.
Qed.

«BINDDEF»
Lemma «AEQ»_swap : forall a b t u,
  «AEQ» t u -> «AEQ» («SW» a b t) («SW» a b u).
Proof.
  intros a b t u H. induction H«AIND»; simpl; try (constructor; first [ «T»_lists | auto ]; fail).
  all: match goal with
       | Hz : ~ In ?z («NM» _) |- _ =>
           «BIND» («SX» a b z);
           first [ match goal with
                   | Hf : ~ In z («NM» ?t) |- _ =>
                       intro Hin; apply Hf; apply («NM»_swap_in a b z t); exact Hin
                   end
                 | rewrite <- !«SW»_swap; assumption
                 | assumption ]
       end.
Qed.
Lemma «AEQ»_refl : forall t, «AEQ» t t.
Proof.
  intros t. induction t«TIND»; try (constructor; first [ «T»_lists | auto ]; fail).
  all: match goal with
       | |- «AEQ» ?t ?t =>
           let zz := fresh "zz" in
           let Hzz := fresh "Hzz" in
           destruct («FRESH» («NM» t)) as [zz Hzz]; «BIND» zz; auto using «AEQ»_swap
       end.
Qed.
Lemma «AEQ»_sym : forall t u, «AEQ» t u -> «AEQ» u t.
Proof.
  intros t u H. induction H«AIND»; try (constructor; first [ «T»_lists | auto ]; fail).
  all: match goal with
       | Hz : ~ In ?z («NM» _) |- _ => «BIND» z; auto
       end.
Qed.
Lemma «AEQ»_rename : forall z z' x y t u,
  x <> z -> x <> z' -> ~ In z («NM» t) -> ~ In z' («NM» t) ->
  y <> z -> y <> z' -> ~ In z («NM» u) -> ~ In z' («NM» u) ->
  «AEQ» («SW» x z t) («SW» y z u) ->
  «AEQ» («SW» x z' t) («SW» y z' u).
Proof.
  intros z z' x y t u ? ? ? ? ? ? ? ? H.
  apply («AEQ»_swap z z') in H.
  rewrite !«SW»_cancel in H; auto.
Qed.
Lemma «AEQ»_trans : forall t u, «AEQ» t u -> forall v, «AEQ» u v -> «AEQ» t v.
Proof.
  intros t u H. induction H«AIND»; intros v Hv; inversion Hv; subst;
    try (constructor; first [ «T»_lists | eauto ]; fail).
  all: match goal with
       | Ha : ~ In ?za («NM» ?tp), Hb : ~ In ?zb («NM» ?tr) |- «AEQ» ?tp ?tr =>
           match goal with
           | Hq : ~ In za («NM» ?tq) |- _ =>
               let zz := fresh "zz" in
               let Hzz := fresh "Hzz" in
               destruct («FRESH» («NM» tp ++ «NM» tq ++ «NM» tr ++ [za; zb])) as [zz Hzz];
               repeat (progress (simpl in *; rewrite ?in_app_iff in * ));
               «BIND» zz; simpl; rewrite ?in_app_iff; simpl;
               first [ match goal with
                       | Hpq : «AEQ» («SW» ?x ?z1 ?t) («SW» ?y ?z1 ?u),
                         Hqr : «AEQ» («SW» ?y ?z2 ?u) («SW» ?w ?z2 ?s)
                         |- «AEQ» («SW» ?x zz ?t) («SW» ?w zz ?s) =>
                           let A := fresh "A" in
                           assert (A : «AEQ» («SW» y zz u) («SW» w zz s));
                           [ apply («AEQ»_rename z2 zz); solve [ assumption | intuition congruence ] | ];
                           apply («AEQ»_swap zz z1) in A;
                           rewrite («SW»_cancel zz z1 y u) in A by (intuition congruence);
                           match goal with
                           | IH : forall v, _ -> «AEQ» («SW» x z1 t) v |- _ => apply IH in A
                           end;
                           apply («AEQ»_swap z1 zz) in A;
                           rewrite («SW»_cancel z1 zz x t) in A by (intuition congruence);
                           rewrite («SW»_comm z1 zz), «SW»_invol in A;
                           exact A
                       end
                     | solve [ eauto ]
                     | solve [ intuition congruence ] ]
           end
       end.
Qed.

#[export] Instance «AEQ»_equivalence : Equivalence «AEQ».
Proof.
  split.
  - exact «AEQ»_refl.
  - exact «AEQ»_sym.
  - intros t u v H1 H2. exact («AEQ»_trans t u H1 v H2).
Qed.
EOT
  )


;; about lists alone, stated once in a file
(define lemmas-lists #<<EOT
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

EOT
  )
