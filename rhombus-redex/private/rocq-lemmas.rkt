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
;; The pieces, in the order "rocq.rkt" puts them together:
;;   lemmas-lists         about lists alone, once in a file
;;   lemmas-fresh-*, lemmas-names   about names of one kind, once for each
;;   lemmas-tactics       for a type, once
;;   lemmas-swap          for a type and each kind of name it holds
;;   lemmas-cross         for a type and each two kinds of name it holds
;;   lemmas-aeq-swap      for a type with binding and each kind of name
;;   lemmas-aeq-rename    ... and each kind of name it binds
;;   lemmas-aeq-refl-sym, lemmas-aeq-trans   for a type with binding
;; Proved lemmas go into the hint database `redex`, which is how a proof
;; about one type uses the lemmas of the types it holds.
(provide lemmas-fresh-string lemmas-fresh-nat lemmas-names lemmas-lists lemmas-tactics lemmas-swap lemmas-cross lemmas-aeq-swap lemmas-aeq-refl-sym lemmas-aeq-rename lemmas-aeq-trans)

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
#[export] Hint Resolve «SX»_invol «SX»_comm «SX»_swap : redex.

EOT
  )

(define lemmas-lists #<<EOT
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

EOT
  )

(define lemmas-tactics #<<EOT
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
              solve [ congruence | auto with redex ] ]
  end.
Ltac «T»_lists :=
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

EOT
  )

(define lemmas-swap #<<EOT
Ltac «SW»_list_fresh a b :=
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
Lemma «SW»_invol : forall a b u, «SW» a b («SW» a b u) = u.
Proof. intros a b u. induction u«TIND»; simpl; f_equal; first [ «T»_list_eq | auto with redex ]. Qed.
#[export] Hint Resolve «SW»_invol : redex.
Lemma «SW»_comm : forall a b u, «SW» a b u = «SW» b a u.
Proof. intros a b u. induction u«TIND»; simpl; f_equal; first [ «T»_list_eq | auto with redex ]. Qed.
#[export] Hint Resolve «SW»_comm : redex.
Lemma «SW»_swap : forall a b c d u,
  «SW» a b («SW» c d u) = «SW» («SX» a b c) («SX» a b d) («SW» a b u).
Proof. intros a b c d u. induction u«TIND»; simpl; f_equal; first [ «T»_list_eq | auto with redex ]. Qed.
#[export] Hint Resolve «SW»_swap : redex.
Lemma «SW»_fresh : forall a b u,
  ~ In a («NM» u) -> ~ In b («NM» u) -> «SW» a b u = u.
Proof.
  intros a b u. induction u«TIND»; simpl; intros Ha Hb; rewrite ?in_app_iff in Ha, Hb; simpl in Ha, Hb;
    f_equal; first [ «SW»_list_fresh a b | apply «SX»_fresh«SUBFRESH» | auto ]; intuition congruence.
Qed.
Lemma «NM»_swap : forall a b u,
  «NM» («SW» a b u) = map («SX» a b) («NM» u).
Proof.
  intros a b u. induction u«TIND»; simpl; rewrite ?map_app; simpl;
    first [ congruence
          | repeat match goal with
                   | |- _ ++ _ = _ ++ _ => f_equal
                   | |- _ :: _ = _ :: _ => f_equal
                   end;
            first [ «T»_list_eq | congruence | auto with redex ] ].
Qed.
#[export] Hint Resolve «NM»_swap : redex.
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

EOT
  )

(define lemmas-cross #<<EOT
Lemma «SWA»_past_«B» : forall a b c d u,
  «SWA» a b («SWB» c d u) = «SWB» c d («SWA» a b u).
Proof. intros a b c d u. induction u«TIND»; simpl; f_equal; first [ «T»_list_eq | auto with redex ]. Qed.
«HINT»
Lemma «NMA»_past_«B» : forall c d u, «NMA» («SWB» c d u) = «NMA» u.
Proof.
  intros c d u. induction u«TIND»; simpl;
    first [ congruence
          | repeat match goal with
                   | |- _ ++ _ = _ ++ _ => f_equal
                   | |- _ :: _ = _ :: _ => f_equal
                   end;
            first [ «T»_list_eq | congruence | auto with redex ] ].
Qed.
#[export] Hint Resolve «NMA»_past_«B» : redex.

EOT
  )

(define lemmas-aeq-swap #<<EOT
Lemma «AEQ»_swap«SFX» : forall a b t u,
  «AEQ» t u -> «AEQ» («SW» a b t) («SW» a b u).
Proof.
  intros a b t u H. induction H«AIND»; simpl; try (constructor; first [ «T»_lists | auto with redex ]; fail).
  all: match goal with
       | Hz : ~ In ?z _ |- _ =>
           («BIND» («SX» a b z) + «BIND» z);
           first [ match goal with
                   | Hf : ~ In z («NM» ?t) |- _ =>
                       intro Hin; apply Hf; apply («NM»_swap_in a b z t); exact Hin
                   end«PASTALTS»
                 | «UNSWAP»; assumption
                 | assumption
                 | solve [ auto with redex ] ]
       end.
Qed.
#[export] Hint Resolve «AEQ»_swap«SFX» : redex.
EOT
  )

(define lemmas-aeq-refl-sym #<<EOT
Lemma «AEQ»_refl : forall t, «AEQ» t t.
Proof.
  intros t. induction t«TIND»; try (constructor; first [ «T»_lists | auto with redex ]; fail).
  all: match goal with
       | |- «AEQ» ?t ?t =>
           first [ «FRESHBIND» ]
       end.
Qed.
#[export] Hint Resolve «AEQ»_refl : redex.
Lemma «AEQ»_sym : forall t u, «AEQ» t u -> «AEQ» u t.
Proof.
  intros t u H. induction H«AIND»; try (constructor; first [ «T»_lists | auto with redex ]; fail).
  all: match goal with
       | Hz : ~ In ?z _ |- _ => «BIND» z; solve [ auto with redex ]
       end.
Qed.
#[export] Hint Resolve «AEQ»_sym : redex.
EOT
  )

(define lemmas-aeq-rename #<<EOT
Lemma «AEQ»_rename«SFX» : forall z z' x y t u,
  x <> z -> x <> z' -> ~ In z («NM» t) -> ~ In z' («NM» t) ->
  y <> z -> y <> z' -> ~ In z («NM» u) -> ~ In z' («NM» u) ->
  «AEQ» («SW» x z t) («SW» y z u) ->
  «AEQ» («SW» x z' t) («SW» y z' u).
Proof.
  intros z z' x y t u ? ? ? ? ? ? ? ? H.
  apply («AEQ»_swap«SFX» z z') in H.
  rewrite !«SW»_cancel in H; auto.
Qed.
Ltac «AEQ»_trans_step«SFX» :=
  match goal with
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
                      [ apply («AEQ»_rename«SFX» z2 zz); solve [ assumption | intuition congruence ] | ];
                      apply («AEQ»_swap«SFX» zz z1) in A;
                      rewrite («SW»_cancel zz z1 y u) in A by (intuition congruence);
                      match goal with
                      | IH : forall v, _ -> «AEQ» («SW» x z1 t) v |- _ => apply IH in A
                      end;
                      apply («AEQ»_swap«SFX» z1 zz) in A;
                      rewrite («SW»_cancel z1 zz x t) in A by (intuition congruence);
                      rewrite («SW»_comm z1 zz), «SW»_invol in A;
                      exact A
                  end
                | solve [ eauto with redex ]
                | solve [ intuition congruence ] ]
      end
  end.
EOT
  )

(define lemmas-aeq-trans #<<EOT
Lemma «AEQ»_trans : forall t u, «AEQ» t u -> forall v, «AEQ» u v -> «AEQ» t v.
Proof.
  intros t u H. induction H«AIND»; intros v Hv; inversion Hv; subst;
    try (constructor; first [ «T»_lists | eauto with redex ]; fail).
  all: first [ «TRANSSTEPS» ].
Qed.
#[export] Hint Resolve «AEQ»_trans : redex.

#[export] Instance «AEQ»_equivalence : Equivalence «AEQ».
Proof.
  split.
  - exact «AEQ»_refl.
  - exact «AEQ»_sym.
  - intros t u v H1 H2. exact («AEQ»_trans t u H1 v H2).
Qed.
EOT
  )

