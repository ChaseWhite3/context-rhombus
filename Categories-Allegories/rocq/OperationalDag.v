(* The diamond wiring interpreted as typed binary relations. *)
From Stdlib Require Import String.
From RelationAlgebra Require Import rel.
From CA Require Import Allegory AllegoryModel.

Local Open Scope string_scope.

Section Diamond.
  Context {A B C D E : monoid.ob hrel_monoid_ops}.
  Variables (P : hrel A B) (Q : hrel B C) (R : hrel B D)
    (J : hrel (C * D) E).

  (* A frame keeps every wire produced so far. A node adds exactly one
     value, and the projection selects the result. *)
  Definition run_b : hrel A (A * B) :=
    fun a ab => fst ab = a /\ P a (snd ab).
  Definition run_c : hrel (A * B) (A * B * C) :=
    fun ab abc => fst abc = ab /\ Q (snd ab) (snd abc).
  Definition run_d : hrel (A * B * C) (A * B * C * D) :=
    fun abc abcd => fst abcd = abc /\ R (snd (fst abc)) (snd abcd).
  Definition run_e : hrel (A * B * C * D) (A * B * C * D * E) :=
    fun abcd abcde => fst abcde = abcd /\ J (snd (fst abcd), snd abcd) (snd abcde).
  Definition outputs : hrel (A * B * C * D * E) E :=
    fun abcde e => snd abcde = e.

  Local Definition pack (source target : monoid.ob hrel_monoid_ops)
    (arrow : hrel source target) :
    { a : monoid.ob hrel_monoid_ops & { b : monoid.ob hrel_monoid_ops & hrel a b } } :=
    existT _ source (existT _ target arrow).

  Definition diamond_env (name : Allegory_x) :=
    match name with
    | "run-b" => pack _ _ run_b
    | "run-c" => pack _ _ run_c
    | "run-d" => pack _ _ run_d
    | "run-e" => pack _ _ run_e
    | "outputs" => pack _ _ outputs
    | _ => pack A E (fun _ _ => False)
    end.

  Definition diamond_term : Allegory_m :=
    m_then (m_then (m_then (m_then (m_x "run-b") (m_x "run-c"))
      (m_x "run-d")) (m_x "run-e")) (m_x "outputs").

  Local Definition then_rel {a b c : monoid.ob hrel_monoid_ops} :=
    @hrel_dot a b c.

  Definition diamond_relation : hrel A E :=
    then_rel (then_rel (then_rel (then_rel run_b run_c) run_d) run_e) outputs.

  Theorem diamond_denotes :
    denotes (X := hrel_monoid_ops) diamond_env diamond_term A E diamond_relation.
  Proof.
    unfold diamond_term, diamond_relation, then_rel.
    repeat (apply denotes_compose).
    all: apply denotes_var.
  Qed.

  Theorem diamond_shared : forall a e,
    diamond_relation a e <->
    exists b c d, P a b /\ Q b c /\ R b d /\ J (c, d) e.
  Proof.
    intros a e.
    unfold diamond_relation, then_rel, hrel_dot, run_b, run_c, run_d, run_e, outputs.
    split.
    - intros [abcde [abcd [abc [ab H_b H_c] H_d] H_e] H_out].
      destruct ab as [a' b], abc as [ab' c], abcd as [abc' d], abcde as [abcd' e'].
      cbn in *. destruct H_b, H_c, H_d, H_e. subst.
      exists b, c, d. now repeat split.
    - intros (b & c & d & Hp & Hq & Hr & Hj).
      exists ((((a, b), c), d), e); [| reflexivity].
      exists (((a, b), c), d); [| now split].
      exists ((a, b), c); [| now split].
      exists (a, b); now split.
  Qed.
End Diamond.
