(* The language Allegory, exported from Redex by rhombus-redex. *)
From Stdlib Require Import String List.
Import ListNotations.

Definition Allegory_x : Type := string.

Inductive Allegory_m : Type :=
  | m_x : Allegory_x -> Allegory_m
  | m_then : Allegory_m -> Allegory_m -> Allegory_m
  | m_converse_after : Allegory_m -> Allegory_m
  | m_meet : Allegory_m -> Allegory_m -> Allegory_m
.

Inductive Allegory_k : Type :=
  | k_composite : Allegory_k
  | k_double : Allegory_k
  | k_meet : Allegory_k
.

Inductive Allegory_d : Type :=
  | d_reflexive : Allegory_m -> Allegory_d
  | d_chain : Allegory_d -> Allegory_d -> Allegory_d
  | d_useModular : Allegory_m -> Allegory_m -> Allegory_m -> Allegory_d
  | d_forward : Allegory_k -> Allegory_m -> Allegory_d
  | d_backward : Allegory_k -> Allegory_m -> Allegory_d
  | d_composeLeft : Allegory_d -> Allegory_m -> Allegory_d
  | d_composeRight : Allegory_m -> Allegory_d -> Allegory_d
  | d_meetLeft : Allegory_d -> Allegory_m -> Allegory_d
  | d_meetRight : Allegory_m -> Allegory_d -> Allegory_d
  | d_underConverse : Allegory_d -> Allegory_d
.

Inductive converse_axiom : Allegory_k -> Allegory_m -> Allegory_m -> Prop :=
  | composite_equation : forall (m_1 m_2 : Allegory_m),
      converse_axiom k_composite (m_converse_after (m_then m_1 m_2)) (m_then (m_converse_after m_2) (m_converse_after m_1))
  | double_equation : forall (m : Allegory_m),
      converse_axiom k_double (m_converse_after (m_converse_after m)) m
  | meet_equation : forall (m_1 m_2 : Allegory_m),
      converse_axiom k_meet (m_converse_after (m_meet m_1 m_2)) (m_meet (m_converse_after m_1) (m_converse_after m_2))
.

Inductive converse_rewrites : Allegory_m -> Allegory_m -> Prop :=
  | converse_of_a_composite : forall (m_1 m_2 : Allegory_m),
      converse_axiom k_composite m_1 m_2 ->
      converse_rewrites m_1 m_2
  | double_converse : forall (m_1 m_2 : Allegory_m),
      converse_axiom k_double m_1 m_2 ->
      converse_rewrites m_1 m_2
  | converse_of_a_meet : forall (m_1 m_2 : Allegory_m),
      converse_axiom k_meet m_1 m_2 ->
      converse_rewrites m_1 m_2
  | converse_rewrites_in_2 : forall (m_91 m_1 m_92 : Allegory_m),
      converse_rewrites m_91 m_92 ->
      converse_rewrites (m_then m_91 m_1) (m_then m_92 m_1)
  | converse_rewrites_in_3 : forall (m_1 m_91 m_92 : Allegory_m),
      converse_rewrites m_91 m_92 ->
      converse_rewrites (m_then m_1 m_91) (m_then m_1 m_92)
  | converse_rewrites_in_4 : forall (m_91 m_92 : Allegory_m),
      converse_rewrites m_91 m_92 ->
      converse_rewrites (m_converse_after m_91) (m_converse_after m_92)
  | converse_rewrites_in_5 : forall (m_91 m_1 m_92 : Allegory_m),
      converse_rewrites m_91 m_92 ->
      converse_rewrites (m_meet m_91 m_1) (m_meet m_92 m_1)
  | converse_rewrites_in_6 : forall (m_1 m_91 m_92 : Allegory_m),
      converse_rewrites m_91 m_92 ->
      converse_rewrites (m_meet m_1 m_91) (m_meet m_1 m_92)
.

Inductive below : Allegory_m -> Allegory_m -> Prop :=
  | modular_law : forall (m_1 m_2 m_3 : Allegory_m),
      below (m_meet (m_then m_1 m_2) m_3) (m_then m_1 (m_meet m_2 (m_then (m_converse_after m_1) m_3)))
.

Inductive order_proof : Allegory_d -> Allegory_m -> Allegory_m -> Prop :=
  | order_reflexivity : forall (m : Allegory_m),
      order_proof (d_reflexive m) m m
  | order_transitivity : forall (d_1 d_2 : Allegory_d) (m_1 m_3 m_2 : Allegory_m),
      order_proof d_1 m_1 m_2 ->
      order_proof d_2 m_2 m_3 ->
      order_proof (d_chain d_1 d_2) m_1 m_3
  | order_modularity : forall (m_1 m_2 m_3 : Allegory_m),
      below (m_meet (m_then m_1 m_2) m_3) (m_then m_1 (m_meet m_2 (m_then (m_converse_after m_1) m_3))) ->
      order_proof (d_useModular m_1 m_2 m_3) (m_meet (m_then m_1 m_2) m_3) (m_then m_1 (m_meet m_2 (m_then (m_converse_after m_1) m_3)))
  | order_equation_forward : forall (k : Allegory_k) (m_1 m_2 : Allegory_m),
      converse_axiom k m_1 m_2 ->
      order_proof (d_forward k m_1) m_1 m_2
  | order_equation_backward : forall (k : Allegory_k) (m_1 m_2 : Allegory_m),
      converse_axiom k m_1 m_2 ->
      order_proof (d_backward k m_1) m_2 m_1
  | order_compose_left : forall (d : Allegory_d) (m_3 m_1 m_2 : Allegory_m),
      order_proof d m_1 m_2 ->
      order_proof (d_composeLeft d m_3) (m_then m_1 m_3) (m_then m_2 m_3)
  | order_compose_right : forall (m_3 : Allegory_m) (d : Allegory_d) (m_1 m_2 : Allegory_m),
      order_proof d m_1 m_2 ->
      order_proof (d_composeRight m_3 d) (m_then m_3 m_1) (m_then m_3 m_2)
  | order_meet_left : forall (d : Allegory_d) (m_3 m_1 m_2 : Allegory_m),
      order_proof d m_1 m_2 ->
      order_proof (d_meetLeft d m_3) (m_meet m_1 m_3) (m_meet m_2 m_3)
  | order_meet_right : forall (m_3 : Allegory_m) (d : Allegory_d) (m_1 m_2 : Allegory_m),
      order_proof d m_1 m_2 ->
      order_proof (d_meetRight m_3 d) (m_meet m_3 m_1) (m_meet m_3 m_2)
  | order_converse : forall (d : Allegory_d) (m_1 m_2 : Allegory_m),
      order_proof d m_1 m_2 ->
      order_proof (d_underConverse d) (m_converse_after m_1) (m_converse_after m_2)
.

Inductive opposite_modular : Allegory_m -> Allegory_m -> Prop :=
  | derive_opposite_modularity : forall (m_1 m_2 m_3 : Allegory_m),
      order_proof (d_chain (d_backward k_double (m_converse_after (m_converse_after (m_meet (m_then m_1 m_2) m_3)))) (d_chain (d_underConverse (d_chain (d_forward k_meet (m_converse_after (m_meet (m_then m_1 m_2) m_3))) (d_chain (d_meetLeft (d_forward k_composite (m_converse_after (m_then m_1 m_2))) (m_converse_after m_3)) (d_chain (d_useModular (m_converse_after m_2) (m_converse_after m_1) (m_converse_after m_3)) (d_chain (d_composeRight (m_converse_after m_2) (d_meetRight (m_converse_after m_1) (d_backward k_composite (m_converse_after (m_then m_3 (m_converse_after m_2)))))) (d_chain (d_composeRight (m_converse_after m_2) (d_backward k_meet (m_converse_after (m_meet m_1 (m_then m_3 (m_converse_after m_2)))))) (d_backward k_composite (m_converse_after (m_then (m_meet m_1 (m_then m_3 (m_converse_after m_2))) m_2))))))))) (d_forward k_double (m_converse_after (m_converse_after (m_then (m_meet m_1 (m_then m_3 (m_converse_after m_2))) m_2)))))) (m_meet (m_then m_1 m_2) m_3) (m_then (m_meet m_1 (m_then m_3 (m_converse_after m_2))) m_2) ->
      opposite_modular (m_meet (m_then m_1 m_2) m_3) (m_then (m_meet m_1 (m_then m_3 (m_converse_after m_2))) m_2)
.

