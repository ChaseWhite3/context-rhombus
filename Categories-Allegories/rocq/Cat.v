(* The language Cat, exported from Redex by rhombus-redex. *)
From Stdlib Require Import String List.
Import ListNotations.

Definition Cat_x : Type := string.

Inductive Cat_m : Type :=
  | m_x : Cat_x -> Cat_m
  | m_box : Cat_m -> Cat_m
  | m_box_after : Cat_m -> Cat_m
  | m_then : Cat_m -> Cat_m -> Cat_m
.

Inductive rewrites : Cat_m -> Cat_m -> Prop :=
  | target_of_a_source : forall (m : Cat_m),
      rewrites (m_box_after (m_box m)) (m_box m)
  | source_of_a_target : forall (m : Cat_m),
      rewrites (m_box (m_box_after m)) (m_box_after m)
  | source_then_it : forall (m : Cat_m),
      rewrites (m_then (m_box m) m) m
  | it_then_target : forall (m : Cat_m),
      rewrites (m_then m (m_box_after m)) m
  | source_of_a_composite : forall (m_1 m_2 : Cat_m),
      rewrites (m_box (m_then m_1 m_2)) (m_box (m_then m_1 (m_box m_2)))
  | target_of_a_composite : forall (m_1 m_2 : Cat_m),
      rewrites (m_box_after (m_then m_1 m_2)) (m_box_after (m_then (m_box_after m_1) m_2))
  | associativity : forall (m_1 m_2 m_3 : Cat_m),
      rewrites (m_then m_1 (m_then m_2 m_3)) (m_then (m_then m_1 m_2) m_3)
  | rewrites_in_2 : forall (m_91 m_92 : Cat_m),
      rewrites m_91 m_92 ->
      rewrites (m_box m_91) (m_box m_92)
  | rewrites_in_3 : forall (m_91 m_92 : Cat_m),
      rewrites m_91 m_92 ->
      rewrites (m_box_after m_91) (m_box_after m_92)
  | rewrites_in_4 : forall (m_91 m_1 m_92 : Cat_m),
      rewrites m_91 m_92 ->
      rewrites (m_then m_91 m_1) (m_then m_92 m_1)
  | rewrites_in_5 : forall (m_1 m_91 m_92 : Cat_m),
      rewrites m_91 m_92 ->
      rewrites (m_then m_1 m_91) (m_then m_1 m_92)
.

