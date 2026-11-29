(* Getting started: a check that Rocq works, plus the commands the book
   uses from its first pages.

   In VS Code (VsRocq extension): step through this file with
     Alt+Down   run the next sentence
     Alt+Up     undo the last sentence
     Alt+Right  run up to the cursor
   The Goals panel shows the proof state; the output of Check / Compute /
   Print shows up next to it. *)

(* The book writes  Require Import Arith.  Current Rocq keeps the standard
   library in a package called Stdlib, so the full form is: *)
From Stdlib Require Import Arith ZArith Bool.

(* --- Asking Rocq questions ------------------------------------------------ *)

(* Check: what is the type of this expression? *)
Check 3.                  (* 3 : nat *)
Check plus.               (* Init.Nat.add : nat -> nat -> nat *)
Check (3 + 4).
Check true.

(* Compute: evaluate it.  (The book writes  Eval compute in (3 + 4).  Both work.) *)
Compute 3 + 4.
Eval compute in (3 + 4).

(* The same notation means different things in different scopes.
   3 is a natural number by default; in Z_scope it is an integer. *)
Open Scope Z_scope.
Check 3.                  (* 3 : Z *)
Check (-5).
Compute 3 - 5.            (* -2 : possible in Z *)
Close Scope Z_scope.
Compute 3 - 5.            (* 0  : subtraction on nat stops at zero *)

(* Or pick a scope for one expression with % *)
Check (3 - 5)%Z.

(* Locate: what does this notation stand for? *)
Locate "_ + _".

(* Print: show a definition. *)
Print nat.
Print Nat.add.

(* Search: find lemmas by shape. *)
Search (_ + 0 = _).

(* --- Definitions ---------------------------------------------------------- *)

Definition double (n : nat) : nat := n + n.

Compute double 21.

(* --- A first proof -------------------------------------------------------- *)

Lemma double_is_twice : forall n : nat, double n = 2 * n.
Proof.
  intro n.
  unfold double.
  simpl.               (* 2 * n  computes to  n + (n + 0) *)
  rewrite Nat.add_0_r. (* n + 0 = n *)
  reflexivity.
Qed.

(* lia decides linear arithmetic. The book uses  omega , which no longer
   exists; lia replaces it everywhere. *)
From Stdlib Require Import Lia.

Lemma double_is_twice' : forall n : nat, double n = 2 * n.
Proof.
  intro n. unfold double. lia.
Qed.
