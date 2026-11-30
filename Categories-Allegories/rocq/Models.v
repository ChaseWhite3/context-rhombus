(* Freyd and Scedrov, Categories, Allegories, 1.1: categories.

   So far the theory has been its terms and what the axioms prove of
   them. A category is a model of it: some morphisms, with a source and a
   target for each and a composition for some pairs, such that the axioms
   hold. Here that is a record, the axioms as the book has them, and the
   two are tied together: a term has a value in a category once its
   variables are given morphisms, where it is defined, and terms the
   axioms prove equal have the same value (`sound`). *)
From Stdlib Require Import String List Setoid Morphisms RelationClasses.
From CA Require Import Cat Basic Defined.

(* a value that may not be defined, used for the next thing *)
Definition bind {A B : Type} (o : option A) (f : A -> option B) : option B :=
  match o with Some a => f a | None => None end.

(* The composition of x and y is `comp x y`: `Some` of it where it is
   defined, `None` where it is not. An equation between two such is the
   book's symmetric sense: if either side is defined then so is the other
   and they are equal. *)
Record Category : Type := {
  mor : Type;
  src : mor -> mor;
  tgt : mor -> mor;
  comp : mor -> mor -> option mor;
  (* xy is defined iff x□ = □y *)
  comp_defined : forall x y, comp x y <> None <-> tgt x = src y;
  (* (□x)□ = □x and □(x□) = x□ *)
  tgt_src : forall x, tgt (src x) = src x;
  src_tgt : forall x, src (tgt x) = tgt x;
  (* (□x)x = x and x(x□) = x *)
  src_comp_it : forall x, comp (src x) x = Some x;
  it_comp_tgt : forall x, comp x (tgt x) = Some x;
  (* □(xy) = □(x(□y)) and (xy)□ = ((x□)y)□ *)
  src_of_comp : forall x y, option_map src (comp x y) = option_map src (comp x (src y));
  tgt_of_comp : forall x y, option_map tgt (comp x y) = option_map tgt (comp (tgt x) y);
  (* x(yz) = (xy)z *)
  comp_assoc : forall x y z, bind (comp y z) (comp x) = bind (comp x y) (fun w => comp w z)
}.

Arguments src {_} _.
Arguments tgt {_} _.
Arguments comp {_} _ _.

Section Model.
  Variable C : Category.
  Implicit Types x y z : mor C.

  (* a composition is defined where the ends meet *)
  Lemma comp_some : forall x y, tgt x = src y -> exists z, comp x y = Some z.
  Proof.
    intros x y E. apply (comp_defined C) in E. destruct (comp x y) as [z |]; [ eauto | congruence ].
  Qed.

  Lemma comp_ends : forall x y z, comp x y = Some z -> tgt x = src y.
  Proof. intros x y z H. apply (comp_defined C). congruence. Qed.

  (* 1.12 in a category: the source of xy is the source of x, and its
     target the target of y *)
  Lemma src_comp : forall x y z, comp x y = Some z -> src z = src x.
  Proof.
    intros x y z H. pose proof (comp_ends _ _ _ H) as E.
    pose proof (src_of_comp C x y) as K. rewrite H, <- E, it_comp_tgt in K.
    simpl in K. congruence.
  Qed.

  Lemma tgt_comp : forall x y z, comp x y = Some z -> tgt z = tgt y.
  Proof.
    intros x y z H. pose proof (comp_ends _ _ _ H) as E.
    pose proof (tgt_of_comp C x y) as K. rewrite H, E, src_comp_it in K.
    simpl in K. congruence.
  Qed.

  (* The value of a term, its variables given morphisms. *)
  Fixpoint eval (env : Cat_x -> mor C) (t : Cat_m) : option (mor C) :=
    match t with
    | m_x v => Some (env v)
    | □ m => option_map src (eval env m)
    | m □' => option_map tgt (eval env m)
    | m ⨾ n => bind (eval env m) (fun a => bind (eval env n) (fun b => comp a b))
    end.

  (* One use of an axiom does not change the value, or whether there is
     one. *)
  Lemma sound_rewrites : forall env a b, rewrites a b -> eval env a = eval env b.
  Proof.
    intros env a b H. induction H; simpl.
    - destruct (eval env m); simpl; [ rewrite tgt_src | ]; reflexivity.
    - destruct (eval env m); simpl; [ rewrite src_tgt | ]; reflexivity.
    - destruct (eval env m); simpl; [ apply src_comp_it | reflexivity ].
    - destruct (eval env m); simpl; [ apply it_comp_tgt | reflexivity ].
    - destruct (eval env m_1), (eval env m_2); simpl; try reflexivity. apply src_of_comp.
    - destruct (eval env m_1), (eval env m_2); simpl; try reflexivity. apply tgt_of_comp.
    - destruct (eval env m_1) as [a |], (eval env m_2) as [b |], (eval env m_3) as [c |];
        simpl; try reflexivity.
      + apply (comp_assoc C a b c).
      + destruct (comp a b); reflexivity.
    - rewrite IHrewrites. reflexivity.
    - rewrite IHrewrites. reflexivity.
    - rewrite IHrewrites. reflexivity.
    - rewrite IHrewrites. reflexivity.
  Qed.

  (* Terms the axioms prove equal have the same value in every category. *)
  Theorem sound : forall env a b, a ≡ b -> eval env a = eval env b.
  Proof.
    intros env a b H. induction H; [ apply sound_rewrites; assumption | congruence .. ].
  Qed.

  (* and a term the theory says is defined has a value in every category *)
  Theorem defined_has_value : forall env t, defined t -> eval env t <> None.
  Proof.
    intros env t. induction t; simpl.
    - discriminate.
    - intro D. destruct (eval env t); [ discriminate | exact (IHt D) ].
    - intro D. destruct (eval env t); [ discriminate | exact (IHt D) ].
    - intros [D1 [D2 E]]. apply (sound env) in E. simpl in E.
      destruct (eval env t1) as [a |]; [ | exact (IHt1 D1) ].
      destruct (eval env t2) as [b |]; [ | exact (IHt2 D2) ].
      simpl in *. apply (comp_defined C). congruence.
  Qed.
End Model.

Print Assumptions sound.
Print Assumptions defined_has_value.
