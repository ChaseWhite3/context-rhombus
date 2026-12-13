From Corelib Require Extraction.

Section Syntax.
  Context {Atom : Type}.

  Inductive relation_term : Type :=
  | Literal : Atom -> relation_term
  | Compose : relation_term -> relation_term -> relation_term
  | Converse : relation_term -> relation_term.

  (* An existential body receives the bound variable. It can be a point
     when interpreting the formula or a fresh name when displaying it. *)
  Inductive formula (Name : Type) : Type :=
  | Member : Atom -> Name -> Name -> formula Name
  | And : formula Name -> formula Name -> formula Name
  | Exists : (Name -> formula Name) -> formula Name.

  Arguments Member {Name}.
  Arguments And {Name}.
  Arguments Exists {Name}.

  Fixpoint relation_to_formula {Name} (term : relation_term)
    (source target : Name) : formula Name :=
    match term with
    | Literal atom => Member atom source target
    | Compose lhs rhs =>
        Exists (fun middle =>
          And (relation_to_formula lhs source middle)
              (relation_to_formula rhs middle target))
    | Converse inner => relation_to_formula inner target source
    end.

  Context {Point : Type}.
  Variable atom_holds : Atom -> Point -> Point -> Prop.

  Fixpoint relation_holds (term : relation_term) (source target : Point) : Prop :=
    match term with
    | Literal atom => atom_holds atom source target
    | Compose lhs rhs =>
        exists middle, relation_holds lhs source middle /\ relation_holds rhs middle target
    | Converse inner => relation_holds inner target source
    end.

  Fixpoint formula_holds (claim : formula Point) : Prop :=
    match claim with
    | Member atom source target => atom_holds atom source target
    | And lhs rhs => formula_holds lhs /\ formula_holds rhs
    | Exists body => exists middle, formula_holds (body middle)
    end.

  Theorem relation_to_formula_sound : forall term source target,
    formula_holds (relation_to_formula term source target) <->
    relation_holds term source target.
  Proof.
    induction term as [atom | lhs IHlhs rhs IHrhs | inner IH];
      intros source target; simpl.
    - split; trivial.
    - split; intros (middle & Hlhs & Hrhs); exists middle; split.
      + now apply (IHlhs source middle).
      + now apply (IHrhs middle target).
      + now apply (IHlhs source middle).
      + now apply (IHrhs middle target).
    - apply IH.
  Qed.
End Syntax.

Extraction Language Scheme.
Set Extraction Output Directory ".".
Extraction "relation-formula-extracted.scm" relation_to_formula.
Print Assumptions relation_to_formula_sound.
