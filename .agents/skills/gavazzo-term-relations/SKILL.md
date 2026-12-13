---
name: gavazzo-term-relations
description: Use Gavazzo’s Term Relation Algebras to formalize or review semantic claims about Rhombus, Redex, and Rocq models. Use when asked to put the mathematical thinking cap back on, keep the allegories tight, or justify a claim about substitution, reduction, evaluation, or relational evidence.
---

# Reason in Gavazzo’s Term Relation Algebras

When asked to put the thinking cap back on, start with the strongest precise claim the proposed behavior needs. Write it as a typed equation, inclusion, or fixed point. Give a short derivation, or identify the first premise that still needs a proof. Then return to the design question and say what the result permits the implementation to do. Use Francesco Gavazzo’s definitions and numbering throughout. [An Algebraic Approach to Formal System Metatheory, LICS 2026](https://doi.org/10.4230/LIPIcs.LICS.2026.50)

## Type the claim before calculating

- Name the carriers, the direction of each arrow, and what counts as equality. For a judgment in context, write the family explicitly, e.g. $\Phi_\Gamma : T(\Gamma) \rightsquigarrow \mathrm{Ty}(\Gamma)$. If a rule changes context, supply the action of renaming or substitution and state its obligation. For binding syntax, specify how the interpretation respects α-equivalence.
- Read $R;S$ left to right. Check one pair if the orientation matters: $(R;S)(x,z)\iff\exists y.\,R(x,y)\land S(y,z)$. In particular, single-valuedness of $R:A\rightsquigarrow B$ is $R^\circ;R\leq\Delta_B$. It allows several derivations of the same output and partiality on inputs.
- Identify the structure used by the calculation. For joins or fixed points, state which joins or completeness assumptions are available. Gavazzo’s “RA” means a locally complete allegory (Definition 2). For a claim about term formation or substitution, give the term carrier and the interpretation of the structural operators below. A hardware connection $A\rightsquigarrow B$ can stay a heterogeneous arrow throughout a proof that only uses the relational operations.
- Prefer a calculation with a named law at each substantive step. Use elements to check a direction, expose a witness, or refute an inclusion. For example, if $s:T\rightsquigarrow T$ steps a term and $\Phi_\Gamma:T\rightsquigarrow\mathrm{Ty}$ types it, preservation reads $s^\circ;\Phi_\Gamma\leq\Phi_\Gamma$. An element of the left side is a reduct paired with a type of its predecessor. This reading tells you exactly which typing derivation the proof owes.

## When the claim needs term structure

Use Definition 6 as the entry condition. If claiming a TRA instance, exhibit the locally complete base, the cocartesian relator triple $(\widehat{(-)},\Delta_\eta,\widetilde{(-)})$, and colax binary relation substitution $a[b]$. Check the following obligations against the proposed interpretation.

| Obligation | What to exhibit |
|---|---|
| Variables and constructors | Identify the variable diagonal $\Delta_\eta$ and strict compatible refinement $\widetilde a$. Show how $\widehat a=\Delta_\eta\vee\widetilde a$ gives the decomposition of Definitions 4–6, including disjointness. Interpret $\widetilde a$ using the same outer constructor and related immediate operands, respecting binders. |
| Structural recursion | Justify preservation of joins of increasing ω-chains by $\widetilde{(-)}$. For $x=\widehat x;a$, identify the uniform unique solution $a^{\mathrm H}$ and establish $\Delta^{\mathrm H}=\Delta$. One unfolding establishes a fixed-point equation. Uniqueness and uniformity require their own justification. |
| Substitution | Give the closed monoid with unit $\Delta_\eta$. Check associativity, both unit laws, and the right adjoint to $(-)[b]$ for fixed $b$. Check the direction $\widetilde a[b]\leq\widetilde{a[b]}$. A Rhombus binding space supplies lexical resolution; an interpretation of simultaneous substitution needs to account for its action on terms. |

For a specific theorem, use the weakest structure it requires. For an incomplete instance, write down the missing law and continue conditionally. This makes “what would we have to prove next?” answerable.

## Choose the construction that matches the semantics

- **Parallel reduction (§4).** Start with a primitive reduction $a$ satisfying $\Delta_\eta;a=\bot$. Form its substitution instances $a[\Delta]$, add identity, and take the Howe extension: $p=(\Delta\vee a[\Delta])^{\mathrm H}$. A proof of $p\leq X$ can use the concrete obligation $\widehat X;(\Delta\vee a[\Delta])\leq X$. This is a useful test for a proposed Redex traversal: identify which clause handles variables, which handles constructors, and where a root contraction is permitted.
- **Big-step evaluation (§5, Proposition 29).** Specify the operational decomposition, including the introduction forms and the major argument positions of each eliminator. The evaluation development assumes Gentzen inversion, $a\leq\langle\overline\Delta\rangle;a$. Establish it for the primitive rules. Then use $e=\mu X.\,(\overline\Delta\vee(\langle X\rangle;a;X))$. Read the second summand in order: evaluate the major arguments, contract the primitive redex, and evaluate its result. Changing which arguments are major can change the evaluator even when the syntax is identical.
- **Applicative similarity and bisimilarity (§6).** State the simulation transformer, its monotonicity and its domain of complete terms. Use a greatest fixed point for similarity and track open extension when relating operands under a binder. To invoke the bridge theorem (Theorem 37), establish the operational decomposition and discharge determinism, Gentzen inversion, and Gentzen conservation for $a[\Delta]$ as specified there. Preserve the theorem’s scopes: confluence of parallel reduction, determinism of evaluation for $\square a$, and congruence of the open extension of its applicative bisimilarity. For conservation, instantiate the paper’s condition $\langle\widehat X,X\rangle;b\leq b;X[X]$ for compatible $X$, checking the scope of $b$ in Definition 33 and Theorem 37.

## Worked reset for the board explorer

Suppose a change would collapse SDA and SCL because they reach the same channel. Let $D,C:B\rightsquigarrow H$ be the data and clock routes from bus to HAT, and $O:H\rightsquigarrow T$ the output connection. The model queries $J=(D;O)\vee(C;O)$. Distributivity gives $J=(D\vee C);O$ extensionally. At terminal $t$, the source query denotes $\{b\in B\mid J(b,t)\}$. In the current tables this contains one bus. Deriving membership before erasing evidence yields two reasons, one through each GPIO. A rewrite that preserves pairs therefore suffices for the source list. For the witness display it also needs a correspondence that preserves the observable branch labels and intermediate values. The Back action restores the visited view from history. Its correctness criterion is restoration of that view and witness selection.

## Tie the result to the repository

Read `Algebraic-Metatheory/REPORT.md` to locate the relevant claim, then inspect the named lemma (e.g. `comp_join_l` or `preservation_proved`) in `Algebraic-Metatheory/rocq/` or the operation in `rhombus-redex/relations.rhm`. For a GUI claim, follow the relation down to `tutorials/2-reduction-languages/allegory/board-explorer/`. Report the scope of the evidence: a theorem in the paper with discharged hypotheses, a checked Rocq lemma with its assumptions, an exhaustive finite calculation over named carriers, a concrete derivation, or an open obligation. A proof about predicates on pairs justifies an implementation change once its connection to the observable operation has been established.
