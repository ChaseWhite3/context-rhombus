# context-rhombus


Yes—let’s put the **typing judgment** beside the Redex reduction.

The notation is:

$$
\Gamma \vdash e : \tau
$$

Read it as: “Under the assumptions in $\Gamma$, expression $e$ has type $\tau$.”

| Notation | Meaning | In our example |
|---|---|---|
| $\Gamma$ | Known types of variables | Empty—we only use literals |
| $e$ | Expression being checked | `(+ 100 (+ 7 1))` |
| $\tau$ | Its type | `Number` |
| $E$ | Evaluation context | `(+ 100 hole)` |

**$E$ and $\Gamma$ are different kinds of context:** surrounding code versus typing assumptions.

For our little language, we could give addition this typing rule:

$$
\frac{
\Gamma \vdash e_1 : \mathrm{Number}
\qquad
\Gamma \vdash e_2 : \mathrm{Number}
}{
\Gamma \vdash (+\ e_1\ e_2) : \mathrm{Number}
}
$$

The premises above the line justify the conclusion below it.

Applied to our example:

$$
\frac{
\Gamma \vdash 100 : \mathrm{Number}
\qquad
\Gamma \vdash (+\ 7\ 1) : \mathrm{Number}
}{
\Gamma \vdash (+\ 100\ (+\ 7\ 1)) : \mathrm{Number}
}
$$

Now compare the two questions:

```text
Typing:
  (+ 100 (+ 7 1)) : Number

Reduction:
  (+ 100 (+ 7 1)) → (+ 100 8) → 108
```

The typing rule establishes what type the expression has. Our evaluation-context grammar determines where computation happens next. **The typing premises themselves don’t specify left-to-right execution.**

Our Redex file currently implements the reductions; these typing rules would be the next layer.

Does that help place $\tau$—as the **type assigned to a term**, rather than a part being evaluated?