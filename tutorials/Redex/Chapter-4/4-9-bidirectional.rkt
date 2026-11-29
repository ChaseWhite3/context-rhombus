#lang racket

;; A bidirectional type checker for a small lambda calculus.
;;
;; Two judgments, which call each other:
;;   (synth Γ e t)   Γ ⊢ e ⇒ t   "e SYNTHESIZES t"   mode (I I O): the type is computed
;;   (check Γ e t)   Γ ⊢ e ⇐ t   "e CHECKS against t" mode (I I I): the type is given
;;
;; Unlike 4-9.rkt, λ carries no type annotation. A λ can only be CHECKED, because
;; its parameter type comes from the expected type (→ t_1 t_2).

(require redex/reduction-semantics)

;; OVERALL GRAMMAR: the types only ever start in two places: the term (annotations, number literals, variables looked up in Γ)
(define-language Bi
  (e ::= x
         number
         (+ e e)
         (λ (x) e)        ;; no annotation on x
         (e e)
         (e : t))         ;; an annotation: lets a checkable term be synthesized
  (t ::= num
         (→ t t)) ;; bind → as a function-type from t to t
  (Γ ::= · (x : t Γ))
  (x ::= variable-not-otherwise-mentioned))

;;; Repeated names: GRAMMAR vs PATTERN
;; In the grammar above, the two t's in (→ t t) are INDEPENDENT slots:
;; each can be filled with a different type. num is the base case (the
;; elementary type); every other type is built by wrapping arrows around it.
(println "=== repeated names: grammar vs pattern ===")

;; The grammar allows an arrow whose two sides differ: num vs (→ num num).
(redex-match? Bi t (term (→ num (→ num num)))) ;; #t

;; But in a PATTERN, a repeated name must match the SAME thing both times.
;; (→ t t) here means "an arrow whose domain and range are equal",
;;                ↓       and num ≠ (→ num num), so it fails.
(redex-match? Bi (→ t t) (term (→ num (→ num num)))) ;; #f

;; Same name, same type on both sides: the pattern matches.
(redex-match? Bi (→ t t) (term (→ num num))) ;; #t

;; Different subscripts (t_1, t_2) are different names, so they're independent.
;; This is why typing rules use t_1, t_2, t_3: to say when types may differ.
(redex-match? Bi (→ t_1 t_2) (term (→ num (→ num num)))) ;; #t



;; Variable lookup, as in 4-9.rkt: the nearest binding wins.
(define-judgment-form Bi
  #:mode (lookup I I O)
  #:contract (lookup Γ x t)
  [-----------------------
   (lookup (x : t Γ) x t)]

  [(lookup Γ x_1 t_1)
   (side-condition (different x_1 x_2))
   ---------------------------------
   (lookup (x_2 : t_2 Γ) x_1 t_1)])

(define-metafunction Bi
  different : x x -> boolean
  [(different x_1 x_1) #f]
  [(different x_1 x_2) #t])

;; ⇒  Forms whose type can be read off the term or the context.
(define-judgment-form Bi
  #:mode (synth I I O)
  #:contract (synth Γ e t)

  [(lookup Γ x t)
   --------------- "var"
   (synth Γ x t)]

  [-------------------- "num"
   (synth Γ number num)]

  ;; The arguments of + must be num, so they are CHECKED against num.
  [(check Γ e_1 num) (check Γ e_2 num)
   ----------------------------------- "add"
   (synth Γ (+ e_1 e_2) num)]

  ;; Synthesize the function first. Its type supplies t_1,
  ;; so the argument can then be CHECKED against t_1.
  [(synth Γ e_1 (→ t_1 t_2))  ; synthesizing a function produces a t_1 ...
    (check Γ e_2 t_1)         ; ... and check takes it as input.
   ------------------------------------------- "app"
   (synth Γ (e_1 e_2) t_2)]

  ;; An annotation turns a check into a synthesis.
  [(check Γ e t) ; 2. hand that t to check as an INPUT. Does e have it? yes/no ;premise: check mode (I I I): here t is synth's OUTPUT
   ----------------- "ann"
   (synth Γ (e : t) t)]) ;  1. read t out of the annotation in the term
                         ;  3. if yes, synth OUTPUTS that same t that is input to check, so synth mode (I I O): here t is synth's OUTPUT

;; ⇐  Forms that need the expected type.
(define-judgment-form Bi
  #:mode (check I I I)
  #:contract (check Γ e t)

  ;; The expected type (→ t_1 t_2) is an INPUT, so matching it binds t_1.
  ;; That is the type x needs. No annotation, no guessing.
  [(check (x : t_1 Γ) e t_2)
   -------------------------------- "lam"
   (check Γ (λ (x) e) (→ t_1 t_2))]

  ;; Switching direction: anything that synthesizes t also checks against t.
  ;; t is bound by the conclusion (an input), so the premise's output must equal it.
  [(synth Γ e t)  ; synth produces t ──┐
   -------------  ;                    | must equal: the synth's output becomes the type the check compares against:
   (check Γ e t)]); check was given t ─┘

;; ---------------------------------------------------------------------------
;; Reading rules as relations (Freyd & Scedrov, "Categories, Allegories")
;;
;; Redex rules do their plumbing with NAMED variables (Prolog style).
;; An allegory does the same plumbing point-free, with composition (;),
;; converse (°) and meet (∩). Each piece of Redex binding has a counterpart:
;;
;;   Redex                               Secretly means                   Allegory
;;   ----------------------------------  -------------------------------  ---------------------------
;;   variable only in premises            "there exists a t_1 such that"   composition: t_1 is the
;;     (t_1 in "app")                                                       hidden middle object
;;   same variable in two places          those positions are equal        meet with the identity
;;     (t in "sub", or (→ t t))                                             (the diagonal)
;;   two premises sharing inputs          both relations hold at once      meet  R ∩ S
;;   a mode like (I I O)                  which way the relation may run   direction of composition;
;;                                                                          never apply the converse
;;   "unbound pattern variable" error     you'd have to run a relation     Redex won't compute R°
;;                                          backwards (search)              for you
;;
;; Examples:
;;   - "sub": check is the GRAPH of synth.
;;       check(Γ,e,t)  iff  t is one of the outputs of synth(Γ,e)
;;     The shared name t is just that inclusion written with a variable.
;;   - "app": synth(Γ,(e_1 e_2)) = t_2 when, for SOME t_1,
;;       synth(Γ,e_1) = (→ t_1 t_2)  and  check(Γ,e_2,t_1)
;;     t_1 never appears in the conclusion, so it is the middle object of a composite.
;;   - eq below: putting the premises in the wrong order asks Redex to compose with eq°
;;     (find every t_2 that leads to a given t_3), which it refuses to do.
;;
;; Reading tip: treat each rule as a diagram. Variables only in premises are the
;; middle objects, repeated names are equalities, and modes are arrow directions.

;; ---------------------------------------------------------------------------
;; Examples

(define-judgment-form Bi
  #:mode (eq I O)
  [(eq t t)] ; "eq" just copies its input to its output
  [(eq t_1 t_2) (eq t_2 t_3)   ; t_1 is bound by the conclusion, which binds t_2, which binds t_3. 
   ---------  ; so the binding order goes like this t_1 (in conclusion) → t_2 (in premise 1) → t_3 (in premise 2)
   (eq t_1 t_3)])

;; A λ checks against a function type.
(judgment-holds (check · (λ (x) (+ x 1)) (→ num num)))              ; #t
(judgment-holds (check · (λ (x) (+ x 1)) (→ num (→ num num))))      ; #f

;; But a bare λ does not synthesize: nothing says what x is.
(judgment-holds (synth · (λ (x) x) t) t)                            ; '()

;; So applying a bare λ does not synthesize either, since "app" synthesizes the function.
(judgment-holds (synth · ((λ (x) (+ x 1)) 5) t) t)                  ; '()

;; Annotate the λ, and the whole application synthesizes.
(judgment-holds (synth · (((λ (x) (+ x 1)) : (→ num num)) 5) t) t)  ; '(num)

;; Higher-order: f's type comes from the expected type, then f's uses synthesize from Γ.
(judgment-holds (check · (λ (f) (λ (y) (f (f y))))
                       (→ (→ num num) (→ num num))))                ; #t

;; Shadowing still works: the inner x is the nearest binding.
(judgment-holds (check · (λ (x) (λ (x) (+ x 1)))
                       (→ (→ num num) (→ num num))))                ; #t
