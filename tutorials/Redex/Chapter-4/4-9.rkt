#lang racket

(require redex/reduction-semantics
         text-table
         "../print-t.rkt")

(define-language Lambda
  (e ::= x
         (lambda (x) e)
         (e e))
  (v ::= (lambda (x) e))
  (x ::= variable-not-otherwise-mentioned)

  ;; Evaluation contexts
  (E ::= hole
         (E e)
         (v E))

  ;; Arbitrary program contexts
  (C ::= hole
         (lambda (x) C)
         (C e)
         (e C)))

;;; (define-language Lambda
;;;   [x variable-not-otherwise-mentioned]
;;;   [v (lambda (x) e)] ;;v is a non-terminal representing values
;;;   [e x v (e e)]) ;;e represents all expressions. By including v in the definition of e,
;;;                  ;;we are saying that values are also expressions.

(define-language L
  (e (e e)       ;;non-terminal representing all 8 productions of e
     (λ (x t) e)
     x
     (amb e ...)
     number
     (+ e ...)
     (if0 e e e)
     (fix e))
  (t (→ t t) ;; non-terminal representing all 2 productions of t 
      num) ;; this is the 2nd production of t, which is a type for numbers
  (x variable-not-otherwise-mentioned) ;; non-terminal x that uses the pattern key-word variable-not-otherwise-mentioned (can't be anythign in e's productions, but can be in t's productions)
  )

 (redex-match
   L ;;names the language to be used in the match
   e ;; names the pattern
   (term (λ (x) x))) ;;names the racket expression to be matched against the pattern. The term function is used to convert the racket expression into a redex term.

(redex-match
   L
   e
   (term ((λ (x num) (amb x 1))
          (+ 1 2)))) ;;expression does match

;;we can also match explicit subpieces.
(redex-match
   L
   (e_1 e_2) ;; note that this is a pattern that matches the first two subexpressions of e
   (term ((λ (x num) (amb x 1)) 
          (+ 1 2))))

(redex-match
   L
   (e_1 ...  ;; zero or more occurrences of e_1, e_2, etc.
    e_2      ;; exactly one expression.
    e_3 ...) ;; zero or more occurrences of e_3 etc.
   (term ((+ 1 2)
          (+ 3 4)
          (+ 5 6))))
(redex-match
   L
   ((λ (_ _) e_body) _)
   (term ((λ (x num) (+ x 1))
       17)))

(redex-match
   L
   (→ _ t_range) ;;!!! NOTE!!! if you put e_range THIS WOULD FAIL, he uses the PREFIX to indicate the type t or express e!
   (term (→ num (→ num num))))

(displayln "Only A list containing only two expressions")
(redex-match
 L
 (e_l e_r)
 (term (1 2 3 4))) ;; there are more than two expressions here so the pattern does not match.

(displayln "\nOnly First Pair of Matches")
(redex-match
 L
 (e_l e_r e_rr ...)
 (term (1 2 3 4)))

(displayln "\nOnly the last pair of Matches")
(redex-match
 L
 (e_ll ... e_l e_r)
 (term (1 2 3 4)))

(displayln "\nEvery Adjacent Pair of Matches")
(define matches (redex-match
 L
 (e_ll ... e_l e_r e_rr ...)
 (term (1 2 3 4))))

(for/list ([m (in-list matches)])
  (list (binding-value m 'e_l)
        (binding-value m 'e_r)))

(print-redex-matches
 matches
 #:columns '(e_ll e_l e_r e_rr))

(redex-match 
 L
 ((λ (x ..._1) e) v ..._1)
 (term ((λ (x num num) e) v num)))

(redex-match
 L
 ((λ (x ..._1) e) v ..._1)
 (term ((λ (a b) 1) v v))) ;; this matches (but not because it's a real expression in the language) NOTICE BELOW!

(redex-match
 L
 e
 (term ((λ (a b) 1) v v))) ;; this isn't an actual real expression in the language, so it doesn't match. 
                           ;; The previous match was a pattern that matched the first two subexpressions of e, which is why it matched.

(redex-match
 L
 ((e_prefix ..._1) e_left e_middle ... e_2 (e_suffix ..._1))
 (term (1 2 3 4 5)))


(redex-match
       L
       (e_prefix ..._1 e_mid ... e_suffix ..._1) ;;grants at least 1 of the outer bindings
       (term (1 2 3 4 5)))

(redex-match
            L
            (e_prefix ..._1 e_left e_mid_l e_mid ..._2 e_right e_suffix ..._1) ;; grants at least 2 of the outer bindings but is works for event, they required that be out.
            (term (1 2 3 4 5)))

;;the odd example is what we are chasing so how can we get three as the last entry?
(redex-match
       L
       (e_prefix ..._1 e_left e_l_mid ..._2 e_mid  e_r_mid ..._2 e_right e_suffix ..._1)
       (term (1 2 3 4 5)))

;; name of new language, name of extended language
(define-extended-language L+Γ L
  [Γ · (x : t Γ)]) ;;middle dot means empty env


(define-judgment-form
  L+Γ
  #:mode (types I I O) ;;specification of the input and output positions of the judgment form. I = input,(2 I's because Γ and e) O = output (type position is thought of as output)
  #:contract (types Γ e t) ;;contract declaration, indicating judgements all have same shape
 
  ;; given environment Γ, if e_1 has type (→ t_2 t_3) and e_2 has type t_2 
  [(types Γ e_1 (→ t_2 t_3)) (types Γ e_2 t_2)
   -------------------------------------------  ;; THEN (typing rule for application expressions)
   (types Γ (e_1 e_2) t_3)] ;; (e_1 e_2) has type t_3.
 
  [(types (x : t_1 Γ) e t_2)
   -----------------------------------
   (types Γ (λ (x t_1) e) (→ t_1 t_2))]
 
  [(types Γ e (→ (→ t_1 t_2) (→ t_1 t_2)))
   ---------------------------------------
   (types Γ (fix e) (→ t_1 t_2))]
 
  [---------------------
   (types (x : t Γ) x t)]
 
  [(types Γ x_1 t_1)
   (side-condition (different x_1 x_2)) ;; if a variable type checks in some environment, 
   ------------------------------------ ;; THEN 
   (types (x_2 : t_2 Γ) x_1 t_1)] ;; it also type checks in any environment that extends that environment (provided (see above) with a new variable binding for a different variable)
 
  [(types Γ e num) ...
   -----------------------
   (types Γ (+ e ...) num)]
 
  [--------------------
   (types Γ number num)]
 
  [(types Γ e_1 num)
   (types Γ e_2 t)
   (types Γ e_3 t)
   -----------------------------
   (types Γ (if0 e_1 e_2 e_3) t)]
 
  [(types Γ e num) ...
   --------------------------
   (types Γ (amb e ...) num)])

(define-metafunction L+Γ
  [(different x_1 x_1) #f] ;; means they are the same variable, so the side condition fails
  [(different x_1 x_2) #t]) ;; means they are different variables, so the side condition passes

(println "=== the following is not a computation, doesn't run anythign, it's a statement ===")
(judgment-holds ;;not a computation, doesn't run anythign, it's a statement
   ;;the below first argument is an instance of some judgment form, the second argument is a list of the values of the variables in the judgment form, and the third argument is a list of the values of the variables in the judgment form that are not bound by the judgment form. 
   (types · ;;in the empty environment
          ((λ (x num) (amb x 1))  ;;e has the type of num because the body of the lambda expression is an ambiguous expression that has type num, 
           (+ 1 2)) ;; and the argument to the lambda expression is also of type num, so the whole application has type num.
          t)
   t) ;; 'num

;;                    dot is empty context, so the judgment is "in the empty environment, the expression has type t"
(judgment-holds (types · 5 t) t)
;;                ^      ^ ^
;;                |       \ \
;;                |        \ \_ t is the type of 5, which is num
;;                |         \_ 5 is the expression being typed
;;                |
;;             bound in contract, so t is a variable that can be anything.

(judgment-holds
  (types · (λ (x (→ num num)) (λ (x num) x)) t)
  t)
;;The correct answer is only (→ (→ num num) (→ num num)). 
;;      With different commented out, you'll get the wrong (→ (→ num num) (→ num (→ num num))), 
;;           because the inner x gets typed against the outer binding.

;; A variable can STAND FOR a lambda, even though syntactically it's just a name.
;;   - f is an x: a plain symbol (variable-not-otherwise-mentioned), never a list.
;;   - Its TYPE (→ num num) is what says "f is a function". That type lives in Γ.
;;   - The lambda (λ (y num) y) is an e, passed in as the argument that f names.
(println "=== a variable f whose type is a function ===")
(judgment-holds
  (types ·
         ((λ (f (→ num num))  ;; parameter f, declared to have type (→ num num)
            (f 1))            ;; body: apply f to 1. Typed with Γ = (f : (→ num num) ·),
                              ;;   so (f 1) uses the application rule: f : (→ num num), 1 : num ⇒ num
          (λ (y num) y))      ;; argument: the identity function on num, type (→ num num),
                              ;;   which matches f's declared type, so the application is well typed
         t)
  t) ;; '(num)

;;; ===================================================================
;;; Step by step: typing (λ (x (→ num num)) (λ (x num) x))
;;; ===================================================================
;; We check each piece bottom-up, the way a derivation tree is built.
;; Here judgment-holds is used with NO output pattern (every position is concrete),
;; so it just answers #t / #f: "is this exact judgment derivable?"

;; The environment at the body, after entering both lambdas.
;; Γ is a stack: the FIRST entry is the innermost (nearest) binding.
(define Γ-body (term (x : num (x : (→ num num) ·))))
;; inner x (nearest)  ^^^^^^^                  ^<- that is the empty bottom.
;;                             ^^^^^^^^^^^^^^^^^ outer x (shadowed, went in first and is now deeper in the stack)
;;program:  (λ (x (→ num num))  (λ (x num)  x))

;;start:                    Γ = ·
;;enter outer λ:            Γ = (x : (→ num num) ·)
;;enter inner λ:            Γ = (x : num (x : (→ num num) ·))

(println "=== RIGHT derivation, step by step ===")

;; Step 1: the body x looks at the NEAREST binding, via the axiom
;;   (types (x : t Γ) x t)   with t = num
(judgment-holds (types (x : num (x : (→ num num) ·)) x num) t) ;; #t

;; Step 2: the inner lambda. λ-rule: push (x : num) onto Γ and type the body.
;;   body has type num (step 1), so (λ (x num) x) : (→ num num)
(judgment-holds (types (x : (→ num num) ·) (λ (x num) x) (→ num num)) t) ;; #t

;; Step 3: the outer lambda. λ-rule again: push (x : (→ num num)) onto the empty Γ.
;;   body has type (→ num num) (step 2), so the whole thing : (→ (→ num num) (→ num num))
(judgment-holds (types · (λ (x (→ num num)) (λ (x num) x))
                       (→ (→ num num) (→ num num)))) ;; #t

(println "=== WRONG derivation, step by step ===")

;; The wrong answer needs the body x to have type (→ num num).
;; The only way to get that is the "skip a binding" rule:
;;   [(types Γ x_1 t_1) (side-condition (different x_1 x_2))
;;    ------------------------------------
;;    (types (x_2 : t_2 Γ) x_1 t_1)]
;; with x_1 = x, x_2 = x, t_2 = num, Γ = (x : (→ num num) ·)

;; Step 1a: the premise is fine on its own: in the OUTER env, x : (→ num num).
(judgment-holds (types (x : (→ num num) ·) x (→ num num))) ;; #t

;; Step 1b: the side condition is where it must fail. Both names are x,
;;   so skipping the inner (x : num) would mean looking past the binding that shadows it.
(term (different x x)) ;; #f  -> the skip rule can't fire

;; So the conclusion of the skip rule is NOT derivable:
(judgment-holds (types (x : num (x : (→ num num) ·)) x (→ num num))) ;; #f
;; (With different commented out, (different x x) is just a list, which counts as
;;  true, so this line would give #t and the wrong derivation would go through.)

;; Steps 2 and 3 would then have built the wrong types on top of that bad step 1:
(judgment-holds (types (x : (→ num num) ·) (λ (x num) x) (→ num (→ num num)))) ;; #f
(judgment-holds (types · (λ (x (→ num num)) (λ (x num) x))
                       (→ (→ num num) (→ num (→ num num))))) ;; #f

;; Contrast: the skip rule is FINE when the names really are different.
;; Here the body is y, the nearest binding is for x, so we skip it to reach y.
(term (different y x)) ;; #t
(judgment-holds (types (x : num (y : (→ num num) ·)) y (→ num num))) ;; #t
