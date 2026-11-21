#lang racket

;; A simply typed lambda calculus with numbers. Open this file in VS Code and
;; click "Open Proof Tree" above a judgment form to build a typing derivation.
(require redex/reduction-semantics)
(provide STLC types lookup)

(define-language STLC
  [e x (λ (x t) e) (e e) n (+ e e)]
  [n number]
  [t num (t -> t)]
  [Γ · (x t Γ)]
  [x variable-not-otherwise-mentioned])

;; The nearest binding of a variable gives its type.
(define-judgment-form STLC
  #:mode (lookup I I O)
  #:contract (lookup Γ x t)

  [---------------------- "here"
   (lookup (x t Γ) x t)]

  [(lookup Γ x_2 t_2)
   (side-condition ,(not (equal? (term x_1) (term x_2))))
   ---------------------- "there"
   (lookup (x_1 t_1 Γ) x_2 t_2)])

(define-judgment-form STLC
  #:mode (types I I O)
  #:contract (types Γ e t)

  [(lookup Γ x t)
   ---------------------- "var"
   (types Γ x t)]

  [---------------------- "num"
   (types Γ n num)]

  [(types Γ e_1 num) (types Γ e_2 num)
   ---------------------- "add"
   (types Γ (+ e_1 e_2) num)]

  [(types (x t_1 Γ) e t_2)
   ---------------------- "abs"
   (types Γ (λ (x t_1) e) (t_1 -> t_2))]

  [(types Γ e_1 (t_2 -> t)) (types Γ e_2 t_2)
   ---------------------- "app"
   (types Γ (e_1 e_2) t)])

(module+ test
  (test-judgment-holds (types · ((λ (f (num -> num)) (f 2)) (λ (x num) (+ x 1))) num))
  (test-equal (judgment-holds (types · (1 2) t)) #f)
  (test-results))
