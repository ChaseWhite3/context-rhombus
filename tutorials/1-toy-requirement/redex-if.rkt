#lang racket

(require redex/reduction-semantics)
(provide Tiny step example)

;; 1. Our tiny language: numbers, booleans, and four expression forms.
;; This is a model of evaluation, not a type checker or all of Racket.
(define-language Tiny
  [n number]
  [v n #t #f]
  [e v (integer? e) (+ e e) (/ e e) (if e e e)
     division-by-zero]

  ;; 2. An evaluation context locates the next computation with a hole.
  ;; Arithmetic evaluates left to right. An if evaluates only its test
  ;; before selecting a branch. There are no holes in its branches here.
  [E hole
     (integer? E)
     (+ E e) (+ v E)
     (/ E e) (/ v E)
     (if E e e)])

;; 3. Each rule takes one computation step at the hole.
(define step
  (reduction-relation
   Tiny
   #:domain e
   (--> (in-hole E (integer? v))
        (in-hole E ,(integer? (term v)))
        "test integer")
   (--> (in-hole E (if #t e_yes e_no))
        (in-hole E e_yes)
        "choose true branch")
   (--> (in-hole E (if #f e_yes e_no))
        (in-hole E e_no)
        "choose false branch")
   (--> (in-hole E (+ n_1 n_2))
        (in-hole E ,(+ (term n_1) (term n_2)))
        "add")
   (--> (in-hole E (/ n_1 n_2))
        (in-hole E ,(/ (term n_1) (term n_2)))
        (side-condition (not (zero? (term n_2))))
        "divide")
   ;; An evaluated division by zero stops our model with an error term.
   (--> (in-hole E (/ n_1 n_2))
        division-by-zero
        (side-condition (zero? (term n_2)))
        "division by zero")))

;; term constructs data for Redex; Racket does not execute this if.
(define example
  (term (if (integer? 7) (+ 7 1) (/ 1 0))))

(module+ main
  (let loop ([expression example])
    (pretty-write expression)
    (match (apply-reduction-relation/tag-with-names step expression)
      ['() (void)]
      [(list (list name next))
       (printf "  -- ~a -->\n" name)
       (loop next)])))

(module+ test
  (test-->> step example 8)
  (test-->> step (term (if #f (+ 7 1) (/ 1 0))) (term division-by-zero))
  (test--> step example (term (if #t (+ 7 1) (/ 1 0))))
  (test--> step (term (+ (+ 1 2) (+ 3 4))) (term (+ 3 (+ 3 4))))
  (test-results))

(require redex/gui)
(stepper step
         (term (+ 100 (if #t (+ 7 1) (/ 1 0)))))
