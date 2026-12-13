#lang racket

;; The Redex evaluator and formula translator both consume the literal/composition tree.
(require redex/reduction-semantics
         (only-in "finite-arrow.rhm" compose_terms redex_expression)
         (prefix-in extracted: "relation-formula-extraction.rkt")
         (only-in "redex-allegory.rkt" step R S))
(provide R S (rename-out [compose_terms compose]) is_relation_term relation_to_formula relation_formula normal_forms show_steps)

(define (encode-relation expression reject)
  ;; Host code can share subterms or supply cyclic data. Mark a term while
  ;; visiting its children, then cache its encoding when they succeed.
  (define encodings (make-hasheq))
  (define (encode term)
    (or (hash-ref! encodings term
                   (lambda ()
                     (hash-set! encodings term #f)
                     (match term
                       [(list 'compose lhs rhs) (list 'Compose (encode lhs) (encode rhs))]
                       [(list 'converse inner) (list 'Converse (encode inner))]
                       ;; Check for a finite list before iterating through its pairs.
                       [(? list? (list 'rel (list (? symbol?) (? symbol?)) ...))
                        (list 'Literal term)]
                       [_ #f])))
        (reject term)))
  (encode (redex_expression expression)))

;; Both consumers use the encoder's grammar, including its checks on nested
;; terms. The predicate answers yes/no; the translator reports the bad term.
(define (is_relation_term expression)
  (let/ec return
    (encode-relation expression (lambda (_) (return #f)))
    #t))

(define (relation_to_formula expression source target)
  (define (reject term)
    (raise-argument-error 'relation_to_formula "a relation literal, composition, or converse" term))
  (((extracted:relation_to_formula (encode-relation expression reject)) source) target))

(define (relation_formula expression)
  (define next-witness 0)
  (define (render-atom table source target)
    (match table
      [(== R) (format "R(~a, ~a)" source target)]
      [(== S) (format "S(~a, ~a)" source target)]
      [(list 'rel) (format "(~a, ~a) ∈ ∅" source target)]
      [(list 'rel (list sources targets) ...)
       (define entries
         (for/list ([from (in-list sources)] [to (in-list targets)])
           (format "(~e, ~e)" from to)))
       (format "(~a, ~a) ∈ {~a}" source target (string-join entries ", "))]))
  (define (render formula [nested? #f])
    (match formula
      [(list 'Exists body)
       (define middle (if (zero? next-witness) "b" (format "b~a" next-witness)))
       (set! next-witness (add1 next-witness))
       (define quantified (format "∃ ~a. ~a" middle (render (body middle))))
       (if nested? (format "(~a)" quantified) quantified)]
      [(list 'And lhs rhs) (format "~a ∧ ~a" (render lhs #t) (render rhs #t))]
      [(list 'Member table source target) (render-atom table source target)]))
  (string->immutable-string (render (relation_to_formula expression "a" "c"))))

(define (normal_forms input) (apply-reduction-relation* step (redex_expression input)))
(define (show_steps input)
  ((dynamic-require 'redex/gui 'stepper) step (redex_expression input)))
