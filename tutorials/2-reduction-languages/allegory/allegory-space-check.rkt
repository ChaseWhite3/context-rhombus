#lang racket

(require rackunit
         (prefix-in model: "allegory-model.rkt")
         (prefix-in original: "redex-allegory.rkt")
         (prefix-in demo: "allegory-space-demo.rhm")
         (only-in "dfam-pitch-cv.rhm" step_voltage))

(define (formula-holds? formula points)
  (match formula
    [(list 'Member (list 'rel pairs ...) source target)
     (and (member (list source target) pairs) #t)]
    [(list 'And lhs rhs)
     (and (formula-holds? lhs points) (formula-holds? rhs points))]
    [(list 'Exists body)
     (for/or ([point (in-list points)])
       (formula-holds? (body point) points))]))

(module+ test
  (for ([term (in-list (list '(rel) '(converse (rel (left right))) demo:example))])
    (check-true (model:is_relation_term term)))
  (for ([bad (in-list (list '(join (rel)) '(rel (a)) '(rel (a 1)) '(converse (rel) (rel))
                            '(compose (rel) (converse 42))
                            (shared ([loop (list 'converse loop)]) loop)
                            (shared ([edges (cons '(a b) edges)]) (cons 'rel edges))))])
    (check-false (model:is_relation_term bad))
    (check-exn exn:fail:contract? (lambda () (model:relation_formula bad))))
  ;; The frontend emits the same input as the original lesson, before reduction.
  (check-equal? demo:example original:example)
  (check-equal? demo:formula "∃ b. R(a, b) ∧ S(b, c)")
  (check-equal? (model:normal_forms demo:example) '((rel (a d) (a e))))
  (check-equal? (model:normal_forms demo:reversed) '((rel)))
  (check-equal? demo:with_alias original:example)
  (check-equal? demo:host_value 42)
  (check-equal? demo:with_host original:example)
  ;; Inspect the emitted trees: associative composition can give the same final
  ;; relation even when the parser constructs the wrong grouping.
  (check-equal? demo:chained
                `(compose (compose ,model:R ,model:S) ,model:R))
  (check-equal? demo:grouped
                `(compose ,model:R (compose ,model:S ,model:R)))
  ;; Each nested composition binds its own witness and preserves grouping.
  (check-equal? (model:relation_formula demo:chained)
                "∃ b. (∃ b1. R(a, b1) ∧ S(b1, b)) ∧ R(b, c)")
  (check-equal? (model:relation_formula demo:grouped)
                "∃ b. R(a, b) ∧ (∃ b1. S(b, b1) ∧ R(b1, c))")
  (check-equal? (model:relation_formula `(converse ,demo:example))
                "∃ b. R(c, b) ∧ S(b, a)")
  (check-equal? (model:relation_formula '(rel (a d)))
                "(a, c) ∈ {('a, 'd)}")

  ;; Quantify over the knob and its position for every step/voltage pair.
  (define dfam-points '(step_1 step_2 step_3 pitch_1 pitch_2 pitch_3 nine_oclock ten_oclock noon -3V -2V 0V))
  (define step-volts '((step_1 -3V) (step_1 -2V) (step_2 -3V) (step_3 0V)))
  (for* ([step '(step_1 step_2 step_3)] [cv '(-3V -2V 0V)])
    (check-equal? (formula-holds? (model:relation_to_formula step_voltage step cv) dfam-points)
                  (and (member (list step cv) step-volts) #t)))

  ;; Compare the extracted formulas with the existing Redex evaluator.
  ;; Try every endpoint pair, including pairs outside the resulting relation.
  (define points '(a b c d e))
  (for ([term (in-list (list model:R
                             '(rel)
                             demo:example
                             demo:reversed
                             `(converse ,demo:example)
                             `(compose ,model:R (compose ,model:S (converse ,model:S)))))])
    (match-define (list (list 'rel expected ...)) (model:normal_forms term))
    (define actual
      (for*/list ([source (in-list points)] [target (in-list points)]
                  #:when (formula-holds? (model:relation_to_formula term source target) points))
        (list source target)))
    (check-equal? (list->set actual) (list->set expected))))
