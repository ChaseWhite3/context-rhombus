#lang racket

(require redex/reduction-semantics
         (prefix-in ccg: "../ccg/redex-ccg.rkt")
         (prefix-in rel: "../allegory/redex-allegory.rkt"))
(provide Bridge step start extract_relation normal_forms show_steps
         embedded-step embedded_normal_forms show_embedded_steps)

;; The stage tag makes the boundary visible in a single Redex stepper.
(define-extended-language Bridge ccg:CCG
  ;; The relational evaluator temporarily produces administrative `join` terms.
  [meaning .... expression]
  [state (ccg sentence) (allegory expression)]
  ;; P preserves the surrounding phrases, this phrase's text, and its category.
  [P (ccg (phrase ... (string Rel hole) phrase ...))])

;; The base CCG language excludes the relational evaluator's intermediate join.
(define (ccg-steps phrases)
  (if (redex-match? ccg:CCG sentence phrases)
      (apply-reduction-relation/tag-with-names ccg:step phrases)
      '()))

;; Delegate CCG only on the adjacent pair; other phrases may be inside join.
;; CCG can resume after relation reduction, without losing the enclosing phrase.
(define embedded-step
  (reduction-relation
   Bridge #:domain state
   (--> (ccg (phrase_before ... phrase_left phrase_right phrase_after ...))
        (ccg (phrase_before ... phrase_combined phrase_after ...))
        (where (any_before ... (string_rule (phrase_combined)) any_after ...)
               ,(ccg-steps (term (phrase_left phrase_right))))
        (computed-name (string-append "CCG: " (term string_rule))))
   (--> (in-hole P expression)
        (in-hole P expression_next)
        (where (any_before ... (string_rule expression_next) any_after ...)
               ,(apply-reduction-relation/tag-with-names rel:step (term expression)))
        (computed-name (string-append "relation inside phrase: " (term string_rule))))))

;; Earlier lesson: finish CCG, then hand its meaning to a separate stage.
(define step
  (reduction-relation
   Bridge #:domain state
   (--> (ccg sentence)
        (ccg sentence_next)
        (where (any_before ... (string_rule sentence_next) any_after ...)
               ,(ccg-steps (term sentence)))
        (computed-name (term string_rule)))
   ;; Only one completed Rel phrase with a relation-expression meaning crosses.
   (--> (ccg ((string_text Rel relation-expression)))
        (allegory relation-expression)
        "handoff: use the completed Rel phrase's meaning")
   (--> (allegory expression)
        (allegory expression_next)
        (where (any_before ... (string_rule expression_next) any_after ...)
               ,(apply-reduction-relation/tag-with-names rel:step (term expression)))
        (computed-name (term string_rule)))))

(define (start sentence) (list 'ccg sentence))
(define (normal_forms sentence) (apply-reduction-relation* step (start sentence)))
(define (embedded_normal_forms sentence)
  (apply-reduction-relation* embedded-step (start sentence)))

;; A stuck or incomplete sentence is also a normal form; check its shape.
(define (extract_relation sentence)
  (match (apply-reduction-relation* ccg:step sentence)
    [(list (list (list (? string?) 'Rel meaning)))
     #:when (redex-match? ccg:CCG relation-expression meaning)
     meaning]
    [_ (raise-arguments-error 'extract_relation
                              "expected one complete Rel phrase"
                              "sentence" sentence)]))

(define (show_steps sentence)
  ((dynamic-require 'redex/gui 'stepper) step (start sentence)))

(define (show_embedded_steps sentence)
  ((dynamic-require 'redex/gui 'stepper) embedded-step (start sentence)))


(module+ main
  (require (only-in redex/gui [stepper reflex-stepper])
           (only-in racket/base [quote reflex-quote]))

  (reflex-stepper embedded-step (reflex-quote (ccg ()))))


(module+ reflex-run
  (require (only-in redex/gui [stepper reflex-stepper2])
           (only-in racket/base [quote reflex-quote2]))

  (reflex-stepper2 embedded-step (reflex-quote2 (ccg (("report" (S / Rel) report) ("follow" ((Rel / Rel) / Rel) follow) ("R" Rel (rel (a b) (a c))) ("S" Rel (rel (b d) (c d) (c e))))))))

(module+ main
  (dynamic-require (module-path-index-join '(submod ".." reflex-run)
                                           (variable-reference->module-path-index (#%variable-reference)))
                   #f))
