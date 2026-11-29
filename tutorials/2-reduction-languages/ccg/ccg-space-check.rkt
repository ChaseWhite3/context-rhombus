#lang racket

(require rackunit redex/reduction-semantics
         (prefix-in model: "redex-ccg.rkt")
         (prefix-in demo: "ccg-space-demo.rhm"))

;; Integration checks: the frontend constructs the existing model's inputs.
;; These do not claim an independent proof of the CCG semantics.
(module+ test
  (check-equal? demo:example model:example)
  (check-equal? demo:with_host model:example)
  (check-equal? demo:host_value 42)
  (check-equal? (apply-reduction-relation* model:step demo:example)
                '((("silence the alarm on the simulator" S
                     (command stop-alarm alarm-1 simulator-1)))))
  (check-equal? (apply-reduction-relation model:step demo:wrong_order) '()))
