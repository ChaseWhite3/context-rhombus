#lang racket

(require rackunit
         (prefix-in model: "allegory-model.rkt")
         (prefix-in original: "redex-allegory.rkt")
         (prefix-in demo: "allegory-space-demo.rhm"))

(module+ test
  ;; The frontend emits the same input as the original lesson, before reduction.
  (check-equal? demo:example original:example)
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
                `(compose ,model:R (compose ,model:S ,model:R))))
