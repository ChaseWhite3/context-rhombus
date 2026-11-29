#lang typed/racket/base

;; The macro supplies control flow. The type checker supplies the facts.
(define-syntax-rule (choose test yes no)
  (if test yes no))

(: measure (-> (U Integer String) Integer))
(define (measure value)
  (choose (integer? value)
    (+ value 1)
    (string-length value)))

(provide measure)
