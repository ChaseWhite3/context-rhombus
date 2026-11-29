#lang racket

;; Construct ordinary Racket data; the existing Redex rules do the reduction.
(require redex/reduction-semantics
         (only-in "redex-allegory.rkt" step R S))
(provide R S compose normal_forms show_steps)

(define (compose left right) (list 'compose left right))
(define (normal_forms input) (apply-reduction-relation* step input))
(define (show_steps input)
  ((dynamic-require 'redex/gui 'stepper) step input))
