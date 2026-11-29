#lang racket

;; The boundary uses ordinary Racket lists, exactly as redex-ccg.rkt does.
(require redex/reduction-semantics
         (only-in "redex-ccg.rkt" step silence alarm location follow R S report))
(provide silence alarm location follow R S report sentence normal_forms show_steps)

(define (sentence . phrases) phrases)
(define (normal_forms input) (apply-reduction-relation* step input))
(define (show_steps input)
  ((dynamic-require 'redex/gui 'stepper) step input))
