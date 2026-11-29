#lang racket

;; The first transformer handles patterns; the second handles expressions.
(define-match-expander <~>
  (syntax-rules ()
    [(_ left right) (list left right)])
  (syntax-rules ()
    [(_ left right) (list left right)]))

(match-define (<~> a b) (<~> 7 10))
(list a b)


