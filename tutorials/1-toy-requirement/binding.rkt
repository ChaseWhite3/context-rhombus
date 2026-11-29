#lang racket

;; Racket's corresponding facility extends match patterns.
(define-match-expander AddNode
  (syntax-rules ()
    [(_ left right)
     (list 'add left right)]))

(define (operands tree)
  (match tree
    [(AddNode a b)
     (list a b)]))

(operands '(add 7 10))


(define-syntax-rule (with-local expression)
  (let ([x 1])
    expression))

(define x 100)
(with-local x)