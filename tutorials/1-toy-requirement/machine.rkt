#lang racket

;; The FIRST list element is the top of the stack.
(define (step instruction stack)
  (match instruction
    [(list 'PUSH n) (cons n stack)]
    [(list 'ADD)
     (match stack
       [(list* right left rest) (cons (+ left right) rest)])] ;; bind top two values and 
    [(list 'MULTIPLY)
     (match stack
       [(list* right left rest) (cons (* left right) rest)])]))

(define (execute instructions stack)
  (match instructions
    ['() stack]
    [(cons instruction remaining)
     (execute remaining (step instruction stack))]))

(execute '((PUSH 2) (PUSH 3) (PUSH 4) (ADD) (MULTIPLY)) '())
