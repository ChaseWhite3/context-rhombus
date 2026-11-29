#lang racket

;; Tiny grammar: numbers, or parenthesized binary operations.
(define-syntax translate
  (syntax-rules (+ - *)
    [(_ (left + right))
     (list 'add (translate left) (translate right))]
    [(_ (left - right))
     (list 'subtract (translate left) (translate right))]
    [(_ (left * right))
     (list 'multiply (translate left) (translate right))]
    [(_ number)
     number]))

(define (run tree)
  (match tree
    [(? number? n) n]
    [(list 'add left right) (+ (run left) (run right))]
    [(list 'subtract left right) (- (run left) (run right))]
    [(list 'multiply left right) (* (run left) (run right))]))

(translate (10 - (2 + 3)))
(run (translate (10 - (2 + 3))))
