#lang racket

;; Each instruction is a list; the compiled program is a list of instructions.
(define (compile-tree tree)
  (match tree
    [(? number? n)
     (list (list 'PUSH n))]
    [(list 'add left right)
     (append (compile-tree left)
             (compile-tree right)
             (list (list 'ADD)))]
    [(list 'subtract left right)
      (append (compile-tree left)
              (compile-tree right)
              (list (list 'SUBTRACT)))]
    [(list 'multiply left right)
     (append (compile-tree left)
             (compile-tree right)
             (list (list 'MULTIPLY)))]))

(compile-tree '(multiply 2 (add 3 4)))
