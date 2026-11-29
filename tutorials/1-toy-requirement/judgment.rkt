#lang racket

(define-match-expander ⊢
  (syntax-rules ()
    [(_ env expression) (list env expression)])
  (syntax-rules ()
    [(_ env expression) (list env expression)]))

(define (inspect judgment)
  (match judgment
    [(⊢ Γ expression) (list Γ expression)]))

(inspect (⊢ '() 7))
