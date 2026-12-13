#lang racket/base

(require racket/include
         (rename-in racket/match [match racket-match]))

(provide relation_to_formula)

;; The extracted file loads a Scheme prelude. Supply the three forms it
;; uses here so Racket can include the generated code directly.
(define-syntax load
  (syntax-rules ()
    [(_ "macros_extr.scm") (begin)]))
(define-syntax lambdas
  (syntax-rules ()
    [(_ () body) body]
    [(_ (arg rest ...) body) (lambda (arg) (lambdas (rest ...) body))]))
(define-syntax @
  (syntax-rules ()
    [(_ procedure) procedure]
    [(_ procedure arg rest ...) (@ (procedure arg) rest ...)]))
(define-syntax-rule (match value ((tag field ...) body) ...)
  (racket-match value [(list 'tag field ...) body] ...))

(include "relation-formula-extracted.inc")
