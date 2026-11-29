#lang racket/base

;; Optional observation: the syntax returned to Rhombus is unchanged.
;; A listener can record these events while the macro expands.
(provide record_expansion)

(define (record_expansion rule before after)
  (log-message (current-logger) 'info 'toy-expansion
               "translate expanded" (vector rule before after) #f)
  after)
