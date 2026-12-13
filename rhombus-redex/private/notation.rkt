#lang racket/base
;; Bindings for notation that the forms of "../redex.rhm" read but do not
;; leave in the program: `-->`, `rule`, `hole`, `number`, ... Redex
;; recognizes these by name, so nothing in the expanded program refers to
;; them, and an editor has nothing to jump to or to describe.
;;
;; `(define-notation id doc)` binds `id` to a placeholder that carries its
;; documentation. The forms of "../redex.rhm" then record each use of the
;; notation as a use of this binding (go to definition lands on it) and
;; show `doc` when the use is hovered. See "../notation.rhm".
(require (for-syntax racket/base))

(provide define-notation
         (for-syntax notation-doc-of))

(begin-for-syntax
  (struct notation (doc)
    #:property prop:procedure
    (lambda (self stx)
      (raise-syntax-error
       #f
       (string-append "this is notation read by `language`, `reduction`, `metafunction`, "
                      "`judgment` and `term`, and means nothing outside them:\n  "
                      (notation-doc self))
       stx)))

  ;; The documentation of the notation `id` is bound to, or #f
  (define (notation-doc-of id)
    (define v (syntax-local-value id (lambda () #f)))
    (and (notation? v) (notation-doc v))))

(define-syntax (define-notation stx)
  (syntax-case stx ()
    [(_ id doc)
     #'(begin
         (define-syntax id (notation (quote doc)))
         (provide id))]))
