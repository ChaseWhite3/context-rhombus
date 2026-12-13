#lang racket/base
;; (record-uses id ...)
;;
;; A macro that reads notation and drops it, such as the braces and the bar
;; of `{ x | x ∈ A }`, leaves the editor nothing to follow from it. This
;; records each `id`, made by the macro and placed where the notation is
;; written, as a use of what it is bound to: go to definition then lands on
;; that binding. A name a macro made is followed only if it is marked as
;; standing for what the programmer wrote.
(require (for-syntax racket/base))

(provide record-uses)

(define-syntax (record-uses stx)
  (syntax-case stx ()
    [(_ id ...)
     (syntax-property #'(void)
                      'disappeared-use
                      (for/list ([id (in-list (syntax->list #'(id ...)))])
                        (syntax-local-introduce
                         (syntax-property id 'original-for-check-syntax #t))))]))
