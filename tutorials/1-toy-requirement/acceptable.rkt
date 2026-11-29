#lang racket

;; define a function with a parenthesized signature
;;; (define (acceptable? reading limit)
;;;     ;;compare the inputs
;;;     (< reading limit))

;; Call the function
;;; (acceptable? 7 10)

;;; (acceptable? (+ 3 4) 10)

;; Calling: argument position determines which parameter receives a value.
;; Binding: a reference inside the body resolves to a definition in its scope.

;; --- Lets test scope ---
(define reading 100)

(define (acceptable? reading limit)
  (< reading limit))

(acceptable? 7 10)

;; Let’s take our first small step toward macros by distinguishing code from data.
(+ 3 4)    ; evaluates to 7
'(+ 3 4)   ; produces a list containing the symbol + and numbers 3 and 4
;; + does not get called. The result is a list of three pieces of data: the symbol +, the number 3, and the number 4.
;; Think of the difference as performing an instruction versus writing that instruction down.

;; What would this produce: the number 6, or a list?
'(* 2 3)
;; a list of 1 symbol and 2 numbers. The symbol * is not called, so the result is a list of three pieces of data: the symbol *, the number 2, and the number 3.

(list '* (+ 1 1) 3)
;; Here, only * is quoted. What three items would the resulting list contain?
;; because list is an ordinary function, its arguments evaluate first:
;;     so we have a list containing a symbol * and two numbers 2 and 3.

(list 'less-than 7 10)
; → '(less-than 7 10)

;; Does this check whether 7 < 10, or construct a description of that check?
;;  Answer: Constructs a description of that check.

;; Exactly. We’ve represented the check without performing it. That’s our first tiny step toward an IR.

;; Now let’s make a function that builds these descriptions.

(define (make-check reading limit)
  (list 'less_than reading limit))


;;; (define (run-check description)
;;;   (< (list-ref description 1)
;;;      (list-ref description 2)))

;;; (run-check (list 'less_than 12 10))
;;; ; #f

;;; ;;What would it do with this input?
;;; run_check([#'banana, 12, 10])

;;; (define/match (run-check description)
;;;   [((list 'less_than left right))
;;;    (< left right)])

(define (run-check description)
    (match description
    [(list 'less_than
            (? exact-integer? left)
            (? exact-integer? right))
        (< left right)]))

(define-syntax-rule (describe-below left right)
  (list 'less_than left right))

(define-syntax describe-add
  (syntax-rules (+)
    [(_ (left + right))
     (list 'add left right)]))
     
(describe-add (3 + 4))
; '(add 3 4)