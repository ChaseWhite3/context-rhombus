#lang racket

(require redex/reduction-semantics
         text-table)

(provide print-redex-matches binding-value)

(define (print-redex-matches matches
                             #:columns [columns #f]
                             #:transpose? [transpose? #f])
  (cond
    [(or (not matches) (null? matches))
     (displayln "No matches.")]

    [else
     ;; Convert each match into a hash of name -> value.
     (define bindings
       (for/list ([m (in-list matches)])
         (for/hash ([b (in-list (match-bindings m))])
           (values (bind-name b)
                   (bind-exp b)))))

     ;; Discover column names automatically.
     (define names
       (or columns
           (sort
            (remove-duplicates
             (append-map hash-keys bindings))
            string<?
            #:key symbol->string)))

     ;; Construct the table.
     (define rows
       (cons
        (cons "Match" (map symbol->string names))
        (for/list ([b (in-list bindings)]
                   [i (in-naturals 1)])
          (cons i
                (for/list ([name (in-list names)])
                  (hash-ref b name "-"))))))

     ;; Display in either orientation.
     (print-table
      (if transpose?
          (apply map list rows)
          rows))]))

;;; (define-language L
;;;   (e (e e)       ;;non-terminal representing all 8 productions of e
;;;      (λ (x t) e)
;;;      x
;;;      (amb e ...)
;;;      number
;;;      (+ e ...)
;;;      (if0 e e e)
;;;      (fix e))
;;;   (t (→ t t) ;; non-terminal representing all 2 productions of t 
;;;       num) 
;;;   (x variable-not-otherwise-mentioned) ;; non-terminal x that uses the pattern key-word variable-not-otherwise-mentioned
;;;   )

;;; (define matches
;;;   (redex-match
;;;    L
;;;    (e_ll ... e_l e_r e_rr ...)
;;;    (term (1 2 3 4))))

;; Retrieve a named binding from a match.
(define (binding-value m name)
  (for/first ([b (in-list (match-bindings m))]
              #:when (eq? (bind-name b) name))
    (bind-exp b)))

;;; ;; Build the rows.
;;; (define rows
;;;   (cons
;;;    '("Match" "e_ll" "e_l" "e_r" "e_rr")
;;;    (for/list ([m (in-list matches)]
;;;               [i (in-naturals 1)])
;;;      (list i
;;;            (binding-value m 'e_ll)
;;;            (binding-value m 'e_l)
;;;            (binding-value m 'e_r)
;;;            (binding-value m 'e_rr)))))

;;; ;; Display matches as rows.
;;; (print-table rows)

;;; ;; Display pattern variables as rows instead.
;;; (print-table (apply map list rows)
;;;              #:border-style 'double)