#lang racket

(require redex/reduction-semantics
         (for-syntax racket/list syntax/parse))

(provide Lambda Lambda-v wf rule-sites language-site syntax-sites evaluation-sites
         reduces beta-site)

(define-for-syntax (offsets s)
  (list (sub1 (syntax-position s)) (syntax-span s)))

;; Keep the offsets of each production, including separate alternatives of e/E.
(define-syntax (with-grammar-sites stx)
  (syntax-parse stx
    [(_ site:id sites:id (def:id name:id grammar ...))
     (define entries
       (for*/list ([clause (in-list (takef (syntax->list #'(grammar ...))
                                           (lambda (s) (not (keyword? (syntax-e s))))))]
                   #:when (syntax->list clause)
                   [alt (in-list (cdr (syntax->list clause)))])
         (cons (list (syntax-e (car (syntax->list clause))) (syntax->datum alt))
               (offsets alt))))
     #`(begin
         (define site '#,(offsets #'name))
         (define sites (make-immutable-hash '#,entries))
         (def name grammar ...))]))

(with-grammar-sites language-site syntax-sites
  (define-language Lambda
    (x variable-not-otherwise-mentioned)
    (e x
       (lambda (x) e)
       (e e))))

;; Evaluation adds values, evaluation contexts and lexical binding to the syntax.
(with-grammar-sites evaluator-site evaluation-sites
  (define-extended-language Lambda-v Lambda
    (v (lambda (x) e))
    (E hole
       (E e)
       (v E))
    #:binding-forms
    (lambda (x) e #:refers-to x)))

(define-syntax (with-reduction-site stx)
  (syntax-parse stx
    [(_ site:id (def:id rel:id (rr:id lang:id #:domain domain rule)))
     #`(begin
         (define site '#,(offsets #'rule))
         (def rel (rr lang #:domain domain rule)))]))

(with-reduction-site beta-site
  (define reduces
    (reduction-relation Lambda-v #:domain e
      (--> (in-hole E ((lambda (x) e) v))
           (in-hole E (substitute e x v))
           "βv"))))

;; Capture the original clause, bar, label and judgment identifier as character
;; offsets while the rules still have source locations. Redex's proof nodes
;; carry rule names and premises, but no editor ranges.
(define-syntax (with-rule-sites stx)
  (syntax-parse stx
    [(_ sites:id (def:id lang:id #:mode mode #:contract contract clause ...))
     (define entries
       (for/list ([c (in-list (syntax->list #'(clause ...)))])
         (syntax-parse c
           [(_ ... bar:id label:str (judgment:id _ ...))
            (list (syntax-e #'label) (offsets c) (offsets #'bar)
                  (offsets #'label) (offsets #'judgment))])))
     #`(begin
         (define sites (make-immutable-hash '#,entries))
         (def lang #:mode mode #:contract contract clause ...))]))

(with-rule-sites rule-sites
  (define-judgment-form Lambda
    #:mode (wf I)
    #:contract (wf e)

    [---------------- "var"
     (wf x)]

    [(wf e)
     ---------------- "lambda"
     (wf (lambda (x) e))]

    [(wf e_1) (wf e_2)
     ---------------- "app"
     (wf (e_1 e_2))]))
