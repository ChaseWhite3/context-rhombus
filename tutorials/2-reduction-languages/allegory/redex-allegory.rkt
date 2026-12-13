#lang racket

(require redex/reduction-semantics)
(provide Relations step R S example)

;; Finite relations on letters and named objects from the simulated-world lesson.
;; This lesson models composition and converse, not the full operations/laws of
;; an allegory. Converse reverses each edge; it is not CCG backward application.
;; (compose R S) means FIRST R, THEN S: (x,y) in R and (y,z) in S give (x,z).
(define-language Relations
  [x variable]                            ; symbolic endpoints of finite tables
  [p (x x)]
  [r (rel p ...)]                         ; a list representing a set of pairs
  [candidate (x x x x)]                  ; (from middle middle' to)
  [expression r (compose expression expression) (converse expression)
              (join r candidate ...)]
  [E hole (compose E expression) (compose r E) (converse E)])

(define step
  (reduction-relation
   Relations #:domain expression
   ;; Reduce the inner expression first, then reverse the resulting edges.
   (--> (in-hole E (converse (rel (x_from x_to) ...)))
        (in-hole E r_reversed)
        (where r_reversed
               ,(cons 'rel (remove-duplicates (term ((x_to x_from) ...)))))
        "converse: reverse the edges")
   ;; Make every candidate by pairing an edge of R with an edge of S.
   (--> (in-hole E (compose (rel p_left ...) (rel p_right ...)))
        (in-hole E (join (rel) candidate ...))
        (where (candidate ...)
               ,(for*/list ([left (term (p_left ...))]
                            [right (term (p_right ...))])
                  (append left right)))
        "pair up the edges")
   ;; Repeating x_mid requires the two middle points to be equal.
   (--> (in-hole E (join (rel p ...) (x_from x_mid x_mid x_to) candidate ...))
        (in-hole E (join r_new candidate ...))
        (where r_new
               ,(cons 'rel (remove-duplicates (term (p ... (x_from x_to))))))
        "matching middle: keep the endpoints")
   (--> (in-hole E (join r (x_from x_mid1 x_mid2 x_to) candidate ...))
        (in-hole E (join r candidate ...))
        (side-condition (not (equal? (term x_mid1) (term x_mid2))))
        "different middles: skip")
   (--> (in-hole E (join r))
        (in-hole E r)
        "composition complete")))

(define R (term (rel (a b) (a c))))
(define S (term (rel (b d) (c d) (c e))))
(define example (term (compose ,R ,S)))
;; Result: (rel (a d) (a e)). The two routes from a to d give one pair.
;; Redex arrows step through this calculation; the pairs are relation edges.

;; Click Run in DrRacket to open the stepper. In Interactions, try:
;;   (require redex/gui)
;;   (stepper step (term (compose ,S ,R)))
(module+ test
  (test-->> step example (term (rel (a d) (a e))))
  (test-->> step (term (compose ,S ,R)) (term (rel)))
  (test-->> step (term (compose (rel) ,S)) (term (rel)))
  (test-->> step (term (compose ,R (rel))) (term (rel)))
  (test-->> step (term (compose (compose ,R ,S) (rel (d b) (e c))))
           (term (rel (a b) (a c))))
  (test--> step (term (join (rel) (a b c d))) (term (join (rel))))
  (test--> step (term (converse (rel (a b) (a c) (a b))))
           (term (rel (b a) (c a))))
  (test-->> step (term (converse (converse ,R))) R)
  (test-->> step (term (converse (rel))) (term (rel)))
  ;; The context permits composition within converse, and converses within
  ;; composition. Reversing a path reverses the order of its two relations.
  (test-->> step (term (converse (compose ,R ,S)))
            (term (rel (d a) (e a))))
  (test-->> step (term (compose (converse ,S) (converse ,R)))
            (term (rel (d a) (e a))))
  (test-results))


(module+ reflex-run
  (require (only-in redex/gui [stepper reflex-stepper])
           (only-in racket/base [quote reflex-quote]))

  (reflex-stepper step (reflex-quote (converse (compose (rel (a b) (a c)) (rel (b d) (c d) (c e)))))))

(module+ main
  (dynamic-require (module-path-index-join '(submod ".." reflex-run)
                                           (variable-reference->module-path-index (#%variable-reference)))
                   #f))


(module+ reflex-reflex-run
  (require (only-in redex/gui [stepper reflex-stepper2])
           (only-in racket/base [quote reflex-quote2]))

  (reflex-stepper2 step (reflex-quote2 (compose (rel (a b) (a c)) (rel (b d) (c d) (c e))))))

(module+ main
  (dynamic-require (module-path-index-join '(submod ".." reflex-reflex-run)
                                           (variable-reference->module-path-index (#%variable-reference)))
                   #f))
