#lang racket

;; TAPL Exercise 2.2.6
;;
;;   Suppose we are given a relation R on a set S. Define the relation R′ as
;;       R′ = R ∪ {(s,s) | s ∈ S}.
;;   Show that R′ is the reflexive closure of R.
;;
;; Definition 2.2.5 says the reflexive closure of R is the SMALLEST REFLEXIVE
;; relation that CONTAINS R. So there are three things to show:
;;
;;   (1) R′ is reflexive.
;;   (2) R′ contains R.
;;   (3) R′ is the smallest such: if R″ is reflexive and contains R, then R′ ⊆ R″.
;;
;; Redex cannot prove these for EVERY S and R. What it can do:
;;   - state R′ as a judgment with one rule per piece of the union,
;;   - show the derivations, which is where the proof's case analysis comes from,
;;   - check all three claims exhaustively on every relation over a small set.
;; The pencil-and-paper proof is written next to the code that mirrors it.

(require redex/reduction-semantics)

;; ---------------------------------------------------------------------------
;; The language: elements, sets, and relations as sets of pairs (2.1.5).

(define-language Rel
  (s ::= variable-not-otherwise-mentioned)   ; an element
  (S ::= (s ...))                            ; a set of elements
  (R ::= ((s s) ...)))                       ; a binary relation: a set of pairs

;; ---------------------------------------------------------------------------
;; R′ = R ∪ {(s,s) | s ∈ S}
;;
;; A union has two ways in, so the judgment has two rules.
;; (R′ S R s_1 s_2) reads "(s_1, s_2) ∈ R′, where R′ is built from S and R".
;; Mode (I I O O): give it S and R, and it produces every pair of R′.

(define-judgment-form Rel
  #:mode (R′ I I O O)
  #:contract (R′ S R s s)

  ;; the left half of the union: the pair is already in R
  [--------------------------------------------- "in R"
   (R′ S (any_1 ... (s_1 s_2) any_2 ...) s_1 s_2)]

  ;; the right half of the union: (s,s) for an s in S
  [------------------------------ "refl"
   (R′ (s_1 ... s s_2 ...) R s s)])

;; Which pairs are in R′, as a Racket set.
(define (R′-pairs S R)
  ;; , means "evaluate this term and splice it(drop the value) in here"
  ;;                             so S and R are the functions arguemnts, and s_1 and s_2 are the outputs (specifically s_1 and s_2 are pattern variables: Blanks for redex to fill in) 
  (list->set (judgment-holds (R′ ,S ,R s_1 s_2) ;; a query: The judgement mode is (I I O O), so give S and R, 
                                (s_1 s_2)))) ;;             and it produces every pair of R′.(or a template for the output, which is a list of pairs (s_1 s_2) that are in R′)

;; ---------------------------------------------------------------------------
;; The properties from the book, as plain Racket predicates on sets of pairs.

;; 2.2.1: R is reflexive on S if s R s for every s ∈ S.
(define (reflexive? S pairs)
  (for/and ([s S]) (set-member? pairs (list s s))))

;; "R′ contains R" is just ⊆ on sets of pairs.
(define (contains? big small) (subset? small big))

;; ---------------------------------------------------------------------------
;; One concrete example

(define S '(a b c))
(define R '((a b) (b c)))

(module+ main
  (println "=== R′ for S = {a,b,c}, R = {(a,b),(b,c)} ===")
  (judgment-holds (R′ ,S ,R s_1 s_2) (s_1 s_2))
  ;; '((a a) (a b) (b b) (b c) (c c))

  ;; Every pair of R′ has a derivation, and the derivation ends in exactly one
  ;; of the two rules. Look at the name on each one:
  (println "=== why is (a,b) in R′? ===")
  (build-derivations (R′ ,S ,R a b))   ; ends in "in R"
  (println "=== why is (a,a) in R′? ===")
  (build-derivations (R′ ,S ,R a a))   ; ends in "refl"
  (println "=== why is (c,a) in R′? ===")
  (build-derivations (R′ ,S ,R c a))   ; '() : no rule applies, so not in R′

  (println "=== the three claims, for this S and R ===")
  (define R′s (R′-pairs S R))
  (printf "(1) R′ is reflexive:  ~a\n" (reflexive? S R′s))
  (printf "(2) R′ contains R:    ~a\n" (contains? R′s (list->set R))))

;; ---------------------------------------------------------------------------
;; THE PROOF, with the rule each step leans on.
;;
;; (1) R′ is reflexive.
;;     Take any s ∈ S. Rule "refl" gives (s,s) ∈ R′. Done.
;;
;; (2) R′ contains R.
;;     Take any (s,t) ∈ R. Rule "in R" gives (s,t) ∈ R′. Done.
;;
;; (3) R′ is the smallest.
;;     Let R″ be any reflexive relation on S that contains R.
;;     Take any (s,t) ∈ R′. Its derivation ends in one of the two rules:
;;       case "in R":  then (s,t) ∈ R, and R ⊆ R″, so (s,t) ∈ R″.
;;       case "refl":  then t = s and s ∈ S, and R″ is reflexive, so (s,s) ∈ R″.
;;     Either way (s,t) ∈ R″. So R′ ⊆ R″.
;;
;; Step (3) is a case analysis on "which rule was used last". That move is the
;; seed of the "induction on derivations" TAPL uses from Chapter 3 on. Here no
;; rule has premises, so there is no induction step, only cases.

;; ---------------------------------------------------------------------------
;; Checking the proof against every relation on a small set.

;; All subsets of a list.
(define (subsets xs)
  (if (null? xs)
      '(())
      (let ([rest (subsets (cdr xs))])
        (append rest (map (λ (sub) (cons (car xs) sub)) rest)))))

;; Every relation on S: every subset of S × S. (For |S| = 3 that is 2^9 = 512.)
(define (all-relations S)
  (subsets (for*/list ([s S] [t S]) (list s t))))

;; Claim (3) for one R, tested against every candidate R″.
(define (smallest? S R)
  (define R′s (R′-pairs S R))
  (for/and ([R″ (all-relations S)])
    (define R″s (list->set R″))
    (or (not (and (reflexive? S R″s) (contains? R″s (list->set R))))
        (subset? R′s R″s))))

;; Definition 2.2.5 read literally: the smallest reflexive relation containing
;; R is what ALL reflexive relations containing R have in common.
(define (closure-by-definition S R)
  (for/fold ([common (list->set (for*/list ([s S] [t S]) (list s t)))])
            ([R″ (all-relations S)])
    (define R″s (list->set R″))
    (if (and (reflexive? S R″s) (contains? R″s (list->set R)))
        (set-intersect common R″s)
        common)))

(module+ main
  (printf "(3) R′ is the smallest: ~a\n" (smallest? S R))
  (printf "    R′ equals the closure computed from Definition 2.2.5: ~a\n"
          (equal? (R′-pairs S R) (closure-by-definition S R)))

  (println "=== every relation on {a,b,c} ===")
  (define all (all-relations S))
  (printf "~a relations checked\n" (length all))
  (printf "(1) always reflexive:  ~a\n"
          (for/and ([R all]) (reflexive? S (R′-pairs S R))))
  (printf "(2) always contains R: ~a\n"
          (for/and ([R all]) (contains? (R′-pairs S R) (list->set R))))
  ;; (3) compares each R against all 512 candidates R″, so use a 2-element set
  ;; for the full sweep (16 x 16) and keep it instant.
  (printf "(3) always smallest, on {a,b}: ~a\n"
          (for/and ([R (all-relations '(a b))]) (smallest? '(a b) R))))

;; ---------------------------------------------------------------------------
;; Tests:  raco test 1-reflexive-closure.rkt

(module+ test
  (require rackunit)

  ;; the judgment itself
  (check-true  (judgment-holds (R′ (a b c) ((a b) (b c)) a b)))   ; "in R"
  (check-true  (judgment-holds (R′ (a b c) ((a b) (b c)) c c)))   ; "refl"
  (check-false (judgment-holds (R′ (a b c) ((a b) (b c)) c a)))   ; neither
  (check-false (judgment-holds (R′ (a b c) ((a b) (b c)) a c)))   ; NOT transitive closure

  (check-equal? (R′-pairs '(a b c) '((a b) (b c)))
                (set '(a b) '(b c) '(a a) '(b b) '(c c)))

  ;; edge cases
  (check-equal? (R′-pairs '() '()) (set))                         ; empty set
  (check-equal? (R′-pairs '(a) '()) (set '(a a)))                 ; empty relation
  (check-equal? (R′-pairs '(a b) '((a a) (b b) (a b)))            ; already reflexive:
                (set '(a a) '(b b) '(a b)))                       ;   R′ = R

  ;; the three claims, for every relation on a 2-element set ...
  (for ([R (all-relations '(a b))])
    (define R′s (R′-pairs '(a b) R))
    (check-true (reflexive? '(a b) R′s))
    (check-true (contains? R′s (list->set R)))
    (check-true (smallest? '(a b) R))
    (check-equal? R′s (closure-by-definition '(a b) R)))

  ;; ... and (1), (2) for every relation on a 3-element set
  (for ([R (all-relations '(a b c))])
    (define R′s (R′-pairs '(a b c) R))
    (check-true (reflexive? '(a b c) R′s))
    (check-true (contains? R′s (list->set R)))))
