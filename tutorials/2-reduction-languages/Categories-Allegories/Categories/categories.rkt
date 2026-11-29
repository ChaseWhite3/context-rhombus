#lang racket

;; Freyd & Scedrov, "Categories, Allegories", §1.1: the theory of CATEGORIES.
;;
;; "The theory of CATEGORIES is given by two unary operations and a binary
;;  partial operation. In most contexts lower-case variables are used for the
;;  'individuals' which are called morphisms or maps."
;;
;; The three operations, written with Freyd's own squares:
;;
;;   (□ x)    □x   the SOURCE of x
;;   (x □)    x□   the TARGET of x
;;   (x y)    xy   the COMPOSITION of x and y   (PARTIAL: may be undefined)
;;
;; Composition is in DIAGRAMMATIC order: xy means "first x, then y".
;; So xy is only defined when x ends where y starts: x□ = □y.
;;
;; There are no objects. Freyd's sources and targets are themselves MORPHISMS
;; (the identities). In the drawing  A --x--> B --y--> C  the "objects" A, B, C
;; are really the identity morphisms 1A, 1B, 1C, and
;;   □x = 1A,  x□ = 1B = □y,  y□ = 1C.

(require redex/reduction-semantics)
(provide Cat ⇓ ↓ val ≡ ⇝ K-ABC K-broken arrow-names identities
         check-axioms all-equal?
         monoid->cat monoid? monoid-one K-Z3
         set->discrete-cat discrete? K-pqr
         cat-union all-loops? components K-Z3+N)

;;; ===========================================================================
;;; 1. The language: Freyd's terms, plus a finite category to evaluate them in
;;; ===========================================================================

(define-language Cat
  ;; The 'individuals': morphism names in some concrete category.
  (m ::= variable-not-otherwise-mentioned)

  ;; Freyd's terms. □ is a literal keyword, so it is never mistaken for a
  ;; morphism, and (x □), (□ x), (x y) can't be confused with each other.
  (t ::= m
         (□ t)       ;; □t  source
         (t □)       ;; t□  target
         (t t))      ;; tt  composition (diagrammatic order)

  ;; The value of a term: a morphism, or ⊥ when the term is UNDEFINED.
  (v ::= m ⊥)

  ;; A finite category, written out as tables:
  ;;   (arrows (name source target) ...)   source/target are identity morphisms
  ;;   (comps  (x y xy) ...)               every DEFINED composite
  (K ::= (cat (arrows (m m m) ...)
              (comps  (m m m) ...))))

;;; ===========================================================================
;;; 2. A model: the category  A --x--> B --y--> C
;;; ===========================================================================
;; Six morphisms: three identities, x, y, and their composite x·y.

(define K-ABC
  (term
   (cat (arrows (1A  1A 1A)
                (1B  1B 1B)
                (1C  1C 1C)
                (x   1A 1B)
                (y   1B 1C)
                (x·y 1A 1C))
        (comps  (1A  1A  1A)  (1A x  x)   (1A x·y x·y)
                (1B  1B  1B)  (1B y  y)
                (1C  1C  1C)
                (x   1B  x)   (x  y  x·y)
                (y   1C  y)
                (x·y 1C  x·y)))))

;; A "category" with one composite missing from the table: x then y.
;; Axiom (a) should catch it, since x□ = 1B = □y but xy is undefined.
(define K-broken
  (term
   (cat (arrows (1A  1A 1A) (1B 1B 1B) (1C 1C 1C)
                (x   1A 1B) (y  1B 1C) (x·y 1A 1C))
        (comps  (1A  1A  1A)  (1A x  x)   (1A x·y x·y)
                (1B  1B  1B)  (1B y  y)
                (1C  1C  1C)
                (x   1B  x)                          ;; (x y x·y) removed
                (y   1C  y)
                (x·y 1C  x·y)))))

;;; ===========================================================================
;;; 3. Evaluation: what a term DENOTES in a category, when it is defined
;;; ===========================================================================
;; (⇓ K t m): "in category K, the term t is defined and denotes m".
;; If no derivation exists, t is undefined in K.

(define-judgment-form Cat
  #:mode (⇓ I I O)
  #:contract (⇓ K t m)

  ;; A morphism name denotes itself, if K has it.
  [(where (cat (arrows _ ... (m _ _) _ ...) _) K)
   ------------------------------------------- "name"
   (⇓ K m m)]

  ;; □t: evaluate t, then look up its source.
  [(⇓ K t m)
   (where (cat (arrows _ ... (m m_src _) _ ...) _) K)
   ------------------------------------------------ "source □t"
   (⇓ K (□ t) m_src)]

  ;; t□: evaluate t, then look up its target.
  [(⇓ K t m)
   (where (cat (arrows _ ... (m _ m_tgt) _ ...) _) K)
   ------------------------------------------------ "target t□"
   (⇓ K (t □) m_tgt)]

  ;; t_1 t_2: evaluate both, then look the pair up in the composition table.
  ;; If the pair isn't in the table, no rule applies: the composite is UNDEFINED.
  [(⇓ K t_1 m_1)
   (⇓ K t_2 m_2)
   (where (cat _ (comps _ ... (m_1 m_2 m_3) _ ...)) K)
   ------------------------------------------------ "compose"
   (⇓ K (t_1 t_2) m_3)])

;; t↓  "t is defined": there is some m that t evaluates to.
(define-judgment-form Cat
  #:mode (↓ I I)
  #:contract (↓ K t)
  [(⇓ K t m)
   ---------- "defined"
   (↓ K t)])

;; The value of t, or ⊥ if t is undefined.
(define-metafunction Cat
  val : K t -> v
  [(val K t) m_out
   (where (m_out) ,(judgment-holds (⇓ K t m) m))]
  [(val K t) ⊥])

;;; ===========================================================================
;;; 4. Two kinds of equality
;;; ===========================================================================

;; 1.11  ORDINARY (symmetric) equality  s = t:
;;   "if either side is defined then so is the other and they are equal."
;;   Both undefined also counts as equal (Kleene equality).
;;
;;   s = t   ⟺   (s↓ ⟺ t↓)  ∧  (s↓ ⇒ s = t)
(define-metafunction Cat
  ≡ : K t t -> boolean
  [(≡ K t_1 t_2) ,(equal? (term (val K t_1)) (term (val K t_2)))])

;; 1.12  DIRECTED equality  s ⇝ t   (Freyd's "venturi tube" ≍):
;;   "if the left side is defined then so is the right and they are equal."
;;
;;   s ⇝ t   ⟺   s↓ ⇒ (t↓ ∧ s = t)
;;
;; When s is undefined, s ⇝ t holds no matter what t is (vacuously).
(define-metafunction Cat
  ⇝ : K t t -> boolean
  [(⇝ K t_1 _) #t
   (where ⊥ (val K t_1))]                                 ;; s undefined: vacuous
  [(⇝ K t_1 t_2) ,(equal? (term (val K t_1)) (term (val K t_2)))])

;; Symmetric equality is directed equality both ways:  s = t  ⟺  s ⇝ t ∧ t ⇝ s.

;;; ===========================================================================
;;; 5. The axioms (§1.1), checked against a finite category
;;; ===========================================================================
;; Each axiom is a pattern over variables x, y, z. A category satisfies it if
;; it holds for EVERY choice of morphisms. With finitely many morphisms we can
;; just try them all.

(define (arrow-names K)
  (match K [`(cat (arrows (,ms ,_ ,_) ...) ,_) ms]))

;; (label arity lhs rhs): an equation  lhs = rhs  in the symmetric sense of 1.11.
(define equational-axioms
  (list
   ;; target of a source is that source; source of a target is that target
   (list "(b) (□x)□ = □x"           1 (λ (x)     (term ((□ ,x) □)))      (λ (x)     (term (□ ,x))))
   (list "(c) □(x□) = x□"           1 (λ (x)     (term (□ (,x □))))      (λ (x)     (term (,x □))))
   ;; the source/target acts as an identity on the correct side
   (list "(d) (□x)x = x"            1 (λ (x)     (term ((□ ,x) ,x)))     (λ (x)     x))
   (list "(e) x(x□) = x"            1 (λ (x)     (term (,x (,x □))))     (λ (x)     x))
   ;; a composite starts where x starts and ends where y ends
   (list "(f) □(xy) = □(x(□y))"     2 (λ (x y)   (term (□ (,x ,y))))     (λ (x y)   (term (□ (,x (□ ,y))))))
   (list "(g) (xy)□ = ((x□)y)□"     2 (λ (x y)   (term ((,x ,y) □)))     (λ (x y)   (term (((,x □) ,y) □))))
   ;; associativity
   (list "(h) x(yz) = (xy)z"        3 (λ (x y z) (term (,x (,y ,z))))    (λ (x y z) (term ((,x ,y) ,z))))))

;; All ways to pick n morphisms from K.
(define (tuples K n)
  (apply cartesian-product (make-list n (arrow-names K))))

;; Returns a list of (label . counterexamples). Empty counterexamples = holds.
(define (check-axioms K)
  (define axiom-a
    ;; (a) xy is defined  iff  x□ = □y
    (cons "(a) xy↓ iff x□ = □y"
          (for/list ([xy (tuples K 2)]
                     #:unless
                     (let ([x (first xy)] [y (second xy)])
                       (equal? (judgment-holds (↓ ,K (,x ,y)))
                               (term (≡ ,K (,x □) (□ ,y))))))
            xy)))
  (cons axiom-a
        (for/list ([ax equational-axioms])
          (match-define (list label n lhs rhs) ax)
          (cons label
                (for/list ([xs (tuples K n)]
                           #:unless (term (≡ ,K ,(apply lhs xs) ,(apply rhs xs))))
                  xs)))))

(define (print-axiom-report K name)
  (printf "~a:\n" name)
  (for ([r (check-axioms K)])
    (match-define (cons label bad) r)
    (if (null? bad)
        (printf "  ✓ ~a\n" label)
        (printf "  ✗ ~a   fails for ~a\n" label bad))))

(module+ main
(println "=== The axioms of a category ===")
(print-axiom-report K-ABC    "A --x--> B --y--> C")
(print-axiom-report K-broken "same, with xy missing from the table")
;; In K-broken, (a) fails for (x y): x□ = 1B = □y, yet xy is undefined.
;; (f) and (g) fail for (x y) too: □(xy) is ⊥, but □(x(□y)) = □(x 1B) = □x = 1A.
;; Associativity (h) still holds there: both sides are undefined together.

;;; ===========================================================================
;;; 6. Evaluating some terms
;;; ===========================================================================

(println "=== Evaluating terms in A --x--> B --y--> C ===")
(judgment-holds (⇓ ,K-ABC (□ x) m) m)        ;; '(1A)   □x  = 1A
(judgment-holds (⇓ ,K-ABC (x □) m) m)        ;; '(1B)   x□  = 1B
(judgment-holds (⇓ ,K-ABC (x y) m) m)        ;; '(x·y)  xy  = x·y
(judgment-holds (⇓ ,K-ABC (y x) m) m)        ;; '()     yx  undefined: y□ = 1C ≠ 1A = □x
(judgment-holds (↓ ,K-ABC (x y)))            ;; #t      xy↓
(judgment-holds (↓ ,K-ABC (y x)))            ;; #f      yx is not defined
(term (val ,K-ABC (□ (x y))))                ;; 1A      □(xy) = □x
(term (val ,K-ABC (y x)))                    ;; ⊥

;;; ===========================================================================
;;; 7. Directed equality vs ordinary equality
;;; ===========================================================================

(println "=== 1.12: □(xy) ⇝ □x, but not □(xy) = □x ===")
;; Directed: whenever xy is defined, it starts where x starts.
(for/and ([xy (tuples K-ABC 2)])
  (term (⇝ ,K-ABC (□ (,(first xy) ,(second xy))) (□ ,(first xy)))))   ;; #t

;; Symmetric fails: □y is always defined, but □(yx) is not.
(term (⇝ ,K-ABC (□ (y x)) (□ y)))     ;; #t  left side undefined: vacuously true
(term (≡ ,K-ABC (□ (y x)) (□ y)))     ;; #f  ⊥ vs 1B

(println "=== 1.13: □(□x) = □x, and (x□)□ = x□ ===")
(for/and ([x (arrow-names K-ABC)])
  (and (term (≡ ,K-ABC (□ (□ ,x)) (□ ,x)))
       (term (≡ ,K-ABC ((,x □) □) (,x □)))))                             ;; #t
)

;;; ===========================================================================
;;; 8. Identity morphisms (p. 4)
;;; ===========================================================================
;; The following are equivalent properties of a morphism e:
;;   ∃x. e = □x,   ∃x. e = x□,   e = □e,   e = e□,
;;   ∀x. ex ⇝ x,   ∀x. xe ⇝ x.
;; Such an e is called an IDENTITY MORPHISM.

(define (identities K)
  (for/list ([e (arrow-names K)] #:when (term (≡ ,K ,e (□ ,e)))) e))

(module+ main
(println "=== Identity morphisms ===")
(identities K-ABC)                     ;; '(1A 1B 1C)
)

;; Check that every characterization picks out the same morphisms.
(define (identity-by-all? K e)
  (define ms (arrow-names K))
  (list (for/or  ([x ms]) (term (≡ ,K ,e (□ ,x))))       ;; ∃x. e = □x
        (for/or  ([x ms]) (term (≡ ,K ,e (,x □))))       ;; ∃x. e = x□
        (term (≡ ,K ,e (□ ,e)))                          ;; e = □e
        (term (≡ ,K ,e (,e □)))                          ;; e = e□
        (for/and ([x ms]) (term (⇝ ,K (,e ,x) ,x)))      ;; ∀x. ex ⇝ x
        (for/and ([x ms]) (term (⇝ ,K (,x ,e) ,x)))))    ;; ∀x. xe ⇝ x

(module+ main
(for/list ([e (arrow-names K-ABC)])
  (cons e (identity-by-all? K-ABC e)))
;; '((1A #t #t #t #t #t #t)  ...  (x #f #f #f #f #f #f)  ...)
;; Each row is all #t or all #f: the six properties agree.

;; Why ex ⇝ x and not ex = x:  the identity 1A does not compose with y.
(term (⇝ ,K-ABC (1A y) y))   ;; #t  1A y is undefined, so it holds vacuously
(term (≡ ,K-ABC (1A y) y))   ;; #f  1A y is ⊥ but y is defined
)

;;; ===========================================================================
;;; 9. Monoids as special cases of categories (1.14)
;;; ===========================================================================
;; "The theory of MONOIDS is usually given by a constant 1 and a binary
;;  operation xy with equations   1x = x,   x1 = x,   x(yz) = (xy)z.
;;  Given such we obtain a category by defining □x = x□ = 1."
;;
;; One unique boundary: every arrow starts and ends at the same identity 1.
;; So x□ = □y always holds, and by axiom (a) composition is TOTAL.

;; ∀ x ... . lhs = rhs, in the ordinary (symmetric) sense, over all of K.
(define (all-equal? K n lhs rhs)
  (for/and ([xs (tuples K n)])
    (term (≡ ,K ,(apply lhs xs) ,(apply rhs xs)))))

;; Monoid → category: every element becomes an arrow from `one` to `one`,
;; and the multiplication table becomes the composition table.
(define (monoid->cat one elems mul)
  `(cat (arrows ,@(for/list  ([x elems])            (list x one one)))
        (comps  ,@(for*/list ([x elems] [y elems])  (list x y (mul x y))))))

;; Example: the cyclic monoid {1M, a, aa} with a·a·a = 1M.
(define Z3-elems '(1M a aa))
(define (Z3-mul x y)
  (list-ref Z3-elems (modulo (+ (index-of Z3-elems x) (index-of Z3-elems y)) 3)))
(define K-Z3 (monoid->cat '1M Z3-elems Z3-mul))

;; "In the other direction, given a non-empty category satisfying any one of
;;  the following further equations:   □x = □y,   □x = y□,   x□ = y□,
;;  we define 1 as the unique identity morphism and obtain a monoid."
(define (monoid-equations K)
  (list (all-equal? K 2 (λ (x y) `(□ ,x)) (λ (x y) `(□ ,y)))     ;; □x = □y
        (all-equal? K 2 (λ (x y) `(□ ,x)) (λ (x y) `(,y □)))     ;; □x = y□
        (all-equal? K 2 (λ (x y) `(,x □)) (λ (x y) `(,y □)))))   ;; x□ = y□

(define (monoid? K)
  (and (pair? (arrow-names K))            ;; non-empty
       (first (monoid-equations K))))

;; Category → monoid: 1 is the unique identity morphism.
(define (monoid-one K) (first (identities K)))

(module+ main
(println "=== 1.14 Monoids ===")
(print-axiom-report K-Z3 "the monoid {1M, a, aa} as a category")
(monoid-equations K-Z3)        ;; '(#t #t #t)  any one of the three gives the others
(monoid-equations K-ABC)       ;; '(#f #f #f)  three different boundaries
(identities K-Z3)              ;; '(1M)        the UNIQUE identity
(term (val ,K-Z3 (a aa)))      ;; 1M           a·aa = 1M

;; The usual monoid equations, with 1 := the unique identity.
(let ([one (monoid-one K-Z3)])
  (list (all-equal? K-Z3 1 (λ (x) `(,one ,x)) (λ (x) x))                      ;; 1x = x
        (all-equal? K-Z3 1 (λ (x) `(,x ,one)) (λ (x) x))                      ;; x1 = x
        (all-equal? K-Z3 3 (λ (x y z) `(,x (,y ,z))) (λ (x y z) `((,x ,y) ,z))))) ;; assoc
;; '(#t #t #t)

;; Total application: every composite is defined.
(for/and ([xy (tuples K-Z3 2)])
  (judgment-holds (↓ ,K-Z3 (,(first xy) ,(second xy)))))   ;; #t

;; So directed equality BECOMES ordinary equality. In K-ABC we only had
;; ex ⇝ x (1A y was undefined). In a monoid 1x is always defined, so 1x = x.
(all-equal? K-Z3  1 (λ (x) `(1M ,x)) (λ (x) x))   ;; #t   1x = x
(all-equal? K-ABC 1 (λ (x) `(1A ,x)) (λ (x) x))   ;; #f   1A x = x fails (x := y)
)

;;; ===========================================================================
;;; 10. Discrete categories (1.15)
;;; ===========================================================================
;; "Given any set we may define  □x = x□ = xx = x  and obtain a category.
;;  Conversely, any category which satisfies either of the further equations
;;  □x = x  or  x□ = x  necessarily so arises. Such are called DISCRETE."
;;
;; Every morphism is an identity, and nothing composes with anything else.

;; Set → category.
(define (set->discrete-cat xs)
  `(cat (arrows ,@(for/list ([x xs]) (list x x x)))
        (comps  ,@(for/list ([x xs]) (list x x x)))))

(define K-pqr (set->discrete-cat '(p q r)))

(define (discrete-equations K)
  (list (all-equal? K 1 (λ (x) `(□ ,x)) (λ (x) x))      ;; □x = x
        (all-equal? K 1 (λ (x) `(,x □)) (λ (x) x))))    ;; x□ = x

(define (discrete? K) (first (discrete-equations K)))

(module+ main
(println "=== 1.15 Discrete categories ===")
(print-axiom-report K-pqr "the set {p, q, r} as a discrete category")
(discrete-equations K-pqr)        ;; '(#t #t)
(discrete-equations K-Z3)         ;; '(#f #f)   □a = 1M, not a
(identities K-pqr)                ;; '(p q r)   every morphism is an identity
(all-equal? K-pqr 1 (λ (x) `(,x ,x)) (λ (x) x))   ;; #t  xx = x
(term (val ,K-pqr (p q)))         ;; ⊥          different points never compose
)

;;; ===========================================================================
;;; 11. Disjoint unions of monoids (1.16)
;;; ===========================================================================
;; "A category that satisfies the further equation  □x = x□  may be viewed as
;;  a disjoint union of monoids (one for each identity morphism). Note that a
;;  discrete category is, in this context, a disjoint union of trivial monoids."
;;
;; □x = x□ says every arrow is a loop: it ends where it starts.

;; Put two categories side by side (their morphism names must not overlap).
(define (cat-union K1 K2)
  (match* (K1 K2)
    [(`(cat (arrows ,as1 ...) (comps ,cs1 ...))
      `(cat (arrows ,as2 ...) (comps ,cs2 ...)))
     `(cat (arrows ,@as1 ,@as2) (comps ,@cs1 ,@cs2))]))

;; A second monoid: {1N, s} with s·s = s (a monoid that is not a group).
(define K-N (monoid->cat '1N '(1N s) (λ (x y) (if (and (eq? x '1N) (eq? y '1N)) '1N 's))))

(define K-Z3+N (cat-union K-Z3 K-N))

(define (all-loops? K)                                   ;; □x = x□
  (all-equal? K 1 (λ (x) `(□ ,x)) (λ (x) `(,x □))))

;; Split K into one piece per identity: the arrows whose source is that identity.
(define (components K)
  (match-define `(cat (arrows ,as ...) (comps ,cs ...)) K)
  (for/list ([e (identities K)])
    (define ms (for/list ([a as] #:when (eq? (second a) e)) (first a)))
    `(cat (arrows ,@(filter (λ (a) (memq (first a) ms)) as))
          (comps  ,@(filter (λ (c) (memq (first c) ms)) cs)))))

(module+ main
(println "=== 1.16 Disjoint unions of monoids ===")
(print-axiom-report K-Z3+N "{1M, a, aa} + {1N, s}")
(all-loops? K-Z3+N)                       ;; #t
(monoid? K-Z3+N)                          ;; #f   two identities, so not ONE monoid
(identities K-Z3+N)                       ;; '(1M 1N)
(map arrow-names (components K-Z3+N))     ;; '((1M a aa) (1N s))
(map monoid? (components K-Z3+N))         ;; '(#t #t)   each piece is a monoid
(term (val ,K-Z3+N (a s)))                ;; ⊥          the pieces never compose

;; A discrete category is a disjoint union of TRIVIAL monoids: {p} + {q} + {r}.
(all-loops? K-pqr)                        ;; #t
(map arrow-names (components K-pqr))      ;; '((p) (q) (r))
(map monoid? (components K-pqr))          ;; '(#t #t #t)

;; A --x--> B --y--> C is none of these: x is not a loop.
(all-loops? K-ABC)                        ;; #f

;; Summary: each special case is a category plus ONE further equation.
(println "=== Special cases of categories ===")
(for ([K    (list K-ABC K-Z3 K-pqr K-Z3+N)]
      [name '("A→B→C" "Z3" "{p,q,r}" "Z3+N")])
  (printf "  ~a  monoid (□x = □y): ~a   discrete (□x = x): ~a   loops (□x = x□): ~a\n"
          (~a name #:min-width 8) (monoid? K) (discrete? K) (all-loops? K)))
)

;;; ===========================================================================
;;; Tests
;;; ===========================================================================

(module+ test
  (test-equal (judgment-holds (⇓ ,K-ABC ((□ x) x) m) m) '(x))
  (test-equal (term (val ,K-ABC (y x))) '⊥)
  (test-equal (for/and ([r (check-axioms K-ABC)]) (null? (cdr r))) #t)
  (test-equal (cdr (first (check-axioms K-broken))) '((x y)))
  (test-equal (identities K-ABC) '(1A 1B 1C))
  (test-equal (for/and ([e (arrow-names K-ABC)])
                (let ([props (identity-by-all? K-ABC e)])
                  (or (andmap values props) (not (ormap values props)))))
              #t)
  (test-equal (term (⇝ ,K-ABC (1A y) y)) #t)
  (test-equal (term (≡ ,K-ABC (1A y) y)) #f)
  ;; every example category satisfies the axioms
  (for ([K (list K-Z3 K-pqr K-N K-Z3+N)])
    (test-equal (for/and ([r (check-axioms K)]) (null? (cdr r))) #t))
  ;; 1.14
  (test-equal (monoid-equations K-Z3) '(#t #t #t))
  (test-equal (monoid-equations K-ABC) '(#f #f #f))
  (test-equal (identities K-Z3) '(1M))
  (test-equal (term (val ,K-Z3 (a aa))) '1M)
  ;; 1.15
  (test-equal (discrete-equations K-pqr) '(#t #t))
  (test-equal (identities K-pqr) '(p q r))
  (test-equal (term (val ,K-pqr (p q))) '⊥)
  ;; 1.16
  (test-equal (all-loops? K-Z3+N) #t)
  (test-equal (monoid? K-Z3+N) #f)
  (test-equal (map arrow-names (components K-Z3+N)) '((1M a aa) (1N s)))
  (test-equal (map monoid? (components K-pqr)) '(#t #t #t))
  (test-equal (all-loops? K-ABC) #f)
  (test-results))
