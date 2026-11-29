#lang racket

(require rackunit
         (prefix-in model: "freyd-model.rkt")
         (prefix-in demo: "freyd-space-demo.rhm"))

(module+ test
  (define K model:K_ABC)
  ;; A Rhombus [..] list arrives as a treelist; turn it into a Racket list.
  (define (->list xs) (for/list ([x xs]) x))
  (define axioms (map ->list (->list demo:axioms)))

  ;; ABC.value: evaluates a term in the scope of ABC.
  (check-equal? demo:source_of_x '1A)
  (check-equal? demo:target_of_x '1B)
  (check-equal? demo:x_then_y    'x·y)
  (check-equal? demo:y_then_x    '⊥)

  ;; Scope: the arrow x and the variable x = 42 do not interfere.
  (check-equal? demo:still_the_arrow '1B)
  (check-equal? demo:still_the_number 43)
  ;; forall shadows the arrow x: the claim ranges over all of ABC.
  (check-true demo:shadowed)

  ;; freyd: emits plain Redex data; □ binds tighter than composition,
  ;; ↓ and = bind looser.
  (check-equal? (second (first axioms))
                '(∀ (x y) (⇔ (↓ (x y)) (≡ (x □) (□ y)))))
  (check-equal? demo:directed_law '(∀ (x y) (⇝ (□ (x y)) (□ x))))
  ;; identity(...) expands to more notation: e = □e.
  (check-equal? demo:source_is_identity '(∀ (x) (≡ (□ x) (□ (□ x)))))

  ;; All eight axioms hold in A → B → C; (a) fails in the broken category.
  (for ([ax axioms])
    (check-true (model:holds K (second ax)) (first ax)))
  (check-true  demo:a_in_abc)
  (check-false demo:a_in_broken)
  (check-equal? (model:counterexamples model:K_broken (second (first axioms)))
                '(((x . x) (y . y))))

  ;; 1.12: the directed law holds, the symmetric one does not.
  (check-true  (model:holds K demo:directed_law))
  (check-false (model:holds K demo:symmetric_law))
  (check-true  demo:directed_once)
  (check-false demo:symmetric_once)

  ;; Identities: ex ⇝ x, but not ex = x.
  (check-true  demo:id_directed)
  (check-false demo:id_symmetric)
  (check-true  (model:holds K demo:source_is_identity))
  (check-false (model:holds K demo:all_identities))
  (check-true  (model:holds model:K_pqr demo:all_identities))

  ;; In a monoid every composite is defined, so directed and ordinary agree.
  (check-true  (model:holds model:K_Z3 demo:symmetric_law))

  ;; 1.14 Monoids: any one of the three equations gives the others.
  (define monoid-laws (->list demo:monoid_laws))
  (check-equal? (first monoid-laws) '(∀ (x y) (≡ (□ x) (□ y))))
  (for ([c monoid-laws])
    (check-true  (model:holds model:K_Z3 c))
    (check-false (model:holds K c)))
  (check-true  (model:holds model:K_Z3 demo:total))
  (check-false (model:holds K demo:total))
  ;; ex ⇝ x holds everywhere; ex = x needs one boundary.
  (check-true  (model:holds K demo:unit_directed))
  (check-false (model:holds K demo:unit_ordinary))
  (check-true  (model:holds model:K_Z3 demo:unit_ordinary))
  (check-equal? demo:a_cubed '1M)

  ;; 1.15 Discrete categories.
  (for ([c (->list demo:discrete_laws)])
    (check-true  (model:holds model:K_pqr c))
    (check-false (model:holds model:K_Z3 c)))
  (check-true  (model:holds model:K_pqr demo:idempotent))
  (check-equal? demo:p_then_q '⊥)

  ;; 1.16 Disjoint unions of monoids.
  (check-true  (model:holds model:K_Z3_N demo:all_loops))
  (check-false (model:holds model:K_Z3_N (first monoid-laws)))
  (check-true  (model:holds model:K_pqr demo:all_loops))
  (check-false (model:holds K demo:all_loops))
  (check-equal? demo:a_then_s '⊥))
