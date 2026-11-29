#lang racket

;; Plain Racket data for Freyd's terms and claims. The Rhombus front end
;; (freyd-space.rhm) builds this data; categories.rkt (Redex) gives it meaning.
;;
;;   TERMS    t ::= name | (□ t) | (t □) | (t t)
;;   CLAIMS   c ::= (↓ t)            t is defined
;;                | (≡ t t)          ordinary equality   (1.11)
;;                | (⇝ t t)          directed equality   (1.12)
;;                | (⇔ c c)          both hold or both fail
;;                | (∀ (x ...) c)    for every choice of morphisms for x ...
(require redex/reduction-semantics
         "categories.rkt")
(provide name source target compose
         defined equal directed iff forall
         value holds counterexamples explain
         K_ABC K_broken K_Z3 K_pqr K_Z3_N)

;; The example categories, under Rhombus-friendly names.
(define K_ABC    K-ABC)
(define K_broken K-broken)
(define K_Z3     K-Z3)
(define K_pqr    K-pqr)
(define K_Z3_N   K-Z3+N)

;;; Constructors -------------------------------------------------------------

(define (name id)            id)
(define (source t)           `(□ ,t))
(define (target t)           `(,t □))
(define (compose left right) `(,left ,right))

(define (defined t)          `(↓ ,t))
(define (equal left right)   `(≡ ,left ,right))
(define (directed left right) `(⇝ ,left ,right))
(define (iff left right)     `(⇔ ,left ,right))
(define (forall vars claim)  `(∀ ,(for/list ([v vars]) v) ,claim))   ; vars: any sequence

;;; Meaning ------------------------------------------------------------------

(define (term? t)
  (match t
    [(? symbol? s)           (not (memq s '(□ ↓ ≡ ⇝ ⇔ ∀)))]
    [`(□ ,t)                 (term? t)]
    [`(,t □)                 (term? t)]
    [`(,l ,r)                (and (term? l) (term? r))]
    [_                       #f]))

(define (check-term who t)
  (unless (term? t)
    (raise-arguments-error who "expected a morphism term, not a claim" "given" t)))

;; The morphism a term denotes in K, or '⊥ when it is undefined.
(define (value K t)
  (check-term 'value t)
  (term (val ,K ,t)))

;; Replace variables by morphisms throughout a term or claim.
(define (substitute env c)
  (match c
    [(? symbol? s)           (hash-ref env s s)]
    [`(∀ ,vars ,body)        `(∀ ,vars ,(substitute (for/fold ([e env]) ([v vars]) (hash-remove e v))
                                                    body))]
    [(? list? parts)         (map (λ (p) (substitute env p)) parts)]))

;; Every way to assign morphisms of K to the variables.
(define (assignments K vars)
  (for/list ([ms (apply cartesian-product (make-list (length vars) (arrow-names K)))])
    (for/hash ([v vars] [m ms]) (values v m))))

;; Does the claim hold in K?
(define (holds K c)
  (match c
    [`(↓ ,t)           (not (eq? (value K t) '⊥))]
    [`(≡ ,l ,r)        (equal? (value K l) (value K r))]
    [`(⇝ ,l ,r)        (let ([lv (value K l)])
                         (or (eq? lv '⊥)                    ; left undefined: vacuous
                             (equal? lv (value K r))))]
    [`(⇔ ,a ,b)        (eq? (holds K a) (holds K b))]
    [`(∀ ,vars ,body)  (null? (counterexamples K c))]
    [_ (raise-arguments-error 'holds "expected a claim" "given" c)]))

;; For (∀ (x ...) c): the assignments that make c fail, as lists like ((x . y) (y . x)).
;; For any other claim: '() if it holds, '(()) if it fails.
(define (counterexamples K c)
  (match c
    [`(∀ ,vars ,body)
     (for/list ([env (assignments K vars)]
                #:unless (holds K (substitute env body)))
       (for/list ([v vars]) (cons v (hash-ref env v))))]
    [_ (if (holds K c) '() '(()))]))

;;; Explaining a claim -------------------------------------------------------

(define (show t)                       ; print a term the way Freyd writes it
  (match t
    [(? symbol? s)  (symbol->string s)]
    [`(□ ,t)        (format "□~a" (show-atom t))]
    [`(,t □)        (format "~a□" (show-atom t))]
    [`(,l ,r)       (format "~a ~a" (show-atom l) (show-atom r))]))
(define (show-atom t)                  ; anything but a bare name gets parentheses
  (if (symbol? t) (show t) (format "(~a)" (show t))))

(define (show-value v) (if (eq? v '⊥) "⊥ (undefined)" (symbol->string v)))

;; Print a claim the way Freyd writes it.
(define (show-claim c)
  (match c
    [`(↓ ,t)           (format "~a↓" (show-atom t))]
    [`(≡ ,l ,r)        (format "~a = ~a" (show l) (show r))]
    [`(⇝ ,l ,r)        (format "~a ⇝ ~a" (show l) (show r))]
    [`(⇔ ,a ,b)        (format "~a  ⇔  ~a" (show-claim a) (show-claim b))]
    [`(∀ ,vars ,body)  (format "∀ ~a.  ~a" (string-join (map symbol->string vars)) (show-claim body))]))

(define (show-assignment a)            ; ((x . 1A) (y . 1B))  ->  "x := 1A, y := 1B"
  (string-join (for/list ([p a]) (format "~a := ~a" (car p) (cdr p))) ", "))

(define (indent str)
  (string-join (for/list ([line (string-split str "\n")]) (string-append "    " line)) "\n"))

;; A sentence saying WHY the claim holds or fails in K.
(define (explain K c)
  (define verdict (if (holds K c) "holds" "FAILS"))
  (match c
    [`(↓ ,t)
     (format "~a : ~a.  ~a is ~a" (show-claim c) verdict (show t) (show-value (value K t)))]
    [`(≡ ,l ,r)
     (define lv (value K l)) (define rv (value K r))
     (format "~a : ~a.  left is ~a, right is ~a~a"
             (show-claim c) verdict (show-value lv) (show-value rv)
             (cond [(and (eq? lv '⊥) (eq? rv '⊥)) "; both undefined counts as equal"]
                   [(or (eq? lv '⊥) (eq? rv '⊥))  "; only one side is defined"]
                   [else ""]))]
    [`(⇝ ,l ,r)
     (define lv (value K l)) (define rv (value K r))
     (if (eq? lv '⊥)
         (format "~a : holds vacuously.  left is ⊥ (undefined), so nothing is claimed about the right (~a)"
                 (show-claim c) (show-value rv))
         (format "~a : ~a.  left is defined (~a), so the right must be too: it is ~a"
                 (show-claim c) verdict (show-value lv) (show-value rv)))]
    [`(⇔ ,a ,b)
     (format "~a : ~a.\n~a\n~a" (show-claim c) verdict
             (indent (explain K a)) (indent (explain K b)))]
    [`(∀ ,vars ,body)
     (define bad (counterexamples K c))
     (define n (length (assignments K vars)))
     (if (null? bad)
         (format "~a : holds for all ~a choices" (show-claim c) n)
         (format "~a : FAILS for ~a of ~a choices, e.g. ~a:\n~a"
                 (show-claim c) (length bad) n (show-assignment (first bad))
                 (indent (explain K (substitute (make-immutable-hash (first bad)) body)))))]))
