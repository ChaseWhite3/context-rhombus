#lang racket/base
;; Printing terms back in the notation their language was written in.
;;
;; The `language` form records, for every production, a *layout*: the
;; shape of the S-expression pattern together with the punctuation the
;; production was written with. A term is printed by finding a production
;; whose layout matches it and filling the layout in, recursively.
;;
;;   layout = (A datum)                 a pattern leaf: nonterminal,
;;                                      built-in pattern, or literal
;;          | (L kind part ...)         a list
;;          | #f                        (no layout; never matches)
;;   kind   = closed                    delimited: `(a b)`, `f(a)`, `[a, b]`
;;          | bare                      an undelimited group: `a + b`
;;          | blocky                    a group with a block or `|`: `fun (x): e`
;;   part   = (S string)                punctuation
;;          | (I sep context layout)    one element
;;          | (R sep context layout)    an element followed by `...`
;;   context = item                     inside a group; a bare group needs parentheses
;;           | elem                     its own comma-separated group
;;           | tail                     a block body: a group with a block or `|`
;;                                      needs parentheses unless it ends the line
;;           | alt                      a `|` alternative: such a group always
;;                                      needs them, or its `|` would join ours
;;
;; `sep` is written before an element unless it directly follows punctuation.
(require redex/reduction-semantics
         (only-in redex/private/matcher compile-pattern match-pattern)
         racket/list
         racket/string)

(provide register-language!
         register-judgment-surface!
         render-term
         render-judgment-term
         render-judgment-outputs
         render-binding)

;; ---- languages ----

(struct info (lang
              nts      ; (listof symbol), all nonterminals including inherited
              order    ; (listof symbol), nonterminals with layouts, in order
              layouts  ; hasheq: nonterminal -> (listof layout)
              ops      ; hasheq: operator -> (cons level associativity)
              compiled)) ; hasheq: nonterminal -> compiled pattern (cache)

(define languages (make-weak-hasheq))

(define (extension-marker? layout)
  (and (pair? layout) (eq? (car layout) 'A) (eq? (cadr layout) '....)))

;; ops  : (listof (list operator level associativity)); a lower level
;;        binds tighter. An extension with none inherits its parent's.
;; rows : (listof (cons nonterminal (listof layout)))
(define (register-language! lang parent op-list rows)
  (define base (and parent (hash-ref languages parent #f)))
  (define ops
    (cond
      [(pair? op-list)
       (for/hasheq ([o (in-list op-list)])
         (values (car o) (cons (cadr o) (caddr o))))]
      [base (info-ops base)]
      [else (hasheq)]))
  (define layouts (make-hasheq))
  (define order (if base (info-order base) '()))
  (when base
    (for ([(nt ls) (in-hash (info-layouts base))])
      (hash-set! layouts nt ls)))
  (for ([row (in-list rows)])
    (define nt (car row))
    (define new (filter (lambda (l) (and l (not (extension-marker? l)))) (cdr row)))
    (define extends? (ormap extension-marker? (cdr row)))
    (hash-set! layouts nt
               (if extends?
                   (append (hash-ref layouts nt '()) new)
                   new))
    (unless (memq nt order)
      (set! order (append order (list nt)))))
  (hash-set! languages lang
             (info lang (language-nts lang) order layouts ops (make-hasheq)))
  lang)

(define (info-of lang)
  (or (hash-ref languages lang #f)
      ;; a language defined in Racket: no layouts, so terms print as S-expressions
      (info lang (language-nts lang) '() (make-hasheq) (hasheq) (make-hasheq))))

(define (in-nonterminal? i nt t)
  (define compiled
    (or (hash-ref (info-compiled i) nt #f)
        (let ([c (compile-pattern (info-lang i) `(nt ,nt) #f)])
          (hash-set! (info-compiled i) nt c)
          c)))
  (and (match-pattern compiled t) #t))

;; ---- leaves ----

;; `e_1` ==> `e`; `_` stays `_`
(define (prefix-of sym)
  (define s (symbol->string sym))
  (define m (regexp-match #rx"^([^_]+)_" s))
  (if m (string->symbol (cadr m)) sym))

(define built-ins
  (hasheq 'any (lambda (t) #t)
          '_ (lambda (t) #t)
          'number number?
          'natural exact-nonnegative-integer?
          'integer exact-integer?
          'real real?
          'string string?
          'boolean boolean?
          'variable symbol?
          'variable-not-otherwise-mentioned symbol?))

(define (atom t)
  (cond
    [(symbol? t)
     (define s (symbol->string t))
     (if (or (regexp-match? #px"^(?:\\p{L}|_)(?:\\p{L}|\\p{N}|_)*$" s)
             ;; an operator, such as `+` or `->`
             (regexp-match? #px"^(?:(?!\\p{L}|\\p{N})[^\\s()\\[\\]{}'\",;#\\\\_`|:])+$" s))
         s
         ;; anything else needs the S-expression escape
         (format "#{~s}" t))]
    [else
     (parameterize ([print-boolean-long-form #f])
       (format "~s" t))]))

;; ---- rendering ----
;;
;; A rendering is (cons string kind), where kind is `atom`, a layout kind,
;; or `(infix . operator)` for a use of one of the language's operators.

;; The layouts to try for a term expected to be a `nt` (#f: anything).
;; A production that is just another nonterminal contributes that
;; nonterminal's layouts.
(define (candidates i nt)
  (cond
    [nt
     (let loop ([nt nt] [seen '()])
       (if (memq nt seen)
           '()
           (append*
            (for/list ([l (in-list (hash-ref (info-layouts i) nt '()))])
              (case (car l)
                [(L) (list l)]
                [(A)
                 (define d (cadr l))
                 (if (and (symbol? d) (memq (prefix-of d) (info-nts i)))
                     (loop (prefix-of d) (cons nt seen))
                     '())]
                [else '()])))))]
    [else
     (for*/list ([nt (in-list (info-order i))]
                 [l (in-list (hash-ref (info-layouts i) nt '()))]
                 #:when (eq? (car l) 'L))
       l)]))

(define (render-as i nt t)
  (cond
    [(not (list? t)) (cons (atom t) 'atom)]
    [else
     (or (for/or ([l (in-list (candidates i nt))])
           (match-node i l t))
         (and nt
              (for/or ([l (in-list (candidates i #f))])
                (match-node i l t)))
         ;; no production fits: an S-expression-style list
         (cons (string-append
                "("
                (string-join (for/list ([e (in-list t)])
                               (wrap i (render-as i #f e) 'item #f))
                             " ")
                ")")
               'closed))]))

(define (match-node i node t)
  (and (list? t)
       (cond
         [(infix-operator i node)
          => (lambda (op) (render-infix i node op t))]
         [else
          (let ([s (walk i (cddr node) t #f)])
            (and s (cons s (cadr node))))])))

;; The operator of a production written `left op right`, if `op` has a
;; declared precedence
(define (infix-operator i node)
  (define parts (cddr node))
  (and (eq? (cadr node) 'bare)
       (= (length parts) 3)
       (andmap (lambda (p) (eq? (car p) 'I)) parts)
       (let ([middle (cadddr (cadr parts))])
         (and (eq? (car middle) 'A)
              (symbol? (cadr middle))
              (hash-ref (info-ops i) (cadr middle) #f)
              (cadr middle)))))

(define (render-infix i node op t)
  (define parts (cddr node))
  (and (= (length t) 3)
       (eq? (cadr t) op)
       (let ([l (render-item i (cadddr (car parts)) (car t) (cons 'left op) #f)]
             [r (render-item i (cadddr (caddr parts)) (caddr t) (cons 'right op) #f)])
         (and l r
              (cons (string-append l " " (atom op) " " r)
                    (cons 'infix op))))))

;; Does an `inner` operator need parentheses as the `side` operand of `outer`?
(define (infix-needs-parens? i inner outer side)
  (define in (hash-ref (info-ops i) inner))
  (define out (hash-ref (info-ops i) outer))
  (cond
    [(< (car in) (car out)) #f]   ; binds tighter
    [(> (car in) (car out)) #t]
    [else (not (eq? (cdr in) side))]))

(define (open? kind)
  (or (pair? kind) (memq kind '(bare blocky))))

;; Only closing punctuation remains, so nothing can follow on the line
(define (last-part? parts)
  (for/and ([p (in-list parts)])
    (and (eq? (car p) 'S) (member (cadr p) '(")" "]")) #t)))

(define (walk i parts elems need-sep?)
  (cond
    [(null? parts) (and (null? elems) "")]
    [else
     (define p (car parts))
     (case (car p)
       [(S)
        (define rest (walk i (cdr parts) elems #f))
        (and rest (string-append (cadr p) rest))]
       [(I)
        (and (pair? elems)
             (let ([x (render-item i (cadddr p) (car elems) (caddr p)
                                   (last-part? (cdr parts)))])
               (and x
                    (let ([rest (walk i (cdr parts) (cdr elems) #t)])
                      (and rest
                           (string-append (if need-sep? (cadr p) "") x rest))))))]
       [(R)
        ;; longest repetition first
        (for/or ([k (in-range (length elems) -1 -1)])
          (define xs
            (let loop ([es (take elems k)] [acc '()])
              (cond
                [(null? es) (reverse acc)]
                [else
                 (define x (render-item i (cadddr p) (car es) (caddr p) #f))
                 (and x (loop (cdr es) (cons x acc)))])))
          (and xs
               (let ([rest (walk i (cdr parts) (drop elems k) (or need-sep? (pair? xs)))])
                 (and rest
                      (string-append
                       (if (and need-sep? (pair? xs)) (cadr p) "")
                       (string-join xs (cadr p))
                       rest)))))]
       [else #f])]))

(define (render-item i layout t context last?)
  (define r
    (case (and (pair? layout) (car layout))
      [(A) (render-leaf i (cadr layout) t)]
      [(L) (match-node i layout t)]
      [else #f]))
  (and r (wrap i r context last?)))

(define (render-leaf i d t)
  (cond
    [(symbol? d)
     (define p (prefix-of d))
     (cond
       [(memq p (info-nts i))
        (and (in-nonterminal? i p t) (render-as i p t))]
       [(hash-ref built-ins p #f)
        => (lambda (ok?) (and (ok? t) (render-as i #f t)))]
       [(eq? d 'hole)
        (and (equal? t (term hole)) (cons "hole" 'atom))]
       [else
        (and (eq? d t) (cons (atom t) 'atom))])]
    [else
     (and (equal? d t) (cons (atom t) 'atom))]))

(define (wrap i r context last?)
  (define s (car r))
  (define kind (cdr r))
  (define parens?
    (cond
      ;; an operand of an infix operator
      [(pair? context)
       (cond
         [(pair? kind) (infix-needs-parens? i (cdr kind) (cdr context) (car context))]
         [else (open? kind)])]
      [else
       (case context
         [(item) (open? kind)]
         [(tail) (and (eq? kind 'blocky) (not last?))]
         [(alt) (eq? kind 'blocky)]
         [else #f])]))
  (if parens? (string-append "(" s ")") s))

(define (render-term lang t)
  (string->immutable-string (car (render-as (info-of lang) #f t))))

;; ---- judgments ----

;; name -> (cons language contract), where contract is a list of patterns
;; (one per position) or #f
(define judgment-surfaces (make-hasheq))

(define (register-judgment-surface! name lang contract)
  (hash-set! judgment-surfaces name (cons lang contract)))

(define (judgment-of t)
  (and (pair? t) (list? t) (symbol? (car t))
       (hash-ref judgment-surfaces (car t) #f)))

(define (position-nt i contract n)
  (and contract
       (< n (length contract))
       (let ([c (list-ref contract n)])
         (and (symbol? c)
              (memq (prefix-of c) (info-nts i))
              (prefix-of c)))))

(define (render-position i contract n t)
  (if (eq? t '_)
      "_"
      (wrap i (render-as i (position-nt i contract n) t) 'elem #f)))

;; A use of a judgment, `(j term ...)`, as `j(term, ...)`. Anything else
;; prints as an S-expression.
(define (render-judgment-term t)
  (define j (judgment-of t))
  (string->immutable-string
   (cond
     [j
      (define i (info-of (car j)))
      (string-append
       (symbol->string (car t))
       "("
       (string-join (for/list ([arg (in-list (cdr t))] [n (in-naturals)])
                      (render-position i (cdr j) n arg))
                    ", ")
       ")")]
     [else (atom t)])))

;; The parts of `result` at the positions where `call` has `_`
(define (render-judgment-outputs call result)
  (define j (judgment-of call))
  (string->immutable-string
   (cond
     [(and j (list? result) (= (length call) (length result)))
      (define i (info-of (car j)))
      (string-join (for/list ([c (in-list (cdr call))]
                              [r (in-list (cdr result))]
                              [n (in-naturals)]
                              #:when (eq? c '_))
                     (render-position i (cdr j) n r))
                   ", ")]
     [else (atom result)])))

;; The value of rule variable `name` in a derivation of `conclusion`
(define (render-binding conclusion name value)
  (define j (judgment-of conclusion))
  (string->immutable-string
   (cond
     [j
      (define i (info-of (car j)))
      (define p (prefix-of (string->symbol name)))
      (define nt (and (memq p (info-nts i)) p))
      (cond
        ;; a variable under `...` stands for a sequence of terms
        [(and nt
              (list? value)
              (not (in-nonterminal? i nt value))
              (andmap (lambda (v) (in-nonterminal? i nt v)) value))
         (string-append
          "["
          (string-join (for/list ([v (in-list value)])
                         (wrap i (render-as i nt v) 'elem #f))
                       ", ")
          "]")]
        [else (car (render-as i nt value))])]
     [else (atom value)])))
