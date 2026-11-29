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
;;          | form                      an undelimited keyword form with literals
;;                                      in it: `if t then t else t`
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
;;           | part                     a part of a keyword form such as
;;                                      `if t then t else t`, ended by the next
;;                                      literal: only another such form needs
;;                                      them
;;           | last                     the last part of such a form, which
;;                                      runs to the end: never
;;
;; `sep` is written before an element unless it directly follows punctuation.
(require redex/reduction-semantics
         (only-in redex/private/matcher compile-pattern match-pattern)
         racket/list
         racket/string)

(provide judgment-contract
         register-language!
         register-judgment-surface!
         register-clause-surface!
         call-with-renaming
         (rename-out [language-of term-language])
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

;; Redex renames a bound variable apart whenever it opens a binder, to
;; `x«35»`. For reading, each such name goes back to plain `x`, or `x′`,
;; `x″` if `x` is already taken by a different variable in what is being
;; shown. One renaming covers everything shown together, such as a whole
;; derivation, so a variable has the same name on every line.
(define current-renaming (make-parameter (hasheq)))

(define (renaming-for terms)
  (define symbols
    (remove-duplicates
     (let collect ([t terms])
       (cond [(pair? t) (append (collect (car t)) (collect (cdr t)))]
             [(symbol? t) (list t)]
             [else '()]))))
  (define (fresh-base sym)
    (define m (regexp-match #rx"^(.*)«[0-9]+»$" (symbol->string sym)))
    (and m (cadr m)))
  (define taken
    (for/list ([s (in-list symbols)] #:unless (fresh-base s)) (symbol->string s)))
  (let loop ([symbols symbols] [names (hasheq)] [taken taken])
    (cond
      [(null? symbols) names]
      [(fresh-base (car symbols))
       => (lambda (base)
            (define name
              (let try ([candidate base])
                (if (member candidate taken) (try (string-append candidate "′")) candidate)))
            (loop (cdr symbols) (hash-set names (car symbols) name) (cons name taken)))]
      [else (loop (cdr symbols) names taken)])))

(define (call-with-renaming terms thunk)
  (parameterize ([current-renaming (renaming-for terms)])
    (thunk)))

(define (atom t)
  (cond
    [(and (symbol? t) (hash-ref (current-renaming) t #f))]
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
  (or (pair? kind) (memq kind '(bare blocky form))))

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
         [(part) (and (memq kind '(blocky form)) #t)]
         [(last) #f]
         [(tail) (and (eq? kind 'blocky) (not last?))]
         [(alt) (eq? kind 'blocky)]
         [else #f])]))
  (if parens? (string-append "(" s ")") s))

(define (render-term lang t)
  (define (render) (string->immutable-string (car (render-as (info-of lang) #f t))))
  ;; inside a derivation the renaming is already chosen
  (if (zero? (hash-count (current-renaming)))
      (call-with-renaming t render)
      (render)))

;; ---- judgments ----

;; name -> (list language contract notation), where contract is a list of
;; patterns (one per position) or #f, and notation is a list of literal
;; strings with #f at each position, or #f
(define judgment-surfaces (make-hasheq))

;; the judgment's contract, one datum for each position, or #f
(define (judgment-contract name)
  (define j (hash-ref judgment-surfaces name #f))
  (and j (cadr j)))

(define (register-judgment-surface! name lang contract [notation #f])
  (hash-set! judgment-surfaces name (list lang contract notation)))

;; clause judgment -> (cons language function-name)
(define clause-surfaces (make-hasheq))

(define (register-clause-surface! name lang function)
  (hash-set! clause-surfaces name (cons lang function)))

(define (judgment-of t)
  (and (pair? t) (list? t) (symbol? (car t))
       (hash-ref judgment-surfaces (car t) #f)))

;; The language of the judgment a term is a use of, if any
(define (language-of t)
  (define j (judgment-of t))
  (define c (and (pair? t) (symbol? (car t)) (hash-ref clause-surfaces (car t) #f)))
  (cond [j (car j)] [c (car c)] [else #f]))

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

;; A use of a judgment, `(j term ...)`, in the judgment's own notation if
;; it has one and as `j(term, ...)` if not. A side premise prints as it is
;; written, `x ∈ Y`, and a step of a metafunction's clauses as
;; `f(term, ...) = value`; `context` is the judgment whose rule they are
;; premises of, which says what language their terms are in. Anything else
;; prints as an S-expression.
(define (render-judgment-term t [context #f])
  (define j (judgment-of t))
  (define clause (and (pair? t) (symbol? (car t)) (hash-ref clause-surfaces (car t) #f)))
  (define side (and (pair? t) (memq (car t) '(side:∈ side:∉ side:≠ side:=)) (car t)))
  (define (in-context x)
    (define lang (and context (language-of context)))
    (if lang
        (car (render-as (info-of lang) #f x))
        (atom x)))
  (string->immutable-string
   (cond
     [(and j (caddr j))
      (define i (info-of (car j)))
      (define-values (pieces _)
        (for/fold ([pieces '()] [args (cdr t)] [n 0] #:result (values (reverse pieces) n))
                  ([item (in-list (caddr j))])
          (if item
              (values (cons item pieces) args n)
              (values (cons (render-position i (cadr j) n (car args)) pieces) (cdr args) (add1 n)))))
      (string-join pieces " ")]
     [j
      (define i (info-of (car j)))
      (string-append
       (symbol->string (car t))
       "("
       (string-join (for/list ([arg (in-list (cdr t))] [n (in-naturals)])
                      (render-position i (cadr j) n arg))
                    ", ")
       ")")]
     [clause
      (define i (info-of (car clause)))
      (define (show x) (if (eq? x '_) "_" (wrap i (render-as i #f x) 'elem #f)))
      (define args (cdr t))
      (string-append
       (symbol->string (cdr clause))
       "("
       (string-join (map show (drop-right args 1)) ", ")
       ") = "
       (show (last args)))]
     [side
      (define args (cdr t))
      (case side
        [(side:∈) (string-append (in-context (cadr args)) " ∈ " (in-context (car args)))]
        [(side:∉) (string-append (in-context (cadr args)) " ∉ " (in-context (car args)))]
        [(side:≠) (string-append (in-context (car args)) " ≠ " (in-context (cadr args)))]
        ;; the right side as it was written, and what it came to
        [else (string-append (car args) " = " (in-context (cadr args)))])]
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
                     (render-position i (cadr j) n r))
                   ", ")]
     [else (atom result)])))

;; The value of rule variable `name` in a derivation of `conclusion`.
;; Finding the value opens the conclusion's binders afresh, so its bound
;; names are new ones again: they are named for this value alone.
(define (render-binding conclusion name value)
  (parameterize ([current-renaming (renaming-for value)])
    (render-binding* conclusion name value)))

(define (render-binding* conclusion name value)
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
