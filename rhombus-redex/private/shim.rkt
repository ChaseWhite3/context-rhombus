#lang racket/base
;; Racket-side shim for the Rhombus front end.
;;
;; Re-exports Redex's syntactic forms so Rhombus macros can expand into
;; them, renames `term` (the Rhombus layer defines its own `term`), and
;; wraps Redex's contracted functions as plain procedures.
(require redex/reduction-semantics
         racket/list
         racket/string
         racket/pretty
         racket/trace
         racket/port
         rhombus/parse
         (for-syntax racket/base)
         "surface.rkt"
         "rocq.rkt")

(provide (except-out (all-from-out redex/reduction-semantics) term)
         (rename-out [term redex-term])
         unquote
         rhombus-escape
         (for-syntax racket-ellipsis
                     in-judgment-space
                     language-info
                     redex-name
                     bound-id?)
         redex-define-language-info
         redex-rule-matcher
         matcher-name
         matcher-applies?
         redex-register-judgment
         redex-register-clauses
         redex-register-grammar
         redex-register-rules
         exported-grammar
         exported-rules
         judgment-contract
         rocq-export
         redex-rocq-problems
         registered-matchers
         side:∈ side:∉ side:≠ side:=
         redex-alpha-equivalent?
         redex-uses
         redex-unique-result
         call-with-renaming
         term-language
         redex-search
         redex-check/quiet
         redex-surface-language
         redex-language-value
         render-term
         render-judgment-term
         render-judgment-outputs
         render-binding
         matcher-bindings
         derivation-rule-name
         pad-right
         trim-right
         redex-step
         redex-step*
         redex-step/names
         redex-test-results
         term->string
         term-pretty-string)

;; Redex term templates recognize `...` by its Racket binding, which the
;; `...` written in a Rhombus module does not have.
(begin-for-syntax
  (define racket-ellipsis (quote-syntax ...)))

;; Judgment forms live in their own binding space, the way Rhombus keeps
;; annotations or binding patterns apart from expressions. The Redex
;; judgment form for `types` is bound to `types` plus this scope, which
;; leaves plain `types` free to be a Rhombus expression form. Identifiers
;; inside terms get the scope too, so a premise `(types ...)` finds the
;; judgment form while every other name falls back to its usual binding.
(begin-for-syntax
  (define judgment-introducer
    (make-interned-syntax-introducer 'rhombus-redex/judgment))
  (define (in-judgment-space id)
    (judgment-introducer id 'add)))

;; Names as the book writes them: `t₁` is Redex's `t_1`, `t′` is `t_′`, and
;; `t₁′` is `t_1′`: a nonterminal, an underscore, then what tells two of
;; them apart. A name with no subscript or prime is left alone.
(begin-for-syntax
  (define subscripts "₀₁₂₃₄₅₆₇₈₉")
  (define (subscript-digit c)
    (for/first ([s (in-string subscripts)] [k (in-naturals)] #:when (char=? c s)) k))
  (define (redex-name str)
    (define i
      (for/first ([c (in-string str)] [k (in-naturals)]
                  #:when (or (char=? c #\′) (subscript-digit c)))
        k))
    (string->immutable-string
     (if (and i (> i 0))
         (string-append
          (substring str 0 i) "_"
          (list->string
           (for/list ([c (in-string (substring str i))])
             (define d (subscript-digit c))
             (if d (integer->char (+ 48 d)) c))))
         str)))
  ;; Does the name mean something where it is written: a metafunction, a
  ;; judgment, or anything else that is bound?
  (define (bound-id? id)
    (and (or (identifier-binding id)
             (identifier-binding (in-judgment-space id)))
         #t)))

;; (redex-rule-matcher lang name pattern input-pattern)
;;
;; What is known about one rule at run time: its name (a string, or #f),
;; a matcher for its conclusion (to recover what the rule's variables were
;; bound to in a derivation), and a matcher for just the conclusion's
;; inputs (to tell whether the rule could apply to a call at all).
(define-syntax-rule (redex-rule-matcher lang name pat in-pat)
  (vector (quote name) (redex-match lang pat) (redex-match lang in-pat)))

(define (matcher-name m) (vector-ref m 0))

(define (matcher-applies? m call)
  (and ((vector-ref m 2) call) #t))

;; Judgments by name, so that a search trace can say which rules apply to
;; a call of any judgment it passes through. Two judgments with the same
;; name share an entry; the one defined last wins.
(define judgment-registry (make-hasheq))

;; `contract` is the judgment's `#:contract` patterns, one per position, or
;; #f; with `lang`, it says how to print each position of a use. `notation`
;; is how the judgment is written, `Γ ⊢ t : T`, as a list of literal strings
;; with #f at each position, or #f for the plain `name(term, ...)`.
(define-syntax-rule (redex-register-judgment name lang contract notation matcher ...)
  (let ([ms (list matcher ...)])
    (hash-set! judgment-registry (quote name) ms)
    (register-judgment-surface! (quote name) lang (quote contract) (quote notation))
    ms))

;; ---- side premises ----
;;
;; `x ∈ Y`, `x ∉ Y`, `a ≠ b` and `a = b` in a rule are premises on these
;; small judgments, so a derivation shows them, with the terms they held
;; of. They belong to a language of their own with no grammar, and work on
;; the terms of any language.
(define-language side-language)

(define-judgment-form side-language
  #:mode (side:∈ I O)
  [-----------------------------------------
   (side:∈ (any_1 ... any_x any_2 ...) any_x)])

(define-judgment-form side-language
  #:mode (side:∉ I I)
  [(side-condition ,(not (member (term any_x) (term any_list))))
   -----------------------------------------
   (side:∉ any_list any_x)])

(define-judgment-form side-language
  #:mode (side:≠ I I)
  [(side-condition ,(not (equal? (term any_a) (term any_b))))
   -----------------------------------------
   (side:≠ any_a any_b)])

;; `any_text` is the right side as it was written, to show beside its value
(define-judgment-form side-language
  #:mode (side:= I I O)
  [-----------------------------------------
   (side:= any_text any_value any_value)])

;; ---- unordered clauses ----
;;
;; In a `~strict` language a metafunction's clauses are the rules of a
;; judgment, `f:clauses`, and the function's value is what the clauses that
;; apply agree on. It is an error for them to disagree, or for none to
;; apply.
(define-syntax-rule (redex-register-clauses clauses lang name)
  (register-clause-surface! (quote clauses) lang (quote name)))

(define-syntax-rule (redex-unique-result name lang args results)
  (unique-result (quote name) lang args results))

(define (unique-result name lang args results)
  (define distinct (remove-duplicates results (lambda (a b) (alpha-equivalent? lang a b))))
  (define (show ts) (string-join (map (lambda (t) (render-term lang t)) ts) ", "))
  (cond
    [(null? distinct) (error name "no clause applies to ~a" (show args))]
    [(null? (cdr distinct)) (car distinct)]
    [else (error name "its clauses overlap and disagree on ~a: ~a" (show args)
                 (string-join (map (lambda (t) (render-term lang t)) distinct) " and "))]))

;; (redex-surface-language lang (parent) (operator ...) (nonterminal layout ...) ...)
;; or with `()` when there is no parent;
;; records how the language's productions were written; see "surface.rkt".
;; operator = (name level associativity)
(define-syntax redex-surface-language
  (syntax-rules ()
    [(_ lang () ops row ...)
     (register-language! lang #f (quote ops) (quote (row ...)))]
    [(_ lang (parent) ops row ...)
     (register-language! lang parent (quote ops) (quote (row ...)))]))

;; What the term notation needs to know about a language at compile time:
;; its infix operators and their precedence, the identifiers that begin a
;; keyword-headed production, and its nonterminals. Like a judgment form,
;; this is bound to the language's name in a binding space of its own, so
;; it travels with the name through `export` and `import`.
;;   info = ((operator ...) (keyword ...) (nonterminal ...) (literal ...)
;;           applies? strict? ((keyword item ...) ...))
;; Names are strings. applies? says whether two terms side by side are an
;; application, and strict? whether the language is `~strict`. The last
;; part is how each keyword's production is written: an item is a literal's
;; text, or #f where a nonterminal stands.
(begin-for-syntax
  (define language-introducer
    (make-interned-syntax-introducer 'rhombus-redex/language))
  ;; -> info, or #f if `id` is not a language defined by this front end
  (define (language-info id)
    (syntax-local-value (language-introducer id 'add) (lambda () #f))))

(define-syntax (redex-define-language-info stx)
  (syntax-case stx ()
    [(_ name info)
     #`(define-syntax #,(language-introducer #'name 'add) (quote info))]))

;; `redex-check` that reports a counterexample by returning it, not printing
(define-syntax redex-check/quiet
  (syntax-rules ()
    [(_ lang pat prop) (redex-check lang pat prop #:print? #f)]
    [(_ lang pat prop n) (redex-check lang pat prop #:attempts n #:print? #f)]))

;; What the export to Rocq reads: a language's productions and a judgment's
;; rules, as they were handed to Redex. See "rocq.rkt".
(define-syntax redex-register-grammar
  (syntax-rules ()
    [(_ lang () binds (profile loc) prod ...)
     (register-grammar! lang (quote lang) #f (quote (prod ...)) (quote binds) (quote profile) (quote loc))]
    [(_ lang (parent) binds (profile loc) prod ...)
     (register-grammar! lang (quote lang) parent (quote (prod ...)) (quote binds) (quote profile) (quote loc))]))

(define-syntax-rule (redex-register-rules lang name kind modes contract (loc ...) rule ...)
  (register-rules! lang (quote name) (quote kind) (quote modes) (quote contract) (quote (rule ...))
                   (quote (loc ...))))

;; Rocq export problems, for reading
(define (redex-rocq-problems lang) (map string->immutable-string (rocq-problem-lines lang)))

;; A language's name is not an expression in Rhombus; this makes it one.
(define-syntax-rule (redex-language-value lang) lang)

;; -> (listof matcher), or #f if `name` is not a judgment
(define (registered-matchers name)
  (hash-ref judgment-registry name #f))

;; (redex-search expr) runs `expr` and records every judgment and
;; metafunction call it makes, using the hooks behind Redex's
;; `current-traced-metafunctions`. The result is
;;   (list (listof node) error-message-or-#f)
;;   node = (list name call results children)
;; where `call` is `(name input ... _ ...)` for a judgment (`_` at output
;; positions), `results` is the list of values the call returned or #f if
;; it raised an exception, and `children` are the calls made during it.
;; Caching is off so that repeated calls show their own subcalls.
(define-syntax-rule (redex-search expr)
  (capture-search (lambda () expr)))

(struct node (level name call [results #:mutable] [children #:mutable]))

(define (capture-search thunk)
  (define roots '())
  (define open '())
  (define (close-deeper-than! level)
    (let loop ()
      (when (and (pair? open) (> (node-level (car open)) level))
        (set! open (cdr open))
        (loop))))
  (define (on-call name args kws kw-args level)
    (close-deeper-than! (sub1 level))
    (define n (node level name (cons name args) #f '()))
    (if (null? open)
        (set! roots (cons n roots))
        (set-node-children! (car open) (cons n (node-children (car open)))))
    (set! open (cons n open))
    ;; racket/trace expects a printer to write a line
    (newline))
  (define (on-return name results level)
    (close-deeper-than! level)
    (when (and (pair? open) (= (node-level (car open)) level))
      (set-node-results! (car open) results)
      (set! open (cdr open)))
    (newline))
  ;; A metafunction's clause judgment is how it is carried out, not a call
  ;; anyone wrote: the calls made beneath it are shown in its place.
  ;; The same goes for a side premise, which makes no calls.
  (define (clause-judgment? name)
    (regexp-match? #rx":clauses$|^side:" (symbol->string name)))
  (define (node->lists n)
    (define children (append-map node->lists (reverse (node-children n))))
    (if (clause-judgment? (node-name n))
        children
        (list (list (node-name n) (node-call n) (node-results n) children))))
  (define err
    (with-handlers ([exn:fail? exn-message])
      (parameterize ([current-traced-metafunctions 'all]
                     [caching-enabled? #f]
                     [current-trace-print-args on-call]
                     [current-trace-print-results on-return]
                     [current-trace-notify void]
                     ;; Redex prints a cache marker before each traced call
                     [current-output-port (open-output-nowhere)])
        (thunk))
      #f))
  (list (append-map node->lists (reverse roots))
        (and err (string->immutable-string err))))

;; -> (listof (list name-string term)), or '() if the pattern cannot be
;; matched (for example, when the conclusion computes with a metafunction)
(define (matcher-bindings m t)
  (define ms ((vector-ref m 1) t))
  (if (pair? ms)
      (for/list ([b (in-list (match-bindings (car ms)))])
        (list (string->immutable-string (symbol->string (bind-name b)))
              (bind-exp b)))
      '()))

(define (derivation-rule-name d)
  (define n (derivation-name d))
  (and n (string->immutable-string (if (symbol? n) (symbol->string n) n))))

(define (pad-right s n)
  (define len (string-length s))
  (string->immutable-string
   (if (< len n) (string-append s (make-string (- n len) #\space)) s)))

(define (trim-right s)
  (string->immutable-string (regexp-replace #rx" +$" s "")))

;; (rhombus-escape ctx (parens (group term ...)))
;;
;; Embeds a Rhombus expression in a Redex form. Redex rebuilds the
;; syntax of rule bodies and gives non-identifier atoms its own lexical
;; context, but Rhombus resolves a literal's meaning (`#%literal`)
;; through the literal's context. `ctx` is an identifier carrying the
;; user's context (identifiers survive Redex intact), and it is
;; reattached to each literal before the expression is parsed.
(define-syntax (rhombus-escape stx)
  (define (reattach ctx s)
    (define e (syntax-e s))
    (cond
      [(symbol? e) s]
      [(pair? e)
       (datum->syntax s
                      (let loop ([e e])
                        (cond
                          [(pair? e) (cons (reattach ctx (car e)) (loop (cdr e)))]
                          [(null? e) e]
                          [else (reattach ctx e)]))
                      s s)]
      [(null? e) s]
      [else (datum->syntax ctx e s s)]))
  (syntax-case stx ()
    [(_ ctx (_ g))
     #`(rhombus-expression #,(reattach #'ctx #'g))]))

;; (redex-uses (id ...) (binder ...) ((at span text) ...))
;;
;; Redex finds a judgment or metafunction named in a rule by its name, and
;; the name does not survive into the expanded program as a reference. So an
;; editor has nothing to follow from it: no arrow, and no "go to definition".
;; This records each such name as a use of what it is bound to, which is the
;; way a macro tells the editor about a reference it consumed.
;;
;; The literals of a grammar are bound to nothing, so a `language` names
;; where each is first written as a `binder`, and the uses of it name the
;; same symbol: the editor pairs names that are bound to nothing by name.
;;
;; The same for the notation a form reads (see "../notation.rhm"), and, for
;; each `at`, the text to show while the pointer is over the `span`
;; characters where `at` is written. The text goes to the editor the way
;; Typed Racket sends its types: logged to `online-check-syntax`, which
;; DrRacket and racket-langserver read as they expand the file. A tooltip
;; left on the expanded program instead would lose to the editor's own "1
;; bound occurrence" on a name that has an arrow, which is shown last.
(begin-for-syntax
  (define-logger online-check-syntax))

(define-syntax (redex-uses stx)
  (syntax-case stx ()
    [(_ (id ...) (binder ...) ((at span text) ...))
     (let ([tips (for/list ([at (in-list (syntax->list #'(at ...)))]
                            [span (in-list (syntax->datum #'(span ...)))]
                            [text (in-list (syntax->datum #'(text ...)))]
                            #:when (syntax-position at))
                   (define start (sub1 (syntax-position at)))
                   (vector at start (+ start span) text))])
       (unless (null? tips)
         (log-message online-check-syntax-logger
                      'info
                      "rhombus-redex notation tooltips"
                      (list (syntax-property #'(void) 'mouse-over-tooltips tips))))
       ;; a name made by a macro, such as a reference to notation, is followed
       ;; only if it is marked as standing for what the programmer wrote
       (define (original id)
         (syntax-local-introduce (syntax-property id 'original-for-check-syntax #t)))
       (syntax-property
        (syntax-property #'(void)
                         'disappeared-use
                         (map original (syntax->list #'(id ...))))
        'disappeared-binding
        (map original (syntax->list #'(binder ...)))))]))

(define (redex-alpha-equivalent? lang a b) (and (alpha-equivalent? lang a b) #t))

(define (redex-step rel t) (apply-reduction-relation rel t))
(define (redex-step* rel t) (apply-reduction-relation* rel t))
(define (redex-step/names rel t) (apply-reduction-relation/tag-with-names rel t))
(define (redex-test-results) (test-results))

(define (term->string t)
  (parameterize ([print-boolean-long-form #f])
    (string->immutable-string (format "~s" t))))

(define (term-pretty-string t [width 80])
  (parameterize ([pretty-print-columns width]
                 [print-boolean-long-form #f])
    (string->immutable-string (pretty-format t #:mode 'write))))
