#lang racket
;; The Racket half of the maths-like notation in math.rhm.
;;
;; math.rhm parses the notation and hands over plain structure; the macros
;; here write the ordinary Redex forms (define-language, define-judgment-form)
;; and a few functions for asking questions of a judgment from Rhombus.
(require redex/reduction-semantics racket/treelist racket/set
         (for-syntax racket/base racket/list racket/string "registry.rkt"))
(provide math-language math-judgment math-metafunction math-term show)

;; ---------------------------------------------------------------------------
;; Names. t₁ is Redex's t_1, t₁′ is t_1′, t′ is t_′: a nonterminal, an
;; underscore, then whatever tells two of them apart.

(begin-for-syntax
  (define subscripts "₀₁₂₃₄₅₆₇₈₉")
  (define (mark? c) (or (char=? c #\′) (for/or ([s subscripts]) (char=? c s))))
  (define (redex-name sym)
    (define s (symbol->string sym))
    (define i (for/first ([c s] [k (in-naturals)] #:when (mark? c)) k))
    (cond
      [(eq? sym 'variable_not_otherwise_mentioned) 'variable-not-otherwise-mentioned]
      [(and i (> i 0))
       (string->symbol
        (string-append (substring s 0 i) "_"
                       (list->string
                        (for/list ([c (substring s i)])
                          (define d (for/first ([sub subscripts] [k (in-naturals)] #:when (char=? c sub)) k))
                          (if d (integer->char (+ 48 d)) c)))))]
      [else sym]))
  ;; Rename every identifier in a pattern, keeping where it came from.
  (define (rename stx)
    (define e (syntax-e stx))
    (cond [(eq? e '|#%substitute|) (quote-syntax substitute)]   ; [x ↦ s] t
          ;; in a term Redex wants the real ellipsis, not just one spelt the same
          [(eq? e '...) (datum->syntax (quote-syntax here) '...)]
          [(symbol? e) (datum->syntax stx (redex-name e) stx)]
          [(pair? e) (datum->syntax stx (map rename (syntax->list stx)) stx)]
          [(null? e) stx]
          [else stx]))
  ;; Every name in a rule has to be a metavariable (a nonterminal, perhaps
  ;; with a subscript or prime) or a literal of the grammar. Redex itself
  ;; takes any other name as a symbol standing for itself, which turns a
  ;; misspelt metavariable into a rule that means something else.
  (define builtin-patterns
    '(any number natural integer real string boolean variable hole
      variable-not-otherwise-mentioned))
  (define (check-names! language who stx)
    (define info (language_names language))
    (when info
      (define nonterminals (car info))
      (define literals (cdr info))
      (define (base sym) (string->symbol (car (string-split (symbol->string sym) "_"))))
      (let loop ([s stx])
        (define e (syntax-e s))
        (cond
          [(symbol? e)
           (define sym (redex-name e))
           (unless (or (memq sym '(... |#%substitute|))
                       (memq (base sym) nonterminals)
                       (memq sym literals)
                       (memq (base sym) builtin-patterns))
             (raise-syntax-error
              who
              (format "~a is not a metavariable of ~a (it has no nonterminal ~a) nor a literal of its grammar"
                      e language (base sym))
              s))]
          [(pair? e)
           (define parts (syntax->list s))
           ;; the name of a metafunction or judgment being applied is not a term
           (define head (and (pair? parts) (syntax-e (car parts))))
           (for-each loop (if (and (symbol? head) (is_callable head)) (cdr parts) parts))]
          [else (void)]))))
  ;; the terms of one line of a rule
  (define (check-line! language who l)
    (syntax-case l ()
      [(kind J arg ...) (eq? (syntax-e #'kind) 'call)
       (for-each (λ (a) (check-names! language who a)) (syntax->list #'(arg ...)))]
      [(kind a nt) (eq? (syntax-e #'kind) 'is)
       (check-names! language who #'a)]
      [(kind a b . _)
       (begin
         (syntax-case #'a ()
           [(head arg ...) (and (eq? (syntax-e #'kind) '⟶) (capitalised? #'head))
            (for-each (λ (x) (check-names! language who x)) (syntax->list #'(arg ...)))]
           [_ (check-names! language who #'a)])
         (check-names! language who #'b))]))
  ;; x ∈ Y and the like, as premises on the language's side judgments, so a
  ;; derivation shows them. Returns #f for a line that is not one.
  (define (clauses-of f) (datum->syntax f (string->symbol (format "~a:clauses" (syntax-e f))) f))
  (define (side-premise l lang)
    (define (side sign)
      (datum->syntax lang (string->symbol (format "~a:~a" (syntax-e lang) sign)) lang))
    (syntax-case l ()
      [(kind a nt)
       (eq? (syntax-e #'kind) 'is)                       ; a is a nt
       #`(#,(side (format "is:~a" (syntax-e #'nt))) #,(rename #'a))]
      [(kind a b . more)
       (memq (syntax-e #'kind) '(∈ ∉ ≠ =))
       (with-syntax ([a* (rename #'a)] [b* (rename #'b)])
         (case (syntax-e #'kind)
           [(∈) #`(#,(side '∈) b* a*)]
           [(∉) #`(#,(side '∉) b* a*)]
           [(≠) #`(#,(side '≠) a* b*)]
           [(=)
            (syntax-case #'b ()
              ;; a = f(x, y): a step of f's clauses, so the derivation shows
              ;; which clause, and where no clause applies the rule does not
              [(f arg ...)
               (and (identifier? #'f) (is_metafunction (syntax-e #'f)))
               #`(#,(clauses-of #'f) #,@(map rename (syntax->list #'(arg ...))) a*)]
              [_ (syntax-case #'more ()
                   [(text) #`(#,(side '=) text b* a*)]
                   [_ #`(#,(side '=) "…" b* a*)])])]))]
      [_ #f]))
  (define (capitalised? stx)
    (and (identifier? stx) (char-upper-case? (string-ref (symbol->string (syntax-e stx)) 0)))))

;; ---------------------------------------------------------------------------
;; Terms cross the boundary as lists: Rhombus has treelists, Redex plain ones.

(define (->term v)
  (cond [(treelist? v) (map ->term (treelist->list v))]
        [(pair? v) (map ->term v)]
        [else v]))
(define (->rhombus v)
  (if (list? v) (list->treelist (map ->rhombus v)) v))

;; Infix operators, for printing: language -> operator -> (level
;; associativity), level 0 binding tightest. T₁ × T₂ is the term (× T₁ T₂).
;; Parsing does not use this: each language's operators are macros in its own
;; Rhombus space. A term printed without naming its language uses whichever
;; language declared the operator last.
(define infix-by-language (make-hasheq))
(define infix-any (make-hasheq))
(define current-language (make-parameter #f))
(define (infix-ref op)
  (hash-ref (if (current-language)
                (hash-ref infix-by-language (current-language) (hasheq))
                infix-any)
            op #f))
(define (infix-term? t)
  (and (list? t) (= (length t) 3) (symbol? (car t)) (infix-ref (car t)) #t))

;; succ(zero) rather than (succ zero): heads that a language uses as
;; constructors are remembered when the language is defined.
(define constructors (mutable-seteq))
;; Forms a language writes with keywords, for printing: language -> keyword
;; -> items, an item being a literal's text or #f for a slot.
;;   λ x: T. t   is the term (λ x T t), with items (#f ":" #f "." #f)
(define mixfix-by-language (make-hasheq))
(define mixfix-any (make-hasheq))
(define (mixfix-ref t)
  (and (pair? t) (symbol? (car t)) (list? t)
       (let ([items (hash-ref (if (current-language)
                                  (hash-ref mixfix-by-language (current-language) (hasheq))
                                  mixfix-any)
                              (car t) #f)])
         (and items (= (length (cdr t)) (length (filter not items))) items))))

;; Languages where t₁ t₂, the term (app t₁ t₂), is application.
(define applying (mutable-seteq))
(define (application? t)
  (and (list? t) (= (length t) 3) (eq? (car t) 'app)
       (if (current-language)
           (set-member? applying (current-language))
           (not (set-empty? applying)))))

;; Redex renames a bound variable apart whenever it opens a binder, to x«35».
;; For reading, each such name goes back to plain x, or x′, x″ if x is already
;; taken by a different variable in what is being shown. One renaming covers
;; a whole derivation, so a variable has the same name on every line.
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
  (define taken (list->set (for/list ([s symbols] #:unless (fresh-base s)) (symbol->string s))))
  (for/fold ([names (hasheq)] [taken taken] #:result names)
            ([s symbols] #:when (fresh-base s))
    (define name
      (let try ([candidate (fresh-base s)])
        (if (set-member? taken candidate) (try (string-append candidate "′")) candidate)))
    (values (hash-set names s name) (set-add taken name))))

;; (show term) or (show term 'Language)
(define (show v [language #f])
  (define t (->term v))
  (parameterize ([current-language language]
                 [current-renaming (renaming-for t)])
    (string->immutable-string (show* t))))

;; Each kind of term has a looseness: 0 for names and bracketed forms, 1 for
;; application and for a keyword with only arguments (succ t), 2 and up for
;; infix operators by level, 100 for other keyword forms, whose last part
;; runs as far right as it can. A term looser than its
;; position allows gets brackets.
(define (show* v [start 100])
  (let loop ([t v] [limit start])
    (define-values (text looseness)
      (cond
        [(application? t)
         (values (format "~a ~a" (loop (cadr t) 1) (loop (caddr t) 0)) 1)]
        [(mixfix-ref t)
         => (λ (items)
              ;; A keyword with nothing but arguments, succ t, reads like an
              ;; application: succ (succ zero).
              (define prefix? (andmap not items))
              (define last-slot? (not (last items)))
              (define pieces
                (let walk ([items items] [args (cdr t)])
                  (cond [(null? items) '()]
                        [(car items) (cons (car items) (walk (cdr items) args))]
                        [else
                         (define final? (and last-slot? (null? (cdr items))))
                         (cons (loop (car args) (cond [prefix? 0] [final? 100] [else 99]))
                               (walk (cdr items) (cdr args)))])))
              (values
               (for/fold ([out (symbol->string (car t))]) ([piece pieces])
                 (string-append out (if (member piece '(":" "." ",")) "" " ") piece))
               (if prefix? 1 100)))]
        [(infix-term? t)
         (define-values (level assoc) (apply values (infix-ref (car t))))
         (define mine (+ 2 level))
         (values (format "~a ~a ~a"
                         (loop (cadr t) (if (eq? assoc 'left) mine (- mine 0.5)))
                         (car t)
                         (loop (caddr t) (if (eq? assoc 'right) mine (- mine 0.5))))
                 mine)]
        [(and (pair? t) (symbol? (car t)) (set-member? constructors (car t)))
         (values (format "~a(~a)" (car t) (string-join (map (λ (x) (loop x 100)) (cdr t)) ", ")) 0)]
        [(list? t) (values (format "(~a)" (string-join (map (λ (x) (loop x 100)) t) ", ")) 0)]
        [(symbol? t) (values (hash-ref (current-renaming) t (λ () (symbol->string t))) 0)]
        [else (values (format "~a" t) 0)]))
    (if (> looseness limit) (format "(~a)" text) text)))

;; The side premises of a rule, x ∈ Y and the like, are small judgments of
;; their own, made with each language, so that they appear in a derivation
;; with the terms they held of. name -> which of ∈ ∉ ≠ = it is.
(define side-premises (make-hasheq))

;; A metafunction's clauses are a judgment too. name -> (function . notation)
;; where notation is 'substitution for the function a language writes as
;; [x ↦ s] t, and #f otherwise.
(define clause-judgments (make-hasheq))

;; What a metafunction is worth, given what its clauses gave. The clauses are
;; not tried in order: when more than one applies they have to agree.
(define (unique-result name args results same?)
  (define distinct (remove-duplicates results same?))
  (cond
    [(null? distinct)
     (error name "no clause applies to ~a" (string-join (map show args) ", "))]
    [(null? (cdr distinct)) (car distinct)]
    [else
     (error name "its clauses overlap and disagree on ~a: ~a"
            (string-join (map show args) ", ")
            (string-join (map show distinct) " and "))]))

;; How each judgment is written: a list of literal strings and #f for a slot,
;; slots being the inputs in order and then the output. Judgments without a
;; notation of their own print as Name(in, ...) gives out.
(define notations (make-hasheq))
(define (show-judgment t)
  (define args (cdr t))
  (define side (hash-ref side-premises (car t) #f))
  (define clause (hash-ref clause-judgments (car t) #f))
  (define items (hash-ref notations (car t) #f))
  (cond
    [clause
     (define ins (drop-right args 1))
     (if (and (eq? (cdr clause) 'substitution) (= (length ins) 3))
         (format "[~a ↦ ~a] ~a = ~a" (show* (car ins)) (show* (cadr ins))
                 (show* (caddr ins) 0) (show* (last args)))
         (format "~a(~a) = ~a" (car clause) (string-join (map show* ins) ", ") (show* (last args))))]
    [(pair? side)                                        ; a is a nt
     (format "~a is a ~a" (show* (car args)) (cdr side))]
    [side
     (case side
       [(∈) (format "~a ∈ ~a" (show* (cadr args)) (show* (car args)))]
       [(∉) (format "~a ∉ ~a" (show* (cadr args)) (show* (car args)))]
       [(≠) (format "~a ≠ ~a" (show* (car args)) (show* (cadr args)))]
       ;; the right side as it was written, and what it came to
       [(=) (format "~a = ~a" (car args) (show* (cadr args)))])]
    [items
      (let loop ([items items] [args args])
        (cond [(null? items) ""]
              [else
               (define rest (loop (cdr items) (if (car items) args (cdr args))))
               (string-append (if (car items) (car items) (show* (car args)))
                              (if (string=? rest "") "" " ")
                              rest)]))]
    [else
      (format "~a(~a) gives ~a" (car t)
              (string-join (map show* (drop-right args 1)) ", ")
              (show* (last args)))]))

;; (math-term datum): a term written in the notation, as data.
(define-syntax (math-term stx)
  (syntax-case stx ()
    [(_ t) #'(quote t)]))

;; ---------------------------------------------------------------------------
;; (math-language Name ((op level assoc) ...) ((form binder body) ...)
;;                ((keyword item ...) ...) applies? (nt alt ...) ...)
;; The keyword forms and whether juxtaposition is application are only
;; needed here for printing; math.rhm reads them.
;; The ops are the language's infix operators. Each (form binder body) says
;; that in terms shaped like form, the name binder is bound in the part body:
;; Redex then treats terms that differ only in bound names as equal, and
;; substitution avoids capture. Also defines Name_same, which compares two
;; terms that way.

(define-syntax (math-language stx)
  (syntax-case stx ()
    [(_ name ((op level assoc) ...) ((form binder body) ...) ((keyword item ...) ...) applies? (nt alt ...) ...)
     (let* ([nts (map syntax-e (syntax->list #'(nt ...)))]
            [base (λ (s) (string->symbol (car (string-split (symbol->string s) "_"))))]
            [heads (remove-duplicates
                    (for*/list ([alts (syntax->datum #'((alt ...) ...))]
                                [a alts]
                                #:when (and (pair? a) (symbol? (car a))
                                            (not (memq (base (redex-name (car a))) nts))))
                      (car a)))])
       (with-syntax ([((alt* ...) ...) (map (λ (as) (map rename (syntax->list as)))
                                           (syntax->list #'((alt ...) ...)))]
                     [(head ...) heads]
                     [same (datum->syntax #'name (string->symbol (format "~a_same" (syntax-e #'name))) #'name)]
                     [(member-of not-member-of differs is)
                      (for/list ([sign '(∈ ∉ ≠ =)])
                        (datum->syntax #'name (string->symbol (format "~a:~a" (syntax-e #'name) sign)) #'name))]
                     [(is-a ...)
                      (for/list ([n (syntax->list #'(nt ...))])
                        (datum->syntax #'name (string->symbol (format "~a:is:~a" (syntax-e #'name) (syntax-e n))) #'name))]
                     ;; every other symbol of the grammar is one of its literals
                     [(literal ...)
                      (remove-duplicates
                       (let flatten ([d (map (λ (as) (map (λ (a) (syntax->datum (rename a))) (syntax->list as)))
                                             (syntax->list #'((alt ...) ...)))])
                         (cond [(pair? d) (append (flatten (car d)) (flatten (cdr d)))]
                               [(and (symbol? d) (not (memq (base d) nts))) (list d)]
                               [else '()])))]
                     ;; (λ x T t) binding x in t  ->  (λ x T t #:refers-to x)
                     [(binding-form ...)
                      (for/list ([f (syntax->list #'(form ...))]
                                 [x (syntax->list #'(binder ...))]
                                 [b (syntax->list #'(body ...))])
                        (unless (memq (syntax-e b) (map syntax-e (syntax->list f)))
                          (raise-syntax-error 'language "the bound part is not in the form" b))
                        (datum->syntax
                         f
                         (apply append
                                (for/list ([part (syntax->list f)])
                                  (if (eq? (syntax-e part) (syntax-e b))
                                      (list (rename part) '#:refers-to (rename x))
                                      (list (rename part)))))))])
         #`(begin
             #,(if (null? (syntax->list #'(binding-form ...)))
                   #'(define-language name (nt ::= alt* ...) ...)
                   #'(define-language name (nt ::= alt* ...) ...
                       #:binding-forms binding-form ...))
             (begin-for-syntax (add_language 'name '(nt ...) '(literal ...)))
             ;; the side premises, as judgments of this language
             (define-judgment-form name
               #:mode (member-of I O)
               [---------------------------------------
                (member-of (any_1 (... ...) any_x any_2 (... ...)) any_x)])
             (define-judgment-form name
               #:mode (not-member-of I I)
               [(side-condition ,(not (member (term any_x) (term any_list))))
                ---------------------------------------
                (not-member-of any_list any_x)])
             (define-judgment-form name
               #:mode (differs I I)
               [(side-condition ,(not (equal? (term any_a) (term any_b))))
                ---------------------------------------
                (differs any_a any_b)])
             (define-judgment-form name
               #:mode (is I I O)
               [---------------------------------------
                (is any_text any_value any_value)])
             ;; a is a nt: one small judgment for each nonterminal
             (define-judgment-form name
               #:mode (is-a I)
               [---------------------------------------
                (is-a nt)])
             ...
             (hash-set! side-premises 'is-a '(is . nt)) ...
             (hash-set! side-premises 'member-of '∈)
             (hash-set! side-premises 'not-member-of '∉)
             (hash-set! side-premises 'differs '≠)
             (hash-set! side-premises 'is '=)
             ;; Name_same(a, b): equal up to the names of bound variables
             (define (same a b) (alpha-equivalent? name (->term a) (->term b)))
             (for ([h '(head ...)]) (set-add! constructors h))
             (hash-set! infix-by-language 'name (make-hasheq (list (cons 'op '(level assoc)) ...)))
             (hash-set! infix-any 'op '(level assoc)) ...
             (hash-set! mixfix-by-language 'name (make-hasheq (list (cons 'keyword '(item ...)) ...)))
             (hash-set! mixfix-any 'keyword '(item ...)) ...
             (when 'applies? (set-add! applying 'name))
             ;; for whatever is compiled against this module later
             (begin-for-syntax (set_last_language (quote-syntax name))))))]))

;; ---------------------------------------------------------------------------
;; (math-judgment Lang Name (in ...) out (notation-item ...)
;;    (label (line ...) line) ...)        premises, then the conclusion
;;
;; A line is one of
;;    (⟶ lhs rhs)   a judgment: Name(in, ...) ⟶ out when lhs is a capitalised
;;                  application, otherwise this judgment with the one input lhs
;;    (call J a ... b)  judgment J, already recognised by its own notation
;;    (∈ x Y)       x is somewhere in the list Y
;;    (∉ x Y)       x is nowhere in the list Y
;;    (≠ a b)       a and b are different terms
;;    (= a b)       a names, or has to match, the term b
;; A notation-item is a string, or #f for a slot.
;;
;; Defines the Redex judgment form Name with every input before the output,
;; plus Name_all, Name_holds, Name_why, Name_by and, for one input,
;; Name_steps. Name_why gives every derivation, side premises included;
;; Name_by gives the rules those derivations end in.

(define-syntax (math-judgment stx)
  (syntax-case stx ()
    [(_ lang name (in ...) out (item ...) (label (premise ...) concl) ...)
     (let* ([J #'name]
            [arity (length (syntax->list #'(in ...)))]
            [judgment-line
             (λ (line)
               (syntax-case line ()
                 [(kind head arg ...)
                  (eq? (syntax-e #'kind) 'call)
                  #`(head #,@(map rename (syntax->list #'(arg ...))))]
                 [(_ lhs rhs)
                  (syntax-case #'lhs ()
                    [(head arg ...)
                     (capitalised? #'head)
                     #`(head #,@(map rename (syntax->list #'(arg ...))) #,(rename #'rhs))]
                    [_ (begin
                         (unless (= arity 1)
                           (raise-syntax-error 'judgment
                             (format "write ~a(…) ⟶ … here: it takes ~a inputs" (syntax-e J) arity) line))
                         #`(#,J #,(rename #'lhs) #,(rename #'rhs)))])]))]
            [language (syntax-e #'lang)]
            [line (λ (l) (or (side-premise l #'lang) (judgment-line l)))]
            [_checked
             (begin
               (for ([t (syntax->list #'(in ... out))]) (check-names! language 'judgment t))
               (for ([l (append (apply append (map syntax->list (syntax->list #'((premise ...) ...))))
                                (syntax->list #'(concl ...)))])
                 (check-line! language 'judgment l)))]
            [rules (for/list ([lab (syntax->list #'(label ...))]
                              [prems (syntax->list #'((premise ...) ...))]
                              [c (syntax->list #'(concl ...))])
                     #`[#,@(map line (syntax->list prems))
                        ---------------- #,lab
                        #,(judgment-line c)])]
            [id (λ (fmt) (datum->syntax J (string->symbol (format fmt (syntax-e J))) J))])
       (with-syntax ([(rule ...) rules]
                     [(mode ...) (append (map (λ (_) 'I) (syntax->list #'(in ...))) '(O))]
                     [(in* ...) (map rename (syntax->list #'(in ...)))]
                     [out* (rename #'out)]
                     [(arg ...) (generate-temporaries #'(in ...))]
                     [all (id "~a_all")] [holds (id "~a_holds")] [why (id "~a_why")] [by (id "~a_by")]
                     [steps (id "~a_steps")]
                     [J J])
         #`(begin
             (unless (null? '(item ...)) (hash-set! notations 'J '(item ...)))
             (begin-for-syntax
               (add_callable 'J)
               (unless (null? '(item ...))
                 (add_notation (quote-syntax J) '(item ...) #,(add1 arity))))
             (define-judgment-form lang
               #:mode (J mode ...)
               #:contract (J in* ... out*)
               rule ...)
             ;; every output for these inputs
             (define (all arg ...)
               (let ([arg (->term arg)] ...)
                 (->rhombus (remove-duplicates
                             (judgment-holds (J (unquote arg) ... any_result) any_result)))))
             (define (holds arg ... result)
               (let ([arg (->term arg)] ... [result (->term result)])
                 (and (member result (judgment-holds (J (unquote arg) ... any_result) any_result)) #t)))
             ;; Inversion: the rules a derivation of this can end in. One name
             ;; means the judgment could only have come from that rule.
             (define (by arg ... result)
               (let ([arg (->term arg)] ... [result (->term result)])
                 (->rhombus
                  (remove-duplicates
                   (for/list ([d (build-derivations (J (unquote arg) ... any_result))]
                              #:when (equal? (last (derivation-term d)) result))
                     (string->immutable-string (derivation-name d)))))))
             ;; the derivation, one rule name per line, premises indented
             (define (why arg ... result)
               (let ([arg (->term arg)] ... [result (->term result)])
                 ;; An output position takes a pattern, so ask for every
                 ;; derivation and keep the ones that end in this result.
                 (define ds (filter (λ (d) (equal? (last (derivation-term d)) result))
                                    (build-derivations (J (unquote arg) ... any_result))))
                 (define (tree d depth)
                   (string-append
                    (make-string (* 2 depth) #\space)
                    ;; a side premise has no rule name
                    (if (derivation-name d)
                        (format "~a:  ~a\n" (derivation-name d) (show-judgment (derivation-term d)))
                        (format "~a\n" (show-judgment (derivation-term d))))
                    (apply string-append
                           (for/list ([s (derivation-subs d)]) (tree s (add1 depth))))))
                 (define (terms d) (cons (derivation-term d) (map terms (derivation-subs d))))
                 (parameterize ([current-language 'lang]
                                [current-renaming (renaming-for (map terms ds))])
                   (string->immutable-string
                    (cond
                      [(null? ds) "no derivation"]
                      [(null? (cdr ds)) (tree (car ds) 0)]
                      ;; more than one way to derive it: show them all
                      [else
                       (apply string-append
                              (for/list ([d ds] [k (in-naturals 1)])
                                (format "derivation ~a of ~a\n~a" k (length ds) (tree d 1))))])))))
             #,@(if (= arity 1)
                    ;; follow the judgment from a term until it gives nothing more
                    #'((define (steps start)
                         (->rhombus
                          (let loop ([t (->term start)] [fuel 1000])
                            (define next (judgment-holds (J (unquote t) any_result) any_result))
                            (if (or (null? next) (zero? fuel))
                                (list t)
                                (cons t (loop (car next) (sub1 fuel))))))))
                    #'()))))]))

;; ---------------------------------------------------------------------------
;; (math-metafunction Lang Name substitution? (in ...) out (lhs rhs line ...) ...)
;;
;; A function on terms, defined by clauses. The clauses are a judgment,
;; Name:clauses, one rule each; the function's value is what the clauses that
;; apply agree on, and it is an error for them to disagree or for none to
;; apply. A line is one of the conditions ∈ ∉ ≠ = above. Calling it inside any term of the language,
;; Name(a, b), applies it. Also defines Name_of, to call it from Rhombus.
;; With substitution? true, the language's [x ↦ s] t is this function.

(define-syntax (math-metafunction stx)
  (syntax-case stx ()
    [(_ lang name substitution? (in ...) out (lhs rhs line ...) ...)
     (let ()
       ;; known at once, for clauses that use the function they define
       (add_callable (syntax-e #'name))
       (add_metafunction (syntax-e #'name))
       (for ([t (syntax->list #'(in ... out lhs ... rhs ...))])
         (check-names! (syntax-e #'lang) 'metafunction t))
       (for ([l (syntax->list #'(line ... ...))])
         (check-line! (syntax-e #'lang) 'metafunction l))
       (with-syntax ([(in* ...) (map rename (syntax->list #'(in ...)))]
                     [out* (rename #'out)]
                     [clauses (clauses-of #'name)]
                     [(mode ...) (append (map (λ (_) 'I) (syntax->list #'(in ...))) '(O))]
                     [(any-arg ...) (for/list ([_ (syntax->list #'(in ...))] [k (in-naturals 1)])
                                      (datum->syntax #'here (string->symbol (format "any_arg~a" k))))]
                     [(arg ...) (generate-temporaries #'(in ...))]
                     [of (datum->syntax #'name (string->symbol (format "~a_of" (syntax-e #'name))) #'name)])
         (with-syntax ([(rule ...)
                        (for/list ([l (syntax->list #'(lhs ...))]
                                   [r (syntax->list #'(rhs ...))]
                                   [ls (syntax->list #'((line ...) ...))]
                                   [k (in-naturals 1)])
                          ;; A clause whose value is another call, f(a) = g(b),
                          ;; takes a step of g's clauses: the derivation
                          ;; follows the recursion, and where g has no clause
                          ;; neither has f.
                          (define-values (value call)
                            (syntax-case r ()
                              [(g a ...)
                               (and (identifier? #'g) (is_metafunction (syntax-e #'g)))
                               (values #'any_value
                                       (list #`(#,(clauses-of #'g) #,@(map rename (syntax->list #'(a ...))) any_value)))]
                              [_ (values (rename r) '())]))
                          (syntax-case (rename l) ()
                            [(_ pattern ...)
                             #`[#,@(for/list ([c (syntax->list ls)])
                                     (or (side-premise c #'lang)
                                         (raise-syntax-error 'metafunction "expected a condition: ∈ ∉ ≠ =" c)))
                                #,@call
                                ---------------- #,(format "~a, clause ~a" (syntax-e #'name) k)
                                (clauses pattern ... #,value)]]))])
           #'(begin
               (begin-for-syntax
                 (add_callable 'name)
                 (add_metafunction 'name)
                 ;; [x ↦ s] t in this language means this function
                 (when 'substitution? (set_substitution 'lang (quote-syntax name))))
               (hash-set! clause-judgments 'clauses (cons 'name (and 'substitution? 'substitution)))
               ;; one rule for each clause
               (define-judgment-form lang
                 #:mode (clauses mode ...)
                 rule ...)
               ;; the function: whatever its clauses agree on
               (define-metafunction lang
                 name : in* ... -> out*
                 [(name any-arg ...)
                  ,(unique-result 'name
                                  (list (term any-arg) ...)
                                  (judgment-holds (clauses any-arg ... any_result) any_result)
                                  (λ (a b) (alpha-equivalent? lang a b)))])
               (define (of arg ...)
                 (let ([arg (->term arg)] ...)
                   (->rhombus (term (name (unquote arg) ...)))))))))]))
