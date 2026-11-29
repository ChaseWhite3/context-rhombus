#lang racket/base
;; Export of a language, and the judgments and unordered metafunctions
;; defined on it, as Rocq inductive definitions.
;;
;; What Redex has and what Rocq gets:
;;
;;   nonterminal with alternatives      Inductive type, a constructor each
;;   nonterminal that is one list       Definition, a list or a product
;;   nonterminal that is a variable     Definition := string
;;   nonterminal whose terms are all    a predicate on that other type:
;;     terms of another (v within t)      Inductive is_v : t -> Prop
;;   judgment                           Inductive relation, a constructor
;;                                        for each rule
;;   metafunction with unordered        Inductive relation f_rel between
;;     clauses                            arguments and result
;;   a metafunction call inside a rule  a new variable for its value, and a
;;                                        premise f_rel args value
;;   x ∈ Y, x ∉ Y, a ≠ b                In x Y, ~ In x Y, a <> b
;;   variables under one ellipsis       one list of tuples; each use is a
;;                                        map over it
;;   a premise followed by `...`        Forall over that list
;;   a call under an ellipsis           a part of each tuple for its value
;;   an ellipsis under an ellipsis      a list inside each tuple
;;
;; A rule that uses something outside this (a Rhombus side condition, an
;; ellipsis this does not understand) is left out, with a comment saying
;; why.
;;
;; Binding. Names are strings, and a term is the term as written: nothing
;; is renamed. What Redex does by renaming a bound name apart whenever it
;; opens a binder is said instead as a relation. For a type with a binding
;; form, `λ x: T. t ~refers_to x`, there are
;;
;;   T_swap a b t     t with the names a and b exchanged everywhere
;;   T_names t        every name in t, bound or free
;;   T_aeq t u        t and u differ only in their bound names: under a
;;                    binder, the two bodies agree once each bound name is
;;                    exchanged for one name that occurs in neither
;;
;; and every judgment and metafunction with a position of that type has one
;; more rule, `name_alpha`: it holds of a term when it holds of a term that
;; differs only in bound names.
;;
;; A type can have several binding forms, and a constructor that does not
;; bind can hold a list of terms, or of tuples with a term among their
;; parts (a record's labelled fields); such a type also gets induction
;; principles that reach the elements of its lists.
;;
;; With them come lemmas, proved: a name outside any given list exists,
;; exchanging names is its own inverse and distributes over itself, and
;; T_aeq is reflexive, symmetric and transitive. See "rocq-lemmas.rkt".
(require racket/list racket/string racket/match "rocq-lemmas.rkt")
(provide register-grammar! register-rules! exported-grammar exported-rules rocq-export)

;; language value -> (list name parent-or-#f productions)
;;   production = (nonterminal ... ::= pattern ...)
(define grammars (make-weak-hasheq))
;; language value -> (listof (list name kind modes contract rules)), oldest first
;;   kind = 'judgment, or the name of the metafunction whose clauses these are
(define rule-sets (make-weak-hasheq))

(define (register-grammar! lang name parent prods [binding-forms '()])
  (hash-set! grammars lang (list name parent prods binding-forms)))

(define (register-rules! lang name kind modes contract rules)
  (hash-set! rule-sets lang
             (append (filter (lambda (r) (not (eq? (car r) name))) (hash-ref rule-sets lang '()))
                     (list (list name kind modes contract rules)))))

(define (exported-grammar lang) (hash-ref grammars lang #f))
(define (exported-rules lang) (hash-ref rule-sets lang '()))

;; ---------------------------------------------------------------------------

(struct unsupported (why))
(define (give-up fmt . args) (raise (unsupported (apply format fmt args))))

(define builtins
  (hash 'variable-not-otherwise-mentioned "string" 'variable "string" 'string "string"
        'natural "nat" 'number "nat" 'integer "nat" 'boolean "bool"))

(define symbol-names
  (hash "→" "arrow" "->" "arrow" "×" "prod" "*" "times" "+" "plus" "-" "minus" "=" "eq"
        "λ" "lam" "∀" "all" "∃" "ex" "↦" "mapsto" "⇒" "implies" "∧" "and" "∨" "or"
        "¬" "not" "<" "lt" "≤" "le" "," "comma" "." "dot" ":" "colon" "⊢" "entails"))

;; a Rocq identifier for a name, or #f
(define (ident s)
  (define str (if (symbol? s) (symbol->string s) s))
  (cond
    [(hash-ref symbol-names str #f)]
    [else
     (define chars
       (for/list ([c (in-string (string-replace str "′" "'"))])
         (cond [(or (char-alphabetic? c) (char-numeric? c) (memv c '(#\_ #\'))) c]
               [(memv c '(#\- #\space #\:)) #\_]
               [else #f])))
     (define kept (list->string (filter values chars)))
     (cond [(string=? kept "") #f]
           [(or (char-alphabetic? (string-ref kept 0)) (char=? (string-ref kept 0) #\_)) kept]
           [else (string-append "_" kept)])]))

(define (dashes? x)
  (and (symbol? x)
       (let ([s (symbol->string x)])
         (and (>= (string-length s) 3)
              (for/and ([c (in-string s)]) (memv c '(#\- #\─)))))))

(define (ellipsis? x) (eq? x '...))

(define (rocq-export lang)
  (define g (exported-grammar lang))
  (unless g (error 'rocq "not a language defined with `language`"))
  (define lang-name (symbol->string (car g)))

  ;; ---- the grammar, with a parent's productions under its own ----
  (define productions
    (let loop ([l lang])
      (define e (exported-grammar l))
      (define own
        (for*/list ([p (in-list (caddr e))]
                    [names (in-value (takef p (lambda (x) (not (eq? x '::=)))))]
                    [n (in-list names)])
          (cons n (cdr (memq '::= p)))))
      (define inherited (if (cadr e) (loop (cadr e)) '()))
      (append (filter (lambda (p) (not (assq (car p) own))) inherited) own)))
  (define nts (map car productions))
  (define (nt? x) (and (symbol? x) (memq x nts) #t))
  (define (prods-of n) (cdr (assq n productions)))

  (define (literal? x) (and (symbol? x) (not (nt? x)) (not (ellipsis? x)) (not (hash-ref builtins x #f))))
  (define (has-literal? p)
    (cond [(pair? p) (ormap has-literal? p)] [else (literal? p)]))

  ;; atom, alias or inductive
  (define (kind n)
    (match (prods-of n)
      [(list (? symbol? b)) #:when (hash-ref builtins b #f) 'atom]
      [(list (? list? p)) #:when (not (has-literal? p)) 'alias]
      [_ 'inductive]))

  ;; ---- nonterminals whose terms are all terms of another ----
  (define (rename p from to)
    (cond [(pair? p) (map (lambda (x) (rename x from to)) p)]
          [(memq p from) to]
          [else p]))
  (define refines (make-hasheq)) ; nonterminal -> the one it is within
  (for ([m (in-list nts)] #:when (and (eq? (kind m) 'inductive) (not (hash-ref refines m #f))))
    (define candidates
      (filter (lambda (n) (and (not (eq? n m)) (eq? (kind n) 'inductive)
                               (not (hash-ref refines n #f))
                               (not (for/or ([(k v) (in-hash refines)]) (eq? v n)))))
              nts))
    ;; grown from nothing: a nonterminal joins when each of its productions
    ;; is one of m's, reading itself and those already in as m
    (let loop ([in '()])
      (define more
        (for/first ([n (in-list candidates)]
                    #:unless (memq n in)
                    #:when (for/and ([p (in-list (prods-of n))])
                             (or (and (symbol? p) (memq p in) #t)
                                 (and (member (rename p (cons n in) m) (prods-of m)) #t))))
          n))
      (if more
          (loop (cons more in))
          (for ([n (in-list in)]) (hash-set! refines n m)))))
  (define (main-of n) (hash-ref refines n n))

  ;; ---- names ----
  (define used (make-hash))
  (define (fresh-name base)
    (let loop ([name base] [k 2])
      (cond [(hash-ref used name #f) (loop (format "~a_~a" base k) (add1 k))]
            [else (hash-set! used name #t) name])))
  (define type-names
    (for/hasheq ([n (in-list nts)] #:unless (hash-ref refines n #f))
      (values n (fresh-name (format "~a_~a" lang-name (or (ident n) "nt"))))))
  (define (type-name n) (hash-ref type-names (main-of n)))
  (define pred-names
    (for/hasheq ([n (in-list nts)] #:when (hash-ref refines n #f))
      (values n (fresh-name (format "is_~a" (or (ident n) "nt"))))))

  ;; ---- types ----
  ;; type = (nt N) | (list type) | (shape S) | (atom "string")
  (define (shape-args s)
    (let loop ([s s])
      (match s
        ['() '()]
        [(list* sub (? ellipsis?) rest)
         (cons `(list ,(if (pair? sub) `(shape ,sub) (leaf-type sub))) (loop rest))]
        [(cons (? pair? sub) rest) (append (shape-args sub) (loop rest))]
        [(cons '() rest) (loop rest)]
        [(cons x rest) (if (literal? x) (loop rest) (cons (leaf-type x) (loop rest)))])))
  (define (leaf-type x)
    (cond [(nt? x) `(nt ,x)]
          [(hash-ref builtins x #f) => (lambda (t) `(atom ,t))]
          [else (give-up "~a in a grammar is not something this can export" x)]))
  (define (type->string t [parens? #f])
    (define (wrap s) (if parens? (format "(~a)" s) s))
    (match t
      [`(nt ,n) (type-name n)]
      [`(atom ,s) s]
      [`(raw ,s) (wrap s)]
      [`(list ,e) (wrap (format "list ~a" (type->string e #t)))]
      [`(shape ,s)
       (match (shape-args s)
         ['() "unit"]
         [(list one) (type->string one parens?)]
         [args (wrap (string-join (map (lambda (a) (type->string a #t)) args) " * "))])]))
  ;; what a nonterminal's type is underneath, when it is not an inductive
  (define (unfold t)
    (match t
      [`(nt ,n)
       (case (kind (main-of n))
         [(alias) (unfold `(shape ,(car (prods-of n))))]
         [(atom) `(atom ,(hash-ref builtins (car (prods-of n))))]
         [else t])]
      [`(shape ,s) (match (shape-args s) [(list one) (unfold one)] [_ t])]
      [_ t]))

  ;; ---- constructors ----
  (define (first-literal p)
    (cond [(pair? p) (ormap first-literal p)]
          [(literal? p) (ident p)]
          [else #f]))
  (define constructors (make-hash)) ; (cons nonterminal production) -> name
  (define (constructor-for n p k)
    (define prefix (or (ident n) "c"))
    (define tail
      (cond [(first-literal p)]
            [(symbol? p) (or (ident p) (format "~a" k))]
            [(and (= (length p) 2) (andmap nt? p)) "app"]
            [else (format "~a" k)]))
    (fresh-name (format "~a_~a" prefix tail)))
  (for* ([n (in-list nts)] #:when (and (eq? (kind n) 'inductive) (not (hash-ref refines n #f)))
         [(p k) (in-indexed (prods-of n))])
    (hash-set! constructors (cons n p) (constructor-for n p (add1 k))))

  ;; ---- judgments and metafunctions ----
  (define sets (exported-rules lang))
  (define relation-names
    (for/hasheq ([s (in-list sets)])
      (match-define (list name kind _ _ _) s)
      (values name
              (fresh-name (if (eq? kind 'judgment)
                              (or (ident name) "judgment")
                              (format "~a_rel" (or (ident kind) "f")))))))

  ;; the nonterminal a variable is named for, 'any, or #f for a literal
  (define (var-prefix s)
    (define str (symbol->string s))
    (define base (string->symbol (car (string-split str "_" #:trim? #f))))
    (cond [(nt? s) s]
          [(and (nt? base) (regexp-match? #rx"_" str)) base]
          [(memq base '(any)) 'any]
          [else #f]))
  (define (var-name s) (ident s))

  (define (position-type p)
    (cond [(nt? p) `(nt ,p)]
          [(and (symbol? p) (var-prefix p) (not (eq? (var-prefix p) 'any))) `(nt ,(var-prefix p))]
          [(pair? p) `(shape ,p)]
          [else (give-up "the contract position ~a is not a nonterminal" p)]))
  (define (contract-types s)
    (match-define (list name kind _ contract _) s)
    (unless contract
      (give-up "~a has no ~~contract, so the types of its positions are not known"
               (if (eq? kind 'judgment) name kind)))
    (map position-type (filter (lambda (x) (not (eq? x '->))) contract)))
  ;; metafunction name -> (list relation-name argument-types result-type), the
  ;; types #f when it has no contract
  (define functions
    (for/hasheq ([s (in-list sets)] #:unless (eq? (cadr s) 'judgment))
      (define types (with-handlers ([unsupported? (lambda (e) #f)]) (contract-types s)))
      (values (cadr s) (list (hash-ref relation-names (car s))
                             (and types (drop-right types 1))
                             (and types (last types))))))

  ;; ---- one rule ----
  ;; `goal` is given the translator and returns the conclusion; `patterns`
  ;; are everything the rule mentions. Returns the constructor's type, as
  ;; lines.
  (define (translate-rule patterns premises goal)
    (define vars '())                 ; (name . type-string), newest first
    (define conditions '())           ; premises this translation adds, newest first
    ;; Variables under `...`. Those that stand under the same ellipsis
    ;; anywhere in the rule are one group, and a group is one list, of
    ;; tuples with a part for each of its members. A member is a variable,
    ;; the value of a metafunction call made once for each element, or,
    ;; for variables under a second ellipsis, a group in turn: a list
    ;; inside each element.
    (define member-of (make-hasheq))  ; variable or call's value -> (cons group index)
    (define call-values (make-hash))  ; a call under an ellipsis -> the name for its value
    (define value-types (make-hasheq)); that name -> its type
    (define stated (make-hash))       ; calls whose premise has been added
    (define scope '())                ; the groups whose elements are in scope, innermost first
    (define counter 0)
    (define (declare! name type)
      (define str (type->string type))
      (define old (assoc name vars))
      (cond [(not old) (set! vars (cons (cons name str) vars))]
            [(equal? (cdr old) str) (void)]
            [else (give-up "~a is used at two types, ~a and ~a" name (cdr old) str)]))
    (define declare-variable! declare!)
    (define (new-var type)
      (set! counter (add1 counter))
      (define name (format "r~a" counter))
      (declare! name type)
      name)

    (struct group ([members #:mutable] parent depth [var #:mutable]))
    (define (vars-in p)
      (remove-duplicates
       (let loop ([p p])
         (cond [(pair? p) (append-map loop p)]
               [(and (symbol? p) (not (ellipsis? p)) (var-prefix p)) (list p)]
               [else '()]))))
    (define (call? p) (and (pair? p) (symbol? (car p)) (hash-ref functions (car p) #f) #t))
    ;; the name of a group's element where it is in scope
    (define (element-name g) (if (= (group-depth g) 1) "e" (format "e~a" (sub1 (group-depth g)))))
    ;; part i of n of an element: a tuple (a, b, c) is ((a, b), c)
    (define (part-of e i n)
      (cond [(= n 1) e]
            [(= i (sub1 n)) (format "(snd ~a)" e)]
            [else (part-of (format "(fst ~a)" e) i (sub1 n))]))
    (define (member-term m)
      (match-define (cons g i) (hash-ref member-of m))
      (part-of (element-name g) i (length (group-members g))))
    ;; the list a group is: a variable, or a part of its parent's element
    (define (group-list g)
      (if (group-parent g) (member-term g) (group-var g)))
    ;; `body`, about one element of g, said of every element
    (define (for-all g body)
      (define e (element-name g))
      (define said
        (match (regexp-match #rx"^([A-Za-z_][A-Za-z0-9_']*) (.*)$" body)
          [(list _ pred (== e)) (format "Forall ~a ~a" pred (group-list g))]
          [_ (format "Forall (fun ~a => ~a) ~a" e body (group-list g))]))
      (if (group-parent g) (for-all (group-parent g) said) said))
    (define (member-type m)
      (cond [(group? m) `(raw ,(format "list ~a" (element-type m #t)))]
            [(hash-ref value-types m #f)]
            [else `(nt ,(main-of (var-prefix m)))]))
    (define (element-type g [parens? #f])
      (define parts (map (lambda (m) (type->string (member-type m) #t)) (group-members g)))
      (cond [(= (length parts) 1) (car parts)]
            [parens? (format "(~a)" (string-join parts " * "))]
            [else (string-join parts " * ")]))

    (define (find-groups! everything)
      ;; how deep under ellipses each variable stands at its shallowest, and
      ;; what stands under each ellipsis
      (define depth-of (make-hasheq))
      (define under '()) ; (cons depth variables), outermost first
      (let walk ([p everything] [depth 0])
        (cond
          [(pair? p)
           (let loop ([p p])
             (match p
               [(cons x (and rest (cons (? ellipsis?) _)))
                (define-values (dots after) (splitf-at rest ellipsis?))
                (define inner (+ depth (length dots)))
                (when (> inner 2) (give-up "more than two ellipses deep"))
                (for ([d (in-range (add1 depth) (add1 inner))])
                  (set! under (cons (cons d (vars-in x)) under)))
                (walk x inner)
                (loop after)]
               [(cons x rest) (walk x depth) (loop rest)]
               [_ (void)]))]
          [(and (symbol? p) (not (ellipsis? p)) (var-prefix p))
           (hash-update! depth-of p (lambda (d) (min d depth)) depth)]
          [else (void)]))
      (define (depth v) (hash-ref depth-of v))
      ;; variables that stand under one ellipsis together are one group
      (define (grouped level)
        (for/fold ([groups '()])
                  ([o (in-list (reverse under))] #:when (= (car o) level))
          (define ms (filter (lambda (v) (>= (depth v) level)) (cdr o)))
          (when (null? ms)
            (give-up "an ellipsis that repeats no variable of its own"))
          (define-values (touching apart)
            (partition (lambda (g) (ormap (lambda (v) (memq v g)) ms)) groups))
          (append apart (list (remove-duplicates (append (apply append touching) ms))))))
      (define tops (grouped 1))
      (define inners (grouped 2))
      (define groups
        (for/list ([vs (in-list tops)])
          (define g (group (filter (lambda (v) (= (depth v) 1)) vs) #f 1 #f))
          (set-group-members!
           g
           (append (group-members g)
                   (for/list ([ws (in-list inners)] #:when (memq (car ws) vs))
                     (group (filter (lambda (v) (= (depth v) 2)) ws) g 2 #f))))
          g))
      (define (index! g)
        (for ([m (in-list (group-members g))] [i (in-naturals)])
          (hash-set! member-of m (cons g i))
          (when (group? m) (index! m))))
      (for-each index! groups)
      ;; a call under an ellipsis has a value for each element: of the
      ;; deepest group one of its arguments belongs to
      (let walk ([p everything])
        (when (pair? p)
          (for-each walk p)
          (when (and (call? p) (not (hash-ref call-values p #f)))
            (define among
              (filter values
                      (for/list ([a (in-list (cdr p))])
                        (define inside
                          (append (vars-in a)
                                  (let loop ([a a])
                                    (cond [(hash-ref call-values a #f) => list]
                                          [(pair? a) (append-map loop a)]
                                          [else '()]))))
                        (for/fold ([best #f]) ([v (in-list inside)])
                          (define g (and (hash-ref member-of v #f) (car (hash-ref member-of v))))
                          (if (and g (or (not best) (> (group-depth g) (group-depth best)))) g best)))))
            (unless (null? among)
              (define g (argmax group-depth among))
              (define f (hash-ref functions (car p)))
              (unless (caddr f)
                (give-up "~a has no ~~contract, so the type of its value is not known" (car p)))
              (define name (string->uninterned-symbol (format "~a" (car p))))
              (hash-set! call-values p name)
              (hash-set! value-types name (caddr f))
              (set-group-members! g (append (group-members g) (list name)))
              (index! g)))))
      (for ([g (in-list groups)])
        (for ([v (in-list (vars-in (let names ([g g])
                                     (for/list ([m (in-list (group-members g))])
                                       (if (group? m) (names m) m)))))])
          (when (eq? (var-prefix v) 'any)
            (give-up "~a ... has no type to go by" v)))
        (define (names-of g)
          (apply string-append
                 (for/list ([m (in-list (group-members g))])
                   (cond [(group? m) (names-of m)]
                         [(hash-ref value-types m #f) ""]
                         [else (var-name m)]))))
        (set-group-var! g (string-append (names-of g) "s"))
        (declare! (group-var g) `(raw ,(format "list ~a" (element-type g #t))))
        ;; each v is a value: said of the whole list
        (let conditions-of ([g g])
          (for ([m (in-list (group-members g))])
            (cond
              [(group? m) (conditions-of m)]
              [(hash-ref value-types m #f) (void)]
              [(hash-ref refines (var-prefix m) #f)
               (set! conditions
                     (cons (for-all g (format "~a ~a" (hash-ref pred-names (var-prefix m))
                                              (member-term m)))
                           conditions))]
              [else (void)])))))
    ;; `body`, a term about one element of g, for every element
    (define (over g body)
      (define n (length (group-members g)))
      (define e (element-name g))
      (define whole (tuple (for/list ([i (in-range n)]) (part-of e i n))))
      (cond [(equal? body whole) (group-list g)]
            [(equal? body (format "(fst ~a)" e)) (format "(map fst ~a)" (group-list g))]
            [(equal? body (format "(snd ~a)" e)) (format "(map snd ~a)" (group-list g))]
            [else (format "(map (fun ~a => ~a) ~a)" e body (group-list g))]))
    ;; run `thunk` with an element of the group that `x` repeats in scope
    (define (with-element x thunk)
      (define level (add1 (length scope)))
      (define g
        (or (for/or ([v (in-list (vars-in x))])
              (define m (hash-ref member-of v #f))
              (and m
                   (let climb ([g (car m)])
                     (cond [(not g) #f]
                           [(= (group-depth g) level) g]
                           [else (climb (group-parent g))]))))
            (give-up "~a ... repeats no variable" x)))
      (unless (or (not (group-parent g)) (memq (group-parent g) scope))
        (give-up "~a ... is used outside the ellipsis it belongs under" x))
      (define saved scope)
      (dynamic-wind
       (lambda () (set! scope (cons g scope)))
       (lambda () (values g (thunk)))
       (lambda () (set! scope saved))))

    ;; a pattern as a Rocq term of the given type
    (define (tr p type)
      (cond
        [(symbol? p) (tr-symbol p type)]
        [(and (pair? p) (symbol? (car p)) (hash-ref functions (car p) #f))
         => (lambda (f) (tr-call p f))]
        [(list? p)
         (match (unfold type)
           [`(nt ,n) (tr-production p n)]
           [`(list ,e) (tr-list p e)]
           [`(shape ,s) (tuple (tr-shape s p))]
           [t (give-up "~a where a ~a is expected" p (type->string t))])]
        [else (give-up "~a is not something this can export" p)]))

    (define (tuple args)
      (match args
        [(list one) one]
        [_ (format "(~a)" (string-join args ", "))]))

    (define (tr-symbol p type)
      (define prefix (var-prefix p))
      (cond
        [(not prefix)
         (match (unfold type)
           [`(nt ,n)
            (define c (hash-ref constructors (cons (main-of n) p) #f))
            (unless c (give-up "~a is not a ~a" p (type-name n)))
            c]
           [t (give-up "~a where a ~a is expected" p (type->string t))])]
        [(eq? prefix 'any) (declare! (var-name p) type) (var-name p)]
        [else
         ;; a variable under an ellipsis is a part of the element in scope
         (define member (hash-ref member-of p #f))
         (when (and member (not (memq (car member) scope)))
           (give-up "~a is used both under an ellipsis and on its own" p))
         (define name (if member (member-term p) (var-name p)))
         (define (declare! n t) (unless member (declare-variable! n t)))
         (define own `(nt ,prefix))
         (define wanted (match type [`(nt ,n) n] [_ #f]))
         (cond
           ;; a v where a t is expected: a t, with the condition that it is a v
           [(hash-ref refines prefix #f)
            (declare! name own)
            (define c (format "~a ~a" (hash-ref pred-names prefix) name))
            (unless (or member (memf (lambda (x) (equal? x c)) conditions))
              (set! conditions (cons c conditions)))
            (cond [(or (not wanted) (eq? (main-of wanted) (main-of prefix))) name]
                  [else (inject name (main-of prefix) wanted)])]
           [(or (not wanted) (eq? (main-of wanted) prefix)
                (equal? (type->string (unfold type)) (type->string (unfold own))))
            (declare! name own)
            name]
           [else (declare! name own) (inject name prefix wanted)])]))

    ;; an x where a t is expected, when `x` is one of t's productions
    (define (inject name from to)
      (define c (hash-ref constructors (cons (main-of to) from) #f))
      (unless c (give-up "~a is a ~a where a ~a is expected" name (type-name from) (type-name to)))
      (format "(~a ~a)" c name))

    (define (tr-call p f)
      (match-define (list rel arg-types result-type) f)
      (unless arg-types (give-up "~a has no ~~contract, so the type of its value is not known" (car p)))
      (unless (= (length (cdr p)) (length arg-types))
        (give-up "~a is given ~a arguments" (car p) (length (cdr p))))
      (define args (map tr (cdr p) arg-types))
      (define per-element (hash-ref call-values p #f))
      (cond
        [per-element
         ;; a value for each element: a part of the element, and the
         ;; premise said of every element
         (define g (car (hash-ref member-of per-element)))
         (unless (memq g scope) (give-up "a call of ~a outside its ellipsis" (car p)))
         (define r (member-term per-element))
         (unless (hash-ref stated p #f)
           (hash-set! stated p #t)
           (set! conditions
                 (cons (for-all g (string-join (append (list rel) args (list r)) " ")) conditions)))
         r]
        [else (tr-call-once rel args result-type)]))
    (define (tr-call-once rel args result-type)
      (define r (new-var result-type))
      (set! conditions (cons (string-join (append (list rel) args (list r)) " ") conditions))
      r)

    (define (tr-production p n)
      (define m (main-of n))
      (or (for/or ([prod (in-list (prods-of m))] #:when (pair? prod))
            (define saved (list vars conditions counter))
            (with-handlers ([unsupported?
                             (lambda (e)
                               (set! vars (car saved))
                               (set! conditions (cadr saved))
                               (set! counter (caddr saved))
                               #f)])
              (define args (tr-shape prod p))
              (define c (hash-ref constructors (cons m prod)))
              (if (null? args) c (format "(~a ~a)" c (string-join args " ")))))
          (give-up "~a is not written as any production of ~a" p m)))

    ;; the pattern against a production's shape: the constructor's arguments
    (define (tr-shape shape p)
      (unless (list? p) (give-up "~a where a list is expected" p))
      (let loop ([shape shape] [p p])
        (match shape
          ['() (unless (null? p) (give-up "too many parts")) '()]
          [(list* sub (? ellipsis?) rest)
           (define after (length (filter (lambda (x) (not (ellipsis? x))) rest)))
           (define items (filter (lambda (x) (not (ellipsis? x))) p))
           (define n-here (- (length items) after))
           (when (< n-here 0) (give-up "too few parts"))
           ;; split p, keeping each item's ellipsis with it
           (define-values (here there)
             (let split ([p p] [k n-here] [acc '()])
               (cond [(and (zero? k) (not (and (pair? p) (ellipsis? (car p)))))
                      (values (reverse acc) p)]
                     [(ellipsis? (car p)) (split (cdr p) k (cons (car p) acc))]
                     [else (split (cdr p) (sub1 k) (cons (car p) acc))])))
           (cons (tr-list here (if (pair? sub) `(shape ,sub) (leaf-type sub)))
                 (loop rest there))]
          [(cons s rest)
           (when (null? p) (give-up "too few parts"))
           (when (and (pair? (cdr p)) (ellipsis? (cadr p)))
             (give-up "an ellipsis where the grammar has none"))
           (cond
             [(or (pair? s) (null? s))
              (append (tr-shape s (car p)) (loop rest (cdr p)))]
             [(literal? s)
              (unless (eq? s (car p)) (give-up "~a where ~a is expected" (car p) s))
              (loop rest (cdr p))]
             [else (cons (tr (car p) (leaf-type s)) (loop rest (cdr p)))])])))

    ;; a sequence with ellipses, as a list of the element type
    (define (tr-list p elem)
      (define segments ; (cons 'one term) or (cons 'many list-expression)
        (let loop ([p p])
          (match p
            ['() '()]
            ;; `x ... ...`: the lists for each element, end to end
            [(list* x (? ellipsis?) (? ellipsis?) rest)
             (define-values (g inner) (with-element x (lambda () (tr-repeated x elem))))
             (define e (element-name g))
             (cons (cons 'many
                         (if (equal? inner e)
                             (format "(concat ~a)" (group-list g))
                             (format "(flat_map (fun ~a => ~a) ~a)" e inner (group-list g))))
                   (loop rest))]
            [(list* x (? ellipsis?) rest) (cons (cons 'many (tr-repeated x elem)) (loop rest))]
            [(cons x rest) (cons (cons 'one (tr x elem)) (loop rest))])))
      (let build ([segs segments])
        (match segs
          ['() "[]"]
          [(list (cons 'many l)) l]
          [(cons (cons 'one x) rest)
           (if (andmap (lambda (s) (eq? (car s) 'one)) segs)
               (format "[~a]" (string-join (map cdr segs) "; "))
               (format "(~a :: ~a)" x (build rest)))]
          [(cons (cons 'many l) rest) (format "(~a ++ ~a)" l (build rest))])))

    (define (tr-repeated x elem)
      (define-values (g body) (with-element x (lambda () (tr x elem))))
      (over g body))

    (define (infer p)
      (cond [(and (symbol? p) (var-prefix p) (not (eq? (var-prefix p) 'any))) `(nt ,(var-prefix p))]
            [(and (pair? p) (symbol? (car p)) (hash-ref functions (car p) #f)) => caddr]
            [else #f]))
    (define (list-and-element l)
      (define lt (or (infer l) (give-up "the type of ~a is not known" l)))
      (define elem (match (unfold lt) [`(list ,e) e] [_ (give-up "~a is not a list" l)]))
      (values (tr l lt) elem))

    (define (tr-premise p)
      (match p
        [(list 'side:∈ l x)
         (define-values (l* elem) (list-and-element l))
         (format "In ~a ~a" (tr x elem) l*)]
        [(list 'side:∉ l x)
         (define-values (l* elem) (list-and-element l))
         (format "~~ In ~a ~a" (tr x elem) l*)]
        [(list 'side:≠ a b)
         (define t (or (infer a) (infer b) (give-up "the type of ~a is not known" a)))
         (format "~a <> ~a" (tr a t) (tr b t))]
        [(list 'side:= _ a b)
         (define t (or (infer a) (infer b) (give-up "the type of ~a is not known" a)))
         (format "~a = ~a" (tr a t) (tr b t))]
        [(cons (? symbol? name) args)
         #:when (assq name sets)
         (define types (contract-types (assq name sets)))
         (unless (= (length args) (length types)) (give-up "~a is given ~a terms" name (length args)))
         (string-join (cons (hash-ref relation-names name) (map tr args types)) " ")]
        [(cons (? symbol? name) _)
         (give-up "a premise on ~a, which is not a judgment of this language" name)]
        [_ (give-up "the premise ~a is not something this can export" p)]))

    (find-groups! patterns)
    (define conclusion (goal tr tr-premise))
    ;; a premise followed by `...` holds of every element
    (define hyps
      (let loop ([ps premises])
        (match ps
          ['() '()]
          [(list* p (? ellipsis?) rest)
           (define-values (g body) (with-element p (lambda () (tr-premise p))))
           (cons (for-all g body) (loop rest))]
          [(cons p rest) (cons (tr-premise p) (loop rest))])))
    (define binders
      (let group ([vs (reverse vars)])
        (cond [(null? vs) '()]
              [else
               (define type (cdar vs))
               (define-values (same rest) (splitf-at vs (lambda (v) (equal? (cdr v) type))))
               (cons (format "(~a : ~a)" (string-join (map car same) " ") type) (group rest))])))
    (append (if (null? binders) '() (list (format "forall ~a," (string-join binders " "))))
            (map (lambda (h) (format "~a ->" h)) (append (reverse conditions) hyps))
            (list conclusion)))

  ;; ---- output ----
  (define out (open-output-string))
  (define (emit fmt . args) (apply fprintf out fmt args) (newline out))
  (define skipped 0)

  (emit "(* The language ~a, exported from Redex by rhombus-redex. *)" lang-name)
  (emit "From Stdlib Require Import ~a."
        (if (let any? ([l lang])
              (define e (exported-grammar l))
              (or (pair? (cadddr e)) (and (cadr e) (any? (cadr e)))))
            "String Ascii List PeanoNat Lia RelationClasses"
            "String List"))
  (emit "Import ListNotations.")
  (emit "")

  ;; types, each after what it mentions; a cycle becomes one mutual block
  (define mains (filter (lambda (n) (not (hash-ref refines n #f))) nts))
  (define (mentions n)
    (remove-duplicates
     (let loop ([p (prods-of n)])
       (cond [(pair? p) (append-map loop p)]
             [(nt? p) (list (main-of p))]
             [else '()]))))
  (define (reaches a b [seen '()])
    (for/or ([m (in-list (mentions a))])
      (or (eq? m b) (and (not (memq m seen)) (reaches m b (cons m seen))))))
  (define groups
    (let loop ([todo mains] [done '()])
      (cond
        [(null? todo) '()]
        [else
         (define ready
           (or (for/first ([n (in-list todo)]
                           #:when (for/and ([m (in-list (mentions n))])
                                    (or (memq m done) (eq? m n) (and (reaches m n) (reaches n m)))))
                 n)
               (car todo)))
         (define group
           (filter (lambda (n) (or (eq? n ready) (and (reaches n ready) (reaches ready n)))) todo))
         (cons group (loop (remq* group todo) (append group done)))])))
  (define (emit-inductive n keyword)
    (emit "~a ~a : Type :=" keyword (type-name n))
    (for ([p (in-list (prods-of n))])
      (define args (if (pair? p) (shape-args p) (if (literal? p) '() (list (leaf-type p)))))
      (emit "  | ~a : ~a" (hash-ref constructors (cons n p))
            (string-join (append (map (lambda (a) (type->string a #t)) args) (list (type-name n)))
                         " -> "))))
  (define (emit-definition n)
    (emit "Definition ~a : Type := ~a." (type-name n)
          (case (kind n)
            [(atom) (hash-ref builtins (car (prods-of n)))]
            [else (type->string `(shape ,(car (prods-of n))))])))
  (for ([group (in-list groups)])
    (define inductives (filter (lambda (n) (eq? (kind n) 'inductive)) group))
    (define others (filter (lambda (n) (not (eq? (kind n) 'inductive))) group))
    (cond
      [(and (pair? inductives) (pair? others))
       (emit "(* ~a: not exported, a list or product that is defined in terms of itself *)"
             (string-join (map symbol->string group) ", "))
       (set! skipped (add1 skipped))]
      [(pair? inductives)
       (for ([n (in-list inductives)] [k (in-naturals)])
         (emit-inductive n (if (zero? k) "Inductive" "with")))
       (emit ".")]
      [else (for-each emit-definition others)])
    (emit ""))

  ;; ---- binding ----
  ;; type with a binding form -> the name of its alpha-equivalence
  (define aeq-names (make-hasheq))
  (define (mentions-type? t x)
    (match t
      [`(nt ,n) (or (eq? (main-of n) x) (and (reaches (main-of n) x) #t))]
      [`(list ,e) (mentions-type? e x)]
      [`(shape ,s) (ormap (lambda (a) (mentions-type? a x)) (shape-args s))]
      [_ #f]))
  ;; the leaves of a shape that are constructor arguments, in order
  (define (shape-leaves s)
    (let loop ([s s])
      (match s
        ['() '()]
        [(list* sub (? ellipsis?) rest) (cons sub (loop rest))]
        [(cons (? pair? sub) rest) (append (shape-leaves sub) (loop rest))]
        [(cons '() rest) (loop rest)]
        [(cons x rest) (if (literal? x) (loop rest) (cons x (loop rest)))])))
  (define (strip form)
    (let loop ([f form])
      (match f
        ['() '()]
        [(list* '#:refers-to _ rest) (loop rest)]
        [(cons (? pair? x) rest) (cons (strip x) (loop rest))]
        [(cons x rest) (cons x (loop rest))])))
  (define binding-forms
    (let loop ([l lang])
      (define e (exported-grammar l))
      (append (if (cadr e) (loop (cadr e)) '()) (cadddr e))))
  ;; a name in a binding form may carry a subscript the production lacks
  (define (plain form)
    (let loop ([f form])
      (cond [(pair? f) (map loop f)]
            [(and (symbol? f) (var-prefix f) (not (eq? (var-prefix f) 'any))) (var-prefix f)]
            [else f])))
  ;; -> (list type production binder-index scope-start scope-length atom)
  (define (read-binding form)
    (define shape (plain (strip form)))
    (define m
      (or (for/first ([n (in-list mains)]
                      #:when (and (eq? (kind n) 'inductive) (member shape (prods-of n))))
            n)
          (give-up "it is not written as a production")))
    ;; the name that binds, and how many arguments come before the part it binds in
    ;; the parts as written, subscripts and all
    (define (parts-of f)
      (let loop ([f f])
        (cond [(pair? f) (append-map loop f)]
              [(and (symbol? f) (var-prefix f)) (list f)]
              [else '()])))
    (define-values (binder scope-start scope-length)
      (let loop ([f form] [before 0])
        (match f
          [(list* part '#:refers-to (? symbol? x) _)
           (values x before (length (parts-of (strip (list part)))))]
          [(list* _ '#:refers-to _) (give-up "its ~~refers_to is more than one name")]
          [(cons part rest) (loop rest (+ before (length (parts-of (strip (list part))))))]
          ['() (give-up "it has no ~~refers_to")])))
    (define written (parts-of (strip form)))
    (define binder-at
      (or (index-of written binder)
          (give-up "~a is not one of its parts" binder)))
    (define atom (list-ref (shape-leaves shape) binder-at))
    (unless (and (nt? atom) (eq? (kind atom) 'atom))
      (give-up "~a is not a variable" binder))
    (list m shape binder-at scope-start scope-length atom))

  ;; what is known about names of one kind: the exchange of two names, and
  ;; the lemma that a fresh one exists. Stated once however many types use it.
  (define atoms (make-hasheq)) ; atom nonterminal -> (list swap-x fresh)
  (define (names-of-kind atom)
    (or (hash-ref atoms atom #f)
        (let ()
          (define X (type-name atom))
          (define eqb
            (match (hash-ref builtins (car (prods-of atom)))
              ["string" "String.eqb"] ["nat" "Nat.eqb"]
              [other (give-up "names of type ~a cannot be compared" other)]))
          (define swap-x (fresh-name (format "~a_swap" X)))
          (define fresh (fresh-name (format "~a_fresh" X)))
          (emit "(* Names: ~a. *)" atom)
          (emit "Definition ~a (a b c : ~a) : ~a :=" swap-x X X)
          (emit "  if ~a c a then b else if ~a c b then a else c." eqb eqb)
          (emit "")
          (display (fill-in (string-append (if (equal? eqb "String.eqb")
                                               lemmas-fresh-string
                                               lemmas-fresh-nat)
                                           lemmas-names)
                            (list (cons "«SX»" swap-x) (cons "«FRESH»" fresh)
                                  (cons "«PAD»" (fresh-name (format "~a_pad" X)))
                                  (cons "«BOUND»" (fresh-name (format "~a_bound" X)))
                                  (cons "«CASES»" (fresh-name (format "~a_cases" X)))
                                  (cons "«X»" X) (cons "«EQB»" eqb)))
                   out)
          (hash-set! atoms atom (list swap-x fresh))
          (list swap-x fresh))))
  (define (fill-in text names)
    (for/fold ([text text]) ([f (in-list names)])
      (string-replace text (car f) (cdr f))))

  (define list-lemmas? #f)
  ;; one type and all its binding forms
  (define (emit-binding m forms)
    (define atom
      (let ([as (remove-duplicates (map sixth forms))])
        (unless (= (length as) 1)
          (give-up "~a binds names of more than one kind: ~a" m
                   (string-join (map symbol->string as) ", ")))
        (car as)))
    (when (> (length (car (filter (lambda (g) (memq m g)) groups))) 1)
      (give-up "~a is defined together with other types" m))
    ;; each argument of each constructor: 'rec, 'name, 'list (a list of this
    ;; type) or 'other
    (define (arg-kind t)
      (match t
        [`(nt ,n) #:when (eq? (main-of n) m) 'rec]
        [`(nt ,n) #:when (eq? n atom) 'name]
        ;; a list whose elements are terms, or tuples with a term among their
        ;; parts: the kind is the list of the parts' kinds
        [`(list ,e)
         #:when (mentions-type? e m)
         (define parts (match e [`(shape ,s) (shape-args s)] [_ (list e)]))
         (define kinds (map arg-kind parts))
         (when (ormap pair? kinds) (give-up "~a holds a list of lists" m))
         kinds]
        [_ (when (or (mentions-type? t m) (mentions-type? t atom))
             (give-up "~a holds names inside a ~a" m (type->string t)))
           'other]))
    (define cases ; (list constructor kinds types binding), binding = (binder-at start length) or #f
      (for/list ([p (in-list (prods-of m))])
        (define args (if (pair? p) (shape-args p) (if (literal? p) '() (list (leaf-type p)))))
        (define form (for/first ([f (in-list forms)] #:when (equal? (second f) p)) f))
        (list (hash-ref constructors (cons m p)) (map arg-kind args) (map type->string args)
              (and form (list (third form) (fourth form) (fifth form))))))
    (for ([c (in-list cases)])
      (match-define (list _ kinds _ binding) c)
      (when (and binding (ormap pair? kinds))
        (give-up "a form that binds holds a list of ~a" m))
      (when binding
        (for ([k (in-list kinds)] [i (in-naturals)])
          (when (and (eq? k 'name) (>= i (second binding)) (< i (+ (second binding) (third binding))))
            (give-up "a name is bound in a name")))))
    (match-define (list swap-x fresh) (names-of-kind atom))
    (define T (type-name m))
    (define X (type-name atom))
    (define swap (fresh-name (format "~a_swap" T)))
    (define names (fresh-name (format "~a_names" T)))
    (define aeq (fresh-name (format "~a_aeq" T)))
    (define (vars prefix n) (for/list ([i (in-range 1 (add1 n))]) (format "~a~a" prefix i)))
    (define (app c args) (if (null? args) c (format "~a ~a" c (string-join args " "))))
    (define (papp c args) (if (null? args) c (format "(~a ~a)" c (string-join args " "))))

    ;; ---- the elements of a list ----
    ;; part i of n of an element e: a tuple (a, b, c) is ((a, b), c)
    (define (part e i n)
      (cond [(= n 1) e]
            [(= i (sub1 n)) (format "(snd ~a)" e)]
            [else (part (format "(fst ~a)" e) i (sub1 n))]))
    (define (single? ks) (equal? ks '(rec)))
    (define (element-swap ks)
      (if (single? ks)
          (format "(~a a b)" swap)
          (format "(fun e => (~a))"
                  (string-join
                   (for/list ([k (in-list ks)] [i (in-naturals)])
                     (define c (part "e" i (length ks)))
                     (case k
                       [(rec) (format "~a a b ~a" swap c)]
                       [(name) (format "~a a b ~a" swap-x c)]
                       [else c]))
                   ", "))))
    (define (element-names ks)
      (if (single? ks)
          names
          (format "(fun e => ~a)"
                  (string-join
                   (for/list ([k (in-list ks)] [i (in-naturals)] #:unless (eq? k 'other))
                     (define c (part "e" i (length ks)))
                     (if (eq? k 'rec) (format "~a ~a" names c) (format "[~a]" c)))
                   " ++ "))))
    ;; the relation between two elements, with `rel` between their terms
    (define (element-related ks rel)
      (if (single? ks)
          rel
          (format "(fun e f => ~a)"
                  (string-join
                   (for/list ([k (in-list ks)] [i (in-naturals)])
                     (define c (part "e" i (length ks)))
                     (define d (part "f" i (length ks)))
                     (if (eq? k 'rec) (format "~a ~a ~a" rel c d) (format "~a = ~a" c d)))
                   " /\\ "))))
    ;; what an induction says of each element
    (define (element-holds ks)
      (if (single? ks)
          "P"
          (format "(fun e => ~a)"
                  (string-join
                   (for/list ([k (in-list ks)] [i (in-naturals)] #:when (eq? k 'rec))
                     (format "P ~a" (part "e" i (length ks))))
                   " /\\ "))))

    (emit "(* Binding in ~a: ~a. *)" m
          (string-join (for/list ([f (in-list forms)])
                         (string-join (map (lambda (x) (format "~a" x)) (second f)) " "))
                       "; "))
    (emit "Fixpoint ~a (a b : ~a) (u : ~a) : ~a :=" swap X T T)
    (emit "  match u with")
    (for ([c (in-list cases)])
      (match-define (list ctor kinds _ _) c)
      (define ps (vars "p" (length kinds)))
      (emit "  | ~a => ~a" (app ctor ps)
            (app ctor (for/list ([p (in-list ps)] [k (in-list kinds)])
                        (cond
                          [(pair? k) (format "(map ~a ~a)" (element-swap k) p)]
                          [(eq? k 'rec) (format "(~a a b ~a)" swap p)]
                          [(eq? k 'name) (format "(~a a b ~a)" swap-x p)]
                          [else p])))))
    (emit "  end.")
    (emit "")
    (emit "Fixpoint ~a (u : ~a) : list ~a :=" names T X)
    (emit "  match u with")
    (for ([c (in-list cases)])
      (match-define (list ctor kinds _ _) c)
      (define ps (vars "p" (length kinds)))
      (define parts
        (for/list ([p (in-list ps)] [k (in-list kinds)] #:unless (eq? k 'other))
          (cond
            [(pair? k) (format "flat_map ~a ~a" (element-names k) p)]
            [(eq? k 'rec) (format "~a ~a" names p)]
            [else (format "[~a]" p)])))
      (emit "  | ~a => ~a" (app ctor ps) (if (null? parts) "[]" (string-join parts " ++ "))))
    (emit "  end.")
    (emit "")
    ;; A type that holds lists of itself needs its own induction principles:
    ;; the ones Rocq derives say nothing about the elements of the lists.
    (define lists? (for/or ([c (in-list cases)]) (ormap pair? (second c))))
    (define t-ind (and lists? (fresh-name (format "~a_ind'" T))))
    (define aeq-ind (and lists? (fresh-name (format "~a_ind'" aeq))))
    (define (hyp-names n) (for/list ([i (in-range 1 (add1 n))]) (format "H~a" i)))
    (unless list-lemmas?
      (set! list-lemmas? #t)
      (display lemmas-lists out))
    (when lists?
      (emit "Lemma ~a : forall (P : ~a -> Prop)," t-ind T)
      (for ([c (in-list cases)])
        (match-define (list ctor kinds types _) c)
        (define ps (vars "p" (length kinds)))
        (emit "  (~a~aP ~a) ->"
              (if (null? ps) ""
                  (format "forall ~a, "
                          (string-join (for/list ([p (in-list ps)] [t (in-list types)])
                                         (format "(~a : ~a)" p t))
                                       " ")))
              (apply string-append
                     (for/list ([p (in-list ps)] [k (in-list kinds)]
                                #:when (or (eq? k 'rec) (pair? k)))
                       (if (eq? k 'rec)
                           (format "P ~a -> " p)
                           (format "Forall ~a ~a -> " (element-holds k) p))))
              (papp ctor ps)))
      (emit "  forall u, P u.")
      (emit "Proof.")
      (emit "  intros P ~a. fix IH 1. intros u. destruct u." (string-join (hyp-names (length cases)) " "))
      (emit "  all: [> ~a ]."
            (string-join
             (for/list ([h (in-list (hyp-names (length cases)))])
               (format "apply ~a; first [ match goal with |- Forall _ ?l => induction l; constructor; [ repeat split; apply IH | assumption ] end | apply IH ]" h))
             "\n        | "))
      (emit "Qed.")
      (emit ""))
    (define binder-rules '())
    (define aeq-cases '()) ; for the induction principle: (list binders hyps conclusion)
    (define list-hyps (make-hash)) ; a hypothesis about a list -> the same with P
    (emit "Inductive ~a : ~a -> ~a -> Prop :=" aeq T T)
    (for ([c (in-list cases)])
      (match-define (list ctor kinds types binding) c)
      (define ps (vars "p" (length kinds)))
      (define binder-at (and binding (first binding)))
      ;; the other side: its own name where the two may differ
      (define qs
        (for/list ([p (in-list ps)] [k (in-list kinds)] [i (in-naturals)])
          (if (or (eq? k 'rec) (pair? k) (and binding (= i binder-at)))
              (string-append "q" (substring p 1))
              p)))
      (define (in-scope? i)
        (and binding (>= i (second binding)) (< i (+ (second binding) (third binding)))))
      (define binders
        (append
         (if binding (list (format "(z : ~a)" X)) '())
         (for/list ([p (in-list ps)] [q (in-list qs)] [t (in-list types)])
           (if (equal? p q) (format "(~a : ~a)" p t) (format "(~a ~a : ~a)" p q t)))))
      (define hyps
        (append
         (if binding
             (list (format "~~ In z (~a ~a)" names (papp ctor ps))
                   (format "~~ In z (~a ~a)" names (papp ctor qs)))
             '())
         (for/list ([p (in-list ps)] [q (in-list qs)] [k (in-list kinds)] [i (in-naturals)]
                    #:when (or (eq? k 'rec) (pair? k)))
           (cond
             [(pair? k)
              ;; kept with its form for the induction principle, P for aeq
              (define h (format "Forall2 ~a ~a ~a" (element-related k aeq) p q))
              (hash-set! list-hyps h (format "Forall2 ~a ~a ~a" (element-related k "P") p q))
              h]
             [(in-scope? i)
              (format "~a (~a ~a z ~a) (~a ~a z ~a)" aeq
                      swap (list-ref ps binder-at) p swap (list-ref qs binder-at) q)]
             [else (format "~a ~a ~a" aeq p q)]))))
      (set! aeq-cases
            (append aeq-cases
                    (list (list binders hyps (format "~a ~a" (papp ctor ps) (papp ctor qs))))))
      (define rule (fresh-name (format "aeq_~a" ctor)))
      (when binding (set! binder-rules (append binder-rules (list rule))))
      (emit "  | ~a : ~a~a" rule
            (if (null? binders) "" (format "forall ~a,~a" (string-join binders " ")
                                           (if (null? hyps) " " "")))
            (if (null? hyps) (format "~a ~a ~a" aeq (papp ctor ps) (papp ctor qs)) ""))
      (unless (null? hyps)
        (for ([h (in-list hyps)]) (emit "      ~a ->" h))
        (emit "      ~a ~a ~a" aeq (papp ctor ps) (papp ctor qs))))
    (emit ".")
    (emit "")
    (when lists?
      ;; a hypothesis about aeq, with P in its place
      (define (with-P h)
        (cond [(hash-ref list-hyps h #f)]
              [(string-prefix? h (string-append aeq " "))
               (string-append "P " (substring h (add1 (string-length aeq))))]
              [else #f]))
      (emit "Lemma ~a : forall (P : ~a -> ~a -> Prop)," aeq-ind T T)
      (for ([c (in-list aeq-cases)])
        (match-define (list binders hyps conclusion) c)
        (emit "  (~a~aP ~a) ->"
              (if (null? binders) "" (format "forall ~a, " (string-join binders " ")))
              (apply string-append
                     (for/list ([h (in-list hyps)])
                       (if (with-P h) (format "~a -> ~a -> " h (with-P h)) (format "~a -> " h))))
              conclusion))
      (emit "  forall t u, ~a t u -> P t u." aeq)
      (emit "Proof.")
      (emit "  intros P ~a. fix IH 3. intros t u H. destruct H."
            (string-join (hyp-names (length aeq-cases)) " "))
      (emit "  all: [> ~a ]."
            (string-join
             (for/list ([h (in-list (hyp-names (length aeq-cases)))])
               (format "eapply ~a; first [ eassumption | match goal with HF : Forall2 _ ?l ?m |- Forall2 _ ?l ?m => induction HF; constructor; [ repeat match goal with Hc : _ /\\ _ |- _ => destruct Hc end; repeat split; first [ assumption | apply IH; assumption ] | assumption ] end | apply IH; assumption ]" h))
             "\n        | "))
      (emit "Qed.")
      (emit ""))
    ;; the lemmas: exchanging names behaves, and aeq is an equivalence
    (define bind (fresh-name (format "~a_binder" aeq)))
    (display (fill-in lemmas-terms
                      (list (cons "«BINDDEF»"
                                  (format "Ltac ~a zexp :=\n  first [ ~a ]."
                                          bind
                                          (string-join (for/list ([r (in-list binder-rules)])
                                                         (format "apply ~a with (z := zexp)" r))
                                                       "\n        | ")))
                            (cons "«BIND»" bind)
                            (cons "«TIND»" (if lists? (format " using ~a" t-ind) ""))
                            (cons "«AIND»" (if lists? (format " using ~a" aeq-ind) ""))
                            (cons "«AEQ»" aeq) (cons "«SW»" swap) (cons "«NM»" names)
                            (cons "«SX»" swap-x) (cons "«FRESH»" fresh)
                            (cons "«X»" X) (cons "«T»" T)))
             out)
    (emit "")
    (hash-set! aeq-names m aeq))

  (let ()
    (define read
      (filter values
              (for/list ([form (in-list binding-forms)])
                (with-handlers ([unsupported?
                                 (lambda (e)
                                   (set! skipped (add1 skipped))
                                   (emit "(* the binding form ~a is not exported: ~a *)" (strip form)
                                         (unsupported-why e))
                                   (emit "")
                                   #f)])
                  (read-binding form)))))
    (for ([m (in-list (remove-duplicates (map first read)))])
      (define forms (filter (lambda (f) (eq? (first f) m)) read))
      (with-handlers ([unsupported?
                       (lambda (e)
                         (set! skipped (add1 skipped))
                         (emit "(* the binding in ~a is not exported: ~a *)" m (unsupported-why e))
                         (emit ""))])
        (emit-binding m forms))))

  (define (emit-rules name type rules #:keyword [keyword "Inductive"] #:end? [end? #t])
    (emit "~a ~a : ~a :=" keyword name type)
    (for ([r (in-list rules)])
      (match r
        [(cons 'skip why) (emit "  (* ~a *)" why)]
        [(list c first rest ...)
         (emit "  | ~a : ~a" c first)
         (for ([l (in-list rest)]) (emit "      ~a" l))]))
    (when end?
      (emit ".")
      (emit "")))
  (define (attempt label c thunk)
    (with-handlers ([unsupported?
                     (lambda (e)
                       (set! skipped (add1 skipped))
                       (cons 'skip (format "~a is not exported: ~a" label (unsupported-why e))))])
      (cons c (thunk))))

  ;; the predicates for nonterminals within another
  ;; Those within the same nonterminal can mention each other, so they are
  ;; one mutual definition.
  (for ([m (in-list mains)])
    (define within (filter (lambda (n) (eq? (hash-ref refines n #f) m)) nts))
    (for ([n (in-list within)] [k (in-naturals)])
      (define pred (hash-ref pred-names n))
      (define rules
        (for/list ([p (in-list (prods-of n))] [i (in-naturals 1)])
          (define c (fresh-name (format "~a_~a" (or (ident n) "p")
                                        (or (if (pair? p) (first-literal p) (ident p))
                                            (format "~a" i)))))
          (attempt (format "~a" p) c
                   (lambda ()
                     ;; the production as a pattern: each nonterminal a variable
                     (define counter 0)
                     (define pattern
                       (let loop ([p p])
                         (cond [(pair? p) (map loop p)]
                               [(nt? p) (set! counter (add1 counter))
                                        (string->symbol (format "~a_~a" p counter))]
                               [else p])))
                     (translate-rule (list pattern) '()
                                     (lambda (tr tr-premise)
                                       (format "~a ~a" pred (tr pattern `(nt ,m)))))))))
      (emit-rules pred (format "~a -> Prop" (type-name m)) rules
                  #:keyword (if (zero? k) "Inductive" "with")
                  #:end? (= k (sub1 (length within))))))

  ;; judgments and metafunctions, in the order they were defined
  (for ([s (in-list sets)])
    (match-define (list name kind _ contract rules) s)
    (define rel (hash-ref relation-names name))
    (define type
      (with-handlers ([unsupported? (lambda (e) e)])
        (string-join (append (map (lambda (t) (type->string t #t)) (contract-types s)) '("Prop"))
                     " -> ")))
    (cond
      [(unsupported? type)
       (set! skipped (add1 skipped))
       (emit "(* ~a is not exported: ~a *)" (if (eq? kind 'judgment) name kind) (unsupported-why type))
       (emit "")]
      [else
       (define lines
         (for/list ([r (in-list rules)] [k (in-naturals 1)])
           (define at (index-where r dashes?))
           (define premises (if at (take r at) '()))
           (define after (if at (drop r (add1 at)) r))
           (define label (for/first ([x (in-list after)] #:when (string? x)) x))
           (define conclusion (for/first ([x (in-list after)] #:when (pair? x)) x))
           (define c
             (fresh-name
              (cond [(and label (eq? kind 'judgment)) (or (ident label) (format "~a_~a" rel k))]
                    [else (format "~a_~a" (if (eq? kind 'judgment) rel (ident kind)) k)])))
           (attempt (if label (format "rule ~s" label) (format "rule ~a" k)) c
                    (lambda ()
                      (translate-rule (cons conclusion premises) premises
                                      (lambda (tr tr-premise) (tr-premise conclusion)))))))
       ;; it holds of a term when it holds of one that differs in bound names
       (define types (contract-types s))
       (define alpha
         (cond
           [(for/or ([t (in-list types)])
              (match t [`(nt ,n) (hash-ref aeq-names (main-of n) #f)] [_ #f]))
            (define as (for/list ([i (in-range 1 (add1 (length types)))]) (format "a~a" i)))
            (define bs
              (for/list ([a (in-list as)] [t (in-list types)])
                (match t
                  [`(nt ,n) #:when (hash-ref aeq-names (main-of n) #f) (string-append a "'")]
                  [_ a])))
            (list
             (append
              (list (fresh-name (format "~a_alpha" rel))
                    (format "forall ~a,"
                            (string-join
                             (for/list ([a (in-list as)] [b (in-list bs)] [t (in-list types)])
                               (if (equal? a b)
                                   (format "(~a : ~a)" a (type->string t))
                                   (format "(~a ~a : ~a)" a b (type->string t))))
                             " ")))
              (for/list ([a (in-list as)] [b (in-list bs)] [t (in-list types)]
                         #:unless (equal? a b))
                (format "~a ~a ~a ->" (hash-ref aeq-names (main-of (cadr t))) a b))
              (list (format "~a ->" (string-join (cons rel bs) " "))
                    (string-join (cons rel as) " "))))]
           [else '()]))
       (emit-rules rel type (append lines alpha))]))
  (when (> skipped 0)
    (emit "(* ~a part~a of the model ~a not exported; see the comments above. *)"
          skipped (if (= skipped 1) "" "s") (if (= skipped 1) "is" "are")))
  (get-output-string out))
