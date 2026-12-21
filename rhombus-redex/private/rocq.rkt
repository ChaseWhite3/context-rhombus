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
;; Names can be of several kinds (term and type variables): a type has an
;; exchange and a list of names for each kind it holds, and a term of one
;; type inside another is compared by its own type's aeq.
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
(provide register-grammar! register-rules! exported-grammar exported-rules rocq-export
         rocq-problems rocq-problem-lines)

;; language value -> (list name parent-or-#f productions)
;;   production = (nonterminal ... ::= pattern ...)
(define grammars (make-weak-hasheq))
;; language value -> (listof (list name kind modes contract rules)), oldest first
;;   kind = 'judgment, or the name of the metafunction whose clauses these are
(define rule-sets (make-weak-hasheq))

(define (register-grammar! lang name parent prods [binding-forms '()] [profile #f] [loc ""])
  (hash-set! grammars lang (list name parent prods binding-forms))
  (when (or profile (and parent (exportable? parent)))
    (hash-set! exportables lang #t)
    (check-profile! lang #f name (list loc))))

;; locs: where the definition is, then where each of its rules is
(define (register-rules! lang name kind modes contract rules [locs '()])
  (hash-set! rule-sets lang
             (append (filter (lambda (r) (not (eq? (car r) name))) (hash-ref rule-sets lang '()))
                     (list (list name kind modes contract rules))))
  (when (exportable? lang)
    (check-profile! lang name (if (memq kind '(judgment -->)) name kind) locs)))

;; ---------------------------------------------------------------------------
;; The profile: a language declared `~exportable` is one whose every part
;; goes to Rocq with every lemma the export can prove. Each definition on
;; it is checked as it is made, and what falls outside is an error there.
(define exportables (make-weak-hasheq))
(define (exportable? lang) (hash-ref exportables lang #f))

;; while an export runs: a box of (list owner rule why), newest first.
;;   owner = the name a set of rules is registered under, or #f for the grammar
;;   rule  = which rule, counting from 1, or #f for the definition as a whole
(define current-problems (make-parameter #f))
(define (problem! owner rule fmt . args)
  (define b (current-problems))
  (when b (set-box! b (cons (list owner rule (apply format fmt args)) (unbox b)))))

(define (rocq-problems lang)
  (define b (box '()))
  (parameterize ([current-problems b]) (rocq-export lang))
  (reverse (unbox b)))

;; for reading: one line for each
(define (rocq-problem-lines lang)
  (define kinds
    (for/hasheq ([s (in-list (exported-rules lang))])
      (values (car s) (if (memq (cadr s) '(judgment -->)) (car s) (cadr s)))))
  (for/list ([p (in-list (rocq-problems lang))])
    (format "~a~a: ~a"
            (if (car p) (hash-ref kinds (car p) (car p)) "the grammar")
            (if (cadr p) (format ", rule ~a" (cadr p)) "")
            (caddr p))))

(define (check-profile! lang owner shown locs)
  (define ps (filter (lambda (p) (eq? (car p) owner)) (rocq-problems lang)))
  (unless (null? ps)
    (define (loc-of p)
      (define k (or (cadr p) 0))
      (cond [(and (< k (length locs)) (not (equal? (list-ref locs k) ""))) (list-ref locs k)]
            [(pair? locs) (car locs)]
            [else ""]))
    (define first-loc (loc-of (car ps)))
    (raise
     (exn:fail
      (format "~a~a: outside the ~~exportable profile~a"
              (if (equal? first-loc "") "" (string-append first-loc ": "))
              shown
              (apply string-append
                     (for/list ([p (in-list ps)])
                       (format "\n  ~a~a~a"
                               (if (equal? (loc-of p) "") "" (string-append (loc-of p) ": "))
                               (if (cadr p) (format "rule ~a: " (cadr p)) "")
                               (caddr p)))))
      (current-continuation-marks)))))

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
        "↑" "up" "↓" "down" "λ" "lam" "∀" "all" "∃" "ex" "↦" "mapsto" "⇒" "implies" "∧" "and" "∨" "or"
        "¬" "not" "<" "lt" "≤" "le" "," "comma" "." "dot" ":" "colon" "⊢" "entails"
        "□" "box" "⨾" "then" "∘" "after" "°" "converse" "∩" "meet" "∪" "join" "⊆" "within" "/" "over"))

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
  (define all-productions
    (let loop ([l lang])
      (define e (exported-grammar l))
      (define own
        (for*/list ([p (in-list (caddr e))]
                    [names (in-value (takef p (lambda (x) (not (eq? x '::=)))))]
                    [n (in-list names)])
          (cons n (cdr (memq '::= p)))))
      (define inherited (if (cadr e) (loop (cadr e)) '()))
      (append (filter (lambda (p) (not (assq (car p) own))) inherited) own)))
  ;; A nonterminal with `hole` among its productions is a context: where a
  ;; step may happen. It is not a type of term here; a reduction that steps
  ;; inside it gets a rule for each of its productions instead.
  (define (context? entry) (and (memq 'hole (cdr entry)) #t))
  (define contexts (filter context? all-productions))
  (define productions (filter (lambda (e) (not (context? e))) all-productions))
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
  ;; a production with every nonterminal that is within another read as
  ;; that other: `v as W`, where W is within T, is `t as T`
  (define (normal p)
    (cond [(pair? p) (map normal p)]
          [(symbol? p) (hash-ref refines p p)]
          [else p]))
  (define (find-refinements!)
    (for/fold ([changed? #f])
              ([m (in-list nts)]
               #:when (and (eq? (kind m) 'inductive) (not (hash-ref refines m #f))))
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
                               (or (and (symbol? p)
                                        (or (memq p in) (eq? (hash-ref refines p #f) m))
                                        #t)
                                   (and (member (normal (rename p (cons n in) m))
                                                (map normal (prods-of m)))
                                        #t))))
            n))
        (cond
          [more (loop (cons more in))]
          [else
           (for ([n (in-list in)]) (hash-set! refines n m))
           (or changed? (pair? in))]))))
  ;; again while anything is found: v is within t only once W is known to
  ;; be within T
  (let again () (when (find-refinements!) (again)))
  (define (main-of n) (hash-ref refines n n))

  ;; ---- names ----
  (define used (make-hash))
  ;; words Rocq keeps for itself: a rule called "let" is `let_`
  (define reserved
    '("let" "in" "if" "then" "else" "fun" "forall" "exists" "match" "with" "end" "fix" "cofix"
      "as" "at" "return" "for" "where" "Type" "Prop" "Set" "SProp" "using" "IF"))
  (define (fresh-name base0)
    (define base (if (member base0 reserved) (string-append base0 "_") base0))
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
    ;; a form with no name in it is numbered, as `m_form3`: `m_3` would be
    ;; the name of a variable in a rule
    (define tail
      (cond [(and (pair? p) (= (length p) 2) (nt? (car p)) (literal? (cadr p)) (ident (cadr p)))
             ;; an operation written after its operand, `m □`
             (format "~a_after" (ident (cadr p)))]
            [(first-literal p)]
            [(symbol? p) (or (ident p) (format "form~a" k))]
            [(and (= (length p) 2) (andmap nt? p)) "app"]
            [else (format "form~a" k)]))
    (fresh-name (format "~a_~a" prefix tail)))
  (for* ([n (in-list nts)] #:when (and (eq? (kind n) 'inductive) (not (hash-ref refines n #f)))
         [(p k) (in-indexed (prods-of n))])
    (hash-set! constructors (cons n p) (constructor-for n p (add1 k))))

  ;; ---- judgments and metafunctions ----
  ;; A reduction relation is exported as a judgment of two terms. A rule
  ;; `E[l] --> E[r]` is the rule `l --> r`, and each production of the
  ;; context E is a rule that a step inside it is a step: `E t` gives
  ;; "if t_1 --> t_1' then t_1 t_2 --> t_1' t_2".
  (define broken (make-hash)) ; (cons name rule-number) -> why it cannot be exported
  (define reductions (make-hasheq)) ; the names of the sets that are reduction relations
  (define (context-of sym)
    (and (symbol? sym)
         (let ([prefix (string->symbol (car (string-split (symbol->string sym) "_" #:trim? #f)))])
           (and (assq prefix contexts) prefix))))
  (define (mentions-context? x)
    (cond [(pair? x) (or (mentions-context? (car x)) (mentions-context? (cdr x)))]
          [else (or (eq? x 'in-hole) (and (context-of x) #t))]))
  (define (convert-reduction s)
    (match-define (list name _ modes contract rules) s)
    (hash-set! reductions name #t)
    (define domain (and (pair? contract) (car contract)))
    (define (in-hole? x) (and (list? x) (= (length x) 3) (eq? (car x) 'in-hole) (symbol? (cadr x))))
    (define parts ; (list lhs rhs label-or-#f extras context-or-#f)
      (for/list ([r (in-list rules)])
        (match r
          [(list* _ lhs rhs rest)
           (define label (and (pair? rest) (string? (car rest)) (car rest)))
           ;; a premise is handed to Redex as `(judgment-holds premise)`
           (define extras
             (for/list ([x (in-list (if label (cdr rest) rest))])
               (match x [(list 'judgment-holds p) p] [_ x])))
           (cond
             [(and (in-hole? lhs) (in-hole? rhs) (eq? (cadr lhs) (cadr rhs)) (context-of (cadr lhs))
                   (not (mentions-context? (list (caddr lhs) (caddr rhs) extras))))
              (list (caddr lhs) (caddr rhs) label extras (context-of (cadr lhs)))]
             [(mentions-context? (list lhs rhs extras))
              (list lhs rhs label extras 'differs)]
             [else (list lhs rhs label extras #f)])])))
    (define used (remove-duplicates (filter symbol? (remq* '(differs) (filter values (map fifth parts))))))
    (define base
      (for/list ([part (in-list parts)] [k (in-naturals 1)])
        (match-define (list lhs rhs label extras ctx) part)
        (cond
          [(eq? ctx 'differs)
           (hash-set! broken (cons name k)
                      "the context is not the same one around both sides, so the rule is not a step inside it")]
          [(and (not ctx) (pair? used))
           (hash-set! broken (cons name k)
                      (format "it steps a whole term only, where the other rules step inside ~a; exported with them it would step inside ~a too" (car used) (car used)))]
          [(and ctx (not (eq? ctx (car used))))
           (hash-set! broken (cons name k)
                      (format "it steps inside ~a, and other rules inside ~a" ctx (car used)))])
        (append extras (list '----- ) (if label (list label) '()) (list (list name lhs rhs)))))
    (define inside
      (if (and (pair? used) (symbol? domain))
          (let ([E (car used)])
            (for/list ([p (in-list (cdr (assq E contexts)))] [i (in-naturals 1)]
                       #:unless (eq? p 'hole))
              (define counter 0)
              (define holes 0)
              (define from (string->symbol (format "~a_91" domain)))
              (define to (string->symbol (format "~a_92" domain)))
              (define (pattern hole)
                (set! counter 0)
                (let loop ([p p])
                  (cond [(pair? p) (map loop p)]
                        [(eq? p E) hole]
                        [(assq p productions)
                         (set! counter (add1 counter))
                         (string->symbol (format "~a_~a" p counter))]
                        [else p])))
              (let count ([p p])
                (cond [(pair? p) (for-each count p)]
                      [(eq? p E) (set! holes (add1 holes))]))
              (list (list name from to) '-----
                    (format "~a_in_~a" name i)
                    (if (and (= holes 1) (not (mentions-context? (pattern 'hole_here))))
                        (list name (pattern from) (pattern to))
                        (list name 'unsupported-context p)))))
          '()))
    ;; a production of the context that is not one place for a step
    (define all (append base inside))
    (for ([r (in-list all)] [k (in-naturals 1)])
      (match (last r)
        [(list _ 'unsupported-context p)
         (hash-set! broken (cons name k)
                    (format "the production ~a of the context has not exactly one place for the step, or holds another context" p))]
        [_ (void)]))
    (list name 'judgment modes
          (cond [(not contract) #f]
                [(symbol? domain) contract]
                [else #f])
          all))
  (define sets
    (for/list ([s (in-list (exported-rules lang))])
      (if (eq? (cadr s) '-->) (convert-reduction s) s)))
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
      (if (hash-ref reductions name #f)
          (give-up "~a has no ~~domain that is a nonterminal, so the type of its terms is not known" name)
          (give-up "~a has no ~~contract, so the types of its positions are not known"
                   (if (eq? kind 'judgment) name kind))))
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
  ;; `info`, if given, is called with the rule's variables, each with its
  ;; type, and its premises.
  (define (translate-rule patterns premises goal [info #f])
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
    ;; a list that is written out, `[x₁, ...]`, has the type of what is
    ;; looked for in it
    (define (list-and-element l [x #f])
      (define lt (or (infer l)
                     (let ([xt (and x (infer x))]) (and xt `(list ,xt)))
                     (give-up "the type of ~a is not known" l)))
      (define elem (match (unfold lt) [`(list ,e) e] [_ (give-up "~a is not a list" l)]))
      (values (tr l lt) elem))

    (define (tr-premise p)
      (match p
        [(list 'side:∈ l x)
         (define-values (l* elem) (list-and-element l x))
         (format "In ~a ~a" (tr x elem) l*)]
        [(list 'side:∉ l x)
         (define-values (l* elem) (list-and-element l x))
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
    (when info (info (reverse vars) (append (reverse conditions) hyps)))
    (append (if (null? binders) '() (list (format "forall ~a," (string-join binders " "))))
            (map (lambda (h) (format "~a ->" h)) (append (reverse conditions) hyps))
            (list conclusion)))

  ;; ---- output ----
  (define cur-owner #f) ; the rules being exported, for `problem!`
  (define cur-rule #f)
  (define out (open-output-string))
  (define (emit fmt . args) (apply fprintf out fmt args) (newline out))
  (define skipped 0)

  (emit "(* The language ~a, exported from Redex by rhombus-redex. *)" lang-name)
  (emit "From Stdlib Require Import ~a."
        (if (let any? ([l lang])
              (define e (exported-grammar l))
              (or (pair? (cadddr e)) (and (cadr e) (any? (cadr e)))))
            "String Ascii List PeanoNat Lia RelationClasses Setoid"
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
       (problem! #f #f "~a: a list or product that is defined in terms of itself is not exported"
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
  (define binding-constructors (make-hash)) ; the constructors that bind
  ;; a constructor of one list -> (list the relation between elements, the kinds of their parts)
  (define list-constructors (make-hash))
  (define atoms (make-hasheq)) ; atom nonterminal -> (list swap-x fresh)
  (define list-lemmas? #f)
  (define (names-of-kind atom)
    (or (hash-ref atoms atom #f)
        (let ()
          (define X (type-name atom))
          (define eqb
            (match (hash-ref builtins (car (prods-of atom)))
              ["string" "String.eqb"] ["nat" "Nat.eqb"]
              [other (give-up "names of type ~a cannot be compared" other)]))
          (unless list-lemmas?
            (set! list-lemmas? #t)
            (display lemmas-lists out)
            (newline out))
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
          (hash-set! atoms atom (list swap-x fresh eqb))
          (list swap-x fresh eqb))))
  ;; a list of names without one of them: defined where free names first are
  (define removes (make-hasheq))
  (define (remove-of atom)
    (or (hash-ref removes atom #f)
        (let ()
          (define X (type-name atom))
          (define rm (fresh-name (format "~a_remove" X)))
          (display (fill-in lemmas-remove
                            (list (cons "«RM»" rm) (cons "«X»" X)
                                  (cons "«EQB»" (third (names-of-kind atom)))))
                   out)
          (hash-set! removes atom rm)
          rm)))
  ;; a template ends without the newline before its closing mark
  (define (fill-in text names)
    (string-append
     (for/fold ([text text]) ([f (in-list names)])
       (string-replace text (car f) (cdr f)))
     "\n"))

  ;; ---- a type that holds bound names ----
  ;; The kinds of name that are bound somewhere: each is a nonterminal.
  (define kinds-of-name '())
  ;; type -> what was defined for it:
  ;;   (list kinds swaps names aeq), swaps and names by kind of name, aeq
  ;;   #f for a type with no binding in it or under it
  (define defined (make-hasheq))
  (define (kinds-in m) (filter (lambda (a) (mentions-type? `(nt ,m) a)) kinds-of-name))
  (define (swap-of n a) (cdr (assq a (second (hash-ref defined n)))))
  (define (names-fn n a) (cdr (assq a (third (hash-ref defined n)))))
  (define (aeq-of n) (fourth (hash-ref defined n)))
  (define (holds-kind? n a) (and (assq a (second (hash-ref defined n))) #t))

  (define (emit-binding m forms)
    (define kinds (kinds-in m))
    (when (> (length (car (filter (lambda (g) (memq m g)) groups))) 1)
      (give-up "~a is defined together with other types" m))
    ;; each argument of each constructor:
    ;;   'rec            a term of this type
    ;;   (name a)        a name of kind a
    ;;   (sub n)         a term of another type that holds names
    ;;   (elems k ...)   a list whose elements have parts of these kinds
    ;;   'other          nothing with a name in it
    (define (arg-kind t)
      (match t
        [`(nt ,n) #:when (eq? (main-of n) m) 'rec]
        [`(nt ,n) #:when (memq n kinds-of-name) `(name ,n)]
        [`(nt ,n) #:when (hash-ref defined (main-of n) #f) `(sub ,(main-of n))]
        [`(list ,e)
         #:when (mentions-type? e m)
         (define parts (match e [`(shape ,s) (shape-args s)] [_ (list e)]))
         (define ks (map arg-kind parts))
         (unless (andmap (lambda (k) (or (memq k '(rec other)) (eq? (car k) 'name))) ks)
           (give-up "~a holds a list of more than names and terms" m))
         `(elems ,@ks)]
        [_ (when (or (mentions-type? t m)
                     (ormap (lambda (a) (mentions-type? t a)) kinds-of-name))
             (give-up "~a holds names inside a ~a" m (type->string t)))
           'other]))
    (define (elems? k) (and (pair? k) (eq? (car k) 'elems)))
    (define (name-of? k a) (equal? k `(name ,a)))
    (define (sub? k) (and (pair? k) (eq? (car k) 'sub)))
    (define (sub-with? k a) (and (sub? k) (holds-kind? (cadr k) a)))
    (define (sub-aeq k) (and (sub? k) (aeq-of (cadr k))))
    (define cases ; (list constructor kinds types binding), binding = (binder-at start length kind) or #f
      (for/list ([p (in-list (prods-of m))])
        (define args (if (pair? p) (shape-args p) (if (literal? p) '() (list (leaf-type p)))))
        (define form (for/first ([f (in-list forms)] #:when (equal? (second f) p)) f))
        (list (hash-ref constructors (cons m p)) (map arg-kind args) (map type->string args)
              (and form (list (third form) (fourth form) (fifth form) (sixth form))))))
    (for ([c (in-list cases)])
      (match-define (list _ ks _ binding) c)
      (when (and binding (ormap elems? ks))
        (give-up "a form that binds holds a list of ~a" m))
      (when binding
        (match-define (list _ start len a) binding)
        (for ([k (in-list ks)] [i (in-naturals)])
          (when (and (>= i start) (< i (+ start len)))
            (when (name-of? k a) (give-up "a name is bound in a name"))
            (when (sub-with? k a)
              (give-up "a name is bound in a term of another type, ~a" (cadr k)))))))
    (define alpha?
      (or (pair? forms)
          (for*/or ([c (in-list cases)] [k (in-list (second c))]) (and (sub-aeq k) #t))))
    (define T (type-name m))
    (define many? (> (length kinds) 1))
    (define (suffix a) (if many? (format "_~a" (ident a)) ""))
    (define swaps
      (for/list ([a (in-list kinds)]) (cons a (fresh-name (format "~a_swap~a" T (suffix a))))))
    (define names
      (for/list ([a (in-list kinds)]) (cons a (fresh-name (format "~a_names~a" T (suffix a))))))
    (define aeq (and alpha? (fresh-name (format "~a_aeq" T))))
    (define (swap a) (cdr (assq a swaps)))
    (define (names-for a) (cdr (assq a names)))
    (define (swap-x a) (first (names-of-kind a)))
    (for-each names-of-kind kinds)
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
    (define (element-swap ks a)
      (if (single? ks)
          (format "(~a a b)" (swap a))
          (format "(fun e => (~a))"
                  (string-join
                   (for/list ([k (in-list ks)] [i (in-naturals)])
                     (define c (part "e" i (length ks)))
                     (cond [(eq? k 'rec) (format "~a a b ~a" (swap a) c)]
                           [(name-of? k a) (format "~a a b ~a" (swap-x a) c)]
                           [else c]))
                   ", "))))
    (define (element-names ks a [names-fn (names-for a)])
      (if (single? ks)
          names-fn
          (format "(fun e => ~a)"
                  (string-join
                   (for/list ([k (in-list ks)] [i (in-naturals)]
                              #:when (or (eq? k 'rec) (name-of? k a)))
                     (define c (part "e" i (length ks)))
                     (if (eq? k 'rec) (format "~a ~a" names-fn c) (format "[~a]" c)))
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

    ;; ---- exchanging names, and the names of a term, for each kind ----
    (emit "(* Names in ~a~a. *)" m
          (if (null? forms)
              ""
              (format ", which binds: ~a"
                      (string-join (for/list ([f (in-list forms)])
                                     (string-join (map (lambda (x) (format "~a" x)) (second f)) " "))
                                   "; "))))
    (for ([a (in-list kinds)])
      (define X (type-name a))
      (emit "Fixpoint ~a (a b : ~a) (u : ~a) : ~a :=" (swap a) X T T)
      (emit "  match u with")
      (for ([c (in-list cases)])
        (match-define (list ctor ks _ _) c)
        (define ps (vars "p" (length ks)))
        (emit "  | ~a => ~a" (app ctor ps)
              (app ctor (for/list ([p (in-list ps)] [k (in-list ks)])
                          (cond
                            [(elems? k) (format "(map ~a ~a)" (element-swap (cdr k) a) p)]
                            [(eq? k 'rec) (format "(~a a b ~a)" (swap a) p)]
                            [(name-of? k a) (format "(~a a b ~a)" (swap-x a) p)]
                            [(sub-with? k a) (format "(~a a b ~a)" (swap-of (cadr k) a) p)]
                            [else p])))))
      (emit "  end.")
      (emit "")
      (emit "Fixpoint ~a (u : ~a) : list ~a :=" (names-for a) T X)
      (emit "  match u with")
      (for ([c (in-list cases)])
        (match-define (list ctor ks _ _) c)
        (define ps (vars "p" (length ks)))
        (define parts
          (filter values
                  (for/list ([p (in-list ps)] [k (in-list ks)])
                    (cond
                      [(elems? k)
                       (and (ormap (lambda (x) (or (eq? x 'rec) (name-of? x a))) (cdr k))
                            (format "flat_map ~a ~a" (element-names (cdr k) a) p))]
                      [(eq? k 'rec) (format "~a ~a" (names-for a) p)]
                      [(name-of? k a) (format "[~a]" p)]
                      [(sub-with? k a) (format "~a ~a" (names-fn (cadr k) a) p)]
                      [else #f]))))
        (emit "  | ~a => ~a" (app ctor ps) (if (null? parts) "[]" (string-join parts " ++ "))))
      (emit "  end.")
      (emit ""))

    ;; A type that holds lists of itself needs its own induction principles:
    ;; the ones Rocq derives say nothing about the elements of the lists.
    (define lists? (for/or ([c (in-list cases)]) (ormap elems? (second c))))
    (define t-ind (and lists? (fresh-name (format "~a_ind'" T))))
    (define aeq-ind (and lists? alpha? (fresh-name (format "~a_ind'" aeq))))
    (define (hyp-names n) (for/list ([i (in-range 1 (add1 n))]) (format "H~a" i)))
    (when lists?
      (emit "Lemma ~a : forall (P : ~a -> Prop)," t-ind T)
      (for ([c (in-list cases)])
        (match-define (list ctor ks types _) c)
        (define ps (vars "p" (length ks)))
        (emit "  (~a~aP ~a) ->"
              (if (null? ps) ""
                  (format "forall ~a, "
                          (string-join (for/list ([p (in-list ps)] [t (in-list types)])
                                         (format "(~a : ~a)" p t))
                                       " ")))
              (apply string-append
                     (for/list ([p (in-list ps)] [k (in-list ks)]
                                #:when (or (eq? k 'rec) (elems? k)))
                       (if (eq? k 'rec)
                           (format "P ~a -> " p)
                           (format "Forall ~a ~a -> " (element-holds (cdr k)) p))))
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

    ;; ---- the lemmas about exchanging names ----
    (define t-ind-clause (if lists? (format " using ~a" t-ind) ""))
    (display (fill-in lemmas-tactics (list (cons "«T»" T))) out)
    (for ([a (in-list kinds)])
      (define subs ; the other types this one holds that have names of this kind
        (remove-duplicates
         (for*/list ([c (in-list cases)] [k (in-list (second c))] #:when (sub-with? k a)) (cadr k))))
      (display (fill-in lemmas-swap
                        (list (cons "«SUBFRESH»"
                                    (apply string-append
                                           (for/list ([n (in-list subs)])
                                             (format " | apply ~a_fresh" (swap-of n a)))))
                              (cons "«TIND»" t-ind-clause)
                              (cons "«SW»" (swap a)) (cons "«NM»" (names-for a))
                              (cons "«SX»" (swap-x a)) (cons "«X»" (type-name a)) (cons "«T»" T)))
               out))
    ;; names of one kind are not touched by exchanging names of another
    (for* ([a (in-list kinds)] [b (in-list kinds)] #:unless (eq? a b))
      (display (fill-in lemmas-cross
                        (list (cons "«HINT»"
                                    ;; one of the two directions is enough as a hint
                                    (if (eq? a (car kinds))
                                        (format "#[export] Hint Resolve ~a_past_~a : redex."
                                                (swap a) (ident b))
                                        ""))
                              (cons "«TIND»" t-ind-clause)
                              (cons "«SWA»" (swap a)) (cons "«SWB»" (swap b))
                              (cons "«NMA»" (names-for a)) (cons "«B»" (ident b)) (cons "«T»" T)))
               out))

    (when alpha?
      (define binder-rules '())
      (define aeq-cases '()) ; for the induction principle: (list binders hyps conclusion)
      (define list-hyps (make-hash)) ; a hypothesis about a list -> the same with P
      (emit "Inductive ~a : ~a -> ~a -> Prop :=" aeq T T)
      (for ([c (in-list cases)])
        (match-define (list ctor ks types binding) c)
        (define ps (vars "p" (length ks)))
        (define binder-at (and binding (first binding)))
        (define a (and binding (fourth binding)))
        ;; the other side: its own name where the two may differ
        (define qs
          (for/list ([p (in-list ps)] [k (in-list ks)] [i (in-naturals)])
            (if (or (eq? k 'rec) (elems? k) (sub-aeq k) (and binding (= i binder-at)))
                (string-append "q" (substring p 1))
                p)))
        (define (in-scope? i)
          (and binding (>= i (second binding)) (< i (+ (second binding) (third binding)))))
        (define binders
          (append
           (if binding (list (format "(z : ~a)" (type-name a))) '())
           (for/list ([p (in-list ps)] [q (in-list qs)] [t (in-list types)])
             (if (equal? p q) (format "(~a : ~a)" p t) (format "(~a ~a : ~a)" p q t)))))
        (define hyps
          (append
           (if binding
               (list (format "~~ In z (~a ~a)" (names-for a) (papp ctor ps))
                     (format "~~ In z (~a ~a)" (names-for a) (papp ctor qs)))
               '())
           (filter values
                   (for/list ([p (in-list ps)] [q (in-list qs)] [k (in-list ks)] [i (in-naturals)])
                     (cond
                       [(elems? k)
                        ;; kept with its form for the induction principle, P for aeq
                        (define h (format "Forall2 ~a ~a ~a" (element-related (cdr k) aeq) p q))
                        ;; a constructor of one list: what relates two of them
                        (when (= (length ks) 1)
                          (hash-set! list-constructors ctor
                                     (list (element-related (cdr k) aeq) (cdr k))))
                        (hash-set! list-hyps h
                                   (format "Forall2 ~a ~a ~a" (element-related (cdr k) "P") p q))
                        h]
                       [(and (eq? k 'rec) (in-scope? i))
                        (format "~a (~a ~a z ~a) (~a ~a z ~a)" aeq
                                (swap a) (list-ref ps binder-at) p (swap a) (list-ref qs binder-at) q)]
                       [(eq? k 'rec) (format "~a ~a ~a" aeq p q)]
                       [(sub-aeq k) (format "~a ~a ~a" (sub-aeq k) p q)]
                       [else #f])))))
        (set! aeq-cases
              (append aeq-cases
                      (list (list binders hyps (format "~a ~a" (papp ctor ps) (papp ctor qs))))))
        (define rule (fresh-name (format "aeq_~a" ctor)))
        (when binding
          (hash-set! binding-constructors ctor #t)
          (set! binder-rules (append binder-rules (list rule))))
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

      ;; ---- the lemmas: aeq survives an exchange, and is an equivalence ----
      (define a-ind-clause (if lists? (format " using ~a" aeq-ind) ""))
      (define bound (remove-duplicates (map sixth forms)))
      (define bind (fresh-name (format "~a_binder" aeq)))
      (define common
        (list (cons "«BIND»" bind) (cons "«AEQ»" aeq) (cons "«T»" T)
              (cons "«TIND»" t-ind-clause) (cons "«AIND»" a-ind-clause)))
      (emit "Ltac ~a zexp :=\n  first [ ~a ]." bind
            (if (null? binder-rules)
                "fail"
                (string-join (for/list ([r (in-list binder-rules)])
                               (format "apply ~a with (z := zexp)" r))
                             "\n        | ")))
      (for ([a (in-list kinds)])
        (define others (filter (lambda (b) (not (eq? a b))) bound))
        (display
         (fill-in lemmas-aeq-swap
                  (append
                   (list
                    ;; a binder of another kind: its names are as they were
                    (cons "«PASTALTS»"
                          (apply string-append
                                 (for/list ([b (in-list others)])
                                   (format "\n                 | match goal with\n                   | Hf : ~~ In z (~a ?t) |- _ =>\n                       intro Hin; apply Hf; rewrite <- (~a_past_~a a b t); exact Hin\n                   end"
                                           (names-for b) (names-for b) (ident a)))))
                    (cons "«UNSWAP»"
                          (string-join
                           (cons (format "rewrite <- ?~a_swap" (swap a))
                                 (for/list ([b (in-list others)])
                                   (format "<- ?~a_past_~a" (swap a) (ident b))))
                           ", "))
                    (cons "«SFX»" (suffix a)) (cons "«SW»" (swap a)) (cons "«NM»" (names-for a))
                    (cons "«SX»" (swap-x a)))
                   common))
         out))
      (display
       (fill-in lemmas-aeq-refl-sym
                (cons (cons "«FRESHBIND»"
                            (if (null? bound)
                                "fail"
                                (string-join
                                 (for/list ([a (in-list bound)])
                                   (format "solve [ let zz := fresh \"zz\" in\n                           let Hzz := fresh \"Hzz\" in\n                           destruct (~a (~a t)) as [zz Hzz]; ~a zz; auto with redex ]"
                                           (second (names-of-kind a)) (names-for a) bind))
                                 "\n                 | ")))
                      common))
       out)
      (for ([a (in-list bound)])
        (display (fill-in lemmas-aeq-rename
                          (append (list (cons "«SFX»" (suffix a)) (cons "«SW»" (swap a))
                                        (cons "«NM»" (names-for a))
                                        (cons "«FRESH»" (second (names-of-kind a))))
                                  common))
                 out))
      (display (fill-in lemmas-aeq-trans
                        (cons (cons "«TRANSSTEPS»"
                                    (if (null? bound)
                                        "fail"
                                        (string-join (for/list ([a (in-list bound)])
                                                       (format "~a_trans_step~a" aeq (suffix a)))
                                                     " | ")))
                              common))
               out)
      (emit "")
      ;; ---- free names ----
      ;; Written for a type with one kind of name, where the proofs are
      ;; known to go through.
      (define free-why
        (cond
          [(null? forms) "nothing is bound in it itself"]
          [(> (length kinds) 1) "it holds more than one kind of name"]
          [(for*/or ([c (in-list cases)] [k (in-list (second c))]) (sub? k))
           "it holds terms of another type with names"]
          [(for/or ([c (in-list cases)]) (> (length (filter elems? (second c))) 1))
           "a form of it holds more than one list"]
          [else #f]))
      (cond
        [free-why
         (unless (null? forms)
           (problem! #f #f "the free names of ~a are not defined: ~a" m free-why))
         (emit "(* The free names of ~a are not defined: ~a. *)" m free-why) (emit "")]
        [else
         (define a (car kinds))
         (define X (type-name a))
         (define rm (remove-of a))
         (define eqb (third (names-of-kind a)))
         (define fv (fresh-name (format "~a_fv" T)))
         (emit "(* Free names in ~a. *)" m)
         (emit "Fixpoint ~a (u : ~a) : list ~a :=" fv T X)
         (emit "  match u with")
         (for ([c (in-list cases)])
           (match-define (list ctor ks _ binding) c)
           (define ps (vars "p" (length ks)))
           (define (in-scope? i)
             (and binding (>= i (second binding)) (< i (+ (second binding) (third binding)))))
           (define parts
             (filter values
                     (for/list ([p (in-list ps)] [k (in-list ks)] [i (in-naturals)])
                       (cond
                         [(elems? k)
                          (and (ormap (lambda (x) (or (eq? x 'rec) (name-of? x a))) (cdr k))
                               (format "flat_map ~a ~a" (element-names (cdr k) a fv) p))]
                         [(and (eq? k 'rec) (in-scope? i))
                          (format "~a ~a (~a ~a)" rm (list-ref ps (first binding)) fv p)]
                         [(eq? k 'rec) (format "~a ~a" fv p)]
                         [(and binding (= i (first binding))) #f]
                         [(name-of? k a) (format "[~a]" p)]
                         [else #f]))))
           (emit "  | ~a => ~a" (app ctor ps) (if (null? parts) "[]" (string-join parts " ++ "))))
         (emit "  end.")
         (emit "")
         (define filled
           (append (list (cons "«FV»" fv) (cons "«RM»" rm) (cons "«SW»" (swap a))
                         (cons "«NM»" (names-for a)) (cons "«SX»" (swap-x a)) (cons "«X»" X)
                         (cons "«FRESH»" (second (names-of-kind a)))
                         (cons "«EQB»" eqb))
                   common))
         (display (fill-in lemmas-free filled) out)
         ;; a bound name can be any name that is not free in what it is bound in
         (for ([c (in-list cases)] #:when (fourth c))
           (match-define (list ctor ks types binding) c)
           (define ps (vars "p" (length ks)))
           (define binder (list-ref ps (first binding)))
           (define (in-scope? i)
             (and (>= i (second binding)) (< i (+ (second binding) (third binding)))))
           (define renamed
             (for/list ([p (in-list ps)] [k (in-list ks)] [i (in-naturals)])
               (cond [(= i (first binding)) "z"]
                     [(and (eq? k 'rec) (in-scope? i)) (format "(~a ~a z ~a)" (swap a) binder p)]
                     [else p])))
           (emit "Lemma ~a : forall z ~a," (fresh-name (format "aeq_~a_rename" ctor))
                 (string-join (for/list ([p (in-list ps)] [t (in-list types)]) (format "(~a : ~a)" p t)) " "))
           (for ([p (in-list ps)] [k (in-list ks)] [i (in-naturals)]
                 #:when (and (eq? k 'rec) (in-scope? i)))
             (emit "  ~~ In z (~a ~a (~a ~a)) ->" rm binder fv p))
           (emit "  ~a ~a ~a." aeq (papp ctor ps) (papp ctor renamed))
           (emit "Proof.")
           (emit "  intros z ~a; intros; ~a_ins_all." (string-join ps " ") X)
           (emit "  destruct (~a_spec z ~a); [ subst; rewrite ?~a_same; apply ~a_refl | ]."
                 eqb binder (swap a) aeq)
           (emit "  match goal with")
           (emit "  | |- ~a ?L _ =>" aeq)
           (emit "      destruct (~a (z :: ~a :: ~a L)) as [w Hw]" (second (names-of-kind a)) binder (names-for a))
           (emit "  end.")
           (emit "  ~a w;" bind)
           (emit "    first")
           (emit "      [ apply ~a_refl" aeq)
           (emit "      | rewrite ~a_swap, (~a_fresh z w ~a), ~a_left by (~a_ins_all; intuition congruence);"
                 (swap a) (swap-x a) binder (swap-x a) X)
           (emit "        apply ~a_sym; apply ~a_swap; apply ~a_swap_notfree; ~a_ins_all; intuition congruence"
                 aeq aeq aeq X)
           (emit "      | ~a_ins_all; rewrite ?~a_swap; intro K;" X (names-for a))
           (emit "        repeat match goal with")
           (emit "               | D : _ \\/ _ |- _ => destruct D")
           (emit "               | D : In _ (map _ _) |- _ => apply ~a_in_map in D" (swap-x a))
           (emit "               end;")
           (emit "        intuition congruence ].")
           (emit "Qed.")
           (emit ""))])
      (hash-set! aeq-names m aeq))
    (hash-set! defined m (list kinds swaps names aeq)))

  (let ()
    (define read
      (filter values
              (for/list ([form (in-list binding-forms)])
                (with-handlers ([unsupported?
                                 (lambda (e)
                                   (set! skipped (add1 skipped))
                                   (problem! #f #f "the binding form ~a is not exported: ~a"
                                             (strip form) (unsupported-why e))
                                   (emit "(* the binding form ~a is not exported: ~a *)" (strip form)
                                         (unsupported-why e))
                                   (emit "")
                                   #f)])
                  (read-binding form)))))
    (set! kinds-of-name (remove-duplicates (map sixth read)))
    ;; every type that holds a name of a kind that is bound, each after the
    ;; types it holds
    (for* ([group (in-list groups)] [m (in-list group)]
           #:when (and (eq? (kind m) 'inductive) (pair? (kinds-in m))))
      (define forms (filter (lambda (f) (eq? (first f) m)) read))
      (with-handlers ([unsupported?
                       (lambda (e)
                         (set! skipped (add1 skipped))
                         (problem! #f #f "the binding in ~a is not exported: ~a" m (unsupported-why e))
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
  ;; A relation with a premise said of every element of a list, `Forall
  ;; (fun e => rel ...) l`, gets an induction principle of its own: the one
  ;; Rocq derives has no hypothesis for the elements.
  (define (emit-induction rel type arity rules)
    (define each (format "Forall (fun e => ~a " rel))
    (define direct (string-append rel " "))
    (define kept (filter (lambda (r) (not (eq? (car r) 'skip))) rules))
    (define (premise l) (and (string-suffix? l " ->") (substring l 0 (- (string-length l) 3))))
    (when (for*/or ([r (in-list kept)] [l (in-list (cdr r))])
            (let ([h (premise l)]) (and h (string-prefix? h each))))
      (define name (fresh-name (format "~a_ind'" rel)))
      (define (with-P h)
        (cond [(string-prefix? h each)
               (string-append "Forall (fun e => P " (substring h (string-length each)))]
              [(string-prefix? h direct) (string-append "P " (substring h (string-length direct)))]
              [else #f]))
      (emit "Lemma ~a : forall (P : ~a)," name type)
      (for ([r (in-list kept)])
        (define ls (cdr r))
        (define binders (if (string-prefix? (car ls) "forall ") (car ls) #f))
        (define body (if binders (cdr ls) ls))
        (define conclusion (last body))
        (emit "  (~a~a~a) ->"
              (if binders (string-append binders " ") "")
              (apply string-append
                     (for/list ([l (in-list (drop-right body 1))])
                       (define h (premise l))
                       (if (with-P h) (format "~a -> ~a -> " h (with-P h)) (format "~a -> " h))))
              (string-append "P " (substring conclusion (string-length direct)))))
      (define args (for/list ([i (in-range 1 (add1 arity))]) (format "i~a" i)))
      (emit "  forall ~a, ~a ~a -> P ~a."
            (string-join args " ") rel (string-join args " ") (string-join args " "))
      (define hs (for/list ([i (in-range 1 (add1 (length kept)))]) (format "H~a" i)))
      (emit "Proof.")
      (emit "  intros P ~a. fix IH ~a. intros ~a H. destruct H."
            (string-join hs " ") (add1 arity) (string-join args " "))
      (emit "  all: [> ~a ]."
            (string-join
             (for/list ([h (in-list hs)])
               (format "eapply ~a; first [ eassumption | match goal with HF : Forall _ ?l |- Forall _ ?l => repeat match goal with HO : Forall _ l |- _ => assert_fails (constr_eq HO HF); clear HO end; induction HF; constructor; [ apply IH; assumption | assumption ] end | apply IH; assumption ]" h))
             "\n        | "))
      (emit "Qed.")
      (emit "")
      name))

  (define (attempt label c thunk)
    (with-handlers ([unsupported?
                     (lambda (e)
                       (set! skipped (add1 skipped))
                       (problem! cur-owner cur-rule "~a is not exported: ~a" label (unsupported-why e))
                       (cons 'skip (format "~a is not exported: ~a" label (unsupported-why e))))])
      (cons c (thunk))))


  ;; ---- a relation survives an exchange of names ----
  ;;
  ;; `rel_swap`: if rel holds of some terms, it holds of them with two names
  ;; exchanged throughout. Each position is exchanged as its type says: a
  ;; name, a term, or a list or tuple of those; a type with no names in it
  ;; is left alone. The proof goes rule by rule, applying the rule to its
  ;; own variables exchanged. It is written for a language with one kind of
  ;; name, and for rules whose premises are of the shapes handled below.
  (define the-kind (and (= (length kinds-of-name) 1) (hash-ref atoms (car kinds-of-name) #f)
                        (car kinds-of-name)))
  (define swappable (make-hash)) ; relation or predicate -> number of positions
  ;; a function applied: `(f x y) z` is written `(f x y z)`
  (define (applied f x)
    (if (and (string-prefix? f "(") (not (string-prefix? f "(fun ")))
        (format "(~a ~a)" (substring f 1 (sub1 (string-length f))) x)
        (format "(~a ~a)" f x)))
  (define (tuple-part e i n)
    (cond [(= n 1) e]
          [(= i (sub1 n)) (format "(snd ~a)" e)]
          [else (tuple-part (format "(fst ~a)" e) i (sub1 n))]))
  ;; the function that exchanges swA and swB in a value of a type, or #f
  ;; where there is nothing to exchange
  (define (swap-fn t)
    (define (of-parts args)
      (define fs (map swap-fn args))
      (cond [(null? args) #f]
            [(null? (cdr args)) (car fs)]
            [(ormap values fs)
             (format "(fun e => (~a))"
                     (string-join
                      (for/list ([f (in-list fs)] [i (in-naturals)])
                        (define c (tuple-part "e" i (length fs)))
                        (if f (applied f c) c))
                      ", "))]
            [else #f]))
    (match t
      [`(nt ,n)
       (define m (main-of n))
       (cond [(eq? m the-kind) (format "(~a swA swB)" (first (hash-ref atoms the-kind)))]
             [(eq? (kind m) 'alias) (swap-fn `(shape ,(car (prods-of m))))]
             [(eq? (kind m) 'inductive)
              (cond [(and (hash-ref defined m #f) (holds-kind? m the-kind))
                     (format "(~a swA swB)" (swap-of m the-kind))]
                    [(mentions-type? `(nt ,m) the-kind)
                     (give-up "exchanging names in ~a is not defined" m)]
                    [else #f])]
             [else #f])]
      [`(list ,e) (let ([f (swap-fn e)]) (and f (format "(map ~a)" f)))]
      [`(shape ,s) (of-parts (shape-args s))]
      [`(tuple ,@args) (of-parts args)]
      [_ #f]))
  ;; a type as the export wrote it, read back
  (define (parse-type str)
    (define (closing str i)
      (let loop ([j (add1 i)] [depth 1])
        (cond [(= j (string-length str)) #f]
              [(char=? (string-ref str j) #\() (loop (add1 j) (add1 depth))]
              [(char=? (string-ref str j) #\)) (if (= depth 1) j (loop (add1 j) (sub1 depth)))]
              [else (loop (add1 j) depth)])))
    (define (unparen str)
      (if (and (> (string-length str) 1) (char=? (string-ref str 0) #\()
               (eqv? (closing str 0) (sub1 (string-length str))))
          (unparen (substring str 1 (sub1 (string-length str))))
          str))
    (define (split str)
      (let loop ([i 0] [depth 0] [start 0] [acc '()])
        (cond
          [(= i (string-length str)) (reverse (cons (substring str start) acc))]
          [(char=? (string-ref str i) #\() (loop (add1 i) (add1 depth) start acc)]
          [(char=? (string-ref str i) #\)) (loop (add1 i) (sub1 depth) start acc)]
          [(and (zero? depth) (<= (+ i 3) (string-length str))
                (string=? (substring str i (+ i 3)) " * "))
           (loop (+ i 3) depth (+ i 3) (cons (substring str start i) acc))]
          [else (loop (add1 i) depth start acc)])))
    (let ([str (unparen (string-trim str))])
      (define parts (split str))
      (cond
        [(pair? (cdr parts)) `(tuple ,@(map parse-type parts))]
        [(string-prefix? str "list ") `(list ,(parse-type (substring str 5)))]
        [(for/first ([n (in-list nts)]
                     #:unless (hash-ref refines n #f)
                     #:when (equal? (hash-ref type-names n #f) str))
           n)
         => (lambda (n) `(nt ,n))]
        [else `(atom ,str)])))
  (define (swap-of-string str) (swap-fn (parse-type str)))
  (define (underscores k) (string-join (for/list ([_ (in-range k)]) "_") " "))
  ;; exchanges the names in every hypothesis that is a relation known to
  ;; survive it
  (define (swap-forward)
    (if (zero? (hash-count swappable))
        "idtac"
        (format "repeat match goal with\n           ~a\n           end; intros"
                (string-join
                 (for/list ([(r k) (in-hash swappable)])
                   (format "| Hx : ~a ~a |- _ => apply (~a_swap swA swB) in Hx; revert Hx" r (underscores k) r))
                 "\n           "))))
  (define (swap-element)
    (string-join
     (cons "exact He"
           (for/list ([(r k) (in-hash swappable)])
             (format "apply (~a_swap swA swB) in He; exact He" r)))
     " | "))

  ;; the predicates for nonterminals within another
  ;; Those within the same nonterminal can mention each other, so they are
  ;; one mutual definition.
  ;; In the order the types were defined in, so that a predicate on terms
  ;; can mention one on types (`v ↑ W`).
  (for ([m (in-list (apply append groups))])
    (define within (filter (lambda (n) (eq? (hash-ref refines n #f) m)) nts))
    (define preds-whole? #t)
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
                  #:end? (= k (sub1 (length within))))
      (when (ormap (lambda (r) (eq? (car r) 'skip)) rules) (set! preds-whole? #f)))
    ;; a predicate survives an exchange of names: by induction on the term,
    ;; for the predicates of one type together
    (define S (and the-kind (pair? within) preds-whole?
                   (with-handlers ([unsupported? (lambda (e) #f)]) (swap-fn `(nt ,m)))))
    (when S
      (define preds (for/list ([n (in-list within)]) (hash-ref pred-names n)))
      (define T (type-name m))
      (define all (fresh-name (format "~a_swap_all" (car preds))))
      (define t-ind
        (and (regexp-match? (regexp (string-append "Lemma " (regexp-quote T) "_ind' "))
                            (get-output-string out))
             (format " using ~a_ind'" T)))
      (emit "#[local] Hint Constructors ~a : redex_swap." (string-join preds " "))
      (emit "Lemma ~a : forall swA swB u," all)
      (emit "  ~a."
            (string-join (for/list ([q (in-list preds)]) (format "(~a u -> ~a ~a)" q q (applied S "u"))) " /\\ "))
      (emit "Proof.")
      (emit "  intros swA swB u. induction u~a; repeat split; intro Hp;" (or t-ind ""))
      (emit "    repeat match goal with")
      (for ([q (in-list preds)])
        (emit "           | Hq : ~a ?t |- _ => tryif is_var t then fail else (inversion Hq; subst; clear Hq)" q))
      (emit "           end;")
      (emit "    repeat match goal with D : _ /\\ _ |- _ => destruct D end; simpl;")
      (emit "    solve [ eauto 7 with redex_swap")
      (emit "          | econstructor; rewrite ?Forall_map; rewrite Forall_forall in *; intros e He;")
      (emit "            repeat match goal with Hq : forall x, In x _ -> _ |- _ => specialize (Hq e He) end;")
      (emit "            simpl in *; repeat match goal with D : _ /\\ _ |- _ => destruct D end;")
      (emit "            eauto 7 with redex_swap ].")
      (emit "Qed.")
      (for ([q (in-list preds)])
        (emit "Lemma ~a_swap : forall swA swB u, ~a u -> ~a ~a." q q q (applied S "u"))
        (emit "Proof. intros swA swB u. apply ~a. Qed." all)
        (hash-set! swappable q 1))
      (emit "")))

  ;; ---- what a derivation says about a term of a given form ----
  ;;
  ;; For a relation that holds up to bound names, `inversion` on a
  ;; derivation does not give the rule for the term's form: the derivation
  ;; may end in the rule for bound names. So for each constructor C there is
  ;; a lemma, `rel_inv_C`: a derivation about `C p ...` gives the premises
  ;; of one of the rules for C, said of p ... themselves. It is proved
  ;; through the whole derivation, moving each premise from a term that
  ;; differs in bound names back to the one asked about.
  ;;
  ;; That move is only possible where a premise is itself a relation that
  ;; holds up to bound names, about the constructor's parts as they are. A
  ;; constructor that binds, or holds a list, or a rule that says more of a
  ;; part (that it is a value, or what it is inside a larger term), is left
  ;; to be done by hand, and no lemma is written for it.
  (define alpha-rules (make-hash)) ; relation -> its rule for bound names
  (define (identifier-tokens str) (regexp-match* #px"(?:\\p{L}|_)(?:\\p{L}|\\p{N}|_|')*" str))
  (define (rename-tokens str names) ; names: hash from identifier to identifier
    (regexp-replace* #px"(?:\\p{L}|_)(?:\\p{L}|\\p{N}|_|')*" str (lambda (tok) (hash-ref names tok tok))))
  ;; "f a (g b) c" -> '("f" "a" "(g b)" "c"), with one pair of outer parentheses taken off first
  (define (application-parts str)
    (define inner
      (if (and (> (string-length str) 1) (char=? (string-ref str 0) #\()
               (char=? (string-ref str (sub1 (string-length str))) #\))
               ;; the first parenthesis closes at the end
               (let loop ([i 1] [depth 1])
                 (cond [(= i (sub1 (string-length str))) #t]
                       [(char=? (string-ref str i) #\() (loop (add1 i) (add1 depth))]
                       [(char=? (string-ref str i) #\)) (and (> depth 1) (loop (add1 i) (sub1 depth)))]
                       [else (loop (add1 i) depth)])))
          (substring str 1 (sub1 (string-length str)))
          str))
    (let loop ([chars (string->list inner)] [depth 0] [current '()] [parts '()])
      (define (flush) (if (null? current) parts (cons (list->string (reverse current)) parts)))
      (cond
        [(null? chars) (reverse (flush))]
        [(and (char=? (car chars) #\space) (zero? depth)) (loop (cdr chars) depth '() (flush))]
        [else
         (loop (cdr chars)
               (cond [(memv (car chars) '(#\( #\[)) (add1 depth)]
                     [(memv (car chars) '(#\) #\])) (sub1 depth)]
                     [else depth])
               (cons (car chars) current) parts)])))
  (define (emit-inversions rel types rules rule-parts)
    (define alpha-type-names
      (for/list ([(m a) (in-hash aeq-names)]) (type-name m)))
    (define (alpha-position? t)
      (match t [`(nt ,n) (and (hash-ref aeq-names (main-of n) #f) #t)] [_ #f]))
    (define all-exported? (for/and ([r (in-list rules)]) (not (eq? (car r) 'skip))))
    (define parts ; (list constructor variables premises arguments), without the rule for bound names
      (for/list ([r (in-list rules)] #:when (hash-ref rule-parts (car r) #f))
        (cons (car r) (hash-ref rule-parts (car r)))))
    ;; the constructors of a type that neither bind nor hold a list: name and number of parts
    (define (plain-constructors m)
      (for/list ([p (in-list (prods-of m))]
                 #:unless (hash-ref binding-constructors (hash-ref constructors (cons m p)) #f)
                 #:unless (for/or ([a (in-list (if (pair? p) (shape-args p) '()))])
                            (match a [`(list ,_) #t] [_ #f])))
        (cons (hash-ref constructors (cons m p))
              (cond [(pair? p) (length (shape-args p))]
                    [(literal? p) 0]
                    [else 1]))))
    ;; the position the rules are about: the first that holds up to bound
    ;; names where every rule has a constructor
    (define principal
      (for/first ([t (in-list types)] [i (in-naturals)]
                  #:when (alpha-position? t)
                  #:when (let ([cs (map (lambda (p) (hash-ref constructors (cons (main-of (cadr t)) p)))
                                        (prods-of (main-of (cadr t))))])
                           (for/and ([r (in-list parts)])
                             (member (car (application-parts (list-ref (fourth r) i))) cs))))
        i))
    (when (and all-exported? principal (pair? parts))
      (define n (length types))
      (define m (main-of (cadr (list-ref types principal))))
      (define aeq (hash-ref aeq-names m))
      (define others (for/list ([i (in-range n)] #:unless (= i principal)) i))
      (define (a i) (format "a~a" (add1 i)))
      ;; ---- a constructor that binds ----
      ;; What a rule says of the bound name and the body cannot be moved to
      ;; another name and body by an argument that fits every judgment. So
      ;; the lemma gives the rule's own term, equal to the one asked about
      ;; up to bound names, with the premises as the rule has them.
      ;; The same is the lemma for any other form where a rule is not of a
      ;; shape whose premises can be moved.
      (define (emit-inversion-up-to C arity)
        (define ps (for/list ([j (in-range 1 (add1 arity))]) (format "p~a" j)))
        (define term (if (null? ps) C (format "(~a ~a)" C (string-join ps " "))))
        (define cases
          (for/list ([r (in-list parts)]
                     #:when (equal? (car (application-parts (list-ref (fourth r) principal))) C))
            (match-define (list _ vars hyps args) r)
            (define names (make-hash))
            (define (variable? str) (and (assoc str vars) #t))
            ;; a position that does not hold up to bound names, with a
            ;; variable not met yet, is that variable; anything else is an
            ;; equation, up to bound names where the position holds so
            (define equations
              (filter values
                      (for/list ([i (in-list others)])
                        (define pattern (list-ref args i))
                        (cond
                          [(and (variable? pattern) (not (hash-ref names pattern #f))
                                (not (alpha-position? (list-ref types i))))
                           (hash-set! names pattern (a i))
                           #f]
                          [else (cons i pattern)]))))
            (define existentials
              (for/list ([v (in-list vars)] #:unless (hash-ref names (car v) #f))
                (format "(~a : ~a)" (car v) (cdr v))))
            (define conjuncts
              (append
               (list (format "~a ~a ~a" aeq term (rename-tokens (list-ref args principal) names)))
               (for/list ([e (in-list equations)])
                 (if (alpha-position? (list-ref types (car e)))
                     (format "~a ~a ~a" (hash-ref aeq-names (main-of (cadr (list-ref types (car e)))))
                             (a (car e)) (rename-tokens (cdr e) names))
                     (format "~a = ~a" (a (car e)) (rename-tokens (cdr e) names))))
               (for/list ([h (in-list hyps)]) (rename-tokens h names))))
            (format "~a~a"
                    (if (null? existentials) "" (format "exists ~a, " (string-join existentials " ")))
                    (string-join conjuncts " /\\ "))))
        (define lemma (fresh-name (format "~a_inv_~a" rel C)))
        (define k (length cases))
        (define (pick j)
          (string-join (append (for/list ([_ (in-range j)]) "right")
                               (if (< j (sub1 k)) '("left") '())
                               '("idtac"))
                       "; "))
        (define build "repeat match goal with |- exists _, _ => eexists | |- _ /\\ _ => split end")
        (if (null? (append others ps))
            (emit "Lemma ~a :" lemma)
            (emit "Lemma ~a : forall ~a," lemma (string-join (append (map a others) ps) " ")))
        (emit "  ~a ->"
              (string-join (cons rel (for/list ([i (in-range n)]) (if (= i principal) term (a i)))) " "))
        (if (null? cases)
            (emit "  False.")
            (emit "  ~a." (string-join (for/list ([c (in-list cases)]) (format "(~a)" c)) "\n  \\/ ")))
        (emit "Proof.")
        (emit "  intros ~a H. remember ~a as u eqn:E. revert ~aE."
              (string-join (append (map a others) ps) " ") term
              (apply string-append (map (lambda (p) (string-append p " ")) ps)))
        (emit "  induction H; intros ~aE; try discriminate."
              (apply string-append (map (lambda (p) (string-append p " ")) ps)))
        (emit "  all: first")
        (emit "    [ (* a derivation that ends in the rule for bound names *)")
        (emit "      subst;")
        (emit "      match goal with")
        (emit "      | A : ~a ~a _ |- _ =>" aeq
              (if (null? ps) C (format "(~a ~a)" C (string-join (map (lambda (_) "_") ps) " "))))
        (emit "          let A0 := fresh \"A0\" in")
        (emit "          pose proof A as A0; inversion A; subst;")
        (emit "          specialize (IH~a ~aeq_refl);" rel
              (apply string-append (map (lambda (_) "_ ") ps)))
        (emit "          repeat match goal with")
        (emit "                 | D : False |- _ => destruct D")
        (emit "                 | D : _ \\/ _ |- _ => destruct D")
        (emit "                 | D : exists _, _ |- _ => destruct D")
        (emit "                 | D : _ /\\ _ |- _ => destruct D")
        (emit "                 end;")
        (emit "          first [ ~a ]"
              (if (zero? k)
                  "fail"
                  (string-join
                   (for/list ([j (in-range k)])
                     (format "~a; solve [ ~a;\n                    first [ solve [ etransitivity; [ exact A0 | eassumption ] ]\n                          | solve [ etransitivity; [ eassumption | eassumption ] ]\n                          | eassumption | reflexivity ] ]"
                             (pick j) build))
                   "\n                | ")))
        (emit "      end")
        (emit "    | (* a derivation that ends in a rule for this form *)")
        (emit "      inversion E; subst;")
        (emit "      first [ ~a ] ]."
              (if (zero? k)
                  "fail"
                  (string-join
                   (for/list ([j (in-range k)])
                     (format "~a; solve [ ~a; first [ eassumption | reflexivity ] ]" (pick j) build))
                   "\n            | ")))
        (emit "Qed.")
        (emit ""))
      (for ([p (in-list (prods-of m))]
            #:when (hash-ref binding-constructors (hash-ref constructors (cons m p)) #f))
        (emit-inversion-up-to (hash-ref constructors (cons m p)) (length (shape-args p))))
      (for ([c+k (in-list (plain-constructors m))])
        (define C (car c+k))
        (define ps (for/list ([j (in-range 1 (add1 (cdr c+k)))]) (format "p~a" j)))
        (define term (if (null? ps) C (format "(~a ~a)" C (string-join ps " "))))
        ;; one case for each rule about C, or #f if a rule is not of the shape the proof handles
        (define cases
          (let/ec return
            (for/list ([r (in-list parts)]
                       #:when (equal? (car (application-parts (list-ref (fourth r) principal))) C))
              (match-define (list _ vars hyps args) r)
              (define names (make-hash))
              (define (bound? v) (hash-ref names v #f))
              (define (variable? str) (and (assoc str vars) #t))
              ;; the constructor's parts are distinct variables
              (define own (cdr (application-parts (list-ref args principal))))
              (unless (and (= (length own) (length ps)) (andmap variable? own)
                           (= (length (remove-duplicates own)) (length own)))
                (return #f))
              (for ([v (in-list own)] [p (in-list ps)]) (hash-set! names v p))
              ;; each other position: a variable not met yet is that position;
              ;; anything else is an equation
              (define equations
                (filter values
                        (for/list ([i (in-list others)])
                          (define pattern (list-ref args i))
                          (cond
                            [(and (variable? pattern) (not (bound? pattern)))
                             (hash-set! names pattern (a i))
                             #f]
                            [else (cons i pattern)]))))
              ;; the variables that stand for terms equal only up to bound names
              (define moved
                (for/list ([(v _) (in-hash names)]
                           #:when (member (cdr (assoc v vars)) alpha-type-names))
                  v))
              (for ([e (in-list equations)])
                (unless (alpha-position? (list-ref types (car e)))
                  (when (for/or ([tok (in-list (identifier-tokens (cdr e)))]) (member tok moved))
                    (return #f))))
              (for ([h (in-list hyps)])
                (when (for/or ([tok (in-list (identifier-tokens h))]) (member tok moved))
                  (define parts-of-h (application-parts h))
                  (unless (and (hash-ref alpha-rules (car parts-of-h) #f)
                               (for/and ([arg (in-list (cdr parts-of-h))])
                                 (or (member arg moved)
                                     (not (for/or ([tok (in-list (identifier-tokens arg))])
                                            (member tok moved))))))
                    (return #f))))
              (define existentials
                (for/list ([v (in-list vars)] #:unless (bound? (car v)))
                  (format "(~a : ~a)" (car v) (cdr v))))
              (define conjuncts
                (append
                 (for/list ([e (in-list equations)])
                   (if (alpha-position? (list-ref types (car e)))
                       (format "~a ~a ~a" (hash-ref aeq-names (main-of (cadr (list-ref types (car e)))))
                               (a (car e)) (rename-tokens (cdr e) names))
                       (format "~a = ~a" (a (car e)) (rename-tokens (cdr e) names))))
                 (for/list ([h (in-list hyps)]) (rename-tokens h names))))
              (format "~a~a"
                      (if (null? existentials) "" (format "exists ~a, " (string-join existentials " ")))
                      (if (null? conjuncts) "True" (string-join conjuncts " /\\ "))))))
        (unless cases (emit-inversion-up-to C (cdr c+k)))
        (when cases
          (define lemma (fresh-name (format "~a_inv_~a" rel C)))
          (define lemma-args
            (for/list ([i (in-range n)]) (if (= i principal) term (a i))))
          (define k (length cases))
          ;; picks the j-th of k alternatives
          (define (pick j)
            (string-join (append (for/list ([_ (in-range j)]) "right")
                                 (if (< j (sub1 k)) '("left") '())
                                 '("idtac"))
                         "; "))
          (define (each-alternative finish)
            (if (zero? k)
                "fail"
                (string-join (for/list ([j (in-range k)]) (format "~a; solve [ ~a ]" (pick j) finish))
                             "\n              | ")))
          (define transfers
            (string-join
             (for/list ([(r rule) (in-hash alpha-rules)])
               (format "| solve [ eapply ~a; [ first [ eassumption | reflexivity ] .. | eassumption ] ]" rule))
             "\n                              "))
          (if (null? (append others ps))
              (emit "Lemma ~a :" lemma)
              (emit "Lemma ~a : forall ~a," lemma
                    (string-join (append (map a others) ps) " ")))
          (emit "  ~a ->" (string-join (cons rel lemma-args) " "))
          (if (null? cases)
              (emit "  False.")
              (emit "  ~a."
                    (string-join (for/list ([c (in-list cases)]) (format "(~a)" c)) "\n  \\/ ")))
          (emit "Proof.")
          (emit "  intros ~a H. remember ~a as u eqn:E. revert ~aE."
                (string-join (append (map a others) ps) " ") term
                (apply string-append (map (lambda (p) (string-append p " ")) ps)))
          (emit "  induction H; intros ~aE; try discriminate."
                (apply string-append (map (lambda (p) (string-append p " ")) ps)))
          (emit "  all: first")
          (emit "    [ (* a derivation that ends in the rule for bound names *)")
          (emit "      subst;")
          (emit "      match goal with A : ~a ~a _ |- _ => inversion A; subst; clear A end;" aeq
                (if (null? ps) C (format "(~a ~a)" C (string-join (map (lambda (_) "_") ps) " "))))
          (emit "      specialize (IH~a ~aeq_refl);" rel
                (apply string-append (map (lambda (_) "_ ") ps)))
          (emit "      repeat match goal with")
          (emit "             | D : False |- _ => destruct D")
          (emit "             | D : _ \\/ _ |- _ => destruct D")
          (emit "             | D : exists _, _ |- _ => destruct D")
          (emit "             | D : _ /\\ _ |- _ => destruct D")
          (emit "             end;")
          (emit "      subst;")
          (emit "      first [ ~a ]"
                (each-alternative
                 (format "repeat match goal with |- exists _, _ => eexists | |- _ /\\ _ => split end;\n                      first [ eassumption | reflexivity\n                            | solve [ repeat first [ eassumption | reflexivity | symmetry; eassumption\n                                                   | etransitivity; [ eassumption | ] ] ]\n                              ~a ]"
                         transfers)))
          (emit "    | (* a derivation that ends in a rule for this form *)")
          (emit "      inversion E; subst;")
          (emit "      first [ ~a ] ]."
                (each-alternative "repeat match goal with |- exists _, _ => eexists | |- _ /\\ _ => split end; first [ eassumption | reflexivity ]"))
          (emit "Qed.")
          (emit "")))
      ;; ---- a constructor of one list (a record) ----
      ;; A rule about it speaks of one list g of tuples, the constructor's
      ;; list being a `map` over g. Through the rule for bound names the
      ;; derivation is about another list; `redex_rebuild` gives the g for
      ;; this one, with each premise moved across.
      (for ([(C about) (in-hash list-constructors)]
            #:when (for/or ([p (in-list (prods-of m))])
                     (equal? (hash-ref constructors (cons m p) #f) C)))
        (match-define (list Q kinds) about)
        (define arity (length kinds))
        (define (starts-at? str i prefix)
          (and (<= (+ i (string-length prefix)) (string-length str))
               (string=? (substring str i (+ i (string-length prefix))) prefix)))
        ;; the parenthesis that closes the one opened at i
        (define (closing str i)
          (let loop ([j (add1 i)] [depth 1])
            (cond [(= j (string-length str)) #f]
                  [(char=? (string-ref str j) #\() (loop (add1 j) (add1 depth))]
                  [(char=? (string-ref str j) #\)) (if (= depth 1) j (loop (add1 j) (sub1 depth)))]
                  [else (loop (add1 j) depth)])))
        ;; every `(map (fun e => ...) g)` and `(flat_map (fun e => ...) g)` in a string
        (define (list-expressions str g)
          (for*/list ([i (in-range (string-length str))]
                      #:when (or (starts-at? str i "(map (fun e => ") (starts-at? str i "(flat_map (fun e => "))
                      [j (in-value (closing str i))]
                      #:when (and j (string-suffix? (substring str i (add1 j)) (format " ~a)" g))))
            (substring str i (add1 j))))
        (define (top-level-split str sep)
          (let loop ([i 0] [depth 0] [start 0] [acc '()])
            (cond
              [(= i (string-length str)) (reverse (cons (substring str start) acc))]
              [(memv (string-ref str i) '(#\( #\[)) (loop (add1 i) (add1 depth) start acc)]
              [(memv (string-ref str i) '(#\) #\])) (loop (add1 i) (sub1 depth) start acc)]
              [(and (zero? depth) (starts-at? str i sep))
               (loop (+ i (string-length sep)) depth (+ i (string-length sep))
                     (cons (substring str start i) acc))]
              [else (loop (add1 i) depth start acc)])))
        (define (part-of e i n)
          (cond [(= n 1) e]
                [(= i (sub1 n)) (format "(snd ~a)" e)]
                [else (part-of (format "(fst ~a)" e) i (sub1 n))]))
        (define (unparen str)
          (if (and (> (string-length str) 1) (char=? (string-ref str 0) #\()
                   (eqv? (closing str 0) (sub1 (string-length str))))
              (substring str 1 (sub1 (string-length str)))
              str))
        (define cases
          (let/ec return
            (for/list ([r (in-list parts)]
                       #:when (equal? (car (application-parts (list-ref (fourth r) principal))) C))
              (match-define (list _ vars hyps args) r)
              ;; the constructor's list is a map over one list variable
              (define own (application-parts (list-ref args principal)))
              (unless (= (length own) 2) (return #f))
              ;; or that variable itself, when the list is of its tuples as they are
              (define direct? (and (assoc (cadr own) vars) #t))
              (define exprs
                (if direct?
                    (list (assoc (cadr own) vars))
                    (filter (lambda (g) (pair? (list-expressions (cadr own) (car g)))) vars)))
              (unless (or direct?
                          (and (= (length exprs) 1)
                               (equal? (list-expressions (cadr own) (car (car exprs))) (list (cadr own)))
                               (starts-at? (cadr own) 0 "(map ")))
                (return #f))
              (define g (car (car exprs)))
              (define g-type (cdr (car exprs)))
              (unless (starts-at? g-type 0 "list ") (return #f))
              (define F (if direct?
                            "(fun e => e)"
                            (let ([inner (unparen (cadr own))])
                              (substring inner 4 (- (string-length inner) (string-length g) 1)))))
              ;; the parts of an element of g, and which of them the map reads
              (define n
                (length (top-level-split (unparen (substring g-type 5)) " * ")))
              (define g-parts (for/list ([i (in-range n)]) (part-of "e" i n)))
              (define read
                (if direct? g-parts (let ([body (unparen (substring (unparen F) (string-length "fun e => ")))])
                  (top-level-split body ", "))))
              (unless (and (= (length read) arity) (andmap (lambda (c) (member c g-parts)) read))
                (return #f))
              ;; the parts that are terms: these differ, up to bound names
              (define moved
                (for/list ([c (in-list read)] [k (in-list kinds)] #:when (eq? k 'rec)) c))
              (define (mentions-moved? str) (for/or ([c (in-list moved)]) (string-contains? str c)))
              (define (mentions-g? str) (and (member g (identifier-tokens str)) #t))
              (define names (make-hash))
              (define (variable? str) (and (assoc str vars) #t))
              (define equations
                (filter values
                        (for/list ([i (in-list others)])
                          (define pattern (list-ref args i))
                          (cond
                            [(and (variable? pattern) (not (hash-ref names pattern #f))
                                  (not (equal? pattern g)))
                             (hash-set! names pattern (a i))
                             #f]
                            [else (cons i pattern)]))))
              ;; elsewhere g is only mapped over, and never for the terms
              (define mapped '())
              (for ([e (in-list equations)])
                (define found (list-expressions (cdr e) g))
                (define without
                  (for/fold ([str (cdr e)]) ([x (in-list found)]) (string-replace str x "")))
                (when (or (mentions-g? without) (mentions-moved? (cdr e))) (return #f))
                (for ([x (in-list found)])
                  (unless (andmap (lambda (tok) (member tok (list "fun" "e" "fst" "snd" "map" "flat_map" g)))
                                  (identifier-tokens x))
                    (return #f)))
                (set! mapped (remove-duplicates (append mapped found))))
              ;; a premise about g says something of each element
              (define bodies
                (filter values
                        (for/list ([h (in-list hyps)])
                          (cond
                            [(not (mentions-g? h)) #f]
                            [(and (starts-at? h 0 "Forall (fun e => ")
                                  (string-suffix? h (format ") ~a" g)))
                             (define body
                               (substring h (string-length "Forall (fun e => ")
                                          (- (string-length h) (string-length g) 2)))
                             (when (mentions-moved? body)
                               (define ps-of (application-parts body))
                               (unless (and (hash-ref alpha-rules (car ps-of) #f)
                                            (for/and ([arg (in-list (cdr ps-of))])
                                              (or (member arg moved) (not (mentions-moved? arg)))))
                                 (return #f)))
                             body]
                            [else (return #f)]))))
              ;; the other premises are about nothing that moves
              (define existentials
                (for/list ([v (in-list vars)] #:unless (hash-ref names (car v) #f))
                  (format "(~a : ~a)" (car v) (cdr v))))
              (define conjuncts
                (append
                 (list (format "fields0 = ~a" (cadr own)))
                 (for/list ([e (in-list equations)])
                   (if (alpha-position? (list-ref types (car e)))
                       (format "~a ~a ~a" (hash-ref aeq-names (main-of (cadr (list-ref types (car e)))))
                               (a (car e)) (rename-tokens (cdr e) names))
                       (format "~a = ~a" (a (car e)) (rename-tokens (cdr e) names))))
                 (for/list ([h (in-list hyps)]) (rename-tokens h names))))
              ;; an element of g with what the map reads taken from k
              (define upd
                (format "(fun k e => (~a))"
                        (string-join
                         (for/list ([c (in-list g-parts)])
                           (cond [(index-of read c) => (lambda (j) (part-of "k" j arity))]
                                 [else c]))
                         ", ")))
              ;; the proof below carries one premise about the elements across
              (when (> (length bodies) 1) (return #f))
              (list (format "exists ~a, ~a" (string-join existentials " ") (string-join conjuncts " /\\ "))
                    F upd
                    (if (null? bodies) "True" (rename-tokens (car bodies) names))
                    (unparen (substring g-type 5))
                    direct?
                    (for/list ([x (in-list mapped)])
                      (cons (rename-tokens x (hash g "gnew")) (rename-tokens x (hash g "gold"))))))))
        (unless cases (emit-inversion-up-to C 1))
        (when (and cases (pair? cases))
          (define lemma (fresh-name (format "~a_inv_~a" rel C)))
          (define k (length cases))
          (define (pick j)
            (string-join (append (for/list ([_ (in-range j)]) "right")
                                 (if (< j (sub1 k)) '("left") '())
                                 '("idtac"))
                         "; "))
          (define transfers
            (string-join
             (for/list ([(r rule) (in-hash alpha-rules)])
               (format "| solve [ eapply ~a; [ first [ eassumption | reflexivity ] .. | eassumption ] ]" rule))
             " "))
          (define pairs "repeat match goal with x : (_ * _)%type |- _ => destruct x end")
          (define ands "repeat match goal with D : _ /\\ _ |- _ => destruct D end")
          (define chain
            "repeat first [ eassumption | reflexivity | symmetry; eassumption | etransitivity; [ eassumption | ] ]")
          (emit "Lemma ~a : forall ~a," lemma (string-join (append (map a others) '("fields0")) " "))
          (emit "  ~a ->"
                (string-join (cons rel (for/list ([i (in-range n)])
                                         (if (= i principal) (format "(~a fields0)" C) (a i))))
                             " "))
          (emit "  ~a." (string-join (for/list ([c (in-list cases)]) (format "(~a)" (car c))) "\n  \\/ "))
          (emit "Proof.")
          (emit "  intros ~a H. remember (~a fields0) as u eqn:E. revert fields0 E."
                (string-join (append (map a others) '("fields0")) " ") C)
          (emit "  induction H; intros fields0 E; try discriminate.")
          ;; one goal for each rule about this form, then the rule for bound names
          (for ([j (in-range k)])
            (emit "  - inversion E; subst; ~a;" (pick j))
            (emit "    solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\\ _ => split end;")
            (emit "            first [ eassumption | reflexivity | exact I ] ]."))
          (emit "  - (* a derivation that ends in the rule for bound names: it is about another")
          (emit "       list, and this one's is rebuilt from it *)")
          (emit "    subst.")
          (emit "    match goal with A : ~a (~a _) _ |- _ => inversion A; subst; clear A end." aeq C)
          (emit "    specialize (IH~a _ eq_refl)." rel)
          (emit "    repeat match goal with")
          (emit "           | D : False |- _ => destruct D")
          (emit "           | D : _ \\/ _ |- _ => destruct D")
          (emit "           | D : exists _, _ |- _ => destruct D")
          (emit "           | D : _ /\\ _ |- _ => destruct D")
          (emit "           end;")
          (emit "    subst;")
          (emit "    first")
          (for ([c (in-list cases)] [j (in-naturals)])
            (match-define (list _ F upd P G direct? mapped) c)
            (emit "      ~a match goal with" (if (zero? j) "[" "|"))
            (cond
              [direct?
               (emit "        | HF0 : Forall2 _ ?lst ?gold |- _ =>")
               (emit "            assert (HF2 : Forall2 ~a lst (map ~a gold)) by (rewrite map_id; exact HF0);" Q F)]
              [else
               (emit "        | HF2 : Forall2 _ ?lst (map _ ?gold) |- _ =>")])
            (when (equal? P "True")
              (emit "            assert (HA0 : Forall (fun _ : ~a => True) gold) by (apply Forall_forall; auto);" G))
            (emit "            match goal with")
            (emit "            | HA : Forall ?Pold gold |- _ =>")
            (emit "                assert (L1 : forall k (e : ~a), ~a k (~a e) -> ~a (~a k e) = k)" G Q F F upd)
            (emit "                  by (intros k e _; ~a; reflexivity);" pairs)
            (emit "                assert (L2 : forall k (e : ~a), ~a k (~a e) -> Pold e -> (fun e => ~a) (~a k e))" G Q F P upd)
            (emit "                  by (intros k e HQ HP; ~a; simpl in *; ~a; subst;" pairs ands)
            (emit "                      repeat match goal with |- _ /\\ _ => split end;")
            (emit "                      first [ eassumption | exact I ~a ]);" transfers)
            (emit "                destruct (redex_rebuild gold lst ~a ~a" F upd)
            (emit "                            ~a" Q)
            (emit "                            Pold (fun e => ~a) L1 L2 HF2 HA) as [gnew [El [HPg Hrel]]];" P)
            (when direct? (emit "                rewrite map_id in El;"))
            (for ([m (in-list mapped)] [i (in-naturals 1)])
              (emit "                assert (Hm~a : ~a = ~a)" i (car m) (cdr m))
              (emit "                  by (clear - Hrel; induction Hrel as [| e1 e2 r1 r2 [k [HQ He]] _ IHr]; simpl;")
              (emit "                      [ reflexivity | subst; ~a; simpl in *; ~a; subst; congruence ]);" pairs ands))
            (emit "                ~a;" (pick j))
            (emit "                solve [ repeat match goal with |- exists _, _ => eexists | |- _ /\\ _ => split end;")
            (emit "                        first [ exact El | exact HPg | eassumption | reflexivity | exact I | congruence")
            (emit "                              | solve [ ~a~a ] ] ]"
                  (apply string-append
                         (for/list ([_ (in-list mapped)] [i (in-naturals 1)]) (format "rewrite ?Hm~a; " i)))
                  chain)
            (emit "            end")
            (emit "        end"))
          (emit "      ].")
          (emit "Qed.")
          (emit "")))))


  (define (emit-swap rel types lines rule-parts ind alpha)
    (define (fail why [report? #t])
      (when report?
        (problem! cur-owner cur-rule "~a_swap, that it survives an exchange of names, is not proved: ~a"
                  rel why))
      (emit "(* ~a_swap is not stated: ~a. *)" rel why) (emit ""))
    (set! cur-rule #f)
    (let/ec return
      (unless the-kind (return (void)))
      (unless (for/and ([r (in-list lines)]) (not (eq? (car r) 'skip)))
        (return (fail "a rule is not exported" #f)))
      (with-handlers ([unsupported? (lambda (e) (fail (unsupported-why e)))])
        (define sx (first (hash-ref atoms the-kind)))
        (define sx-fn (format "(~a swA swB)" sx))
        (define fns (map (lambda (t) (swap-of-string (type->string t))) types))
        (define n (length types))
        (define scripts
          (for/list ([r (in-list lines)] [k (in-naturals 1)])
            (set! cur-rule k)
            (match-define (list vars hyps args) (hash-ref rule-parts (car r)))
            (define fn-of (make-hash))
            (for ([v (in-list vars)])
              (when (member (car v) '("swA" "swB" "Hrel0" "K0" "Hx" "He" "Kx" "e"))
                (give-up "a rule has a variable named ~a" (car v)))
              (hash-set! fn-of (car v) (swap-of-string (cdr v))))
            (define (inert? str)
              (not (for/or ([tok (in-list (identifier-tokens str))]) (hash-ref fn-of tok #f))))
            (define (variable? str) (and (assoc str vars) #t))
            (define (relation? str)
              (define head (car (application-parts str)))
              (or (equal? head rel) (and (hash-ref swappable head #f) #t)))
            (for ([str (in-list (append hyps args))])
              (when (or (string-contains? str "concat") (string-contains? str "\""))
                (give-up "the rule ~a flattens a list of lists or names a literal" (car r))))
            (for ([h (in-list hyps)])
              (define (bad) (give-up "the rule ~a has the premise ~a" (car r) h))
              (cond
                [(inert? h) (void)]
                [(string-prefix? h "Forall (fun e => ")
                 (define body (substring h (string-length "Forall (fun e => ")))
                 (unless (and (not (string-contains? body "Forall")) (relation? body)) (bad))]
                [(let ([ps (application-parts (if (string-prefix? h "~ ") (substring h 2) h))])
                   (and (= (length ps) 3) (equal? (car ps) "In") (variable? (second ps))
                        (not (hash-ref fn-of (second ps)))
                        (regexp-match #rx"^\\(map fst ([^ ()]+)\\)$" (third ps))))
                 ;; a part of each element that has no names in it: as it was
                 => (lambda (m)
                      (define g (assoc (second m) vars))
                      (define t (and g (parse-type (cdr g))))
                      (unless (match t
                                [`(list (tuple ,parts ... ,_)) (not (ormap swap-fn parts))]
                                [_ #f])
                        (bad)))]
                [(string-prefix? h "~ In ")
                 (define ps (application-parts (substring h 2)))
                 (unless (and (= (length ps) 3) (variable? (second ps)) (variable? (third ps))
                              (equal? (hash-ref fn-of (second ps)) sx-fn)
                              (equal? (hash-ref fn-of (third ps)) (format "(map ~a)" sx-fn)))
                   (bad))]
                [(string-prefix? h "In ")
                 (define ps (application-parts h))
                 (unless (and (= (length ps) 3) (variable? (third ps))) (bad))]
                [(regexp-match #rx"^([^ ]+) <> ([^ ]+)$" h)
                 => (lambda (m)
                      (unless (and (variable? (second m)) (variable? (third m))
                                   (equal? (hash-ref fn-of (second m)) sx-fn)
                                   (equal? (hash-ref fn-of (third m)) sx-fn))
                        (bad)))]
                [(relation? h) (void)]
                [else (bad)]))
            (list (car r)
                  (for/list ([v (in-list vars)])
                    (define f (hash-ref fn-of (car v)))
                    (if f (applied f (car v)) (car v))))))
        (define is (for/list ([i (in-range 1 (add1 n))]) (format "i~a" i)))
        (unless (ormap values fns) (return (void)))
        (emit "Lemma ~a_swap : forall swA swB ~a," rel (string-join is " "))
        (emit "  ~a ~a ->" rel (string-join is " "))
        (emit "  ~a ~a." rel
              (string-join (for/list ([i (in-list is)] [f (in-list fns)]) (if f (applied f i) i)) " "))
        (emit "Proof.")
        (emit "  intros swA swB ~a Hrel0. induction Hrel0~a." (string-join is " ")
              (if ind (format " using ~a" ind) ""))
        (for ([s (in-list scripts)])
          (emit "  - ~a;" (swap-forward))
          (emit "    pose proof (~a) as K0; redex_maps;"
                (string-join (cons (car s) (cadr s)) " "))
          (emit "    apply K0; clear K0;")
          (emit "    first [ eassumption")
          (emit "          | rewrite ?Forall_map;")
          (emit "            match goal with")
          (emit "            | HF : Forall _ ?g |- Forall _ ?g =>")
          (emit "                solve [ eapply Forall_impl; [ | exact HF ]; intros e He; first [ ~a ] ]"
                (swap-element))
          (emit "            end")
          (emit "          | intro Kx; apply ~a_inj in Kx; contradiction" sx)
          (emit "          | intro Kx; apply ~a_in_swap in Kx; contradiction" sx)
          (emit "          | match goal with Hx : In ?e ?l |- In _ (map ?F ?l) => exact (in_map F l e Hx) end ]."))
        (when alpha
          (emit "  - eapply ~a; [ first [ ~a ]; eassumption .. | eassumption ]." alpha
                (string-join (for/list ([(m q) (in-hash aeq-names)]) (format "apply ~a_swap" q)) " | ")))
        (emit "Qed.")
        (emit "")
        (hash-set! swappable rel n))))

  ;; judgments and metafunctions, in the order they were defined
  (for ([s (in-list sets)])
    (match-define (list name kind _ contract rules) s)
    (define rel (hash-ref relation-names name))
    (define type
      (with-handlers ([unsupported? (lambda (e) e)])
        (string-join (append (map (lambda (t) (type->string t #t)) (contract-types s)) '("Prop"))
                     " -> ")))
    (define rule-parts (make-hash)) ; a rule's constructor -> (list variables premises arguments)
    (cond
      [(unsupported? type)
       (set! skipped (add1 skipped))
       (problem! name #f "it is not exported: ~a" (unsupported-why type))
       (emit "(* ~a is not exported: ~a *)" (if (eq? kind 'judgment) name kind) (unsupported-why type))
       (emit "")]
      [else
       (set! cur-owner name)
       (define lines
         (for/list ([r (in-list rules)] [k (in-naturals 1)])
           (set! cur-rule k)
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
                      (let ([why (hash-ref broken (cons name k) #f)]) (when why (give-up "~a" why)))
                      (define position-types (contract-types s))
                      (define args #f)
                      (translate-rule
                       (cons conclusion premises) premises
                       (lambda (tr tr-premise)
                         (unless (= (length (cdr conclusion)) (length position-types))
                           (give-up "~a is given ~a terms" name (length (cdr conclusion))))
                         (set! args (map tr (cdr conclusion) position-types))
                         (string-join (cons rel args) " "))
                       (lambda (vars hyps)
                         (hash-set! rule-parts c (list vars hyps args))))))))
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
       (emit-rules rel type (append lines alpha))
       (set! cur-rule #f)
       (define ind (emit-induction rel type (length types) (append lines alpha)))
       (unless (null? alpha)
         (hash-set! alpha-rules rel (car (car alpha)))
         (emit-inversions rel types lines rule-parts))
       (emit-swap rel types lines rule-parts (and (string? ind) ind)
                  (and (pair? alpha) (car (car alpha))))]))
  (when (> skipped 0)
    (emit "(* ~a part~a of the model ~a not exported; see the comments above. *)"
          skipped (if (= skipped 1) "" "s") (if (= skipped 1) "is" "are")))
  (get-output-string out))
