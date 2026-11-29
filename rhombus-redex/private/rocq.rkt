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
(require racket/list racket/string racket/match)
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
    (define list-of (make-hasheq))    ; variable under `...` -> its list, an expression
    (define compounds (make-hash))    ; a compound under `...` -> its list variable
    (define counter 0)
    (define (declare! name type)
      (define str (type->string type))
      (define old (assoc name vars))
      (cond [(not old) (set! vars (cons (cons name str) vars))]
            [(equal? (cdr old) str) (void)]
            [else (give-up "~a is used at two types, ~a and ~a" name (cdr old) str)]))
    (define (new-var type)
      (set! counter (add1 counter))
      (define name (format "r~a" counter))
      (declare! name type)
      name)

    ;; compounds under an ellipsis are found first, so that `x ...` beside
    ;; `(x T) ...` can be read as the first parts of the same list
    (define (scan p)
      (when (pair? p)
        (let loop ([p p])
          (match p
            [(list* (? pair? sub) (? ellipsis?) rest)
             (unless (hash-ref compounds sub #f)
               (unless (and (= (length sub) 2) (andmap symbol? sub) (andmap var-prefix sub)
                            (not (hash-ref functions (car sub) #f)))
                 (give-up "~a ... is more than a pair of variables under an ellipsis" sub))
               (define l (string-append (apply string-append (map var-name sub)) "s"))
               (hash-set! compounds sub l)
               (declare! l `(list (shape ,(map (lambda (v) (var-prefix v)) sub))))
               (for ([v (in-list sub)] [proj '("fst" "snd")])
                 (when (hash-ref list-of v #f)
                   (give-up "~a is under an ellipsis in two different ways" v))
                 (hash-set! list-of v (format "(map ~a ~a)" proj l))))
             (loop rest)]
            [(cons x rest) (scan x) (loop rest)]
            [_ (void)]))))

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
        [(hash-ref list-of p #f)
         (give-up "~a is used both under an ellipsis and on its own" p)]
        [(eq? prefix 'any) (declare! (var-name p) type) (var-name p)]
        [else
         (define name (var-name p))
         (define own `(nt ,prefix))
         (define wanted (match type [`(nt ,n) n] [_ #f]))
         (cond
           ;; a v where a t is expected: a t, with the condition that it is a v
           [(hash-ref refines prefix #f)
            (declare! name own)
            (define c (format "~a ~a" (hash-ref pred-names prefix) name))
            (unless (member c conditions) (set! conditions (cons c conditions)))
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
      (cond
        [(and (pair? x) (hash-ref compounds x #f))
         => (lambda (l)
              (unless (match (unfold elem)
                        [`(shape ,s) (= (length (shape-args s)) 2)]
                        [_ #f])
                (give-up "~a ... where the elements are ~a" x (type->string elem)))
              l)]
        [(pair? x) (give-up "~a ... is not something this can export" x)]
        [(hash-ref list-of x #f)]
        [(var-prefix x)
         (define l (string-append (var-name x) "s"))
         (declare! l `(list ,(if (eq? (var-prefix x) 'any) elem `(nt ,(var-prefix x)))))
         l]
        [else (give-up "~a ... repeats something that is not a variable" x)]))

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

    (for-each scan patterns)
    (define conclusion (goal tr tr-premise))
    (define hyps (map tr-premise premises))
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
  (emit "From Stdlib Require Import String List.")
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
  (define (emit-binding form)
    (define shape (strip form))
    (define m
      (or (for/first ([n (in-list mains)]
                      #:when (and (eq? (kind n) 'inductive) (member shape (prods-of n))))
            n)
          (give-up "it is not written as a production")))
    ;; the name that binds, and how many arguments come before the part it binds in
    (define-values (binder scope-start scope-length)
      (let loop ([f form] [before 0])
        (match f
          [(list* part '#:refers-to (? symbol? x) _)
           (values x before (length (shape-leaves (list part))))]
          [(list* _ '#:refers-to _) (give-up "its ~~refers_to is more than one name")]
          [(cons part rest) (loop rest (+ before (length (shape-leaves (list part)))))]
          ['() (give-up "it has no ~~refers_to")])))
    (define leaves (shape-leaves shape))
    (define binder-at
      (or (index-of leaves binder) (give-up "~a is not one of its parts" binder)))
    (define atom (list-ref leaves binder-at))
    (unless (and (nt? atom) (eq? (kind atom) 'atom))
      (give-up "~a is not a variable" binder))
    (define eqb
      (match (hash-ref builtins (car (prods-of atom)))
        ["string" "String.eqb"] ["nat" "Nat.eqb"]
        [other (give-up "names of type ~a cannot be compared" other)]))
    (when (> (length (filter (lambda (g) (memq m g)) groups)) 0)
      (when (> (length (car (filter (lambda (g) (memq m g)) groups))) 1)
        (give-up "~a is defined together with other types" m)))
    (when (for/or ([f (in-list binding-forms)] #:unless (eq? f form))
            (member (strip f) (prods-of m)))
      (give-up "~a has more than one binding form" m))
    ;; each argument of each constructor: 'rec, 'name or 'other
    (define (arg-kind t)
      (match t
        [`(nt ,n) #:when (eq? (main-of n) m) 'rec]
        [`(nt ,n) #:when (eq? n atom) 'name]
        [_ (when (or (mentions-type? t m) (mentions-type? t atom))
             (give-up "~a holds names inside a ~a" m (type->string t)))
           'other]))
    (define cases ; (list constructor kinds binding?)
      (for/list ([p (in-list (prods-of m))])
        (define args (if (pair? p) (shape-args p) (if (literal? p) '() (list (leaf-type p)))))
        (list (hash-ref constructors (cons m p)) (map arg-kind args) (map type->string args)
              (equal? p shape))))
    (define T (type-name m))
    (define X (type-name atom))
    (define swap-x (fresh-name (format "~a_swap" X)))
    (define swap (fresh-name (format "~a_swap" T)))
    (define names (fresh-name (format "~a_names" T)))
    (define aeq (fresh-name (format "~a_aeq" T)))
    (define (vars prefix n) (for/list ([i (in-range 1 (add1 n))]) (format "~a~a" prefix i)))
    (define (app c args) (if (null? args) c (format "~a ~a" c (string-join args " "))))
    (define (papp c args) (if (null? args) c (format "(~a ~a)" c (string-join args " "))))

    (emit "(* Binding: ~a. *)" (string-join (map (lambda (x) (format "~a" x)) shape) " "))
    (emit "Definition ~a (a b c : ~a) : ~a :=" swap-x X X)
    (emit "  if ~a c a then b else if ~a c b then a else c." eqb eqb)
    (emit "")
    (emit "Fixpoint ~a (a b : ~a) (u : ~a) : ~a :=" swap X T T)
    (emit "  match u with")
    (for ([c (in-list cases)])
      (match-define (list ctor kinds _ _) c)
      (define ps (vars "p" (length kinds)))
      (emit "  | ~a => ~a" (app ctor ps)
            (app ctor (for/list ([p (in-list ps)] [k (in-list kinds)])
                        (case k
                          [(rec) (format "(~a a b ~a)" swap p)]
                          [(name) (format "(~a a b ~a)" swap-x p)]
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
          (if (eq? k 'rec) (format "~a ~a" names p) (format "[~a]" p))))
      (emit "  | ~a => ~a" (app ctor ps) (if (null? parts) "[]" (string-join parts " ++ "))))
    (emit "  end.")
    (emit "")
    (emit "Inductive ~a : ~a -> ~a -> Prop :=" aeq T T)
    (for ([c (in-list cases)])
      (match-define (list ctor kinds types binding?) c)
      (define ps (vars "p" (length kinds)))
      ;; the other side: its own name where the two may differ
      (define qs
        (for/list ([p (in-list ps)] [k (in-list kinds)] [i (in-naturals)])
          (if (or (eq? k 'rec) (and binding? (= i binder-at)))
              (string-append "q" (substring p 1))
              p)))
      (define in-scope?
        (lambda (i) (and binding? (>= i scope-start) (< i (+ scope-start scope-length)))))
      (when binding?
        (for ([k (in-list kinds)] [i (in-naturals)])
          (when (and (in-scope? i) (eq? k 'name))
            (give-up "a name is bound in a name"))))
      (define binders
        (append
         (if binding? (list (format "(z : ~a)" X)) '())
         (for/list ([p (in-list ps)] [q (in-list qs)] [t (in-list types)])
           (if (equal? p q) (format "(~a : ~a)" p t) (format "(~a ~a : ~a)" p q t)))))
      (define hyps
        (append
         (if binding?
             (list (format "~~ In z (~a ~a)" names (papp ctor ps))
                   (format "~~ In z (~a ~a)" names (papp ctor qs)))
             '())
         (for/list ([p (in-list ps)] [q (in-list qs)] [k (in-list kinds)] [i (in-naturals)]
                    #:when (eq? k 'rec))
           (if (in-scope? i)
               (format "~a (~a ~a z ~a) (~a ~a z ~a)" aeq
                       swap (list-ref ps binder-at) p swap (list-ref qs binder-at) q)
               (format "~a ~a ~a" aeq p q)))))
      (emit "  | ~a : ~a~a" (fresh-name (format "aeq_~a" ctor))
            (if (null? binders) "" (format "forall ~a,~a" (string-join binders " ")
                                           (if (null? hyps) " " "")))
            (if (null? hyps) (format "~a ~a ~a" aeq (papp ctor ps) (papp ctor qs)) ""))
      (unless (null? hyps)
        (for ([h (in-list hyps)]) (emit "      ~a ->" h))
        (emit "      ~a ~a ~a" aeq (papp ctor ps) (papp ctor qs))))
    (emit ".")
    (emit "")
    (hash-set! aeq-names m aeq))
  (for ([form (in-list binding-forms)])
    (with-handlers ([unsupported?
                     (lambda (e)
                       (set! skipped (add1 skipped))
                       (emit "(* the binding form ~a is not exported: ~a *)" (strip form)
                             (unsupported-why e))
                       (emit ""))])
      (emit-binding form)))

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
