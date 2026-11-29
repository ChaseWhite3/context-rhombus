#lang racket/base

(require json racket/list racket/match racket/path racket/port racket/string
         redex/reduction-semantics "model-source.rkt")
(provide top-forms languages describe language-name language-reason nonterminals pattern-example
         read-term print-term math-term native-hole make-matchers derive)

;; A file is #f for text in the module being explored. An inherited production
;; or clause head names the base module whose text its range addresses.
(struct production (pattern text range identifiers file) #:transparent)
(struct clause (names head-ranges alternatives extends? file) #:transparent)
(struct language (name clauses range reason) #:transparent)

(define (syntax-range src stx)
  (pos-range src (syntax-position stx) (syntax-span stx)))

;; Redex source locations count characters in the line-counted source port.
;; A plain input-string port reports UTF-8 byte offsets. VS Code and DOM
;; strings both use UTF-16, including two units for a supplementary character.
(define (utf16-offsets text #:bytes? [bytes? #f])
  (define offsets (make-vector (add1 (if bytes? (string-utf-8-length text) (string-length text)))))
  (for/fold ([pos 0] [units 0]) ([c (in-string text)])
    (define next (+ pos (if bytes? (char-utf-8-length c) 1)))
    (define next-units (+ units (if (> (char->integer c) #xffff) 2 1)))
    (vector-set! offsets next next-units)
    (values next next-units))
  offsets)

(define (read-production src alt)
  (define text (raw src alt))
  (define offsets (utf16-offsets text))
  (define (identifiers stx path)
    (cond
      [(identifier? stx)
       (define start (- (syntax-position stx) (syntax-position alt)))
       (list (hasheq 'nonterminal (symbol->string (syntax-e stx))
                     'patternPath (reverse path) 'range (syntax-range src stx)
                     'startOffset (vector-ref offsets start)
                     'endOffset (vector-ref offsets (+ start (syntax-span stx)))))]
      [else
       (define parts (syntax->list stx))
       (if (and (pair? parts) (not (memq (syntax-e (car parts)) '(variable-except variable-prefix))))
           (append* (for/list ([part parts] [i (in-naturals)]) (identifiers part (cons i path))))
           '())]))
  (production (syntax->datum alt) text (syntax-range src alt) (identifiers alt '()) #f))

(define special-patterns
  '(name in-hole hide-hole side-condition side-condition/hidden cross compatible-closure-context
         unquote unquote-splicing))
(define (pattern-limitation p)
  (cond
    [(list? p)
     (cond
       [(and (pair? p) (memq (car p) special-patterns))
        (format "Grammar trees do not yet support the ~a pattern." (car p))]
       [else (ormap pattern-limitation p)])]
    [(symbol? p)
     (and (not (eq? p '_)) (string-contains? (symbol->string p) "_")
          "Grammar trees do not yet support underscore-named patterns.")]
    [(or (number? p) (string? p) (boolean? p)) #f]
    [else "Grammar trees support list, identifier, string, Boolean and numeric patterns."]))

(define (read-clause src stx)
  (define xs (syntax->list stx))
  (unless (and xs (>= (length xs) 2)) (error 'grammar "Expected a nonterminal with BNF alternatives."))
  (define divider (index-where xs (lambda (x) (eq? (syntax-e x) '::=))))
  (define names (if divider (take xs divider) (or (syntax->list (car xs)) (list (car xs)))))
  (define all-rhs (if divider (drop xs (add1 divider)) (cdr xs)))
  ;; In an extended language, a leading .... keeps the base alternatives.
  (define extends? (and (pair? all-rhs) (eq? (syntax-e (car all-rhs)) '....)))
  (define rhs (if extends? (cdr all-rhs) all-rhs))
  (unless (and (pair? names) (andmap identifier? names) (or extends? (pair? rhs)))
    (error 'grammar "Each BNF clause needs nonterminal names and at least one alternative."))
  (clause (map syntax-e names) (map (lambda (s) (syntax-range src s)) names)
          (for/list ([alt (in-list rhs)]) (read-production src alt)) extends? #f))

(define (spec-paths spec)
  (match spec
    [(or (? string? p) (list 'file (? string? p))) (list p)]
    [(list 'combine-in children ...) (append-map spec-paths children)]
    [(list 'prefix-in _ child) (spec-paths child)]
    [(list (or 'only-in 'except-in 'rename-in) child _ ...) (spec-paths child)]
    [_ '()]))

(define (inherited lang file)
  (define name (path->string file))
  (struct-copy language lang
               [clauses (for/list ([c (in-list (language-clauses lang))])
                          (struct-copy clause c [file (or (clause-file c) name)]
                                       [alternatives
                                        (for/list ([a (in-list (clause-alternatives c))])
                                          (if (production-file a) a (struct-copy production a [file name])))]))]))

;; The extension's clauses come first so the module's own text leads the picker.
;; A clause without .... replaces the base nonterminal, as in Redex.
(define (extend base own)
  (define redefined (append-map clause-names own))
  (define (base-alternatives nt)
    (define c (findf (lambda (c) (memq nt (clause-names c))) base))
    (unless c (raise-user-error (format "~a uses .... but the base language does not define it." nt)))
    (clause-alternatives c))
  (append
   (append* (for/list ([c (in-list own)])
              (if (clause-extends? c)
                  (for/list ([nt (in-list (clause-names c))] [head (in-list (clause-head-ranges c))])
                    (clause (list nt) (list head) (append (base-alternatives nt) (clause-alternatives c)) #f #f))
                  (list c))))
   (for*/list ([c (in-list base)]
               #:do [(define kept (for/list ([nt (in-list (clause-names c))] [head (in-list (clause-head-ranges c))]
                                             #:unless (memq nt redefined))
                                    (cons nt head)))]
               #:when (pair? kept))
     (struct-copy clause c [names (map car kept)] [head-ranges (map cdr kept)]))))

;; A union gives each nonterminal the alternatives of every language that
;; defines it, in the order the languages are listed. A production reached
;; through two of them, such as two extensions of one base, appears once.
(define (union grammars)
  (define order '())
  (define merged (make-hasheq))
  (for* ([clauses (in-list grammars)] [c (in-list clauses)]
         [nt (in-list (clause-names c))] [head (in-list (clause-head-ranges c))])
    (define seen (hash-ref merged nt #f))
    (unless seen (set! order (cons nt order)))
    (hash-set! merged nt
               (if seen
                   (struct-copy clause seen
                                [alternatives (remove-duplicates
                                               (append (clause-alternatives seen) (clause-alternatives c))
                                               #:key production-pattern)])
                   (clause (list nt) (list head) (clause-alternatives c) #f (clause-file c)))))
  (for/list ([nt (in-list (reverse order))]) (hash-ref merged nt)))

;; (prefix L) renames every nonterminal of L, in clause heads and in patterns.
;; The displayed production is printed from the renamed pattern. Its ranges
;; still address the unprefixed source text.
(define (prefix-clauses prefix clauses)
  (define nts (append-map clause-names clauses))
  (define (rename id) (if (memq id nts) (string->symbol (format "~a~a" prefix id)) id))
  (define (prefixed a)
    (define ranges
      (for/hash ([site (in-list (production-identifiers a))])
        (values (hash-ref site 'patternPath) (hash-ref site 'range))))
    (define out (open-output-string))
    (define sites '())
    (define (emit p path qualifier?)
      (cond
        [(list? p)
         (define inner? (or qualifier? (and (pair? p) (memq (car p) '(variable-except variable-prefix)) #t)))
         (write-string "(" out)
         (for ([part (in-list p)] [i (in-naturals)])
           (unless (zero? i) (write-string " " out))
           (emit part (cons i path) inner?))
         (write-string ")" out)]
        [(and (symbol? p) (not qualifier?))
         (define start (string-length (get-output-string out)))
         (define renamed (rename p))
         (write-string (print-term renamed) out)
         (set! sites (cons (list renamed (reverse path) start (string-length (get-output-string out))) sites))]
        [else (write-string (print-term p) out)]))
    (emit (production-pattern a) '() #f)
    (define text (get-output-string out))
    (define offsets (utf16-offsets text))
    (struct-copy production a
                 [pattern (let loop ([p (production-pattern a)])
                            (cond [(and (pair? p) (memq (car p) '(variable-except variable-prefix))) p]
                                  [(list? p) (map loop p)]
                                  [else (rename p)]))]
                 [text text]
                 [identifiers
                  (for/list ([site (in-list (reverse sites))])
                    (match-define (list id path start end) site)
                    (hasheq 'nonterminal (symbol->string id) 'patternPath path
                            'range (hash-ref ranges path (production-range a))
                            'startOffset (vector-ref offsets start) 'endOffset (vector-ref offsets end)))]))
  (for/list ([c (in-list clauses)])
    (struct-copy clause c [names (map rename (clause-names c))]
                 [alternatives (map prefixed (clause-alternatives c))])))

;; Bases are followed through the source text of relative-path requires. Like
;; the rest of discovery, this never expands or runs a module.
(define (languages src [seen (list (source-path src))])
  (define forms (top-forms (source-forms src)))
  (define plain (redex-names forms 'define-language))
  (define extended (redex-names forms 'define-extended-language))
  (define unions (redex-names forms 'define-union-language))
  (define imports
    (for*/list ([form (in-list forms)]
                [spec (in-list (match (syntax->datum form) [(list 'require specs ...) specs] [_ '()]))]
                [module (in-list (spec-paths spec))])
      (cons spec module)))
  (define (imported-language id)
    (for*/or ([import (in-list imports)]
              #:do [(define file (simplify-path (path->complete-path (cdr import) (path-only (source-path src)))))]
              #:unless (member file seen)
              [lang (in-list (with-handlers ([exn:fail? (lambda (e) '())])
                               (languages (load-source file) (cons file seen))))])
      (and (memq id (imported-names (car import) (list (cdr import)) (language-name lang)))
           (inherited lang file))))
  (define (base-language id done)
    (unless (symbol? id) (raise-user-error "Expected the name of a base language."))
    (define base
      (or (findf (lambda (l) (eq? (language-name l) id)) done)
          (imported-language id)
          (raise-user-error
           (format "Grammar trees could not find the base language ~a. They follow bases defined in this file or required by a relative path."
                   id))))
    (when (language-reason base)
      (raise-user-error (format "The base language ~a is unsupported. ~a" id (language-reason base))))
    base)
  (reverse
   (for/fold ([done '()])
             ([form (in-list forms)]
              #:do [(define xs (syntax->list form))]
              #:when (and xs (>= (length xs) 2) (identifier? (cadr xs))
                          (memq (syntax-e (car xs)) (append plain extended unions))))
     (define name (syntax-e (cadr xs)))
     (define range (syntax-range src form))
     (define kind (syntax-e (car xs)))
     (cons
      (with-handlers ([exn:fail? (lambda (e) (language name '() range (exn-message e)))])
        (cond
          [(memq kind unions)
           (define clauses
             (union
              (for/list ([spec (in-list (cddr xs))])
                (match (syntax->datum spec)
                  [(? symbol? id) (language-clauses (base-language id done))]
                  [(list (? symbol? prefix) (? symbol? id))
                   (prefix-clauses prefix (language-clauses (base-language id done)))]
                  [_ (raise-user-error "Each language in define-union-language is a name or (prefix name).")]))))
           (language name clauses range (and (null? clauses) "This union names no languages."))]
          [else
           (define base
             (and (memq kind extended)
                  (base-language (and (pair? (cddr xs)) (syntax-e (caddr xs))) done)))
           (define-values (bnf trailing)
             (splitf-at (if base (cdddr xs) (cddr xs)) (lambda (s) (not (keyword? (syntax-e s))))))
           (define own (map (lambda (s) (read-clause src s)) bnf))
           (when (and (not base) (ormap clause-extends? own))
             (raise-user-error ".... can only extend a nonterminal in define-extended-language."))
           ;; Binding specifications affect substitution and α-equivalence.
           ;; Membership in a nonterminal is decided by the BNF alone.
           (define clauses (if base (extend (language-clauses base) own) own))
           (define reason
             (or (and (null? clauses) "This definition has no BNF clauses.")
                 (for*/or ([c (in-list clauses)] [alt (in-list (clause-alternatives c))])
                   (pattern-limitation (production-pattern alt)))))
           (language name clauses range reason)]))
      done))))

(define (nonterminals lang) (append-map clause-names (language-clauses lang)))

;; Only report literal symbols from the supported BNF subset. The identifiers
;; inside variable-except and variable-prefix qualify a pattern, not a term.
(define (grammar-terminals lang)
  (define patterns
    (append (nonterminals lang)
            '(any _ number natural integer real string boolean variable
                  variable-not-otherwise-mentioned hole ...)))
  (define (symbols p)
    (cond [(and (pair? p) (memq (car p) '(variable-except variable-prefix))) '()]
          [(list? p) (append-map symbols p)]
          [(and (symbol? p) (not (memq p patterns))) (list p)]
          [else '()]))
  (map print-term
       (remove-duplicates
        (for*/list ([c (in-list (language-clauses lang))] [alt (in-list (clause-alternatives c))]
                    [symbol (in-list (symbols (production-pattern alt)))])
          symbol))))

;; Build one small inhabitant of each productive nonterminal using only the
;; extracted BNF. Redex checks the requested RHS when the user opens its tree.
(struct sample (value size) #:transparent)
;; With closed?, no variable is generated, so a nonterminal gets an inhabitant
;; without one or none at all.
(define (instantiator lang literals #:closed? [closed? #f])
  (define clauses (language-clauses lang))
  (define known (make-hasheq))
  (for ([nt (in-list (nonterminals lang))]) (hash-set! known nt #f))
  (define (fresh prefix excluded)
    (for/first ([i (in-naturals)]
                #:do [(define id (if (zero? i) prefix (string->symbol (format "~a~a" prefix i))))]
                #:unless (or (member (print-term id) literals) (memq id excluded)))
      (sample id 1)))
  (define generic-variable (fresh 'x '()))
  (define (instantiate p)
    (cond [(hash-has-key? known p) (hash-ref known p)]
          [(memq p '(any _)) generic-variable]
          [(memq p '(variable variable-not-otherwise-mentioned)) (and (not closed?) generic-variable)]
          [(memq p '(number natural integer real)) (sample 0 1)]
          [(eq? p 'string) (sample "" 1)]
          [(eq? p 'boolean) (sample #t 1)]
          [(eq? p 'hole) (sample native-hole 1)]
          [(and closed? (pair? p) (memq (car p) '(variable-except variable-prefix))) #f]
          [(and (pair? p) (eq? (car p) 'variable-except)) (fresh 'x (cdr p))]
          [(and (pair? p) (eq? (car p) 'variable-prefix))
           (and (= (length p) 2) (symbol? (cadr p)) (fresh (cadr p) '()))]
          [(list? p)
           (let loop ([parts p] [items '()] [size 1])
             (cond [(> size 64) #f]
                   [(null? parts) (sample (reverse items) size)]
                   [(and (pair? (cdr parts)) (eq? (cadr parts) '...)) (loop (cddr parts) items size)]
                   [else (define item (instantiate (car parts)))
                         (and item (loop (cdr parts) (cons (sample-value item) items) (+ size (sample-size item))))]))]
          [else (sample p 1)]))
  (let loop ([fuel 32])
    (define grew? #f)
    (for ([c (in-list clauses)] #:unless (hash-ref known (car (clause-names c))))
      (define candidates (filter-map (lambda (a) (instantiate (production-pattern a))) (clause-alternatives c)))
      (when (pair? candidates)
        (define best (argmin sample-size candidates))
        (for ([nt (in-list (clause-names c))]) (hash-set! known nt best))
        (set! grew? #t)))
    (when (and grew? (> fuel 1)) (loop (sub1 fuel))))
  instantiate)

(define (production-examples lang literals)
  (define instantiate (instantiator lang literals))
  (for*/hasheq ([c (in-list (language-clauses lang))] [a (in-list (clause-alternatives c))])
    (define result (instantiate (production-pattern a)))
    (values a (and result (print-term (sample-value result))))))

;; A small term matching a pattern over the language's nonterminals. A term
;; without variables is preferred, since it cannot have a free variable.
(define (pattern-example lang pattern)
  (define literals (grammar-terminals lang))
  (for/or ([closed? '(#t #f)])
    (define result ((instantiator lang literals #:closed? closed?) pattern))
    (and result (print-term (sample-value result)))))

(define (describe-alternatives lang literals)
  (define names (map symbol->string (nonterminals lang)))
  (define examples (production-examples lang literals))
  (for*/list ([c (in-list (language-clauses lang))]
              [(nt head-range) (in-parallel (in-list (clause-names c)) (in-list (clause-head-ranges c)))]
              [a (in-list (clause-alternatives c))])
    (define pat (production-pattern a))
    (define occurrences (filter (lambda (site) (member (hash-ref site 'nonterminal) names))
                                (production-identifiers a)))
    (define entry (hasheq 'nonterminal (symbol->string nt) 'headRange head-range
                          'production (production-text a) 'range (production-range a)
                          'patternMath (math-term pat) 'occurrences occurrences
                          'premises (map (lambda (site) (hash-ref site 'nonterminal)) occurrences)
                          'repetition (and (member '... (flatten pat)) #t)))
    (define example (hash-ref examples a))
    (for/fold ([entry entry])
              ([key (in-list '(example file headFile))]
               [value (in-list (list example (production-file a) (clause-file c)))]
               #:when value)
      (hash-set entry key value))))

(define (describe lang)
  (define info (hasheq 'name (symbol->string (language-name lang)) 'range (language-range lang)
                       'nonterminals (map symbol->string (nonterminals lang))
                       'productions (for*/hasheq ([c (in-list (language-clauses lang))]
                                                  [id (in-list (clause-names c))])
                                      (values id (map production-text (clause-alternatives c))))
                       'supported (not (language-reason lang))))
  (if (language-reason lang) (hash-set info 'reason (language-reason lang))
      (let ([literals (grammar-terminals lang)])
        (hash-set* info 'terminals literals 'alternatives (describe-alternatives lang literals)))))

(define-namespace-anchor anchor)
(define native-hole (term hole))
(define (map-datum f value)
  (cond [(pair? value) (cons (map-datum f (car value)) (map-datum f (cdr value)))]
        [else (f value)]))

;; The entered term is a single datum. In particular, commas and reader
;; extensions cannot cause code from the input to be evaluated.
(define (read-single in reader)
  (parameterize ([read-accept-reader #f] [read-accept-lang #f]
                 [read-accept-graph #f] [read-accept-compiled #f])
    (define v (reader in))
    (when (eof-object? v) (error 'grammar "Enter a term to build its tree."))
    (unless (eof-object? (reader in)) (error 'grammar "Enter exactly one term."))
    v))

(define (datum->term v)
  (map-datum (lambda (x) (if (eq? x 'hole) native-hole x)) v))

(define (read-term in) (datum->term (read-single in read)))

(define (print-term v)
  (format "~s" (map-datum (lambda (x) (if (eq? x native-hole) 'hole x)) v)))

;; Compile the extracted BNF with Redex itself, alongside one fresh nonterminal
;; per RHS. This asks which source production matches a term in language mode,
;; where two bare occurrences in (e e) may match different terms. Fresh names
;; cannot shadow literals in the source or affect variable-not-otherwise-mentioned.
(define (ellipses p) (count (lambda (x) (eq? x '...)) p))
(define (structural? p)
  (and (pair? p) (list? p) (not (memq (car p) '(variable-except variable-prefix)))))

;; With several ellipses in one list, the split is found by testing elements.
;; Those element patterns get matchers of their own, keyed by their datum.
(define (element-patterns p)
  (cond [(structural? p)
         (append (if (> (ellipses p) 1) (remq* '(...) p) '())
                 (append-map element-patterns p))]
        [else '()]))

(define (make-matchers lang) (make-matchers* lang))
(define (make-matchers* lang #:elements? [elements? #f])
  (define clauses (language-clauses lang))
  (define nts (nonterminals lang))
  (define elements
    (if elements?
        (remove-duplicates (append-map (lambda (a) (element-patterns (production-pattern a)))
                                       (append-map clause-alternatives clauses)))
        '()))
  (define alts (append (append-map clause-alternatives clauses) elements))
  (define helpers (for/list ([a (in-list alts)]) (gensym 'ReflexRhs)))
  (define (pattern-of a) (if (production? a) (production-pattern a) a))
  (define g (gensym 'ReflexGrammar))
  (define ns (make-base-namespace))
  (namespace-attach-module (namespace-anchor->namespace anchor) 'redex/reduction-semantics ns)
  (define predicates
    (parameterize ([current-namespace ns])
      (namespace-require 'redex/reduction-semantics)
      (eval
       `(let ()
          (define-language ,g
            ,@(for/list ([c (in-list clauses)])
                (append (clause-names c) '(::=) (map production-pattern (clause-alternatives c))))
            ,@(for/list ([id (in-list helpers)] [a (in-list alts)])
                (list id '::= (pattern-of a))))
          (list ,@(for/list ([id (in-list (append nts helpers))]) `(redex-match? ,g ,id)))))))
  (define keyed (map cons (append nts alts) predicates))
  (define-values (by-identity by-pattern) (split-at keyed (- (length keyed) (length elements))))
  (if elements?
      (values (make-immutable-hasheq by-identity) (make-immutable-hash by-pattern))
      (make-immutable-hasheq by-identity)))

;; The language matcher has already checked the list shape. With at most one
;; repeated element, its count is determined by the list and the fixed suffix.
;; Otherwise take the first split in which earlier repetitions are shortest.
(define (list-patterns patterns term accepts-element?)
  (define size (length term))
  (define indexed (for/list ([p patterns] [i (in-naturals)]) (cons i p)))
  (cond
    [(> (ellipses patterns) 1)
     (define (fits? slot item) (accepts-element? (cdr slot) item))
     (define (then slot rest) (and rest (cons slot rest)))
     (or (let loop ([slots indexed] [items term])
           (cond [(null? slots) (and (null? items) '())]
                 [(and (pair? (cdr slots)) (eq? (cdadr slots) '...))
                  (or (loop (cddr slots) items)
                      (and (pair? items) (fits? (car slots) (car items))
                           (then (car slots) (loop slots (cdr items)))))]
                 [else (and (pair? items) (fits? (car slots) (car items))
                            (then (car slots) (loop (cdr slots) (cdr items))))]))
         (error 'grammar "Redex matched ~s but its repeated elements could not be separated." patterns))]
    [(index-of patterns '...)
     => (lambda (i) (append (take indexed (sub1 i))
                            (make-list (- size (- (length patterns) 2)) (list-ref indexed (sub1 i)))
                            (drop indexed (add1 i))))]
    [else indexed]))

(define (math-term value [charge! void])
  (define text (print-term value))
  (charge! text)
  (cond [(list? value) (hasheq 'kind "list" 'text text 'items (for/list ([v value]) (math-term v charge!)))]
        [(symbol? value) (hasheq 'kind "symbol" 'text text)]
        [else (hasheq 'kind "literal" 'text text)]))

(define (derive lang nt value [production-start #f] #:syntax [stx #f] #:offsets [offsets #f])
  (when (language-reason lang) (error 'grammar "~a" (language-reason lang)))
  (define choices
    (for*/hasheq ([c (in-list (language-clauses lang))] [id (in-list (clause-names c))])
      (values id (clause-alternatives c))))
  (unless (hash-has-key? choices nt) (error 'grammar "Unknown nonterminal ~a." nt))
  (define requested
    (and production-start
         ;; The editor cursor addresses this module's text before an inherited range.
         (or (for/or ([local? '(#t #f)])
               (findf (lambda (alt) (and (eq? local? (not (production-file alt)))
                                         (equal? production-start (hash-ref (production-range alt) 'start))))
                      (hash-ref choices nt)))
             (error 'grammar "The selected BNF alternative moved. Reopen the saved grammar."))))
  (define-values (accepts? accepts-element) (make-matchers* lang #:elements? #t))
  (define (accepts-element? pat item) ((hash-ref accepts-element pat) item))
  (define ambiguous? #f)
  (define remaining 2048)
  ;; Paths are relative to the parent grammar production. With ellipses the
  ;; same source occurrence can own several distinct term paths and branches.
  (define (children pat term pattern-path term-path stx)
    (cond
      [(hash-has-key? choices pat)
       (define child (hash-set* (visit pat term) 'patternPath (reverse pattern-path) 'termPath (reverse term-path)))
       (list (if stx
                 (let ([start (sub1 (syntax-position stx))])
                   (hash-set* child 'termStart (vector-ref offsets start)
                                    'termEnd (vector-ref offsets (+ start (syntax-span stx)))))
                 child))]
      [(and (pair? pat) (not (memq (car pat) '(variable-except variable-prefix))))
       (append* (for/list ([slot (in-list (list-patterns pat term accepts-element?))]
                           [v (in-list term)] [i (in-naturals)]
                           [part (if stx (syntax->list stx) (in-cycle '(#f)))])
                  (children (cdr slot) v (cons (car slot) pattern-path) (cons i term-path) part)))]
      [else '()]))
  (define (visit name term [root-production #f] [input-stx #f])
    (set! remaining (sub1 remaining))
    (when (negative? remaining) (error 'grammar "This term's tree exceeds 2048 nodes. Try a smaller subterm."))
    (define matching (if root-production (list root-production)
                         (filter (lambda (alt) ((hash-ref accepts? alt) term)) (hash-ref choices name))))
    (when (null? matching) (error 'grammar "Redex matched ~a but did not identify a BNF alternative." name))
    (when (pair? (cdr matching)) (set! ambiguous? #t))
    (define alt (car matching))
    (define node
      (hasheq 'nonterminal (symbol->string name) 'term (print-term term) 'math (math-term term)
              'production (production-text alt) 'range (production-range alt)
              'children (children (production-pattern alt) term '() '() input-stx)))
    (if (production-file alt) (hash-set node 'file (production-file alt)) node))
  (cond [(and requested (not ((hash-ref accepts? requested) value)))
         (hasheq 'matched #f 'message "This term does not match the selected BNF alternative.")]
        [((hash-ref accepts? nt) value)
         (define result (hasheq 'matched #t 'tree (visit nt value requested stx)))
         (if ambiguous? (hash-set result 'message "Several productions match. The tree uses the first matching alternative in source order.") result)]
        [else (hasheq 'matched #f 'message (format "This term does not match ~a in ~a." nt (language-name lang)))]))

(define (derive-text lang nt text [production-start #f])
  ;; Keep the user's spelling and whitespace available for exact highlights.
  (define in (parameterize ([port-count-lines-enabled #f]) (open-input-string text)))
  (define stx (read-single in (lambda (p) (read-syntax #f p))))
  (derive lang nt (datum->term (syntax->datum stx)) production-start
          #:syntax stx #:offsets (utf16-offsets text #:bytes? #t)))

(module+ main
  (with-handlers ([exn:fail? (lambda (ex) (eprintf "~a\n" (exn-message ex)) (exit 1))])
    (match (vector->list (current-command-line-arguments))
      [(list "list" file)
       (define src (load-source file))
       (write-json (hasheq 'languages (map describe (languages src)) 'rules (source-rules src)))]
      [(list* "derive" file name nt location)
       (define defs (languages (load-source file)))
       (define lang (findf (lambda (l) (eq? (language-name l) (string->symbol name))) defs))
       (unless lang (error 'grammar "The language ~a was not found in this file." name))
       (define start (match location
                       ['() #f]
                       [(list line character) (hasheq 'line (string->number line) 'character (string->number character))]
                       [_ (error 'grammar "Expected a production start line and character.")]))
       (write-json (derive-text lang (string->symbol nt) (port->string (current-input-port)) start))]
      [_ (error 'grammar "Expected list FILE or derive FILE LANGUAGE NONTERMINAL.")])))

(module+ test
  (require rackunit racket/file)
  (define file (make-temporary-file "reflex-grammar-~a.rkt"))
  (define (read-languages . pieces)
    (call-with-output-file file #:exists 'truncate
      (lambda (out) (display (string-append "#lang racket\r\n" (apply string-append pieces)) out)))
    (languages (load-source file)))
  (define (result lang nt text) (derive lang nt (read-term (open-input-string text))))
  (dynamic-wind
   void
   (lambda ()
     (test-case "grammar discovery reads native imports, literal BNF text and UTF-16 positions without running the model"
       (define defs (read-languages
                     "(require (rename-in redex/reduction-semantics [define-language grammar]))\r\n"
                     "(error 'test \"module initialization ran\")\r\n"
                     "'(grammar Fake (u number)) ; (grammar Comment (n number))\r\n"
                     "(begin (grammar G (n expr ::= 🦊 number)) (grammar Second [b boolean]))\r\n"))
       (check-equal? (map language-name defs) '(G Second))
       (define g (first defs))
       (check-equal? (nonterminals g) '(n expr))
       (check-equal? (hash-ref (describe g) 'terminals) '("🦊"))
       (check-equal? (hash-ref (hash-ref (describe g) 'productions) 'expr) '("🦊" "number"))
       (define t (hash-ref (result g 'expr "12") 'tree))
       (check-equal? (hash-ref t 'production) "number")
       (check-equal? (hash-ref (hash-ref t 'range) 'start) (hasheq 'line 4 'character 33)))
     (test-case "applications, binder and body occurrences, context holes and rejected terms"
       (define g (car (read-languages
                       "(require redex/reduction-semantics)\n"
                       "(define-language Lambda [e ::= x (lambda (x) e) (e e)] [x variable-not-otherwise-mentioned]\n"
                       "  [v (lambda (x) e)] [E hole (E e) (v E)] [C hole (lambda (x) C) (C e) (e C)])")))
       (define root (hash-ref (result g 'e "(lambda (a) (a b))") 'tree))
       (check-equal? (hash-ref (describe g) 'terminals) '("lambda"))
       (check-equal? (hash-ref root 'production) "(lambda (x) e)")
       (define args (hash-ref root 'children))
       (check-equal? (map (lambda (n) (hash-ref n 'nonterminal)) args) '("x" "e"))
       (check-equal? (map (lambda (n) (hash-ref n 'term)) (hash-ref (second args) 'children)) '("a" "b"))
       (check-equal? (hash-ref (hash-ref (result g 'E "((lambda (a) a) hole)") 'tree) 'production) "(v E)")
       (check-equal? (hash-ref (hash-ref (result g 'C "(lambda (a) hole)") 'tree) 'production) "(lambda (x) C)")
       (for ([bad '("lambda" "(lambda (x y) x)" "hole")])
         (check-false (hash-ref (result g 'e bad) 'matched))))
     (test-case "Redex decides overlap in source order, including repeated sequences"
       (define g (car (read-languages "(require redex)\n"
                                     "(define-language L (e x any) (x variable-not-otherwise-mentioned)"
                                     " (args (start e ... string)) (xs ((e ...) ...)))")))
       (define outcome (result g 'e "x"))
       (check-equal? (hash-ref (hash-ref outcome 'tree) 'production) "x")
       (check-regexp-match #rx"first matching" (hash-ref outcome 'message))
       (define (terms nt input)
         (map (lambda (n) (hash-ref n 'term)) (hash-ref (hash-ref (result g nt input) 'tree) 'children)))
       (check-equal? (terms 'args "(start 12 z \"end\")") '("12" "z"))
       (check-equal? (terms 'xs "(() (a) (b c))") '("a" "b" "c")))
     (test-case "a source-selected context production generates and checks its own concrete tree"
       (define g (car (read-languages
                       "(require redex/reduction-semantics)\n"
                       "(error 'model \"discovery and formation must not run the user's module\")\n"
                       "(define-language Lambda [e ::= x (lambda (x) e) (e e)] [x variable-not-otherwise-mentioned]\n"
                       "  [C ::= hole\n         (C e)\n         (e C)])")))
       (define alternatives (hash-ref (describe g) 'alternatives))
       (define a (findf (lambda (a) (equal? (hash-ref a 'production) "(C e)")) alternatives))
       (check-equal? (hash-ref a 'nonterminal) "C")
       (check-equal? (hash-ref a 'premises) '("C" "e"))
       (check-equal? (hash-ref a 'patternMath) (math-term '(C e)))
       (check-equal? (hash-ref a 'headRange) (hasheq 'start (hasheq 'line 4 'character 3)
                                                     'end (hasheq 'line 4 'character 4)))
       (check-equal? (hash-ref a 'example) "(hole x)")
       (define start (hash-ref (hash-ref a 'range) 'start))
       (check-equal? start (hasheq 'line 5 'character 9))
       (define tree (hash-ref (derive g 'C (read-term (open-input-string (hash-ref a 'example))) start) 'tree))
       (check-equal? (hash-ref tree 'range) (hash-ref a 'range))
       (check-equal? (map (lambda (n) (hash-ref n 'production)) (hash-ref tree 'children)) '("hole" "x"))
       (check-false (hash-ref (derive g 'C (read-term (open-input-string "(x hole)")) start) 'matched))
       (check-exn #rx"alternative moved" (lambda () (derive g 'e 'x start))))
     (test-case "equal subterms map to distinct nested RHS occurrences and exact UTF-16 spans"
       (define g (car (read-languages "(require redex/reduction-semantics)\r\n"
                                      "(define-language L\r\n  [e ::= (🦊 e (|e|)) x]\r\n"
                                      "  [x ::= variable-not-otherwise-mentioned])\r\n")))
       (define a (car (hash-ref (describe g) 'alternatives)))
       (define occurrences (hash-ref a 'occurrences))
       (define (fields entries . keys)
         (for/list ([entry entries]) (for/list ([k keys]) (hash-ref entry k))))
       (check-equal? (fields occurrences 'nonterminal 'patternPath 'startOffset 'endOffset)
                     '(("e" (1) 4 5) ("e" (2 0) 7 10)))
       (check-equal? (for/list ([o occurrences])
                       (define r (hash-ref o 'range))
                       (map (lambda (edge) (hash-ref (hash-ref r edge) 'character)) '(start end)))
                     '((13 14) (16 19)))
       (define input " \r\n[🦊 |z z| (|z z|)]")
       (for ([start (list #f (hash-ref (hash-ref a 'range) 'start))])
         (define children (hash-ref (hash-ref (derive-text g 'e input start) 'tree) 'children))
         (check-equal? (fields children 'term 'patternPath 'termPath 'termStart 'termEnd)
                       '(("|z z|" (1) (1) 7 12) ("|z z|" (2 0) (2 0) 14 19)))
         (check-equal? (fields (hash-ref (car children) 'children) 'patternPath 'termPath)
                       '((() ())))))
     (test-case "expanded ellipses retain the source occurrence and concrete path for each branch"
       (define g (car (read-languages "(require redex)\n"
                                      "(define-language L [rows (begin (e ...) ... end e)] [e variable])")))
       (define a (car (hash-ref (describe g) 'alternatives)))
       (check-equal? (map (lambda (entry) (hash-ref entry 'patternPath)) (hash-ref a 'occurrences))
                     '((1 0) (4)))
       (define root (hash-ref (derive-text g 'rows "(begin (q q) () (q) end q)") 'tree))
       (define (paths key) (map (lambda (child) (hash-ref child key)) (hash-ref root 'children)))
       (check-equal? (paths 'patternPath) '((1 0) (1 0) (1 0) (4)))
       (check-equal? (paths 'termPath) '((1 0) (1 1) (3 0) (5)))
       (check-equal? (paths 'termStart) '(8 10 17 24)))
     (test-case "selected alternatives and aliases retain their identity on overlapping matches"
       (define g (car (read-languages "(require redex)\n"
                                     "(define-language L [e expr ::= any x] [x variable-not-otherwise-mentioned]"
                                     " [args (x ...)] [f #f] [pref (variable-prefix p)] [named x1])")))
       (define alternatives (hash-ref (describe g) 'alternatives))
       (define (entry nt pattern)
         (findf (lambda (a) (and (equal? nt (hash-ref a 'nonterminal)) (equal? pattern (hash-ref a 'production))))
                alternatives))
       (define a (entry "e" "x"))
       (define alias (entry "expr" "x"))
       (check-not-equal? (hash-ref a 'headRange) (hash-ref alias 'headRange))
       (check-equal? (hash-ref a 'range) (hash-ref alias 'range))
       (check-equal? (hash-ref (hash-ref (result g 'e "q") 'tree) 'production) "any")
       (check-equal? (hash-ref (hash-ref (derive g 'e 'q (hash-ref (hash-ref a 'range) 'start)) 'tree) 'production) "x")
       (check-true (hash-ref (entry "args" "(x ...)") 'repetition))
       (check-equal? (hash-ref (entry "args" "(x ...)") 'example) "()")
       (check-equal? (hash-ref (entry "f" "#f") 'example) "#f")
       (check-equal? (hash-ref (entry "pref" "(variable-prefix p)") 'premises) '()))
     (test-case "extended languages merge base clauses from this file and from relative requires without running either module"
       (define base (make-temporary-file "reflex-base-~a.rkt"))
       (define-values (_dir base-name _must-be-dir) (split-path base))
       (dynamic-wind
        void
        (lambda ()
          (display-to-file
           (string-append "#lang racket\n(require redex/reduction-semantics)\n(error 'base \"ran the base module\")\n"
                          "(define-language Base\n  [(e t) x (e e)]\n  [x variable-not-otherwise-mentioned]\n  [v x])\n")
           base #:exists 'truncate)
          (define defs
            (read-languages
             (format "(require redex/reduction-semantics (prefix-in b: ~s))\n" (path->string base-name))
             "(error 'model \"ran the extension\")\n"
             "(define-extended-language Mid b:Base\n  [e .... (lambda (x) e)]\n  [v (lambda (x) e)]\n"
             "  #:binding-forms (lambda (x) e #:refers-to x))\n"
             "(define-extended-language Top Mid [E hole (E e) (v E)])\n"
             "(define-extended-language Lost missing:Base [q 1])\n"
             "(define-extended-language Bad Mid [nope .... 1])\n"))
          (match-define (list mid top lost bad) defs)
          (check-false (language-reason mid))
          (check-equal? (nonterminals mid) '(e v t x))
          (define alternatives (hash-ref (describe mid) 'alternatives))
          (define (entries nt) (filter (lambda (a) (equal? nt (hash-ref a 'nonterminal))) alternatives))
          (define (files nt) (map (lambda (a) (and (hash-ref a 'file #f) #t)) (entries nt)))
          ;; e keeps the two base alternatives and adds one. v is replaced. t is only inherited.
          (check-equal? (map (lambda (a) (hash-ref a 'production)) (entries "e")) '("x" "(e e)" "(lambda (x) e)"))
          (check-equal? (files "e") '(#t #t #f))
          (check-equal? (map (lambda (a) (hash-ref a 'production)) (entries "v")) '("(lambda (x) e)"))
          (check-false (hash-ref (first (entries "e")) 'headFile #f))
          (check-equal? (hash-ref (first (entries "t")) 'headFile) (path->string (simplify-path base)))
          (check-equal? (hash-ref (hash-ref (first (entries "t")) 'range) 'start) (hasheq 'line 4 'character 9))
          ;; lambda is a literal of the extension, so it stops being a variable there.
          (check-false (hash-ref (result mid 'x "lambda") 'matched))
          (define tree (hash-ref (result top 'E "((lambda (a) a) (hole b))") 'tree))
          (check-equal? (hash-ref tree 'production) "(v E)")
          (check-false (hash-ref tree 'file #f))
          (match-define (list value context) (hash-ref tree 'children))
          (check-equal? (hash-ref value 'production) "(lambda (x) e)")
          (check-false (hash-ref value 'file #f))
          (define body (second (hash-ref value 'children)))
          (check-equal? (hash-ref body 'production) "x")
          (check-equal? (hash-ref body 'file) (path->string (simplify-path base)))
          (check-equal? (hash-ref context 'production) "(E e)")
          ;; A cursor position in this file selects its own alternative.
          (define local (findf (lambda (a) (equal? "(lambda (x) e)" (hash-ref a 'production))) (entries "e")))
          (check-equal? (hash-ref (hash-ref (derive mid 'e '(lambda (a) a) (hash-ref (hash-ref local 'range) 'start)) 'tree)
                                  'production)
                        "(lambda (x) e)")
          (check-regexp-match #rx"could not find the base language missing:Base" (language-reason lost))
          (check-regexp-match #rx"nope uses [.][.][.][.]" (language-reason bad)))
        (lambda () (delete-file base))))
     (test-case "union languages combine shared nonterminals and rename the nonterminals of a prefixed language"
       (define defs
         (read-languages
          "(require redex/reduction-semantics)\n(error 'model \"ran the model\")\n"
          "(define-language A [e x (e e)] [x variable-not-otherwise-mentioned])\n"
          "(define-extended-language A+ A [e .... (amb e ...)])\n"
          "(define-language B [e number (+ e e)] [t num (variable-except e)])\n"
          "(define-union-language AB A+ A B)\n"
          "(define-union-language Tagged (a. A) (b. B))\n"
          "(define-extended-language Tagged+ Tagged [v a.e b.e])\n"
          "(define-union-language Lost A Missing)\n"))
       (match-define (list _a _a+ _b ab tagged tagged+ lost) defs)
       (check-false (language-reason ab))
       (check-equal? (nonterminals ab) '(e x t))
       (define (productions lang nt)
         (for/list ([a (in-list (hash-ref (describe lang) 'alternatives))] #:when (equal? nt (hash-ref a 'nonterminal)))
           (hash-ref a 'production)))
       ;; The base alternatives reach AB through both A+ and A, and are listed once.
       (check-equal? (productions ab "e") '("x" "(e e)" "(amb e ...)" "number" "(+ e e)"))
       (define tree (hash-ref (result ab 'e "(amb (+ 1 y) z)") 'tree))
       (check-equal? (map (lambda (n) (hash-ref n 'production)) (hash-ref tree 'children)) '("(+ e e)" "x"))
       ;; amb, + and num are literals of the union, so they are not variables there.
       (check-false (hash-ref (result ab 'x "num") 'matched))
       (check-equal? (nonterminals tagged) '(a.e a.x b.e b.t))
       (check-equal? (productions tagged "a.e") '("a.x" "(a.e a.e)"))
       (check-equal? (productions tagged "b.t") '("num" "(variable-except e)"))
       (define application
         (findf (lambda (a) (equal? "(a.e a.e)" (hash-ref a 'production))) (hash-ref (describe tagged) 'alternatives)))
       (check-equal? (hash-ref application 'premises) '("a.e" "a.e"))
       (check-equal? (map (lambda (site) (list (hash-ref site 'startOffset) (hash-ref site 'endOffset)))
                          (hash-ref application 'occurrences))
                     '((1 4) (5 8)))
       ;; The range still addresses (e e) in the definition of A.
       (check-equal? (hash-ref (hash-ref application 'range) 'start) (hasheq 'line 3 'character 24))
       (check-true (hash-ref (result tagged 'b.e "(+ 1 2)") 'matched))
       (check-false (hash-ref (result tagged 'a.e "(+ 1 2)") 'matched))
       ;; The identifiers that qualify variable-except are not nonterminals.
       (check-false (hash-ref (result tagged 'b.t "e") 'matched))
       (check-true (hash-ref (result tagged 'b.t "b.e") 'matched))
       (check-equal? (hash-ref (hash-ref (result tagged+ 'v "(f g)") 'tree) 'production) "a.e")
       (check-regexp-match #rx"could not find the base language Missing" (language-reason lost)))
     (test-case "several ellipses in one list are separated by matching each element"
       (define g (car (read-languages "(require redex)\n"
                                      "(define-language L [p (ctx e ... (mark hole) e ...)] [e variable (e ... : n ...)]"
                                      " [n number])")))
       (check-false (language-reason g))
       (define (paths nt input key)
         (map (lambda (n) (hash-ref n key)) (hash-ref (hash-ref (result g nt input) 'tree) 'children)))
       (check-equal? (paths 'p "(ctx a (mark hole) b c)" 'termPath) '((1) (3) (4)))
       (check-equal? (paths 'p "(ctx a (mark hole) b c)" 'patternPath) '((1) (4) (4)))
       (check-equal? (paths 'p "(ctx (mark hole))" 'termPath) '())
       (check-equal? (paths 'e "(a (b : 1) : 2 3)" 'nonterminal) '("e" "e" "n" "n"))
       (check-equal? (paths 'e "(a (b : 1) : 2 3)" 'patternPath) '((0) (0) (3) (3)))
       (check-false (hash-ref (result g 'p "(ctx a b)") 'matched)))
     (test-case "advanced patterns and input outside a single ordinary datum are explicit"
       (define g (car (read-languages "(require redex)\n"
                                     "(define-language L (x (side-condition any (error 'unsafe))))")))
       (check-false (hash-ref (describe g) 'supported))
       (check-exn #rx"side-condition" (lambda () (result g 'x "x")))
       (for ([bad '("" "x y" "#reader somewhere x" "#0=(a . #0#)")])
         (check-exn exn:fail? (lambda () (read-term (open-input-string bad)))))))
   (lambda () (delete-file file))))
