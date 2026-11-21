#lang racket/base

;; Run a selected Redex call or look for a concrete witness in its own module.
;; `list` reads ordinary Racket datums with reader extensions off.
(require "model-source.rkt" (only-in "grammar.rkt" print-term read-term math-term native-hole) json racket/file racket/list racket/match racket/path racket/port
         racket/pretty racket/runtime-path racket/string racket/vector redex/reduction-semantics)
(provide find-calls call-info run-call rule-witness with-source-module)

(module capture racket/base
  (require (for-syntax racket/base racket/list)
           (only-in redex/reduction-semantics [reduction-relation native-relation] [--> native-arrow] [with native-with] in-hole term))
  (provide intercept-stepper tracked-relation selected-call relation-sites relation-domains relation-tokens current-observer)
  (define selected-call (make-parameter #f))
  (define relation-sites (make-weak-hasheq))
  (define relation-domains (make-weak-hasheq))
  (define relation-tokens (make-weak-hasheq))
  (define current-observer (make-parameter #f))
  (define (record-domain! relation language-id domain)
    ;; Resolve the actual binding after the module is instantiated, so a language
    ;; in another file or a nested module cannot select a same-named local grammar.
    (define binding (identifier-binding language-id))
    (when (list? binding)
      (define file (resolved-module-path-name (module-path-index-resolve (car binding))))
      (hash-set! relation-domains relation (list file (cadr binding) domain))))
  (define-syntax (intercept-stepper stx)
    (syntax-case stx ()
      [(_ relation expression) #`((selected-call) '#,(syntax-source stx) '#,(syntax-position stx)
                                                  (lambda () (values relation expression)))]
      ;; Other native steppers in the same module are inactive in this view.
      [(_ . other) #'(void)]
      [_ #'(lambda args (void))]))
  (define-for-syntax (static-label extras)
    (for/first ([p (in-list extras)] #:when (or (identifier? p) (string? (syntax-e p))))
      (format "~a" (syntax-e p))))
  (define-syntax (tracked-relation stx)
    (syntax-case stx ()
      [(_ lang . body)
       (let ([sites (for/list ([clause (in-list (syntax->list #'body))]
                                #:do [(define parts (syntax->list clause))]
                                #:when (and parts (>= (length parts) 3) (identifier? (car parts))
                                            (free-identifier=? (car parts) #'native-arrow)))
                       (define extras (drop parts 3))
                       (define computed? (for/or ([p (in-list extras)])
                                           (define kv (syntax->list p))
                                           (and (pair? kv) (eq? (syntax-e (car kv)) 'computed-name))))
                       (list computed? (static-label extras) (syntax-source clause)
                             (syntax-position clause) (syntax-span clause)))])
         (define domain-args (member '#:domain (syntax->datum #'body)))
         (define domain (and (identifier? #'lang) domain-args (pair? (cdr domain-args))
                             (symbol? (cadr domain-args)) (cadr domain-args)))
         ;; For a direct context-preserving clause, observe the context Redex
         ;; actually bound. A hidden, always-true extra leaves the original
         ;; source terms intact for both native execution and Redex typesetting.
         (define direct?
           (for/and ([p (in-list (syntax->list #'body))])
             (not (or (eq? (syntax-e p) '#:arrow) (and (identifier? p) (free-identifier=? p #'native-with))))))
         (define (preserves-bindings? extra)
           (or (identifier? extra) (string? (syntax-e extra))
               (let ([parts (syntax->list extra)])
                 (and (pair? parts) (memq (syntax-e (car parts)) '(side-condition side-condition/hidden))))))
         (define clauses
           (for/list ([clause (in-list (syntax->list #'body))])
             (syntax-case clause (native-arrow in-hole)
               [(native-arrow (in-hole ctx pattern) (in-hole dst result) extra ...)
                (and direct? (identifier? #'ctx) (identifier? #'dst) (free-identifier=? #'ctx #'dst)
                     (andmap preserves-bindings? (syntax->list #'(extra ...)))
                     (static-label (syntax->list #'(extra ...))))
                (with-syntax ([(arrow lhs rhs . _) (syntax->list clause)])
                  #`(arrow lhs rhs extra ...
                           (side-condition/hidden
                            (let ([observer (current-observer)])
                              (when (and observer (eq? token (car observer)))
                                ((cdr observer) #,(static-label (syntax->list #'(extra ...))) (term ctx)))
                              #t))))]
               [_ clause])))
         #`(let* ([token (gensym)] [relation (native-relation lang #,@clauses)])
             (hash-set! relation-tokens relation token)
             (hash-set! relation-sites relation '#,sites)
             #,(if domain #`(record-domain! relation (quote-syntax lang) '#,domain) #'(void))
             relation))])))

(module gui racket/base
  (require (submod ".." capture))
  (provide (rename-out [intercept-stepper stepper]))
  ;; Preserve native GUI values (including parameters) when the model actually
  ;; uses them. Simply importing Redex or using its stepper needs no display.
  (define-syntax-rule (provide-gui-value name)
    (begin (provide name)
           (define-syntax name
             (syntax-id-rules ()
               [(id . args) ((dynamic-require 'redex/gui 'name) . args)]
               [id (dynamic-require 'redex/gui 'name)]))))
  (define-syntax-rule (provide-gui-values name ...) (begin (provide-gui-value name) ...))
  (provide-gui-values traces traces/ps stepper/seed show-derivations derivation/ps
                      term-node? term-node-parents term-node-children term-node-labels
                      term-node-set-red! term-node-set-color! term-node-color term-node-expr
                      term-node-set-position! term-node-x term-node-y term-node-width term-node-height
                      dark-pen-color light-pen-color dark-brush-color light-brush-color dark-text-color
                      light-text-color initial-font-size initial-char-width reduction-steps-cutoff
                      default-pretty-printer pretty-print-parameters))
(module semantics racket/base
  (require (except-in redex/reduction-semantics reduction-relation) (submod ".." capture))
  (provide (all-from-out redex/reduction-semantics) (rename-out [tracked-relation reduction-relation])))
(require (submod "." capture))
(define-runtime-path self "stepper-call.rkt")
(define-namespace-anchor anchor)
(define (head xs) (and (pair? xs) (syntax-e (car xs))))
(define no-code '(quote quasiquote syntax quasisyntax quote-syntax term define-syntax define-syntax-rule
                        define-syntaxes begin-for-syntax define-language define-extended-language
                        define-judgment-form define-metafunction reduction-relation))

;; Static discovery recognizes the native binding through common import specs.
;; Actual execution uses hygienic macro bindings, so a shadowed identifier can
;; never run a different function as though it were the Redex stepper.
(define (stepper-names spec)
  (imported-names spec '(redex redex/gui redex/main) 'stepper))

(struct call (stx args modules) #:transparent)
(define (binding-ids stx)
  (match (syntax->datum stx)
    [(? symbol? name) (list name)]
    [(list formals ...) (filter symbol? (for/list ([f formals]) (if (pair? f) (car f) f)))]
    [_ '()]))
(define (walk-forms forms see)
  (define (walk s modules bound)
    (define xs (syntax->list s))
    (define (visit children [scope bound]) (for-each (lambda (x) (walk x modules scope)) children))
    (when (pair? xs)
      (see s xs modules bound)
      (case (head xs)
        [(module+)
         (when (and (pair? (cdr xs)) (identifier? (cadr xs)))
           (define child (append modules (list (syntax-e (cadr xs)))))
           (for-each (lambda (x) (walk x child bound)) (cddr xs)))]
        [(module module* require provide) (void)]
        [(lambda λ define)
         (when (>= (length xs) 3)
           (visit (cddr xs) (append (binding-ids (cadr xs)) bound)))]
        [(let let* letrec let-values let*-values letrec-values)
         (when (>= (length xs) 3)
           (define named? (identifier? (cadr xs)))
           (define body (if named? (cddr xs) (cdr xs)))
           (define bindings (syntax->list (car body)))
           (when bindings
             (define scope (if named? (cons (syntax-e (cadr xs)) bound) bound))
             (define pairs (filter pair? (map syntax->list bindings)))
             (define inner (append (append-map (lambda (p) (binding-ids (car p))) pairs) scope))
             (for ([p pairs])
               (visit (cdr p) (if (memq (head xs) '(letrec letrec-values)) inner scope))
               (when (memq (head xs) '(let* let*-values))
                 (set! scope (append (binding-ids (car p)) scope))))
             (visit (cdr body) inner)))]
        [else (unless (memq (head xs) no-code) (visit xs))])))
  (for-each (lambda (x) (walk x '() '())) forms))

(define (find-calls src)
  (define imports (make-hash))
  (walk-forms (source-forms src)
              (lambda (_ xs modules bound)
                (when (eq? (head xs) 'require)
                  (define names (append-map (lambda (s) (stepper-names (syntax->datum s))) (cdr xs)))
                  (hash-update! imports modules (lambda (old) (append names old)) '()))))
  (define found '())
  (walk-forms (source-forms src)
              (lambda (s xs modules bound)
                (define name (head xs))
                (when (and (symbol? name) (not (memq name bound))
                           (for/or ([n (in-range (add1 (length modules)))])
                             (memq name (hash-ref imports (take modules n) '()))))
                  (set! found (cons (call s (cdr xs) modules) found)))))
  (reverse found))
(define (call-info src c)
  (define s (call-stx c))
  (define args (call-args c))
  (hasheq 'range (pos-range src (syntax-position s) (syntax-span s))
          'relation (if (pair? args) (raw src (car args)) "")
          'term (if (>= (length args) 2) (raw src (cadr args)) "")
          'supported (and (= (length args) 2) (not (ormap (lambda (s) (keyword? (syntax-e s))) args)))))

;; Redirect the imported module paths, preserving require combinators and the
;; source locations of all executable syntax. Relative imports still resolve
;; against the user's original module, which is never written to disk.
(define (headless-forms src)
  (define (rebuild s xs) (datum->syntax s xs s s))
  (define (import s)
    (define replacement (case (syntax-e s) [(redex/gui) 'gui]
                               [(redex/reduction-semantics) 'semantics] [else #f]))
    (define xs (syntax->list s))
    (define (shim name) `(submod (file ,(path->string self)) ,name))
    (cond [replacement (rebuild s (shim replacement))]
          [(memq (syntax-e s) '(redex redex/main))
           (rebuild s `(combine-in ,(shim 'semantics) ,(shim 'gui) redex/pict))]
          [(pair? xs)
           (case (head xs)
             [(only-in except-in rename-in) (rebuild s (list* (car xs) (import (cadr xs)) (cddr xs)))]
             [(prefix-in) (rebuild s (list (car xs) (cadr xs) (import (caddr xs))))]
             [(combine-in) (rebuild s (cons (car xs) (map import (cdr xs))))]
             [else s])]
          [else s]))
  (define (walk s)
    (define xs (syntax->list s))
    (cond [(not (pair? xs)) s]
          [(eq? (head xs) 'require) (rebuild s (cons (car xs) (map import (cdr xs))))]
          [(memq (head xs) no-code) s]
          [else (rebuild s (map walk xs))]))
  (map walk (source-forms src)))

(define (with-source-module src capture consume)
  (define file (source-path src))
  (define source-module `(file ,(path->string file)))
  (define ns (make-base-namespace))
  (define runtime `(submod (file ,(path->string self)) capture))
  (namespace-attach-module (namespace-anchor->namespace anchor) runtime ns)
  (namespace-attach-module (namespace-anchor->namespace anchor) 'redex/reduction-semantics ns)
  (parameterize ([current-namespace ns] [current-directory (path-only file)]
                 [current-load-relative-directory (path-only file)] [selected-call capture]
                 [current-output-port (open-output-nowhere)] [current-input-port (open-input-string "")])
    (parameterize ([current-module-declare-name (make-resolved-module-path file)])
      (eval (datum->syntax #f `(module model ,(source-lang src) ,@(headless-forms src)))))
    (dynamic-require source-module #f)
    (consume source-module)))

(define (evaluate-call src selected consume)
  (define pos (syntax-position (call-stx selected)))
  (define result #f)
  (define (capture actual-file actual-pos thunk)
    (when (and (not result) (equal? (source-path src) actual-file) (equal? pos actual-pos))
      (define-values (relation expression) (thunk))
      (set! result (cons relation expression))))
  (with-source-module src capture
    (lambda (source-module)
      (cond [(pair? (call-modules selected)) (dynamic-require `(submod ,source-module ,@(call-modules selected)) #f)]
            [(and (not result) (module-declared? `(submod ,source-module main)))
             (dynamic-require `(submod ,source-module main) #f)])
      (unless result (error 'stepper "The selected Redex stepper call was not reached. Check its binding and whether the module invokes the enclosing function."))
      (consume (car result) (cdr result)))))

(define (rule-ranges src relation)
  (define sites (hash-ref relation-sites relation '()))
  (define out (make-hash))
  (unless (ormap car sites)
    (for ([site (in-list sites)])
      (match-define (list _ label file pos span) site)
      (when (and label (equal? file (source-path src)) pos span)
        (hash-set! out label (and (not (hash-has-key? out label)) (pos-range src pos span))))))
  out)

(define max-states 128)
(define max-edges 512)
(define max-text (* 1024 1024))
;; Keep optional notation beneath the host's response limit, including deeply
;; nested lists whose printed forms are repeated on each math node.
(define (add-math obj budget . fields)
  (define remaining (unbox budget))
  ;; Arbitrary host values can be steps too. Only traverse finite term data
  ;; here, so optional notation cannot prevent showing the ordinary trace.
  (define (displayable? v depth)
    (or (symbol? v) (number? v) (string? v) (boolean? v) (char? v) (keyword? v) (eq? v native-hole)
        (and (positive? depth) (list? v) (for/and ([item v]) (displayable? item (sub1 depth))))))
  (let/ec omit
    (define (charge! text)
      (set! remaining (- remaining 64 (* 6 (bytes-length (string->bytes/utf-8 text)))))
      (when (negative? remaining) (omit obj)))
    (define result
      (for/fold ([out obj]) ([key/value (in-list fields)])
        (unless (displayable? (cdr key/value) 128) (omit obj))
        (hash-set out (car key/value) (math-term (cdr key/value) charge!))))
    (set-box! budget remaining)
    result))

;; Extract a value through Redex's captured hole. Round-trip through plug to
;; verify all surrounding syntax, including siblings and any hidden holes.
(define (in-context ctx tagged marker whole)
  (define results '())
  (define (walk tagged value)
    (cond [(eq? tagged marker) (set! results (cons value results))]
          [(and (pair? tagged) (pair? value))
           (walk (car tagged) (car value))
           (walk (cdr tagged) (cdr value))]))
  (walk tagged whole)
  (and (= 1 (length results)) (equal? whole (plug ctx (car results))) results))

(define (observed-steps relation before ranges)
  (define token (hash-ref relation-tokens relation #f))
  (define contexts (make-hash))
  (define marker (gensym))
  (define (observe name ctx)
    (when (hash-ref ranges name #f)
      ;; Plug before deduplicating: Redex's visible and hidden holes compare equal.
      (define tagged (plug ctx marker))
      (cond [(not (hash-has-key? contexts name)) (hash-set! contexts name (cons tagged ctx))]
            [(and (hash-ref contexts name) (not (equal? (car (hash-ref contexts name)) tagged)))
             ;; More than one possible hole in this firing. Redex's public
             ;; result labels do not pair decompositions with outgoing edges.
             (hash-set! contexts name #f)])))
  (define steps (parameterize ([current-observer (and token (cons token observe))])
                  (apply-reduction-relation/tag-with-names relation before)))
  (define (focused edge name after budget)
    (define observation (hash-ref contexts name #f))
    (define (extract whole) (in-context (cdr observation) (car observation) marker whole))
    (define redex (and observation (extract before)))
    (define contractum (and redex (extract after)))
    (if contractum
        (add-math edge budget (cons 'redexMath (car redex)) (cons 'contractumMath (car contractum)))
        edge))
  (values steps focused))

(define (graph src relation initial info)
  (unless (or (reduction-relation? relation) (IO-judgment-form? relation))
    (error 'stepper "The first argument did not produce a Redex reduction relation or I/O judgment."))
  (define ranges (rule-ranges src relation))
  (define ids (make-hash))
  (define values-by-id (make-vector max-states))
  (define nodes (make-vector max-states))
  (define count 0)
  (define edge-count 0)
  (define text-size 0)
  (define math-budget (box (* 4 max-text)))
  ;; Admit a whole set of outgoing edges or mark the parent as unexplored.
  ;; This preserves branching and keeps printed terms within the output budget.
  (define (admit! t printed)
    (define id count)
    (set! count (add1 count))
    (set! text-size (+ text-size (bytes-length (string->bytes/utf-8 printed))))
    (hash-set! ids t id)
    (vector-set! values-by-id id t)
    (vector-set! nodes id (add-math (hasheq 'id id 'term printed 'next '()) math-budget (cons 'math t))))
  (define first (pretty-format initial 80 #:mode 'write))
  (when (> (string-length first) 65536)
    (error 'stepper "The initial term exceeds the 65,536-character display limit."))
  (admit! initial first)
  (let loop ([id 0])
    (when (< id count)
      (define t (vector-ref values-by-id id))
      (define-values (steps focused) (observed-steps relation t ranges))
      (define within-edges? (<= (+ edge-count (length steps)) max-edges))
      (define new (and within-edges?
                       (remove-duplicates (filter (lambda (v) (not (hash-has-key? ids v))) (map cadr steps)) equal?)))
      (define texts (and new (<= (+ count (length new)) max-states)
                         (for/list ([v (in-list new)]) (pretty-format v 80 #:mode 'write))))
      (define base (vector-ref nodes id))
      (define entry
        (cond [(or (not texts) (ormap (lambda (s) (> (string-length s) 65536)) texts)
                   (> (+ text-size (for/sum ([s (in-list texts)]) (bytes-length (string->bytes/utf-8 s)))) max-text))
               (hash-set base 'limited #t)]
              [else
               (for-each admit! new texts)
               (set! edge-count (+ edge-count (length steps)))
               (hash-set base 'next
                         (for/list ([s (in-list steps)])
                           (match-define (list name value) s)
                           (define edge (hasheq 'rule (or name 'null) 'to (hash-ref ids value)))
                           (cond [(hash-ref ranges name #f) => (lambda (range) (focused (hash-set edge 'range range) name value math-budget))]
                                 [else edge])))]))
      (vector-set! nodes id entry)
      (loop (add1 id))))
  (define result (hash-set* info 'root 0 'states (vector->list (vector-copy nodes 0 count))))
  (match (hash-ref relation-domains relation #f)
    [(list (== (source-path src)) language domain)
     (hash-set result 'grammarDomain (hasheq 'language (symbol->string language) 'nonterminal (symbol->string domain)))]
    [_ result]))

;; A named (define id (term ...)) is read from the instantiated source module,
;; so model-specific Redex metafunctions and interpolations have their true values.
;; Additionally, quoted data and literal term bodies in direct stepper/test inputs
;; can supply candidate data. We report a step only after Redex takes it.
(struct candidate (example value) #:transparent)

(define (witness-inputs src relation module-ns)
  (define forms (top-forms (source-forms src)))
  (define term-ids (redex-names forms 'term))
  (define test-ids (append-map (lambda (id) (redex-names forms id)) '(test--> test-->> test-->>∃)))
  (define stepper-ids
    (append-map (lambda (form)
                  (match (syntax->datum form)
                    [(list 'require specs ...) (append-map stepper-names specs)] [_ '()])) forms))
  (define named
    (for/list ([form (in-list forms)]
               #:do [(define id
                       (match (syntax->datum form)
                         [(list 'define (? symbol? id) (list op _)) #:when (memq op term-ids) id]
                         [_ #f]))]
               #:when id)
      (candidate (symbol->string id) (eval id module-ns))))
  (define input-ops (append stepper-ids test-ids))
  (define inherited-ops (append input-ops (redex-names forms 'test-results)))
  ;; A module+ may be reopened elsewhere in the file. Only use its inputs if
  ;; all pieces inherit the outer bindings and contain direct native calls.
  (define submodules (make-hasheq))
  (define direct
    (for/list ([s (in-list forms)]
               #:unless (match (syntax->list s)
                          [(list* (app syntax-e 'module+) (app syntax-e id) body)
                           (hash-update! submodules id (lambda (items) (append items (top-forms body))) '())
                           #t]
                          [_ #f]))
      s))
  (define test-forms
    (append direct
            (append* (for/list ([body (in-hash-values submodules)]
                                #:when (andmap (lambda (s) (memq (head (syntax->list s)) inherited-ops)) body))
                       body))))
  ;; A syntactic (term (f x)) may invoke a metafunction. Admit a candidate
  ;; here only when expansion in the inherited lexical scope proves it is
  ;; constant data. In particular, model code in term inputs never runs here.
  (define (literal-value expression)
    (with-handlers ([exn:fail:syntax? (lambda (_) #f)])
      (parameterize ([current-namespace module-ns])
        (let loop ([s (expand (datum->syntax #f expression))])
          (syntax-case s (#%expression let-values quote)
            [(#%expression e) (loop #'e)]
            [(let-values () e) (loop #'e)]
            [(quote v) (list (syntax->datum #'v))]
            [_ #f])))))
  (append named
          (for/list ([s (in-list (sort test-forms < #:key syntax-position))]
                     #:do [(define input
                             (match (syntax->datum s)
                               [(list* (? (lambda (op) (memq op input-ops))) (== relation) (and expr (list wrap _)) _)
                                #:when (or (eq? wrap 'quote) (memq wrap term-ids))
                                (literal-value expr)]
                               [_ #f]))]
                     #:when input)
            (candidate (format "literal input on line ~a" (syntax-line s)) (car input)))))

(define (tree-input value)
  ;; The Grammar Tree must be able to read back exactly the state Redex saw.
  ;; The shared printer preserves Redex holes, and opaque host values are skipped.
  (with-handlers ([exn:fail? (lambda (_) #f)])
    (define printed (print-term value))
    (and (<= (string-length printed) 65536)
         (equal? value (read-term (open-input-string printed)))
         printed)))

(define (rule-witness src rule)
  (define name (hash-ref rule 'name))
  (define id (string->symbol (hash-ref rule 'relation)))
  (define (missing message) (hasheq 'found #f 'rule name 'message message))
  (with-source-module src void
    (lambda (module-path)
      (define ns (module->namespace module-path))
      (define relation (eval id ns))
      (define ranges (rule-ranges src relation))
      (cond
        [(not (equal? (hash-ref ranges name #f) (hash-ref rule 'range)))
         (missing "Redex could not associate a unique runtime rule name with this source clause.")]
        [else
         (define seen (make-hash))
         (define explored 0)
         (define clipped? #f)
         (define incomplete? #f)
         (define pending '())
         (define (admit! seed)
           (define term (candidate-value seed))
           (unless (hash-has-key? seen term)
             (if (>= (hash-count seen) max-states) (set! clipped? #t)
                 (begin (hash-set! seen term #t) (set! pending (cons seed pending))))))
         (for-each admit! (witness-inputs src id ns))
         (let/ec found
           (let level ()
             (define current (reverse pending))
             (set! pending '())
             (for ([seed (in-list current)] #:break (>= explored max-edges))
               (define before (candidate-value seed))
               ;; Another source example may belong to a different domain, or
               ;; a host-language calculation may fail for one branch.
               (define-values (steps focused)
                 (with-handlers ([exn:fail? (lambda (_) (set! incomplete? #t) (values '() #f))])
                   (observed-steps relation before ranges)))
               (for ([step (in-list steps)] #:break (>= explored max-edges))
                 (set! explored (add1 explored))
                 (define after (cadr step))
                 (when (equal? (car step) name)
                   (define before-text (tree-input before))
                   (define after-text (tree-input after))
                   (unless (and before-text after-text) (set! incomplete? #t))
                   (when (and before-text after-text)
                     (define budget (box (* 4 max-text)))
                     (define witness (hasheq 'found #t 'rule name 'example (candidate-example seed)
                                             'before before-text 'after after-text))
                     (found (focused (add-math witness budget (cons 'beforeMath before) (cons 'afterMath after))
                                     name after budget))))
                 (admit! (candidate (candidate-example seed) after))))
             (when (and (pair? pending) (< explored max-edges)) (level)))
           (missing (cond [(or clipped? (>= explored max-edges))
                           "The bounded search found no displayable step using this rule."]
                          [incomplete? "No displayable step using this rule was found. Some source inputs could not be stepped or displayed."]
                          [else "No step using this rule was found from the file’s available examples."])))]))))

(define (run-call src selected)
  (define info (call-info src selected))
  (unless (hash-ref info 'supported) (error 'stepper "Choose a two-argument (stepper relation term) call."))
  (evaluate-call src selected (lambda (relation t) (graph src relation t info))))

(module+ main
  (with-handlers ([exn:fail? (lambda (ex) (eprintf "~a\n" (exn-message ex)) (exit 1))])
    (match (vector->list (current-command-line-arguments))
      [(list "list" file)
       (define src (load-source file))
       (write-json (hasheq 'calls (map (lambda (c) (call-info src c)) (find-calls src))))]
      [(list "witness" file line character)
       (define src (load-source file))
       (define point (hasheq 'line (string->number line) 'character (string->number character)))
       (define rule (findf (lambda (r) (equal? (hash-ref (hash-ref r 'range) 'start) point)) (source-rules src)))
       (unless rule (error 'stepper "The rule moved. Save the file and select it again."))
       (write-json (rule-witness src rule))]
      [(list "run" file line character)
       (define src (load-source file))
       (define location (hasheq 'line (string->number line) 'character (string->number character)))
       (define selected (for/first ([c (in-list (find-calls src))]
                                    #:when (equal? (hash-ref (hash-ref (call-info src c) 'range) 'start) location)) c))
       (unless selected (error 'stepper "The call moved. Save the file and select it again."))
       (write-json (run-call src selected))]
      [_ (error 'stepper "Expected list FILE, run FILE LINE CHARACTER, or witness FILE LINE CHARACTER")])
    (newline)))

(module+ test
  (require rackunit)
  (define dir (make-temporary-file "stepper-call~a" 'directory))
  (define path (build-path dir "model.rkt"))
  (define (load-test text)
    (call-with-output-file path #:exists 'truncate (lambda (out) (display text out)))
    (load-source path))
  (dynamic-wind
   void
   (lambda ()
     (test-case "Reader discovery ignores data and tracks UTF-16 offsets without loading the model"
       (define src (load-test (string-append "#lang racket\r\n(require redex/gui)\r\n"
                                            "(error 'guard \"ran module\")\r\n"
                                            "'(stepper x y) #;(stepper x y) ; (stepper x y)\r\n"
                                            "(begin \"𝛌\" (stepper named expr))\r\n"
                                            "(stepper named expr #:show-font-size-control? #t)\n"
                                            "(let ([stepper list]) (stepper 1 2))")))
       (match-define (list selected unsupported) (map (lambda (c) (call-info src c)) (find-calls src)))
       (check-equal? (hash-ref (hash-ref selected 'range) 'start) (hasheq 'line 4 'character 12))
       (check-false (hash-ref unsupported 'supported))
       (check-exn exn:fail:read? (lambda () (load-test "#lang racket\n#reader \"reader.rkt\" payload"))))
     (test-case "Renamed import, relative dependency, local term and selected module+ main"
       (call-with-output-file (build-path dir "peer.rkt")
         (lambda (out) (display "#lang racket/base\n(provide initial)\n(define initial 1)" out)))
       (define src
         (load-test (string-append "#lang racket/base\n(require redex/reduction-semantics \"peer.rkt\" "
                                   "(prefix-in ui: (only-in redex/gui [stepper inspect] initial-font-size term-node-expr)))\n"
                                   "(define-language L [n number])\n"
                                   "(define r (reduction-relation L [--> 1 2 left] [--> 1 3 \"right\"] [--> 2 1 again]))\n"
                                   "(ui:inspect (error 'unused) 9)\n"
                                   "(module+ main (let ([v initial]) (ui:inspect r (term ,v))))")))
       (match-define (list _ selected) (find-calls src))
       (define nodes (hash-ref (run-call src selected) 'states))
       (define edges (hash-ref (car nodes) 'next))
       (check-equal? (sort (map (lambda (e) (hash-ref e 'rule)) edges) string<?) '("left" "right"))
       (for ([e edges])
         (check-equal? (hash-ref (hash-ref (hash-ref e 'range) 'start) 'line) 3))
       (define two (findf (lambda (n) (equal? (hash-ref n 'term) "2")) nodes))
       (check-equal? (hash-ref (car (hash-ref two 'next)) 'to) 0))
     (test-case "Grammar navigation follows the selected relation's own local language and domain"
       (call-with-output-file (build-path dir "foreign.rkt")
         (lambda (out) (display "#lang racket/base\n(require redex/reduction-semantics)\n(define-language A [t string])\n(provide A)" out)))
       (define src (load-test (string-append "#lang racket/base\n(require redex/reduction-semantics redex/gui (prefix-in f: \"foreign.rkt\"))\n"
                                             "(define-language A [n number]) (define-language B [x variable][e x])\n"
                                             "(define r (reduction-relation A #:domain n (--> 1 2)))\n"
                                             "(define other (reduction-relation f:A #:domain t (--> \"a\" \"b\")))\n"
                                             "(module+ main (let ([r (reduction-relation B #:domain e (--> a b))]) (stepper r 'a)) (stepper other \"a\"))")))
       (match-define (list local foreign) (find-calls src))
       (check-equal? (hash-ref (run-call src local) 'grammarDomain) (hasheq 'language "B" 'nonterminal "e"))
       (check-false (hash-has-key? (run-call src foreign) 'grammarDomain)))
     (test-case "Rule discovery is source-only, includes both sides, and preserves UTF-16 positions"
       (define src (load-test (string-append "#lang racket/base\n(require (prefix-in r: redex/reduction-semantics))\n"
                                             "(error 'guard \"discovery ran my model\")\n"
                                             "(begin (define step (r:reduction-relation L #:domain e #|𝛌|# (r:--> one two \"go\"))))")))
       (define row (car (source-rules src)))
       (define line (list-ref (string-split (source-text src) "\n") 3))
       (define (point-of token)
         (define offset (caar (regexp-match-positions (regexp (regexp-quote token)) line)))
         (hasheq 'line 3 'character (add1 offset))) ; one astral character precedes the clause
       (check-equal? (map (lambda (key) (hash-ref row key)) '(name relation language nonterminal)) '("go" "step" "L" "e"))
       (for ([key '(range lhsRange rhsRange)] [token '("(r:-->" "one" "two")])
         (check-equal? (hash-ref (hash-ref row key) 'start) (point-of token))))
     (test-case "Witnesses follow true Redex branches and cycles and retain the exact selected rule"
       (define src (load-test (string-append "#lang racket/base\n(require redex/reduction-semantics redex/gui)\n"
          "(define-language L [e a b c d x y])\n"
          "(define first (reduction-relation L #:domain e [--> a b path] [--> a x elsewhere]"
          " [--> b a cycle] [--> b c next] [--> c d hit]))\n"
          "(define second (reduction-relation L #:domain e [--> a y hit]))\n"
          "(define example (term ,(string->symbol \"a\")))\n"
          "(stepper first (term y))\n(module+ main (error 'main \"should not run\"))")))
       (define rows (filter (lambda (r) (equal? (hash-ref r 'name) "hit")) (source-rules src)))
       (for ([row rows] [before '("c" "a")] [after '("d" "y")])
         (define w (rule-witness src row))
         (check-equal? w (hasheq 'found #t 'rule "hit" 'example "example" 'before before 'after after
                                 'beforeMath (math-term (string->symbol before)) 'afterMath (math-term (string->symbol after))))))
     (test-case "The live rule supplies a focused contraction in the whole example and the cached graph"
       (define src (load-test (string-append "#lang racket/base\n(require redex/reduction-semantics redex/gui)\n"
         "(define-language Tiny [e number #t (integer? e) (pair e e)] [E hole (pair e E)])\n"
         "(define times 0)\n"
         "(define step (reduction-relation Tiny #:domain e "
         "(--> (in-hole E (integer? number)) (in-hole E ,(begin (set! times (add1 times)) (= 1 times))) \"test integer\")))\n"
         "(define example (term (pair (integer? 7) (integer? 7))))\n(stepper step example)")))
       (define w (rule-witness src (car (source-rules src))))
       (check-equal? (hash-ref w 'beforeMath) (math-term '(pair (integer? 7) (integer? 7))))
       (check-equal? (hash-ref w 'afterMath) (math-term '(pair (integer? 7) #t)))
       (define nodes (hash-ref (run-call src (car (find-calls src))) 'states))
       (check-equal? (hash-ref (last nodes) 'math) (hash-ref w 'afterMath))
       (for ([result (list w (car (hash-ref (car nodes) 'next)))])
         (check-equal? (hash-ref result 'redexMath) (math-term '(integer? 7)))
         (check-equal? (hash-ref result 'contractumMath) (math-term #t))))
     (test-case "Identity steps retain their matched redex; ambiguous contexts and discarded contexts stay whole"
       (define src (load-test (string-append "#lang racket/base\n(require redex/reduction-semantics)\n"
         "(define-language L [e a b (p e e)] [E hole (p E e) (p e E)] [R hole (p e R)])\n"
         "(define r (reduction-relation L #:domain e "
         "(--> (in-hole R a) (in-hole R a) unique) "
         "(--> (in-hole E a) (in-hole E a) ambiguous) "
         "(--> (in-hole R a) b abort)))\n(define example (term (p a a)))")))
       (match-define (list unique ambiguous abort) (source-rules src))
       (define w (rule-witness src unique))
       (check-equal? (hash-ref w 'redexMath) (math-term 'a))
       (check-equal? (hash-ref w 'contractumMath) (math-term 'a))
       (for ([row (list ambiguous abort)])
         (define whole (rule-witness src row))
         (check-true (hash-ref whole 'found))
         (check-true (hash-has-key? whole 'afterMath))
         (check-false (hash-has-key? whole 'redexMath))))
     (test-case "Observing a native rule preserves typesetting, lexical metafunctions, extensions, and compatible closure"
       (define src (load-test #<<MODEL
#lang racket/base
(require redex/reduction-semantics redex/pict pict file/sha1)
(provide audit)
(define-language L [e n (test e) (box e)] [n number] [E hole (box E)])
(define-extended-language L+ L [E .... (test E)])
(define-metafunction L twice : n -> n [(twice n) ,(* 2 (term n))])
(define calls 0)
(define base
  (reduction-relation L #:domain e
    (--> (in-hole E (test n))
         (in-hole E ,(begin (set! calls (add1 calls)) (term (twice n))))
         (side-condition (positive? (term n)))
         double)))
(define extended (extend-reduction-relation base L+))
(define compatible (compatible-closure base L e))
(define (audit run)
  (list (run base '(box (test 3)))
        (run extended '(test (test 5)))
        (run compatible '(test (test 4)))
        calls
        (sha1 (open-input-bytes (pict->argb-pixels (reduction-relation->pict base))))))
MODEL
        ))
       (define native ((dynamic-require path 'audit) apply-reduction-relation/tag-with-names))
       (define observed
         (with-source-module src void
           (lambda (mod)
             ((dynamic-require mod 'audit)
              (lambda (relation t)
                (define-values (steps _) (observed-steps relation t (rule-ranges src relation)))
                steps)))))
       (check-equal? (take native 4) '((("double" (box 6))) (("double" (test 10))) (("double" (test 8))) 3))
       (check-equal? observed native))
     (test-case "Literal test inputs can witness a rule without invoking the test submodule"
       (define src (load-test (string-append "#lang racket/base\n(require redex/reduction-semantics)\n"
          "(define-language L [e a b c]) (define r (reduction-relation L #:domain e [--> a b yes] [--> c b missed]))\n"
          "(module+ test (test--> r (term a) (error 'test \"must not run\")))")))
       (match-define (list yes missed) (source-rules src))
       (check-equal? (rule-witness src yes)
                     (hasheq 'found #t 'rule "yes" 'example "literal input on line 4" 'before "a" 'after "b"
                             'beforeMath (math-term 'a) 'afterMath (math-term 'b)))
       (check-false (hash-ref (rule-witness src missed) 'found)))
     (test-case "Metafunction applications and locally shadowed test terms cannot become invented examples"
       (define src (load-test (string-append "#lang racket/base\n(require redex/reduction-semantics)\n"
         "(define-language L [e any]) (define-metafunction L m : any -> any [(m any) different])\n"
         "(define r (reduction-relation L #:domain e [--> (m x) y wrong] [--> x y shadowed]))\n"
         "(module+ test (test--> r (term (m x)) (term y)))\n"
         "(module+ local-test (define-syntax-rule (term who) 'different) (test--> r (term x) 'y))")))
       (for ([row (in-list (source-rules src))])
         (check-false (hash-ref (rule-witness src row) 'found))))
     (test-case "An unbounded relation ends in an explicitly unexplored fringe"
       (define src (load-test (string-append "#lang racket\n(require redex/reduction-semantics redex/gui)\n"
                                            "(define-language L [n natural])\n"
                                            "(define r (reduction-relation L [--> n ,(add1 (term n)) inc]))\n"
                                            "(stepper r 0)")))
       (define nodes (hash-ref (run-call src (car (find-calls src))) 'states))
       (check-equal? (length nodes) max-states)
       (check-true (hash-ref (last nodes) 'limited))
       (check-equal? (hash-ref (last nodes) 'next) '())))
   (lambda () (delete-directory/files dir))))
