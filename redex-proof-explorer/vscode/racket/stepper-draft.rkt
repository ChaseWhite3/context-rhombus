#lang racket/base

;; Both operations only read the model. A proposal is an appendix for review.
(require json racket/list racket/match racket/string
         "model-source.rkt" "grammar.rkt" "stepper-call.rkt")

(define (identify-relations src)
  (define forms (top-forms (source-forms src)))
  (define specs (append-map (lambda (s)
                              (match (syntax->datum s) [(list 'require xs ...) xs] [_ '()]))
                            forms))
  (define constructors
    (for*/hasheq ([id '(reduction-relation extend-reduction-relation compatible-closure
                                            context-closure union-reduction-relations)]
                  [spec (in-list specs)]
                  [name (in-list (imported-names spec '(redex redex/main redex/reduction-semantics) id))])
      (values name id)))
  (for/list ([form (in-list forms)]
             #:do [(define binding
                     (match (syntax->datum form)
                       [(list 'define (? symbol? name) (list (? symbol? make) args ...))
                        (and (hash-has-key? constructors make) (list name (hash-ref constructors make) args))]
                       [_ #f]))]
             #:when binding)
    (match-define (list name make args) binding)
    (define lang
      (match* (make args)
        [('reduction-relation (list* (? symbol? l) _)) l]
        [((or 'extend-reduction-relation 'compatible-closure 'context-closure) (list* _ (? symbol? l) _)) l]
        [(_ _) #f]))
    (define domain (and (eq? make 'reduction-relation) (member '#:domain args)))
    (define info (hasheq 'name (symbol->string name) 'language (if lang (symbol->string lang) 'null)
                         'range (pos-range src (syntax-position form) (syntax-span form))))
    (if (and domain (pair? (cdr domain)) (symbol? (cadr domain)))
        (hash-set info 'nonterminal (symbol->string (cadr domain))) info)))

(define (inspect src)
  (hasheq 'relations (identify-relations src) 'languages (map describe (languages src))
          'existingCalls (map (lambda (call) (call-info src call)) (find-calls src))))

;; Pick familiar unprefixed names when free. Account for pre-existing module+
;; main bodies as well as the enclosing module, including renamed imports.
(define (source-identifiers src)
  (define used (make-hasheq))
  (define (walk value)
    (cond [(pair? value) (walk (car value)) (walk (cdr value))]
          [(symbol? value) (hash-set! used value #t)]))
  (for-each (lambda (s) (walk (syntax->datum s))) (source-forms src))
  used)

(define (fresh-id used name)
  (define (candidate n)
    (cond [(zero? n) name] [(= n 1) (string->symbol (format "reflex-~a" name))]
          [else (string->symbol (format "reflex-~a~a" name n))]))
  (define result (for/first ([n (in-naturals)] #:unless (hash-has-key? used (candidate n))) (candidate n)))
  (hash-set! used result #t)
  result)

(define (field request key)
  (define s (hash-ref request key #f))
  (unless (and (string? s) (non-empty-string? (string-trim s)))
    (error 'draft "Supply ~a." key))
  s)

(define (input-term request key)
  (with-handlers ([exn:fail? (lambda (e) (error 'draft "~a: ~a" key (exn-message e)))])
    (define value (read-term (open-input-string (field request key))))
    (define (plain? t)
      (or (eq? t native-hole) (symbol? t) (string? t) (number? t) (boolean? t)
          (and (list? t) (andmap plain? t))))
    (unless (plain? value) (error 'term "Enter a proper list, symbol, string, number, Boolean or hole."))
    value))

(define (contains-hole? term)
  (or (eq? term native-hole) (and (list? term) (ormap contains-hole? term))))

;; A submitted list is quoted data even when it contains comma, term names,
;; or Redex metafunction names. Only the distinguished hole needs construction.
(define (term-expression datum term-id hole-id list-id quote-id)
  (cond [(eq? datum native-hole) (format "(~s ~s)" term-id hole-id)]
        [(contains-hole? datum)
         (format "(~s ~a)" list-id (string-join (for/list ([x datum]) (term-expression x term-id hole-id list-id quote-id)) " "))]
        [(or (symbol? datum) (list? datum))
         (if (eq? quote-id 'quote) (format "'~s" datum) (format "(~s ~s)" quote-id datum))]
        [else (format "~s" datum)]))

(define (import-spec native local)
  (if (eq? native local) (format "~s" native) (format "[~s ~s]" native local)))

(define (main-shadows? forms id)
  (for/or ([form forms])
    (match form
      [(list* 'begin body) (main-shadows? body id)]
      [(list* (or 'define 'define-syntax) lhs _) (eq? id (if (pair? lhs) (car lhs) lhs))]
      [(list* (or 'define-values 'define-syntaxes) names _) (memq id names)]
      [(list* 'define-syntax-rule (cons name _) _) (eq? id name)]
      ;; A required module may import the same identifier; names from arbitrary
      ;; user modules cannot be inspected without loading implementation code.
      [(list* 'require _) #t]
      [_ #f])))

;; The relation or grammar a request names, and a matcher for its terms where
;; one can be built without instantiating the program. Imported languages and
;; expression-valued domains are checked by Redex on run.
(define (target src request)
  (unless (hash? request) (error 'draft "Request must be a JSON object."))
  (define existing-name (hash-ref request 'relation #f))
  (define rel
    (and existing-name
         (or (findf (lambda (r) (equal? existing-name (hash-ref r 'name))) (identify-relations src))
             (error 'draft "Choose a named reduction relation from this file."))))
  (define lang-name (if rel (hash-ref rel 'language) (field request 'language)))
  (define lang (findf (lambda (l) (equal? lang-name (symbol->string (language-name l)))) (languages src)))
  (unless (or rel lang) (error 'draft "Choose a language from this file."))
  (define nt-text (if rel (hash-ref rel 'nonterminal #f) (field request 'nonterminal)))
  (define nt (and nt-text (string->symbol nt-text)))
  (unless rel
    (when (language-reason lang) (error 'draft "~a" (language-reason lang)))
    (unless (member nt (nonterminals lang)) (error 'draft "Choose a nonterminal of ~a." lang-name)))
  (define accepts?
    (and lang nt (not (language-reason lang)) (member nt (nonterminals lang))
         (hash-ref (make-matchers lang) nt)))
  (values rel lang lang-name nt accepts?))

;; One entered term, checked the way a proposal would check it.
(define (check-term src request)
  (define-values (rel lang lang-name nt accepts?) (target src request))
  (define term (input-term request 'term))
  (when (and accepts? (not (accepts? term)))
    (error 'draft "This term does not match ~a in ~a." nt lang-name))
  (hasheq 'ok #t))

(define (propose src request)
  (define-values (rel lang lang-name nt accepts?) (target src request))
  (define existing-name (hash-ref request 'relation #f))
  (define initial (input-term request 'term))
  (when (and rel (or (hash-has-key? request 'before) (hash-has-key? request 'after)))
    (error 'draft "Choose an existing relation or a concrete example."))
  (define before (and (not rel) (input-term request 'before)))
  (define after (and (not rel) (input-term request 'after)))
  (when accepts?
    (define (check key t)
      (unless (accepts? t) (error 'draft "~a must match ~a in ~a." key nt lang-name)))
    (check 'term initial)
    (unless rel (check 'before before) (check 'after after)))

  (define ids (source-identifiers src))
  (define stepper (fresh-id ids 'stepper))
  (define relation (if rel (string->symbol existing-name) (fresh-id ids 'example-step)))
  (define term-id (fresh-id ids 'term))
  (define hole-id (fresh-id ids 'hole))
  (define reducer (fresh-id ids 'reduction-relation))
  (define arrow (fresh-id ids '-->))
  (define equal-id (fresh-id ids 'equal?))
  (define list-id (fresh-id ids 'list))
  (define quote-id (fresh-id ids 'quote))
  (define (literal t) (term-expression t term-id hole-id list-id quote-id))
  (define holes? (ormap contains-hole? (if rel (list initial) (list initial before after))))
  (define required
    (append (if rel '() (list (import-spec 'reduction-relation reducer) (import-spec '--> arrow)))
            (if (or (not rel) holes?) (list (import-spec 'term term-id)) '())
            (if holes? (list (import-spec 'hole hole-id)) '())))
  (define core-renames
    (for/list ([name '(quote list equal?)] [local (list quote-id list-id equal-id)]
               [needed? (list #t holes? (not rel))] #:when (and needed? (not (eq? name local))))
      (import-spec name local)))
  ;; An explicit module named main cannot be reopened with module+. Also keep a
  ;; selected parent binding in scope when an existing main body uses that name.
  (define selected-name (if rel relation (language-name lang)))
  (define main-forms (map syntax->datum (top-forms (source-forms src))))
  (define independent-main?
    (for/or ([f main-forms]) (match f [(list* (or 'module 'module*) 'main _) #t] [_ #f])))
  (define shadowed?
    (for/or ([f main-forms]) (match f [(list* 'module+ 'main body) (main-shadows? body selected-name)] [_ #f])))
  (define submodule
    (if (or independent-main? shadowed?) (fresh-id ids 'reflex-run) 'main))
  (define preamble
    (string-append
     (format "\n\n(module+ ~s\n" submodule)
     (format "  (require (only-in redex/gui ~a)" (import-spec 'stepper stepper))
     (if (null? required) "" (format "\n           (only-in redex/reduction-semantics ~a)" (string-join required " ")))
     (if (null? core-renames) "" (format "\n           (only-in racket/base ~a)" (string-join core-renames " ")))
     ")\n"
     (if rel "" (format (string-append "\n  (define ~s\n    (~s ~s #:domain ~s\n"
                                       "      (~s any_input ,~a\n"
                                       "           (side-condition (~s (~s any_input) ~a))\n"
                                       "           \"example step\")))\n")
                        relation reducer (language-name lang) nt arrow (literal after) equal-id term-id (literal before)))
     "\n"))
  (hasheq 'mode (if rel "relation" "example")
          'summary (string-append (cond [rel (format "Start ~a with the entered term." existing-name)]
                         [(equal? initial before)
                          "The example rule rewrites the complete before term to the supplied after term."]
                         [else "The rule rewrites only the complete before term. The chosen starting term has no matching step."])
                                  (if independent-main?
                                      (format " Open the call in the ~s submodule to run it from Reflex." submodule) ""))
          'snippet (string-append preamble (format "  (~s ~s ~a))\n" stepper relation (literal initial))
                                  (if (and shadowed? (not independent-main?))
                                      (format (string-append "\n(module+ main\n"
                                                             "  (dynamic-require (module-path-index-join '(submod \"..\" ~s)\n"
                                                             "                                           (variable-reference->module-path-index (#%variable-reference)))\n"
                                                             "                   #f))\n")
                                              submodule) ""))
          'callLine (count (lambda (c) (char=? c #\newline)) (string->list preamble)) 'callCharacter 2))

(module+ main
  (with-handlers ([exn:fail? (lambda (ex) (eprintf "~a\n" (exn-message ex)) (exit 1))])
    (match (vector->list (current-command-line-arguments))
      [(list "inspect" file) (write-json (inspect (load-source file)))]
      [(list "check" file) (write-json (check-term (load-source file) (read-json)))]
      [(list "propose" file) (write-json (propose (load-source file) (read-json)))]
      [_ (error 'draft "Expected inspect FILE, or check FILE or propose FILE with a JSON request on stdin.")])
    (newline)))

(module+ test
  (require rackunit racket/file)
  (define file (make-temporary-file "reflex-draft-~a.rkt"))
  (define (load text)
    (call-with-output-file file #:exists 'truncate (lambda (out) (display text out)))
    (load-source file))
  (define base "#lang racket/base\n(require redex/reduction-semantics)\n(define-language L [e x (e e)] [x variable-not-otherwise-mentioned] [E hole (E e)])")
  (define example (hasheq 'language "L" 'nonterminal "e" 'term "(f x)" 'before "(f x)" 'after "x"))
  (define (run-proposal original request)
    (define draft (propose (load original) request))
    (define src (load (string-append original (hash-ref draft 'snippet))))
    (define line (+ (sub1 (length (regexp-split #rx"\n" original))) (hash-ref draft 'callLine)))
    (define start (hasheq 'line line 'character (hash-ref draft 'callCharacter)))
    (define call (findf (lambda (c) (equal? start (hash-ref (hash-ref (call-info src c) 'range) 'start)))
                        (find-calls src)))
    (check-not-false call "the review opens the generated call, including when other calls exist")
    (hash-ref (run-call src call) 'states))
  (dynamic-wind
    void
    (lambda ()
      (test-case "inspect and propose read the source without instantiating it or running expressions"
        (define original (string-append base "\n(error 'test \"ran the module\")\n"
                                        "'(define bogus (reduction-relation L (--> x x)))\n"
                                        "(define r (reduction-relation L #:domain e (--> (x_1 x_2) x_1 left)))"))
        (define src (load original))
        (define model (inspect src))
        (check-equal? (map (lambda (r) (hash-ref r 'name)) (hash-ref model 'relations)) '("r"))
        (check-equal? (map (lambda (l) (hash-ref l 'name)) (hash-ref model 'languages)) '("L"))
        (check-equal? (hash-ref model 'existingCalls) '())
        (check-equal? (hash-ref (propose src (hasheq 'relation "r" 'term "(x y)")) 'mode) "relation")
        (check-equal? (file->string file) original)
        (check-exn #rx"match e" (lambda () (propose src (hasheq 'relation "r" 'term "4"))))
        (check-equal? (check-term src (hasheq 'relation "r" 'term "(x y)")) (hasheq 'ok #t))
        (check-equal? (check-term src (hasheq 'language "L" 'nonterminal "E" 'term "(hole x)")) (hasheq 'ok #t))
        (check-exn #rx"does not match e in L" (lambda () (check-term src (hasheq 'language "L" 'nonterminal "e" 'term "4"))))
        (check-exn #rx"term: " (lambda () (check-term src (hasheq 'relation "r" 'term "(x"))))
        (check-exn #rx"nonterminal of L" (lambda () (check-term src (hasheq 'language "L" 'nonterminal "q" 'term "x"))))
        (for ([bad '("" "x y" "#reader abc payload" "#0=(a . #0#)")])
          (check-exn exn:fail? (lambda () (propose src (hash-set example 'term bad)))))
        (check-exn #rx"before" (lambda () (propose src (hash-remove example 'before))))
        (check-exn #rx"after must match" (lambda () (propose src (hash-set example 'after "42")))))
      (test-case "the proposed relation steps exactly the chosen root, preserves source spans, and cannot evaluate terms"
        (define states (run-proposal base example))
        (check-equal? (map (lambda (v) (hash-ref v 'term)) states) '("(f x)" "x"))
        (check-equal? (hash-ref (car (hash-ref (car states) 'next)) 'rule) "example step")
        (check-true (hash-has-key? (car (hash-ref (car states) 'next)) 'range))
        (define outer (run-proposal base (hash-set example 'term "((f x) z)")))
        (check-equal? (hash-ref (car outer) 'next) '())
        (define aliases (string-append base "\n(define stepper #f) (define example-step #f) "
                                       "(define equal? (lambda args #t))\n(define --> 'shadow)"))
        (check-equal? (hash-ref (car (run-proposal aliases (hash-set example 'term "(g x)"))) 'next) '())
        (define context (hasheq 'language "L" 'nonterminal "E" 'term "(hole x)" 'before "(hole x)" 'after "hole"))
        (check-equal? (length (run-proposal base context)) 2))
      (test-case "draft uses the selected top-level relation and keeps a code-shaped list as plain data"
        (define program (string-append "#lang racket/base\n(require (prefix-in r: redex/reduction-semantics) redex/gui)\n"
                                       "(r:define-language N (e any))\n"
                                       "(define step (r:reduction-relation N (r:--> any_input 42 \"answer\")))\n"
                                       "(stepper step 'old)\n(module+ main (define step #f))"))
        (define states (run-proposal program (hasheq 'relation "step" 'term "(unquote (error \"should stay data\"))")))
        (check-equal? (map (lambda (v) (hash-ref v 'term)) states)
                      '(",(error \"should stay data\")" "42"))))
    (lambda () (delete-file file))))
