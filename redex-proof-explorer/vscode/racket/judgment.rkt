#lang racket/base

;; Build Redex derivations for a judgment in the user's own module.
;; `list` only reads syntax. `derive` instantiates the saved module, then asks
;; Redex for derivations of a judgment that is read as data.
(require "model-source.rkt"
         (only-in "grammar.rkt" languages language-name language-reason describe math-term print-term pattern-example)
         (only-in "stepper-call.rkt" with-source-module)
         json racket/list racket/match racket/port racket/string redex/reduction-semantics)
(provide judgment-forms describe-form read-judgment derive-judgment)

(struct rule (name range) #:transparent)
(struct form (name language mode contract range rules reason) #:transparent)

(define (dashes? v) (and (symbol? v) (regexp-match? #rx"^---+$" (symbol->string v))))

;; A rule is named by a string, or by a bare identifier beside its premises.
;; Premises and conclusions are always parenthesized.
(define (clause-name stx)
  (for/or ([part (in-list (or (syntax->list stx) '()))])
    (define v (syntax-e part))
    (cond [(string? v) v]
          [(and (symbol? v) (not (eq? v '...)) (not (dashes? v))) (symbol->string v)]
          [else #f])))

(define (judgment-forms src)
  (define top (top-forms (source-forms src)))
  (define plain (redex-names top 'define-judgment-form))
  (define extended (redex-names top 'define-extended-judgment-form))
  (define (range stx) (pos-range src (syntax-position stx) (syntax-span stx)))
  ;; A definition may sit directly inside a wrapper macro that records sites.
  (define forms
    (append* (for/list ([stx (in-list top)])
               (define xs (or (syntax->list stx) '()))
               (if (and (pair? xs) (memq (syntax-e (car xs)) '(quote quasiquote module module* module+)))
                   '()
                   (cons stx (filter (lambda (x) (pair? (or (syntax->list x) '()))) xs))))))
  (for*/list ([stx (in-list forms)]
              [xs (in-value (syntax->list stx))]
              #:when (and (pair? xs) (memq (syntax-e (car xs)) (append plain extended)))
              [body (in-value (if (memq (syntax-e (car xs)) extended) (cdr xs) xs))]
              #:when (and (>= (length body) 2) (identifier? (cadr body)))
              [parsed (in-value
                       (let loop ([rest (cddr body)] [options (hasheq)] [clauses '()])
                         (cond [(null? rest) (cons options (reverse clauses))]
                               [(and (keyword? (syntax-e (car rest))) (pair? (cdr rest)))
                                (loop (cddr rest) (hash-set options (syntax-e (car rest)) (cadr rest)) clauses)]
                               [else (loop (cdr rest) options (cons (car rest) clauses))])))]
              [spec (in-value (or (hash-ref (car parsed) '#:mode #f) (hash-ref (car parsed) '#:contract #f)))]
              [name (in-value (match (and spec (syntax->datum spec)) [(cons (? symbol? id) _) id] [_ #f]))]
              #:when name)
    (define mode (hash-ref (car parsed) '#:mode #f))
    (define contract (hash-ref (car parsed) '#:contract #f))
    (form name (syntax-e (cadr body))
          (and mode (map symbol->string (filter symbol? (cdr (syntax->datum mode)))))
          (and contract (raw src contract))
          (range stx)
          (for/list ([clause (in-list (cdr parsed))] #:when (pair? (or (syntax->list clause) '())))
            (rule (clause-name clause) (range clause)))
          (and (not mode)
               "Proof trees need a judgment form with #:mode. Redex cannot search for derivations of a modeless form."))))

(define escapes '(unquote unquote-splicing side-condition side-condition/hidden))
(define (escape? v)
  (cond [(pair? v) (or (escape? (car v)) (escape? (cdr v)))]
        [else (and (memq v escapes) #t)]))

;; Judgments that the module itself already asks Redex about, when they are
;; closed terms. An unquoted expression would need the surrounding bindings.
(define (examples src names)
  (define found '())
  (let walk ([stx (source-forms src)])
    (define xs (if (list? stx) stx (syntax->list stx)))
    (when (pair? xs)
      (when (and (memq (syntax-e (car xs)) '(judgment-holds build-derivations test-judgment-holds))
                 (pair? (cdr xs)))
        (define judgment (syntax->datum (cadr xs)))
        (when (and (pair? judgment) (list? judgment) (memq (car judgment) names) (not (escape? judgment)))
          (set! found (cons (cons (car judgment) (raw src (cadr xs))) found))))
      (for-each walk xs)))
  (remove-duplicates (reverse found)))

;; With no judgment in the file to start from, fill each input position of
;; the contract with a small term of its grammar. Outputs stay patterns.
(define (starter f defs)
  (define lang (findf (lambda (l) (eq? (language-name l) (form-language f))) defs))
  (define contract
    (and (form-contract f)
         (with-handlers ([exn:fail? (lambda (e) #f)]) (read (open-input-string (form-contract f))))))
  (define (unnamed p)
    (cond [(list? p) (map unnamed p)]
          [(and (symbol? p) (not (eq? p '_)) (regexp-match #rx"^([^_]+)_" (symbol->string p)))
           => (lambda (m) (string->symbol (cadr m)))]
          [else p]))
  (and lang (not (language-reason lang)) (form-mode f) (list? contract)
       (= (length contract) (add1 (length (form-mode f))))
       (let ([parts (for/list ([p (in-list (cdr contract))] [mode (in-list (form-mode f))])
                      (if (equal? mode "I") (pattern-example lang (unnamed p)) (print-term p)))])
         (and (andmap values parts)
              (string-join (cons (symbol->string (form-name f)) parts) " " #:before-first "(" #:after-last ")")))))

(define (describe-form f samples [defs '()])
  (define start (starter f defs))
  (define info
    (hasheq 'starter (or start 'null)
            'name (symbol->string (form-name f)) 'language (symbol->string (form-language f))
            'range (form-range f) 'supported (not (form-reason f))
            'mode (or (form-mode f) 'null) 'contract (or (form-contract f) 'null)
            'rules (for/list ([r (in-list (form-rules f))])
                     (hasheq 'name (or (rule-name r) 'null) 'range (rule-range r)))
            'examples (for/list ([s (in-list samples)] #:when (eq? (car s) (form-name f))) (cdr s))))
  (if (form-reason f) (hash-set info 'reason (form-reason f)) info))

(define (catalog src)
  (define forms (judgment-forms src))
  (define samples (examples src (map form-name forms)))
  (define defs (with-handlers ([exn:fail? (lambda (e) '())]) (languages src)))
  (hasheq 'forms (for/list ([f (in-list forms)]) (describe-form f samples defs))))

(define (read-judgment text)
  (define in (open-input-string text))
  (define datum
    (parameterize ([read-accept-reader #f] [read-accept-lang #f] [read-accept-graph #f] [read-accept-compiled #f])
      (define v (read in))
      (when (eof-object? v) (raise-user-error "Enter a judgment to build its proof tree."))
      (unless (eof-object? (read in)) (raise-user-error "Enter exactly one judgment."))
      v))
  (unless (and (pair? datum) (list? datum) (symbol? (car datum)))
    (raise-user-error "Enter a judgment as a parenthesized form that starts with the judgment's name."))
  ;; The judgment is a Redex term and pattern. Nothing in it is run as Racket.
  (when (escape? datum)
    (raise-user-error "Enter the judgment as a plain term. Unquoted expressions and side conditions are not evaluated."))
  datum)

;; A rule name locates a clause only when it is unique in its judgment form.
(define (rule-ranges forms)
  (for*/fold ([ranges (hash)]) ([f (in-list forms)] [r (in-list (form-rules f))])
    (define key (cons (form-name f) (rule-name r)))
    (hash-set ranges key (and (not (hash-has-key? ranges key)) (rule-range r)))))

;; Literals of the judgment's own grammars are shown as constructors.
(define (terminals src forms)
  (define defs (with-handlers ([exn:fail? (lambda (e) '())]) (languages src)))
  (remove-duplicates
   (append (map (lambda (f) (symbol->string (form-name f))) forms)
           (for*/list ([lang (in-list defs)]
                       #:when (and (not (language-reason lang)) (memq (language-name lang) (map form-language forms)))
                       [literal (in-list (hash-ref (describe lang) 'terminals '()))])
             literal))))

(define max-shown 16)
(define max-nodes 4096)
(define max-text (* 2 1024 1024))

(define (derive-judgment src text)
  (define datum (read-judgment text))
  (define forms (judgment-forms src))
  (define local (findf (lambda (f) (eq? (form-name f) (car datum))) forms))
  (when (and local (form-reason local)) (raise-user-error (form-reason local)))
  (define ranges (rule-ranges forms))
  (define nodes 0)
  (define size 0)
  (define (charge! printed)
    (set! size (+ size (string-length printed)))
    (when (> size max-text) (raise-user-error "This proof tree exceeds the display budget. Try a smaller judgment.")))
  (define (node d)
    (set! nodes (add1 nodes))
    (when (> nodes max-nodes)
      (raise-user-error (format "This proof tree exceeds ~a judgments. Try a smaller judgment." max-nodes)))
    (define conclusion (derivation-term d))
    (define name (derivation-name d))
    (define range (and (pair? conclusion) (hash-ref ranges (cons (car conclusion) name) #f)))
    (define printed (print-term conclusion))
    (charge! printed)
    (define out
      (hasheq 'rule (or name 'null) 'term printed 'math (math-term conclusion charge!)
              'premises (map node (derivation-subs d))))
    (if range (hash-set out 'range range) out))
  (define found
    (with-source-module src (lambda _ (void))
      (lambda (source-module)
        (parameterize ([current-namespace (module->namespace source-module)])
          (eval #`(build-derivations #,(namespace-syntax-introduce (datum->syntax #f datum))))))))
  (define shown (if (> (length found) max-shown) (take found max-shown) found))
  (hasheq 'judgment (print-term datum) 'count (length found)
          'derivations (map node shown) 'terminals (terminals src forms)))

(module+ main
  (with-handlers ([exn:fail? (lambda (ex) (eprintf "~a\n" (exn-message ex)) (exit 1))])
    (match (vector->list (current-command-line-arguments))
      [(list "list" file) (write-json (catalog (load-source file)))]
      [(list "derive" file)
       (define text (port->string (current-input-port)))
       (write-json (derive-judgment (load-source file) text))]
      [_ (raise-user-error "Expected list FILE or derive FILE with a judgment on stdin.")])))

(module+ test
  (require rackunit racket/file)
  (define file (make-temporary-file "reflex-judgment-~a.rkt"))
  (define model
    (string-append
     "#lang racket\n(require redex/reduction-semantics)\n"
     "(define-language STLC\n  [e x (λ (x t) e) (e e) n (+ e e)]\n  [n number]\n  [t num (t -> t)]\n"
     "  [Γ · (x t Γ)]\n  [x variable-not-otherwise-mentioned])\n"
     "(define-judgment-form STLC\n  #:mode (lookup I I O)\n  #:contract (lookup Γ x t)\n"
     "  [(lookup (x t Γ) x t)]\n"
     "  [(lookup Γ x_2 t_2)\n   (side-condition ,(not (equal? (term x_1) (term x_2))))\n"
     "   ---------------------- next\n   (lookup (x_1 t_1 Γ) x_2 t_2)])\n"
     "(define-judgment-form STLC\n  #:mode (types I I O)\n  #:contract (types Γ e t)\n"
     "  [(lookup Γ x t)\n   ------------- \"var\"\n   (types Γ x t)]\n"
     "  [------------- \"num\"\n   (types Γ n num)]\n"
     "  [(types Γ e_1 num) (types Γ e_2 num)\n   ------------- \"add\"\n   (types Γ (+ e_1 e_2) num)]\n"
     "  [(types (x t_1 Γ) e t_2)\n   ------------- \"abs\"\n   (types Γ (λ (x t_1) e) (t_1 -> t_2))]\n"
     "  [(types Γ e_1 (t_2 -> t)) (types Γ e_2 t_2)\n   ------------- \"app\"\n   (types Γ (e_1 e_2) t)])\n"
     "(define-judgment-form STLC\n  #:mode (pick I O)\n  [(pick (+ e_1 e_2) e_1) \"left\"]\n  [(pick (+ e_1 e_2) e_2) \"right\"])\n"
     "(define-judgment-form STLC\n  #:contract (free e)\n  [(free x)])\n"
     "(define env (term ·))\n"
     "(judgment-holds (types · ((λ (x num) (+ x 1)) 2) t))\n"
     "(judgment-holds (types ,env 1 t))\n"
     "(module+ main (error 'main \"the main submodule must not run\"))\n"))
  (define (rules-of n) (cons (hash-ref n 'rule) (append-map rules-of (hash-ref n 'premises))))
  (dynamic-wind
   void
   (lambda ()
     (display-to-file model file #:exists 'truncate)
     (define src (load-source file))
     (define lines (string-split model "\n" #:trim? #f))
     (define (slice range)
       (define start (hash-ref range 'start))
       (substring (list-ref lines (hash-ref start 'line)) (hash-ref start 'character)))
     (test-case "discovery reads modes, rule names, clause ranges and closed examples from syntax"
       (define forms (hash-ref (catalog src) 'forms))
       (check-equal? (map (lambda (f) (hash-ref f 'name)) forms) '("lookup" "types" "pick" "free"))
       (define types (second forms))
       (check-equal? (hash-ref types 'mode) '("I" "I" "O"))
       (check-equal? (hash-ref types 'contract) "(types Γ e t)")
       ;; Inputs of the contract become small closed terms. The output stays a pattern.
       (check-equal? (hash-ref types 'starter) "(types · 0 t)")
       (check-equal? (hash-ref types 'language) "STLC")
       (check-equal? (map (lambda (r) (hash-ref r 'name)) (hash-ref types 'rules)) '("var" "num" "add" "abs" "app"))
       (check-equal? (map (lambda (r) (hash-ref r 'name)) (hash-ref (first forms) 'rules)) (list 'null "next"))
       (check-regexp-match #rx"^\\[\\(types \\(x t_1 Γ\\) e t_2\\)" (slice (hash-ref (fourth (hash-ref types 'rules)) 'range)))
       ;; The example that unquotes a module variable is not offered.
       (check-equal? (hash-ref types 'examples) '("(types · ((λ (x num) (+ x 1)) 2) t)"))
       (check-false (hash-ref (fourth forms) 'supported))
       (check-regexp-match #rx"#:mode" (hash-ref (fourth forms) 'reason)))
     (test-case "a derivation carries each rule, its premises and the source clause that justifies it"
       (define out (derive-judgment src "(types · ((λ (x num) (+ x 1)) 2) t)"))
       (check-equal? (hash-ref out 'count) 1)
       (define root (car (hash-ref out 'derivations)))
       (check-equal? (hash-ref root 'term) "(types · ((λ (x num) (+ x 1)) 2) num)")
       (check-equal? (rules-of root) (list "app" "abs" "add" "var" 'null "num" "num"))
       (check-regexp-match #rx"^\\[\\(types Γ e_1 \\(t_2 -> t\\)\\)" (slice (hash-ref root 'range)))
       (define lookup (car (hash-ref (car (hash-ref (car (hash-ref (car (hash-ref root 'premises)) 'premises)) 'premises)) 'premises)))
       (check-equal? (hash-ref lookup 'term) "(lookup (x num ·) x num)")
       ;; The only unnamed clause of lookup is still located.
       (check-regexp-match #rx"^\\[\\(lookup \\(x t Γ\\) x t\\)\\]" (slice (hash-ref lookup 'range)))
       (check-equal? (hash-ref (hash-ref root 'math) 'kind) "list")
       (check-not-false (member "λ" (hash-ref out 'terminals)))
       (check-not-false (member "types" (hash-ref out 'terminals))))
     (test-case "several derivations, none, and a judgment that only checks an output"
       (define both (derive-judgment src "(pick (+ 1 2) e)"))
       (check-equal? (hash-ref both 'count) 2)
       (check-equal? (sort (map (lambda (d) (hash-ref d 'term)) (hash-ref both 'derivations)) string<?)
                     '("(pick (+ 1 2) 1)" "(pick (+ 1 2) 2)"))
       (check-equal? (hash-ref (derive-judgment src "(types · (1 2) t)") 'count) 0)
       (check-equal? (hash-ref (derive-judgment src "(types · 1 num)") 'count) 1)
       (check-equal? (hash-ref (derive-judgment src "(types · 1 (num -> num))") 'count) 0)
       (check-equal? (rules-of (car (hash-ref (derive-judgment src "(lookup (y num (x (num -> num) ·)) x t)") 'derivations)))
                     (list "next" 'null)))
     (test-case "input is data, and unsupported judgments are explained"
       (for ([bad '("" "x" "(types · 1 t) extra" "(types · ,(error 'ran) t)" "(types · 1 (side-condition t (error 'ran)))"
                    "#reader x (types)")])
         (check-exn exn:fail? (lambda () (derive-judgment src bad))))
       (check-exn #rx"not evaluated" (lambda () (read-judgment "(types ,@x)")))
       (check-exn #rx"#:mode" (lambda () (derive-judgment src "(free x)")))
       (check-exn exn:fail? (lambda () (derive-judgment src "(missing 1)")))
       ;; Redex enforces the contract of the judgment's inputs.
       (check-exn exn:fail? (lambda () (derive-judgment src "(types · (λ) t)")))))
   (lambda () (delete-file file))))
