#lang racket

(require json racket/runtime-path
         redex/reduction-semantics
         (only-in text-block $/ happend lines->tblock tblock->string)
         "model.rkt" "trace.rkt")

(provide explore proof->block explore-steps)

(define-runtime-path default-term "example.term")
(define-runtime-path model-file "model.rkt")

;; Count the same normalized characters as read-syntax. VS Code columns index
;; UTF-16 code units, so a tab advances once and a non-BMP character twice.
(define (read-source file)
  (regexp-replace* #rx"\r\n?" (file->string file) "\n"))

(define (positions text)
  (define result (make-vector (add1 (string-length text))))
  (define (point line col) (hasheq 'line line 'character col))
  (vector-set! result 0 (point 0 0))
  (for/fold ([line 0] [col 0]) ([ch (in-string text)] [i (in-naturals 1)])
    (define newline? (char=? ch #\newline))
    (define next-line (if newline? (add1 line) line))
    (define next-col (if newline? 0 (+ col (if (> (char->integer ch) #xffff) 2 1))))
    (vector-set! result i (point next-line next-col))
    (values next-line next-col))
  result)

(define (source-range index start length)
  (hasheq 'start (vector-ref index start) 'end (vector-ref index (+ start length))))

(define (syntax-range index stx)
  (source-range index (sub1 (syntax-position stx)) (syntax-span stx)))

(define (read-term text file)
  (define port (open-input-string text))
  (port-count-lines! port)
  (parameterize ([read-accept-lang #f] [read-accept-reader #f]
                 [read-accept-compiled #f] [read-accept-graph #f])
    (define term (read-syntax file port))
    (when (eof-object? term) (error 'wf "~a: expected one lambda term, found an empty file" file))
    (unless (eof-object? (read-syntax file port))
      (error 'wf "~a: expected exactly one lambda term" file))
    term))

;; The wf contract accepts only e. If it rejects an input, locate the first
;; grammar mismatch before asking Redex for a derivation.
(define (grammar-error stx file index)
  (define (reject src expected)
    (define point (hash-ref (syntax-range index src) 'start))
    (error 'wf "~a:~a:~a: outside the Lambda grammar; expected ~a, found ~s"
           file (add1 (hash-ref point 'line)) (add1 (hash-ref point 'character))
           expected (syntax->datum src)))
  (let locate ([src stx])
    (match (syntax->list src)
      [(list (app syntax-e 'lambda) binding body)
       (define binders (syntax->list binding))
       (unless (and binders (= (length binders) 1)
                    (redex-match? Lambda x (syntax->datum (first binders))))
         (reject binding "a single variable in parentheses"))
       (locate body)]
      [(cons (app syntax-e 'lambda) _) (reject src "(lambda (x) e)")]
      [(list operator operand)
       (locate (if (redex-match? Lambda e (syntax->datum operator)) operand operator))]
      [_ (reject src "a variable other than lambda, (lambda (x) e), or (e e)")])))

(define (token text kind source range)
  (hasheq 'text text 'kind kind 'source source 'range range))

;; The proof tree and the stepper use one printer. Paths are stored backwards
;; during the walk so that extending a path takes constant time. Child 0/1 is
;; an application's operator/operand, and child 2 is an abstraction's body.
(define (walk-term stx emit #:visit [visit (lambda (path write-pieces) (write-pieces))])
  (let walk ([src stx] [context 'root] [path '()])
    (define (at text kind [source src]) (emit text kind source path))
    (define (group when? write-inner)
      (when when? (at "(" "punctuation"))
      (write-inner)
      (when when? (at ")" "punctuation")))
    (visit path
           (lambda ()
             (match (syntax->list src)
               [#f (at (~s (syntax-e src)) "variable")]
               [(list kw binding body)
                (define x (first (syntax->list binding)))
                (group (memq context '(operator operand))
                       (lambda ()
                         (at "λ" "constructor" kw)
                         (at (~s (syntax-e x)) "binder" x)
                         (at ". " "punctuation" binding)
                         (walk body 'root (cons 2 path))))]
               [(list operator operand)
                (group (eq? context 'operand)
                       (lambda ()
                         (walk operator 'operator (cons 0 path))
                         (at " " "punctuation")
                         (walk operand 'operand (cons 1 path))))])))))

(define (proof-node proof stx id term-index rule-index rule-text)
  (match-define (list 'wf datum) (derivation-term proof))
  (unless (equal? datum (syntax->datum stx))
    (error 'explore "source and derivation disagree at ~a" id))
  (define rule (derivation-name proof))
  (match-define (list clause-site bar-site name-site wf-site) (hash-ref rule-sites rule))
  (define (site span) (apply source-range rule-index span))
  (define pieces (syntax->list stx))
  (define premise-sources
    (match rule ["var" '()] ["lambda" (list (third pieces))] ["app" pieces]))
  (define subs (derivation-subs proof))
  (unless (= (length premise-sources) (length subs))
    (error 'explore "premise arity changed for rule ~a" rule))
  (define expression
    (let ([pieces '()])
      (walk-term stx (lambda (text kind src path)
                       (set! pieces (cons (token text kind "term" (syntax-range term-index src)) pieces))))
      (reverse pieces)))
  (define (group text)
    (hash-set (token text "punctuation" "term" (syntax-range term-index stx)) 'judgmentOnly #t))
  ;; A lambda body extends to the right. Group it before appending membership.
  (define lhs
    (if (equal? rule "lambda") (append (list (group "(")) expression (list (group ")"))) expression))
  (define conclusion-tokens
    (append lhs
            (list (token " ∈ " "judgment" "rule" (site wf-site))
                  (token "Λ" "language" "rule" (site language-site)))))
  (define (join-tokens ts)
    (apply string-append (map (lambda (t) (hash-ref t 'text)) ts)))
  (define tokens
    (append (list (token "─" "inference" "rule" (site bar-site))
                  (token rule "rule" "rule" (site name-site)))
            conclusion-tokens))
  (hasheq 'id id 'rule rule
          'redex (~s (derivation-term proof))
          'ruleText (substring rule-text (first clause-site) (apply + clause-site))
          'termRange (syntax-range term-index stx) 'ruleRange (site clause-site)
          'term (join-tokens expression) 'conclusion (join-tokens conclusion-tokens)
          'tokens (for/list ([t (in-list tokens)] [i (in-naturals)])
                    (hash-set t 'id (format "~a:~a" id i)))
          'premises (for/list ([sub (in-list subs)] [src (in-list premise-sources)]
                               [i (in-naturals)])
                      (proof-node sub src (format "~a.~a" id i) term-index rule-index rule-text))))

(define (load-term file)
  (define path (simplify-path (path->complete-path file)))
  (define text (read-source path))
  (define term-index (positions text))
  (define stx (read-term text path))
  (define datum (syntax->datum stx))
  (unless (redex-match? Lambda e datum)
    (grammar-error stx path term-index))
  (values path stx datum term-index))

;; A displayed state can be synthesized by substitution. Its proof refers to
;; spans in that displayed term, never to offsets in the original input file.
(define (display-proof datum spans)
  (match-define (list root) (build-derivations (wf ,datum)))
  (let walk ([proof root] [path '()])
    (define rule (derivation-name proof))
    (define branches (match rule ["app" '(0 1)] ["lambda" '(2)] ["var" '()]))
    (hasheq 'rule rule 'span (hash-ref spans path)
            'premises (for/list ([sub (in-list (derivation-subs proof))] [branch (in-list branches)])
                        (walk sub (cons branch path))))))

(define (beta-roles datum focus spans binders)
  (define redex (for/fold ([t datum]) ([i (in-list (reverse focus))]) (list-ref t i)))
  (match-define (list (list 'lambda (list parameter) body) argument) redex)
  (define operator (cons 0 focus))
  ;; These are exactly the uses of the operator's parameter in its body.
  ;; A nested binder with the same name shadows it throughout that body.
  (define (uses expr path)
    (match expr
      [(? symbol? x) (if (eq? x parameter) (list (hash-ref spans path)) '())]
      [(list 'lambda (list x) inner) (if (eq? x parameter) '() (uses inner (cons 2 path)))]
      [(list left right) (append (uses left (cons 0 path)) (uses right (cons 1 path)))]))
  (hasheq 'parameter (list (hash-ref binders operator))
          'argument (list (hash-ref spans (cons 1 focus)))
          'occurrence (uses body (cons 2 operator))))

(define (render-step-term datum path #:proof? [proof? #f] #:roles? [roles? #f])
  (define focus (reverse path))
  (define out (open-output-string))
  (define chars 0)
  (define units 0)
  (define focus-start #f)
  (define focus-end #f)
  (define spans (make-hash))
  (define binders (make-hash))
  (define (span start end) (hasheq 'start start 'end end))
  (define (emit s kind src p)
    (define start units)
    (display s out)
    (set! chars (+ chars (string-length s)))
    (set! units (+ units (for/sum ([c (in-string s)]) (if (> (char->integer c) #xffff) 2 1))))
    (when (and roles? (equal? kind "binder")) (hash-set! binders p (span start units))))
  (define (visit p write-pieces)
    (define char-start chars)
    (define unit-start units)
    (write-pieces)
    (define target? (equal? p focus))
    (when target? (set! focus-start char-start) (set! focus-end chars))
    (when (or proof? roles? target?) (hash-set! spans p (span unit-start units))))
  (walk-term (datum->syntax #f datum) emit #:visit visit)
  (unless focus-start (error 'render-step-term "no occurrence at ~s in ~s" path datum))
  (define text (get-output-string out))
  (hasheq 'text text 'focus (substring text focus-start focus-end) 'span (hash-ref spans focus)
          'proof (and proof? (display-proof datum spans))
          'roles (and roles? (beta-roles datum focus spans binders))))

(define (explore-steps [file default-term] #:max-steps [limit 48])
  (define-values (path stx datum index) (load-term file))
  (define model-index (positions (read-source model-file)))
  (reduction-trace datum path model-file render-step-term
                   (lambda (offsets) (apply source-range model-index offsets)) #:max-steps limit))

(define (explore [file default-term])
  (define-values (path stx datum term-index) (load-term file))
  ;; This grammar has exactly one syntax rule per expression form.
  (match (build-derivations (wf ,datum))
    [(list proof)
     (define rule-text (read-source model-file))
     (hasheq 'schemaVersion 1 'termFile (path->string path) 'ruleFile (path->string model-file)
             'root (proof-node proof stx "n" term-index (positions rule-text) rule-text))]
    ['() (error 'wf "~a: no derivation for ~s" path datum)]
    [_ (error 'wf "the syntax judgment unexpectedly has multiple derivations")]))

(define (proof->block root #:full-judgments? [full? #f])
  (let render ([node root] [root? #t])
    (define children
      (for/list ([child (in-list (hash-ref node 'premises))]) (render child #f)))
    (define premises
      (if (null? children) (lines->tblock '())
          (apply happend #:align 'bottom (add-between children "   "))))
    (define label (if (or root? full?) (hash-ref node 'conclusion)
                      (hash-ref node 'term (lambda () (hash-ref node 'conclusion)))))
    ;; $/ puts the baseline on the bar, so happend aligns each rule name with it.
    (happend ($/ premises label) (format " [~a]" (hash-ref node 'rule)))))

(module+ main
  (define mode 'terminal)
  (define full? #f)
  (command-line
   #:program "reflex"
   #:once-any [("--json") "Emit the derivation with token and source ranges" (set! mode 'json)]
              [("--steps") "Emit Redex reductions and source stops as JSON" (set! mode 'steps)]
              [("--native-stepper") "Open the same reduction relation in the Redex GUI" (set! mode 'gui)]
   #:once-each [("--full-judgments") "Print membership in Λ at every step" (set! full? #t)]
   #:args ([file default-term])
   (with-handlers ([exn:fail? (lambda (ex) (eprintf "~a\n" (exn-message ex)) (exit 1))])
     (case mode
       [(steps) (write-json (explore-steps file)) (newline)]
       [(gui) (define-values (path stx datum index) (load-term file))
              (define native-stepper
                (with-handlers ([exn:fail:filesystem:missing-module?
                                 (lambda (ex)
                                   (raise-user-error 'native-stepper
                                     "Install the optional Redex GUI with raco pkg install --auto redex-gui-lib.\n~a"
                                     (exn-message ex)))])
                  (dynamic-require 'redex/gui 'stepper)))
              (native-stepper reduces datum)]
       [(json) (write-json (explore file)) (newline)]
       [else
        (define document (explore file))
        (define block (proof->block (hash-ref document 'root) #:full-judgments? full?))
        (displayln (regexp-replace* #px"(?m: +$)" (tblock->string block) ""))]))))

(module+ test
  (require rackunit)
  (define (with-term text proc)
    (define file (make-temporary-file "redex-term-~a.term"))
    (dynamic-wind
      void
      (lambda () (display-to-file text file #:exists 'truncate) (proc file))
      (lambda () (delete-file file))))
  (define (get-root text)
    (with-term text (lambda (file) (hash-ref (explore file) 'root))))
  (define (nodes n)
    (cons n (append-map nodes (hash-ref n 'premises))))
  (define (tokens-of-kind n kind)
    (filter (lambda (t) (equal? kind (hash-ref t 'kind))) (hash-ref n 'tokens)))

  (test-case "premises, labels and fraction baselines on an asymmetric tree"
    (define root (get-root "(x (lambda (y) y))"))
    (check-equal? (map (lambda (n) (hash-ref n 'rule)) (nodes root))
                  '("app" "var" "lambda" "var"))
    (define lines (string-split (tblock->string (proof->block root)) "\n"))
    (check-equal? (length lines) 6)
    (check-regexp-match #rx"─ \\[var\\].*─ \\[lambda\\]" (third lines))
    (check-regexp-match #rx"^ *x +λy[.] y *$" (fourth lines))
    (check-equal? (string-trim (last lines)) "x (λy. y) ∈ Λ")
    (define full-tree (tblock->string (proof->block root #:full-judgments? #t)))
    (check-equal? (length (regexp-match* #rx"∈ Λ" full-tree)) 4)
    (check-regexp-match #rx"[(]λy[.] y[)] ∈ Λ" full-tree))

  (test-case "mathematical grouping preserves the underlying Redex term"
    (for ([input '("((a b) c)" "(a (b c))" "(lambda (x) (x y))" "((lambda (x) x) y)")]
          [math '("a b c" "a (b c)" "λx. x y" "(λx. x) y")])
      (define root (get-root input))
      (check-equal? (hash-ref root 'term) math)
      (check-equal? (hash-ref root 'redex) (format "(wf ~a)" input))
      (define visible (drop (hash-ref root 'tokens) 2))
      (check-equal? (apply string-append (map (lambda (t) (hash-ref t 'text)) visible))
                    (hash-ref root 'conclusion))
      (check-equal?
       (apply string-append
              (for/list ([t (in-list visible)]
                         #:unless (or (hash-ref t 'judgmentOnly #f)
                                      (member (hash-ref t 'kind) '("judgment" "language"))))
                (hash-ref t 'text)))
       math)))

  (test-case "equal names keep distinct occurrences in VS Code UTF-16 columns"
    (define root (get-root "; comment\r\n\t(lambda (😀)\r\n  (😀 😀))"))
    (define selected (append (tokens-of-kind root "binder") (tokens-of-kind root "variable")))
    (define (coordinates token)
      (define span (hash-ref token 'range))
      (for/list ([endpoint '(start end)])
        (define loc (hash-ref span endpoint))
        (list (hash-ref loc 'line) (hash-ref loc 'character))))
    (check-equal? (map coordinates selected)
                  '(((1 10) (1 12)) ((2 3) (2 5)) ((2 6) (2 8))))
    (define ids (append-map (lambda (n) (map (lambda (t) (hash-ref t 'id)) (hash-ref n 'tokens)))
                            (nodes root)))
    (check-equal? (length ids) (length (remove-duplicates ids))))

  (test-case "source ranges address actual rule names, bars, and judgments"
    (define source-lines (string-split (read-source model-file) "\n" #:trim? #f))
    (for* ([n (in-list (nodes (get-root "(x (lambda (x) x))")))]
           [t (in-list (hash-ref n 'tokens))]
           #:when (member (hash-ref t 'kind) '("inference" "rule" "judgment" "language")))
      (define range (hash-ref t 'range))
      (define start (hash-ref range 'start))
      (define end (hash-ref range 'end))
      (define slice (substring (list-ref source-lines (hash-ref start 'line))
                               (hash-ref start 'character) (hash-ref end 'character)))
      (match (hash-ref t 'kind)
        ["inference" (check-regexp-match #rx"^-+$" slice)]
        ["rule" (check-equal? slice (~s (hash-ref n 'rule)))]
        ["judgment" (check-equal? slice "wf")]
        ["language" (check-regexp-match #rx"[(]define-language Lambda$"
                                        (substring (list-ref source-lines (hash-ref end 'line))
                                                   0 (hash-ref end 'character)))
                    (check-equal? slice "Lambda")])))

  (test-case "free variables are valid and invalid input never fabricates a proof"
    (check-exn #rx":2:3: outside the Lambda grammar;.*found \\(x x x\\)"
               (lambda () (get-root "(lambda (x)\n  (x x x))")))
    (check-equal? (hash-ref (get-root "free") 'rule) "var")
    (for ([text (in-list '("" "x y" "(lambda (x y) x)" "(a b c)" "4" "#lang racket\nx" "#reader racket x"))])
      (check-exn exn:fail? (lambda () (get-root text))))))

(module+ test
  (define (run-steps text #:max-steps [n 48])
    (with-term text (lambda (f) (explore-steps f #:max-steps n))))
  (define (slice file r)
    (define lines (string-split (read-source file) "\n" #:trim? #f))
    (define (offset endpoint)
      (define pos (hash-ref r endpoint))
      (+ (hash-ref pos 'character)
         (for/sum ([line (in-list (take lines (hash-ref pos 'line)))])
           (add1 (string-length line)))))
    (substring (string-join lines "\n") (offset 'start) (offset 'end)))

  (test-case "named Redex reductions and source-mapped BNF stops"
    (define d (run-steps "(((lambda (f) f) (lambda (x) x)) (lambda (y) y))"))
    (define steps (hash-ref d 'steps))
    (check-equal? (map (lambda (s) (hash-ref s 'path)) steps) '((0) ()))
    (check-equal? (map (lambda (s) (hash-ref s 'rule)) steps) '("βv" "βv"))
    (check-equal? (hash-ref (first steps) 'after) (hash-ref (second steps) 'before))
    (check-equal? (hash-ref d 'final) "λy. y")
    (define snippets (for/list ([s (in-list (hash-ref (first steps) 'stops))])
                       (slice model-file (hash-ref s 'range))))
    (check-equal? (take snippets 5) '("(E e)" "(e e)" "(lambda (x) e)" "(lambda (x) e)" "x"))
    (check-true (string-contains? (list-ref snippets 5) "(substitute e x v)"))
    (check-equal? (last snippets) "(lambda (x) e)")
    (check-equal? (slice model-file (hash-ref (hash-ref d 'terminalStop) 'range)) "(lambda (x) e)"))

  (test-case "CBV redex occurrence spans identify the left then right duplicate in UTF-16"
    (define d (run-steps "(((lambda (😀) 😀) (lambda (y) y)) ((lambda (😀) 😀) (lambda (y) y)))"))
    (define steps (hash-ref d 'steps))
    (check-equal? (map (lambda (s) (hash-ref s 'path)) steps) '((0) (1) ()))
    (for ([s (in-list steps)])
      (for ([field '(before after)] [selected '(redex contractum)] [span '(redexSpan contractumSpan)])
        (define str (hash-ref s field))
        (define focus (hash-ref s selected))
        (define offsets (hash-ref s span))
        (define start (hash-ref offsets 'start))
        (define end (hash-ref offsets 'end))
        ;; Double the non-BMP code point so string indices stand in for JS UTF-16.
        (define (units text) (string-replace text "😀" "__"))
        (check-equal? (substring (units str) start end) (units focus))))
    (check-equal? (hash-ref (hash-ref (first steps) 'redexSpan) 'start) 0)
    (check-true (> (hash-ref (hash-ref (second steps) 'redexSpan) 'start) 0)))

  (test-case "reductions avoid capture, respect shadowing and stop at abstractions"
    (match-define (list (list "βv" result))
      (apply-reduction-relation/tag-with-names reduces
        '((lambda (x) (lambda (y) x)) (lambda (z) y))))
    (check-true (alpha-equivalent? Lambda-v result '(lambda (fresh) (lambda (z) y))))
    (check-false (alpha-equivalent? Lambda-v result '(lambda (y) (lambda (z) y))))
    (check-equal? (apply-reduction-relation reduces '(lambda (f) ((lambda (x) x) (lambda (y) y)))) '())
    (match-define (list shadowed)
      (apply-reduction-relation reduces '((lambda (x) (lambda (x) x)) (lambda (z) free))))
    (check-true (alpha-equivalent? Lambda-v shadowed '(lambda (x) x)))
    (for ([s '("hole" "v" "E")]) (check-equal? (hash-ref (run-steps s) 'status) "stuck")))

  (test-case "trace reports cycles, terminal, stuck and budget outcomes"
    (define cycle (run-steps "((lambda (x) (x x)) (lambda (x) (x x)))"))
    (check-equal? (hash-ref cycle 'status) "cycle")
    (check-equal? (length (hash-ref cycle 'steps)) 1)
    (check-equal? (hash-ref (run-steps "x") 'steps) '())
    (check-equal? (hash-ref (run-steps "(lambda (x) x)" #:max-steps 0) 'status) "value")
    (check-equal? (hash-ref (run-steps "((lambda (x) x) (lambda (y) y))" #:max-steps 0) 'status) "limit")
    ;; A small enough redex can still grow beyond the budget in one contraction.
    (define (dup n t) (if (zero? n) t (let ([v (dup (sub1 n) t)]) (list v v))))
    (define large (run-steps (~s `((lambda (x) ,(dup 5 'x)) (lambda (y) ,(dup 5 'y))))))
    (check-equal? (hash-ref large 'status) "limit")
    (check-equal? (hash-ref large 'steps) '())))

(module+ test
  (define (span-ends span)
    (list (hash-ref span 'start) (hash-ref span 'end)))
  (test-case "substitution highlights respect shadowing, repeated names, and UTF-16"
    (define d (run-steps "((lambda (😀) (😀 ((lambda (😀) 😀) 😀))) (lambda (😀) 😀))"))
    (define edge (first (hash-ref d 'steps)))
    (define roles (hash-ref edge 'roles))
    (define before (hash-ref edge 'before))
    (check-equal? before "(λ😀. 😀 ((λ😀. 😀) 😀)) (λ😀. 😀)")
    ;; Each emoji occupies two VS Code/JS offsets. The variable inside the
    ;; nested abstraction and the binder/use in the argument are independent.
    (check-equal? (map span-ends (hash-ref roles 'parameter)) '((2 4)))
    (check-equal? (map span-ends (hash-ref roles 'occurrence)) '((6 8) (20 22)))
    (define arg (first (hash-ref roles 'argument)))
    (define units (string-replace before "😀" "XX"))
    (check-equal? (substring units (hash-ref arg 'start) (hash-ref arg 'end)) "(λXX. XX)")
    (define erased (first (hash-ref (run-steps "((lambda (x) (lambda (x) x)) (lambda (x) x))") 'steps)))
    (check-equal? (hash-ref (hash-ref erased 'roles) 'occurrence) '()))

  (test-case "state proofs are actual wf derivations with exact current-term ranges"
    (define start '(((lambda (f) f) (lambda (x) x)) ((lambda (f) f) (lambda (x) x))))
    (define d (run-steps (~s start)))
    (define (verify node proof text)
      (check-equal? (hash-ref node 'rule) (derivation-name proof))
      (define raw (second (derivation-term proof)))
      (define displayed (hash-ref (render-step-term raw '()) 'text))
      (match-define (list from to) (span-ends (hash-ref node 'span)))
      (define fragment (substring text from to))
      (check-true (or (equal? fragment displayed) (equal? fragment (string-append "(" displayed ")"))))
      (define children (hash-ref node 'premises))
      (check-equal? (length children) (length (derivation-subs proof)))
      (for ([n (in-list children)] [p (in-list (derivation-subs proof))]) (verify n p text)))
    (define final
      (for/fold ([datum start]) ([edge (in-list (hash-ref d 'steps))])
        (define root (hash-ref edge 'proof))
        (match-define (list proof) (build-derivations (wf ,datum)))
        (verify root proof (hash-ref edge 'before))
        (define target
          (for/fold ([n root]) ([i (in-list (hash-ref edge 'path))])
            (list-ref (hash-ref n 'premises) i)))
        (check-equal? (hash-ref target 'rule) "app")
        (check-equal? (hash-ref target 'span) (hash-ref edge 'redexSpan))
        (first (apply-reduction-relation reduces datum))))
    (match-define (list proof) (build-derivations (wf ,final)))
    (verify (hash-ref d 'finalProof) proof (hash-ref d 'final))
    (define stuck (run-steps "x"))
    (check-equal? (hash-ref (hash-ref stuck 'finalProof) 'rule) "var")))
