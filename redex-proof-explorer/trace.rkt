#lang racket

(require json redex/reduction-semantics "model.rkt")
(provide reduction-trace)

;; Each reduction comes from Redex. The context returned by a Redex match
;; identifies the occurrence even if several subexpressions print identically.
(define (redex-path t)
  (define ctx
    (redex-let Lambda-v ([(in-hole E ((lambda (x) e) v)) t])
      (term E)))
  (let visit ([c ctx])
    (match c
      [(== (term hole)) '()]
      [(list a b) (or (let ([p (visit a)]) (and p (cons 0 p)))
                      (let ([p (visit b)]) (and p (cons 1 p))))]
      [_ #f])))

(define (at-path t path)
  (for/fold ([subterm t]) ([i (in-list path)]) (list-ref subterm i)))

(define (expression-production t)
  (match t
    [(? symbol?) '(e x)]
    [(list 'lambda _ _) '(e (lambda (x) e))]
    [(list _ _) '(e (e e))]))

;; Count before rendering. Even with a finite step count, substitution can
;; expand a term exponentially; keep the CLI and its JSON bounded as well.
(define (within-budget? datum)
  (define remaining-nodes 512)
  (define remaining-chars 4096)
  (let visit ([t datum])
    (set! remaining-nodes (sub1 remaining-nodes))
    (and (positive? remaining-nodes)
         (if (symbol? t)
             (begin (set! remaining-chars (- remaining-chars (string-length (symbol->string t))))
                    (>= remaining-chars 0))
             (andmap visit t)))))

(define (reduction-trace input term-file rule-file render range-at #:max-steps [max-steps 48])
  (define (role-word role text) (hasheq 'role role 'text text))
  (define (stop offsets label parts #:kind [kind #f])
    (define words (if (string? parts) (list parts) parts))
    (define explanation
      (apply string-append (for/list ([word (in-list words)])
                             (if (hash? word) (hash-ref word 'text) word))))
    (define s (hasheq 'label label 'explanation explanation 'range (range-at offsets)))
    (define site (if kind (hash-set s 'kind kind) s))
    (if (string? parts) site (hash-set site 'explanationParts parts)))
  (define (syntax-stop key label why)
    (stop (hash-ref syntax-sites key) label why))
  (define (eval-stop key label why)
    (stop (hash-ref evaluation-sites key) label why))
  (define (brief t)
    (define s (hash-ref (render t '()) 'text))
    (if (> (string-length s) 48) (string-append (substring s 0 47) "…") s))
  (define (make-stops path redex result)
    (match-define (list (list 'lambda (list parameter) body) argument) redex)
    (define x (brief parameter))
    (define arg (brief argument))
    (append
     (for/list ([i (in-list path)] [depth (in-naturals 1)])
       (if (zero? i)
           (eval-stop '(E (E e)) "Operator context"
                      (format "At depth ~a, enter the operator of this application." depth))
           (eval-stop '(E (v E)) "Argument context"
                      (format "At depth ~a the operator is a value, so continue into the right-hand subterm." depth))))
     (list
      (syntax-stop '(e (e e)) "Application"
                   (list "The focused expression has an operator and an " (role-word "argument" "argument") "."))
      (syntax-stop '(e (lambda (x) e)) "Abstraction"
                   (list "The operator binds its " (role-word "parameter" "parameter")
                         (format " ~a in the body ~a." x (brief body))))
      (eval-stop '(v (lambda (x) e)) "Value"
                 (list "The " (role-word "argument" "argument")
                       (format " ~a is a lambda abstraction and therefore a value." arg)))
      (syntax-stop (expression-production body) "Function body"
                   (format "This production describes ~a, the body used for substitution." (brief body)))
      (stop beta-site "βv reduction"
            (list "Redex substitutes the " (role-word "argument" "argument") " " arg
                  " for free " (role-word "occurrence" "occurrences") " of the "
                  (role-word "parameter" "parameter") " " x " in the body, avoiding capture.")
            #:kind "reduction")
      (syntax-stop (expression-production result) "Result form"
                   (format "The replacement ~a has this form in the grammar." (brief result))))))
  (define origin (and (within-budget? input) (hash-ref (render input '()) 'text)))
  (define (finish t current history status reason last-stop)
    (hasheq 'schemaVersion 1 'termFile (path->string term-file) 'ruleFile (path->string rule-file)
            'initial (or origin current) 'final current 'steps (reverse history)
            'status status 'reason reason 'terminalStop last-stop
            'finalProof (if origin (hash-ref (render t '() #:proof? #t) 'proof) 'null)))
  (define (limit-stop t why)
    (syntax-stop (expression-production t) "Trace limit" why))
  (let walk ([t input] [current (or origin "…")] [previous '()] [history '()] [n 0] [encoded-bytes 0])
    (cond
      [(not origin)
       (define why "The input exceeds the stepper’s per-term display budget.")
       (finish t current history "limit" why (limit-stop t why))]
      [(ormap (lambda (past) (alpha-equivalent? Lambda-v t past)) previous)
       (define why "This term repeats an earlier state up to renaming of bound variables.")
       (finish t current history "cycle" why (syntax-stop (expression-production t) "Repeated state" why))]
      [else
       (match (apply-reduction-relation/tag-with-names reduces t)
         ['()
          (if (redex-match? Lambda-v v t)
              (let ([why "A lambda abstraction is a value. This relation does not reduce its body."])
                (finish t current history "value" why (eval-stop '(v (lambda (x) e)) "Final value" why)))
              (let ([why "No rule applies, and the expression is not a value in this call-by-value relation."])
                (finish t current history "stuck" why (syntax-stop (expression-production t) "Stuck term" why))))]
         [(list (list rule next))
          (cond
            [(or (>= n max-steps) (not (within-budget? next)))
             (define why (if (>= n max-steps)
                             (format "Stopped after ~a reductions; a further reduction is available." max-steps)
                             "The next term exceeds the stepper’s display budget. The last displayed term can still reduce."))
             (finish t current history "limit" why (limit-stop t why))]
            [else
             (define p (redex-path t))
             (define before (render t p #:proof? #t #:roles? #t))
             (define after (render next p))
             (define event
               (hasheq 'rule rule 'before (hash-ref before 'text) 'after (hash-ref after 'text)
                       'redex (hash-ref before 'focus) 'contractum (hash-ref after 'focus)
                       'proof (hash-ref before 'proof) 'roles (hash-ref before 'roles)
                       'path p 'redexSpan (hash-ref before 'span) 'contractumSpan (hash-ref after 'span)
                       'stops (make-stops p (at-path t p) (at-path next p))))
             ;; Reserve headroom for the terminal state, source and message
             ;; envelope under the extension host's 8 MiB buffer.
             (define total (+ encoded-bytes (bytes-length (jsexpr->bytes event))))
             (if (> total (* 4 1024 1024))
                 (let ([why "The walkthrough reached its output budget. A further reduction is available."])
                   (finish t current history "limit" why (limit-stop t why)))
                 (walk next (hash-ref after 'text) (cons t previous)
                       (cons event history) (add1 n) total))])]
         [_ (error 'reduction-trace "expected a deterministic reduction")])])))
