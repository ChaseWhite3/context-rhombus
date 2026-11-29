#lang racket/base

;; A persistent JSON-lines adapter. Rhombus owns expansion and execution;
;; this module observes them and serializes their results for the interface.
(require json racket/list racket/match racket/port racket/runtime-path
         racket/string racket/treelist shrubbery/print shrubbery/parse)
(provide analyze)

(define-runtime-path app-dir ".")
(define-runtime-path translator "../../tutorials/1-toy-requirement/translate.rhm")
(define-runtime-path compiler "../../tutorials/1-toy-requirement/compile.rhm")
(define source-name (build-path app-dir "live-input.rhm"))
(define-namespace-anchor bridge-anchor)
(define shared-ns (namespace-anchor->namespace bridge-anchor))
(define compile-tree #f)
(define machine-step #f)
(define interpret #f)

;; Tutorial modules have example expressions. Keep their output off the protocol.
(parameterize ([current-namespace shared-ns]
               [current-output-port (open-output-nowhere)])
  (set! compile-tree (dynamic-require compiler 'compile_tree))
  (set! machine-step (dynamic-require compiler 'step))
  (set! interpret (dynamic-require translator 'run)))

(define (json-value x)
  (cond [(treelist? x) (map json-value (treelist->list x))]
        [(list? x) (map json-value x)]
        [(symbol? x) (symbol->string x)]
        ;; Preserve exact values, including integers beyond JavaScript precision.
        [(number? x) (number->string x)]
        [else x]))

(define (source-range stx prefix-size)
  (define ranges '())
  (define (walk x)
    (cond [(syntax? x)
           (when (and (equal? (syntax-source x) source-name)
                      (syntax-position x) (syntax-span x))
             (define start (- (syntax-position x) 1 prefix-size))
             (when (>= start 0)
               (set! ranges (cons (cons start (+ start (syntax-span x))) ranges))))
           (walk (syntax-e x))]
          [(pair? x) (walk (car x)) (walk (cdr x))]))
  (walk stx)
  (if (null? ranges) 'null
      (hasheq 'start (apply min (map car ranges))
              'end (apply max (map cdr ranges)))))

(define (drain-events receiver prefix-size)
  (let loop ([acc '()])
    (define event (sync/timeout 0 receiver))
    (if event
        (match (vector-ref event 2)
          [(vector rule before after)
           (define range (source-range before prefix-size))
           ;; Exclude example uses in the imported tutorial modules.
           (loop (if (eq? range 'null) acc
                     (cons (hasheq 'rule rule
                                   'before (shrubbery-syntax->string before)
                                   'after (shrubbery-syntax->string after)
                                   'range range) acc)))])
        (reverse acc))))

(define (fresh-namespace)
  (define ns (make-base-empty-namespace))
  (namespace-attach-module shared-ns 'racket/base ns)
  (namespace-attach-module shared-ns compiler ns)
  (parameterize ([current-namespace ns]) (namespace-require 'racket/base))
  ns)

(define (tutorial-expression? expression)
  (define (operand? datum)
    (match datum
      [(? number?) #t]
      [`(parens ,group) (group? group)]
      [_ #f]))
  (define (group? datum)
    (match datum
      [`(group ,one) (operand? one)]
      [`(group ,left (op ,operator) ,right)
       (and (memq operator '(+ - *)) (operand? left) (operand? right))]
      [_ #f]))
  (match (syntax->datum (parse-all (open-input-string expression)))
    [`(multi ,group) (group? group)]
    [_ #f]))

(define (annotated-tree tree)
  (define instructions '())
  (define (walk t path)
    (cond [(number? t)
           (set! instructions (cons path instructions))
           (hasheq 'id path 'kind "number" 'label (number->string t)
                   'value (number->string t) 'children '())]
          [else
           (define parts (treelist->list t))
           (define left (walk (cadr parts) (string-append path ".l")))
           (define right (walk (caddr parts) (string-append path ".r")))
           (set! instructions (cons path instructions))
           (hasheq 'id path 'kind "operation" 'label (symbol->string (car parts))
                   'value (number->string (interpret t))
                   'children (list left right))]))
  (define root (walk tree "root"))
  (values root (reverse instructions)))

(define (analyze request)
  (define revision (hash-ref request 'revision 0))
  (define expression (hash-ref request 'source ""))
  (define started (current-inexact-monotonic-milliseconds))
  (define events '())
  (define stage "read")
  (define logger (make-logger 'live-language))
  (define receiver (make-log-receiver logger 'info 'toy-expansion))
  (define prefix
    (string-append "#lang rhombus\nimport:\n"
                   "  \"../../tutorials/1-toy-requirement/translate.rhm\" open\n"
                   "export: tree\ndef tree = translate("))
  (define (response fields)
    (for/fold ([result (hasheq 'revision revision 'source expression
                               'events events
                               'elapsedMs (- (current-inexact-monotonic-milliseconds) started))])
              ([(k v) (in-hash fields)])
      (hash-set result k v)))
  (with-handlers ([exn:fail?
                   (lambda (exn)
                     (set! events (append events (drain-events receiver (string-length prefix))))
                     (response (hasheq 'ok #f 'stage stage
                                       'message (exn-message exn))))])
    ;; This first lesson accepts arithmetic only; it does not eval arbitrary input.
    (unless (and (string? expression) (<= (string-length expression) 500)
                 (regexp-match? #px"^[0-9+*().\\s-]+$" expression))
      (error 'expression "Use numbers, +, -, *, and parentheses (up to 500 characters)."))
    (define input (open-input-string (string-append prefix expression ")\n")))
    (port-count-lines! input)
    (parameterize ([current-namespace (fresh-namespace)]
                   [current-load-relative-directory app-dir]
                   [current-directory app-dir]
                   [current-output-port (open-output-nowhere)]
                   [current-logger logger]
                   [read-accept-reader #t])
      (define syntax (read-syntax source-name input))
      (set! stage "expand")
      (define expanded (expand syntax))
      (set! events (drain-events receiver (string-length prefix)))
      (set! stage "grammar")
      (unless (tutorial-expression? expression)
        (error 'expression
               "This lesson uses a number or two operands. Put nested operations in parentheses, for example 2 * (3 + 4)."))
      (set! stage "construct")
      (eval expanded)
      (define module-name (cadr (syntax->datum syntax)))
      (define tree (dynamic-require `(quote ,module-name) 'tree))
      (set! stage "execute")
      (define program (compile-tree tree))
      (define-values (root origins) (annotated-tree tree))
      (unless (= (treelist-length program) (length origins))
        (error 'trace "The compiler changed instruction count. Update this adapter's node-to-instruction mapping."))
      (define stack (treelist))
      (define trace
        (for/list ([instruction (in-treelist program)] [origin (in-list origins)]
                   [index (in-naturals)])
          (define before stack)
          (set! stack (machine-step instruction stack))
          (hasheq 'index index 'nodeId origin 'instruction (json-value instruction)
                  'before (json-value before) 'after (json-value stack))))
      (response (hasheq 'ok #t 'tree (json-value tree) 'root root
                        'instructions (json-value program) 'trace trace
                        'result (json-value (interpret tree))
                        'stack (json-value stack))))))

(module+ main
  (displayln "{\"ready\":true}")
  (flush-output)
  (let loop ()
    (define line (read-line))
    (unless (eof-object? line)
      (define result
        (with-handlers ([exn:fail? (lambda (e) (hasheq 'ok #f 'message (exn-message e)))])
          (analyze (string->jsexpr line))))
      (write-json result)
      (newline)
      (flush-output)
      (loop))))
