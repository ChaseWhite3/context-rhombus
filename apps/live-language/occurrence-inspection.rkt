#lang racket/base

;; Typed Racket's online-check-syntax logs supply both the pre-optimization
;; expanded forms and inferred types. We never reconstruct types in JavaScript.
(require json racket/list racket/match racket/port racket/pretty racket/string)
(provide inspect-occurrence)

(define source-path (build-path (current-directory) "algebraic-lab.rkt"))

(define (inspect-occurrence request)
  (define revision (hash-ref request 'revision))
  (define source (regexp-replace* #rx"\r\n?" (hash-ref request 'source) "\n"))
  (define started (current-inexact-milliseconds))
  (define logger (make-logger 'occurrence-lab))
  (define receiver (make-log-receiver logger 'info 'online-check-syntax))
  (define expanded #f)
  (define original #f)
  (define failure #f)
  (define stage "read")
  (define ns (make-base-namespace))
  (define forms '())
  (define tips '())
  (define errors '())
  (define (clip text [max-length 12000])
    (if (> (string-length text) max-length)
        (string-append (substring text 0 max-length) "\n…") text))
  ;; Monaco and textarea selections use UTF-16 offsets; Racket counts characters.
  (define offsets (make-vector (add1 (string-length source)) 0))
  (for/fold ([n 0]) ([ch (in-string source)] [i (in-naturals 1)])
    (define next (+ n (if (> (char->integer ch) #xFFFF) 2 1)))
    (vector-set! offsets i next)
    next)
  (define (range a b)
    (hasheq 'start (vector-ref offsets a) 'end (vector-ref offsets b)))
  (define (stx-range stx)
    (and (equal? (syntax-source stx) source-path)
         (syntax-position stx) (syntax-span stx)
         (let ([a (sub1 (syntax-position stx))])
           (and (<= 0 a (+ a (syntax-span stx)) (string-length source))
                (range a (+ a (syntax-span stx)))))))
  ;; For code introduced by the macro, a source slice can still contain the
  ;; template's `test` placeholder. Print the actual expansion in that case.
  ;; Only application/expression wrappers and self-evaluating quotes are hidden.
  (define (readable datum)
    (match datum
      [(list (or '#%app '#%plain-app) xs ...) (map readable xs)]
      [(list '#%expression x) (readable x)]
      [(list 'quote x) (if (or (number? x) (string? x) (boolean? x)) x datum)]
      [(list 'quote-syntax _) datum]
      [(? list?) (map readable datum)]
      [_ datum]))
  (define (snippet stx within)
    (define r (stx-range stx))
    (if (and r within
             (<= (hash-ref within 'start) (hash-ref r 'start)
                 (hash-ref r 'end) (hash-ref within 'end)))
        (let ([a (sub1 (syntax-position stx))])
          (substring source a (+ a (syntax-span stx))))
        (pretty-format (readable (syntax->datum stx)) 55 #:mode 'write)))
  (define (visit stx f)
    (when (syntax? stx)
      (f stx)
      (define parts (syntax->list stx))
      ;; Quoted syntax contains code-shaped data, not references in this body.
      (unless (and (pair? parts) (memq (syntax-e (car parts)) '(quote quote-syntax)))
        (when parts (for ([child (in-list parts)]) (visit child f))))))
  ;; `ann` retains an identifier under #%expression; TR reports its type on
  ;; that wrapper. Recover the real identifier without resolving by spelling.
  (define (reference-id stx)
    (cond [(identifier? stx) stx]
          [else (define p (syntax->list stx))
                (and p (= 2 (length p)) (eq? (syntax-e (car p)) '#%expression)
                     (reference-id (cadr p)))]))
  (parameterize ([current-namespace ns] [current-logger logger]
                 [current-output-port (open-output-nowhere)]
                 [current-error-port (open-output-nowhere)]
                 [read-accept-reader #t])
    (with-handlers ([exn:fail? (lambda (e) (set! failure e))])
      (define input (open-input-string source))
      (port-count-lines! input)
      (set! original (read-syntax source-path input))
      (define module-parts (and (syntax? original) (syntax->list original)))
      (unless (and module-parts (>= (length module-parts) 4)
                   (eq? (syntax-e (car module-parts)) 'module)
                   (memq (syntax-e (caddr module-parts)) '(typed/racket/base typed/racket)))
        (error 'Algebraic-lab "Use #lang typed/racket/base or #lang typed/racket."))
      (unless (eof-object? (read input)) (error 'Algebraic-lab "Expected one module."))
      (set! stage "typecheck")
      (set! expanded (expand original))))
  ;; Logs can also be emitted on a type error. Keep the actual diagnostics, but
  ;; do not present partial inferred types as a successfully checked program.
  (define (decode property is-error?)
    (cond
      [(pair? property) (decode (car property) is-error?) (decode (cdr property) is-error?)]
      [(and (vector? property) (= 4 (vector-length property)))
       (match-define (vector stx a b text-or-thunk) property)
       (when (and (syntax? stx) (equal? (syntax-source stx) source-path)
                  (exact-nonnegative-integer? a) (exact-nonnegative-integer? b)
                  (< a b) (<= b (string-length source)))
         (with-handlers ([exn:fail? void])
           (define text (if (procedure? text-or-thunk) (text-or-thunk) text-or-thunk))
           (when (string? text)
             (if is-error?
                 (set! errors (cons (hasheq 'message (clip text) 'range (range a b)) errors))
                 (set! tips (cons (list stx a b (clip text 1600)) tips))))))]))
  (let drain ()
    (define log (sync/timeout 0 receiver))
    (when log
      (define message (vector-ref log 1))
      (define data (vector-ref log 2))
      (when (and (list? data) (andmap syntax? data))
        (cond [(string-suffix? message "TR's expanded syntax objects; this message is ignored")
               (set! forms (append forms data))]
              [(or (string-suffix? message "TR's tooltip syntaxes; this message is ignored")
                   (string-suffix? message "TR's type error tooltip syntaxes; this message is ignored"))
               (for ([stx (in-list data)])
                 (decode (syntax-property stx 'mouse-over-tooltips)
                         (string-contains? message "type error")))]))
      (drain)))
  (define definition #f)
  (for ([form (in-list forms)])
    (visit form (lambda (s)
                  (define p (syntax->list s))
                  (when (and p (= 3 (length p)) (stx-range s)
                             (eq? (syntax-e (car p)) 'define-values)
                             (equal? (syntax->datum (cadr p)) '(measure)))
                    (set! definition s)))))
  (define model #f)
  (when (and definition (not failure))
    (define rhs (caddr (syntax->list definition)))
    (define lp (syntax->list rhs))
    (when (and lp (>= (length lp) 3) (memq (syntax-e (car lp)) '(lambda #%plain-lambda)))
      (define parameters (or (syntax->list (cadr lp)) '()))
      (define body (last lp))
      (define bp (syntax->list body))
      (define (uses expr)
        (define ids '())
        (visit expr (lambda (s)
                      (when (and (identifier? s) (stx-range s)
                                 (for/or ([p (in-list parameters)])
                                   (and (identifier? p) (free-identifier=? s p))))
                        (set! ids (cons s ids)))))
        (sort
         (remove-duplicates
          (for*/list ([tip (in-list tips)]
                      [id (in-list ids)]
                      #:when (and (reference-id (car tip))
                                  (free-identifier=? (reference-id (car tip)) id)
                                  (equal? (stx-range id) (range (cadr tip) (caddr tip)))))
            (hasheq 'name (symbol->string (syntax-e id)) 'type (cadddr tip)
                    'range (stx-range id))) equal?)
         < #:key (lambda (u) (hash-ref (hash-ref u 'range) 'start))))
      (define (branch expr) (hasheq 'code (snippet expr (stx-range body)) 'range (or (stx-range expr) 'null)
                                     'uses (uses expr)))
      (when (and bp (= 4 (length bp)) (eq? (syntax-e (car bp)) 'if))
        (set! model (hasheq 'test (branch (cadr bp)) 'yes (branch (caddr bp))
                           'no (branch (cadddr bp)))))))
  (define runtime #f)
  (when (and (not failure) (equal? (hash-ref request 'action "check") "run"))
    (set! stage "runtime")
    (define output (open-output-string))
    (with-handlers ([exn:fail? (lambda (e) (set! runtime (hasheq 'ok #f 'message (clip (exn-message e)))))])
      (parameterize ([current-namespace ns] [current-output-port output] [current-error-port output])
        (eval expanded)
        (define module-name (syntax-e (cadr (syntax->list original))))
        (define measure (dynamic-require `(quote ,module-name) 'measure))
        (define result (measure (hash-ref request 'sample)))
        (set! runtime (hasheq 'ok #t 'result (clip (format "~s" result) 2000)
                              'output (clip (get-output-string output) 2000))))))
  (hasheq 'revision revision 'ok (not failure) 'source source
          'stage stage 'message (if failure (clip (exn-message failure)) "")
          'diagnostics (remove-duplicates errors equal?)
          'expanded (if definition (clip (pretty-format (syntax->datum definition) 62 #:mode 'write)) "")
          'model (or model 'null) 'runtime (or runtime 'null)
          'elapsedMs (inexact->exact (round (- (current-inexact-milliseconds) started)))))

(module+ main
  (displayln "{\"ready\":true}") (flush-output)
  (for ([line (in-lines)])
    (define request (string->jsexpr line))
    (define custodian (make-custodian))
    (define result
      (with-handlers ([exn:fail? (lambda (e) (hasheq 'revision (hash-ref request 'revision)
                                                   'ok #f 'message (exn-message e)
                                                   'stage "service"))])
        (parameterize ([current-custodian custodian]) (inspect-occurrence request))))
    (custodian-shutdown-all custodian)
    (write-json result) (newline) (flush-output)))
