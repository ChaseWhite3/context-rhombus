#lang racket/base

;; Inspect the real expanded module. No eval/dynamic-require of the user's
;; module: transformer code runs, but its phase-0 body is never instantiated.
(require json net/url racket/list racket/match racket/path racket/port
         racket/pretty racket/string syntax/id-table)
(provide inspect-expansion)

(struct registration (id name phase space kind definition occurrences) #:mutable)

(define (inspect-expansion request)
  (define revision (hash-ref request 'revision))
  (with-handlers ([exn:fail? (lambda (e)
                              (hasheq 'revision revision 'ok #f 'message (exn-message e)
                                      'bindings '() 'expansions '() 'literalOrigins '()))])
    (define uri (hash-ref request 'uri))
    (define path (url->path (string->url uri)))
    (define source (regexp-replace* #rx"\r\n?" (hash-ref request 'source) "\n"))
    (define positions (make-vector (add1 (string-length source)) (hasheq 'line 0 'character 0)))
    (for/fold ([line 0] [column 0]) ([ch (in-string source)] [offset (in-naturals)])
      (vector-set! positions offset (hasheq 'line line 'character column))
      (define-values (next-line next-column)
        (if (char=? ch #\newline) (values (add1 line) 0)
            (values line (+ column (if (> (char->integer ch) #xFFFF) 2 1)))))
      (vector-set! positions (add1 offset) (hasheq 'line next-line 'character next-column))
      (values next-line next-column))
    (define (location stx)
      (and (equal? (syntax-source stx) path)
           (syntax-position stx) (syntax-span stx)
           (let ([start (sub1 (syntax-position stx))]
                 [end (+ (sub1 (syntax-position stx)) (syntax-span stx))])
             (and (<= 0 start end (string-length source))
                  (hasheq 'uri uri 'range (hasheq 'start (vector-ref positions start)
                                                'end (vector-ref positions end)))))))
    ;; Generated helper identifiers often borrow a source range. Only retain
    ;; identifiers whose spelling is actually present there; never invent a
    ;; binding for a literal's datum just because it shares a name.
    (define (source-id? id)
      (and (identifier? id) (location id)
           (let* ([start (sub1 (syntax-position id))]
                  [text (substring source start (+ start (syntax-span id)))])
             (equal? text (symbol->string (syntax-e id))))))
    (define tables (make-hash))
    (define registrations '())
    (define counter 0)
    (define truncated? #f)
    (define (table phase)
      (hash-ref! tables phase (lambda () (make-free-id-table #:phase phase))))
    ;; Interned space scopes are compiler data. Removing a candidate must change
    ;; the resolved binding before we report that space (mere scope presence is
    ;; insufficient). No source-position or name-based guessing of spaces.
    (define (binding-space id phase)
      (or (for/or ([scope (in-list (hash-ref (syntax-debug-info id phase) 'context '()))])
            (and (>= (vector-length scope) 3) (eq? (vector-ref scope 1) 'interned)
                 (let* ([name (vector-ref scope 2)]
                        [without ((make-interned-syntax-introducer name) id 'remove)])
                   (and (identifier-distinct-binding id without phase) (symbol->string name)))))
          "expression"))
    (define (register! id phase [kind #f] [definition? #f])
      (and (source-id? id) (identifier-binding id phase)
           (let* ([t (table phase)]
                  [existing (free-id-table-ref t id #f)]
                  [entry (or existing
                             (and (< counter 2000)
                                  (let ([r (registration (format "b~a" counter) (symbol->string (syntax-e id))
                                                         phase (binding-space id phase) (or kind "binding")
                                                         #f '())])
                                    (set! counter (add1 counter))
                                    (set! registrations (cons r registrations))
                                    (free-id-table-set! t id r)
                                    r)))])
             (unless entry (set! truncated? #t))
             (when entry
               ;; A Rhombus variable may also have a rename transformer. Its
               ;; resolved value binding takes precedence over that wrapper.
               (when (and kind (not (equal? (registration-kind entry) "variable")))
                 (set-registration-kind! entry kind))
               (when definition? (set-registration-definition! entry (location id)))
               (define occ (hasheq 'location (location id) 'role (if definition? "definition" "reference")))
               (unless (member occ (registration-occurrences entry))
                 (set-registration-occurrences! entry (cons occ (registration-occurrences entry)))))
             entry)))
    (define (ids value)
      (cond [(identifier? value) (list value)]
            [(syntax? value) (ids (syntax-e value))]
            [(pair? value) (append (ids (car value)) (ids (cdr value)))]
            [else '()]))
    (define ns (make-base-namespace))
    (define expanded
      (parameterize ([current-namespace ns]
                     [current-load-relative-directory (path-only path)]
                     [current-directory (path-only path)]
                     [current-output-port (open-output-nowhere)]
                     [current-error-port (open-output-nowhere)]
                     [read-accept-reader #t])
        (define input (open-input-string source))
        (port-count-lines! input)
        (expand (read-syntax path input))))
    ;; Both passes follow the kernel's phase boundaries; a macro's binding is at
    ;; phase p, while its transformer RHS is expanded at p+1.
    (define (children stx phase visit bind!)
      (define parts (syntax->list stx))
      (define tag (and (pair? parts) (syntax-e (car parts))))
      (define (bind-list value kind) (for ([id (in-list (ids value))]) (bind! id phase kind)))
      (define (walk-list xs p) (for ([x (in-list xs)]) (visit x p)))
      (cond
        [(not parts) (define value (syntax-e stx))
                     (when (pair? value)
                       (for ([id (in-list (ids value))]) (visit id phase)))]
        [else
         (case tag
           [(quote quote-syntax #%require #%provide) (void)]
           [(module module*) (walk-list (cdddr parts) 0)]
           [(begin-for-syntax) (walk-list (cdr parts) (add1 phase))]
           [(define-values define-syntaxes)
            (bind-list (cadr parts) (if (eq? tag 'define-syntaxes) "transformer" "variable"))
            (walk-list (cddr parts) (if (eq? tag 'define-syntaxes) (add1 phase) phase))]
           [(lambda #%plain-lambda)
            (bind-list (cadr parts) "variable") (walk-list (cddr parts) phase)]
           [(case-lambda)
            (for ([clause (in-list (cdr parts))])
              (define c (syntax->list clause))
              (bind-list (car c) "variable") (walk-list (cdr c) phase))]
           [(let-values letrec-values)
            (for ([clause (in-list (syntax->list (cadr parts)))])
              (define c (syntax->list clause))
              (bind-list (car c) "variable") (walk-list (cdr c) phase))
            (walk-list (cddr parts) phase)]
           [else (walk-list parts phase)])]))
    (define pending-origins '())
    (define (collect stx phase)
      (when (syntax? stx)
        (when (identifier? stx) (register! stx phase))
        (set! pending-origins (cons (cons phase (ids (syntax-property stx 'origin))) pending-origins))
        (for ([id (in-list (ids (syntax-property stx 'disappeared-use)))]) (register! id phase))
        (for ([id (in-list (ids (syntax-property stx 'disappeared-binding)))])
          (register! id phase #f #t))
        (children stx phase collect (lambda (id p kind) (register! id p kind #t)))))
    (collect expanded 0)
    ;; Binding patterns also place pre-binding identifiers in origin trees.
    ;; Those are expansion history, not variable references in the program.
    (for* ([pending (in-list pending-origins)] [id (in-list (cdr pending))])
      (define phase (car pending))
      (define entry (free-id-table-ref (table phase) id #f))
      (unless (and entry (equal? (registration-kind entry) "variable"))
        (register! id phase)))
    (define expansions (make-hash))
    (define literal-origins (make-hash))
    (define (macro-origins stx phase)
      (remove-duplicates
       (filter values
               (for/list ([id (in-list (ids (syntax-property stx 'origin)))])
                 (define entry (and (source-id? id) (free-id-table-ref (table phase) id #f)))
                 (and entry (equal? (registration-kind entry) "transformer")
                      (not (equal? (registration-space entry) "rhombus/statinfo"))
                      (registration-definition entry)
                      (cons entry (location id)))))
       equal?))
    (define (origin-key origin) (cons (registration-id (car origin)) (cdr origin)))
    (define (expansion-id origin)
      (define key (origin-key origin))
      (and (hash-has-key? expansions key) (hash-ref (hash-ref expansions key) 'id)))
    (define (walk-origins stx phase ancestors)
      (when (syntax? stx)
        (define here (macro-origins stx phase))
        (for ([origin (in-list here)] #:unless (hash-has-key? expansions (origin-key origin)))
          (if (>= (hash-count expansions) 100)
              (set! truncated? #t)
              (let* ([text (pretty-format (syntax->datum stx) 66 #:mode 'write)]
                     [entry (car origin)])
                (hash-set! expansions (origin-key origin)
                           (hasheq 'id (format "e~a" (hash-count expansions))
                                   'bindingId (registration-id entry) 'name (registration-name entry)
                                   'space (registration-space entry) 'phase phase
                                   'definition (registration-definition entry) 'use (cdr origin)
                                   'boundNames '()
                                   'code (substring text 0 (min 2400 (string-length text)))
                                   'truncated (> (string-length text) 2400))))))
        (define context (remove-duplicates (append here ancestors) equal?))
        (define parts (syntax->list stx))
        (when (and parts (= (length parts) 2) (eq? (syntax-e (car parts)) 'quote)
                   (or (symbol? (syntax-e (cadr parts))) (keyword? (syntax-e (cadr parts))))
                   (location (cadr parts)))
          (define loc (location (cadr parts)))
          (define links (filter values (map expansion-id context)))
          (when (pair? links)
            (hash-set! literal-origins loc
                       (remove-duplicates (append (hash-ref literal-origins loc '()) links)))))
        (children stx phase (lambda (child p) (walk-origins child p context))
                  (lambda (id p kind)
                    (define entry (and (source-id? id) (free-id-table-ref (table p) id #f)))
                    (when (and entry (equal? kind "variable") (location id))
                      (define bound (hasheq 'name (symbol->string (syntax-e id)) 'location (location id)
                                            'phase p 'space (registration-space entry)))
                      (for ([origin (in-list context)] #:when (expansion-id origin))
                        (hash-update! expansions (origin-key origin)
                                      (lambda (expansion)
                                        (hash-update expansion 'boundNames
                                                     (lambda (names) (if (member bound names) names (append names (list bound)))))))))))))
    (walk-origins expanded 0 '())
    (hasheq 'revision revision 'ok #t 'truncated truncated?
            'bindings
            (for/list ([entry (in-list (reverse registrations))])
              (hasheq 'id (registration-id entry) 'name (registration-name entry)
                      'phase (or (registration-phase entry) 'null) 'space (registration-space entry)
                      'kind (registration-kind entry) 'definition (or (registration-definition entry) 'null)
                      'occurrences (reverse (registration-occurrences entry))))
            'expansions (sort (hash-values expansions) string<? #:key (lambda (e) (hash-ref e 'id)))
            'literalOrigins (for/list ([(loc links) (in-hash literal-origins)])
                              (hasheq 'location loc 'expansionIds links)))))

(module+ main
  (displayln "{\"ready\":true}") (flush-output)
  (for ([line (in-lines)])
    (write-json (inspect-expansion (string->jsexpr line)))
    (newline) (flush-output)))
