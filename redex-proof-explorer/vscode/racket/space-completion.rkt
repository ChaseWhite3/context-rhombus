#lang racket/base
(require json racket/list racket/path racket/port racket/string
         shrubbery/syntax-color syntax-color/lexer-contract)

(provide complete)

;; Keep the original file as the source for lexical context and relative imports.
;; Only the inserted identifier gets the callback. An identical spelling in a
;; comment, string, quoted pattern, or elsewhere in the file cannot trigger it.
(define marker "reflexOperandCursor")
(define (mark-cursor stx offset mark)
  (cond
    [(and (identifier? stx) (equal? (syntax-position stx) offset)
          (eq? (syntax-e stx) (string->symbol marker)))
     (mark stx)]
    [(syntax->list stx)
     => (lambda (parts)
          (datum->syntax stx (for/list ([part (in-list parts)]) (mark-cursor part offset mark)) stx stx))]
    [else stx]))

;; The suffix may itself be unfinished. Balance the prefix using Shrubbery's
;; lexer, so parentheses in strings and comments don't affect recovery.
(define closers (hash "(" ")" "[" "]" "{" "}" "«" "»" "'" "'"))
(define (finish-prefix prefix)
  (define in (open-input-string (regexp-replace #px"^#lang[^\n]*" prefix "")))
  (port-count-lines! in)
  (let loop ([state #f] [stack '()])
    (define-values (token attrs paren start end backup next) (shrubbery-lexer in 0 state))
    (define kind (and (hash? attrs) (hash-ref attrs 'rhombus-type #f)))
    (cond
      [(eof-object? token) (string-append prefix (apply string-append stack))]
      [else (loop (if (dont-stop? next) (dont-stop-val next) next)
                  (case kind
                    [(opener) (cons (hash-ref closers token "") stack)]
                    [(closer) (if (pair? stack) (cdr stack) stack)]
                    [else stack]))])))

(define (complete path before after)
  (let/ec done
    (define prefix (regexp-replace* #rx"\r\n?" before "\n"))
    (unless (regexp-match? #px"^#lang +rhombus(?:/[a-z_/]+)?[ \t]*\n" prefix) (done #f))
    (define offset (add1 (string-length prefix)))
    (define (report site scoped-site space expected accepts? preferred?
                    [hint #f] [call? (lambda (_) #f)]
                    [source #f] [goal #f] [endpoints (lambda (_) #f)] [join #f] [picture-key (lambda (_) #f)])
      (define items
        (for/list ([name (in-list (syntax-bound-symbols scoped-site))]
                   #:do [(define label (symbol->string name))]
                   #:when (and (positive? (string-length label))
                               (or (char-alphabetic? (string-ref label 0)) (char=? (string-ref label 0) #\_))
                               (for/and ([c (in-string label)])
                                 (or (char-alphabetic? c) (char-numeric? c) (char=? c #\_))))
                   #:do [(define id (datum->syntax site name))]
                   #:when (and (identifier-binding (datum->syntax scoped-site name)) (accepts? id)))
          (define item (hasheq 'name label 'preferred (and (preferred? id) #t) 'call (and (call? id) #t)))
          (define signature (and source (endpoints id)))
          (define typed (if signature (hash-set item 'endpoints signature) item))
          (define key (picture-key id))
          (if key (hash-set typed 'picture key) typed)))
      (done (hasheq 'space space 'expected expected 'hint hint 'items items 'source source 'goal goal 'join join)))
    (parameterize ([current-namespace (make-base-namespace)]
                   [current-directory (path-only path)] [current-load-relative-directory (path-only path)]
                   [current-output-port (open-output-nowhere)] [current-error-port (open-output-nowhere)]
                   [read-accept-reader #t])
      (define (try source)
        (with-handlers ([exn:fail? (lambda (_) #f)])
          (define in (open-input-string source))
          (port-count-lines! in)
          (define found? #f)
          (define marked
            (mark-cursor (read-syntax path in) offset
                         (lambda (id)
                           (set! found? #t)
                           ;; A user binding with the marker's spelling cannot capture the probe.
                           (syntax-property (datum->syntax id (gensym marker) id id) 'reflex_operand report))))
          ;; In comments and strings the reader never produces that identifier.
          (when found? (expand marked))
          #t))
      (define start (string-append prefix marker))
      (define full (string-append start after))
      (unless (try full)
        (define repaired (finish-prefix start))
        (unless (equal? repaired full) (try repaired)))
      #f)))

(module+ main
  (define args (read-json))
  (write-json (complete (path->complete-path (vector-ref (current-command-line-arguments) 0))
                        (hash-ref args 'before) (hash-ref args 'after))))
