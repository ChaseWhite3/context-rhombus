#lang racket/base

;; Read source syntax without expanding macros, loading imports, or evaluating
;; the user's program. Literal metadata is source evidence, not an execution log.
(require json racket/list racket/match racket/string shrubbery/parse)
(provide inspect-source)

(define symbol-operator (string->symbol "#'"))

(define (inspect-source request)
  (define revision (hash-ref request 'revision))
  (with-handlers ([exn:fail? (lambda (e)
                              (hasheq 'revision revision 'ok #f
                                      'message (exn-message e) 'literals '()))])
    ;; Racket counts a CRLF as one source position. Normalize before parsing and
    ;; convert character offsets to LSP line/UTF-16 columns using the same text.
    (define source (regexp-replace* #rx"\r\n?" (hash-ref request 'source) "\n"))
    (unless (regexp-match? #px"^#lang[ ]+rhombus(?:[/ ]|\n|$)" source)
      (error 'source "Literal inspection supports Rhombus source files."))
    (define body (regexp-replace #px"^#lang[^\n]*" source
                                 (lambda (header) (make-string (string-length header) #\space))))
    (define in (open-input-string body))
    (port-count-lines! in)
    (define syntax (parameterize ([read-accept-reader #f] [read-accept-lang #f])
                     (parse-all in #:source 'editor)))
    ;; An offset table avoids rescanning the file for every literal.
    (define positions (make-vector (add1 (string-length source))))
    (for/fold ([line 0] [column 0]) ([ch (in-string source)] [offset (in-naturals)])
      (vector-set! positions offset (hasheq 'line line 'character column))
      (define-values (next-line next-column)
        (if (char=? ch #\newline) (values (add1 line) 0)
            (values line (+ column (if (> (char->integer ch) #xFFFF) 2 1)))))
      (vector-set! positions (add1 offset) (hasheq 'line next-line 'character next-column))
      (values next-line next-column))
    (define literals '())
    (define (collect! operator name quoted?)
      (define start (sub1 (syntax-position operator)))
      (define end (+ (sub1 (syntax-position name)) (syntax-span name)))
      (define value (syntax-e name))
      (set! literals
            (cons (hasheq 'kind (if (keyword? value) "keyword" "symbol")
                          'name (if (keyword? value) (keyword->string value) (symbol->string value))
                          'spelling (substring source start end)
                          'quoted quoted?
                          'range (hasheq 'start (vector-ref positions start)
                                         'end (vector-ref positions end)))
                  literals)))
    (define (walk stx quoted?)
      (define terms (and (syntax? stx) (syntax->list stx)))
      (when (pair? terms)
        (define tag (syntax-e (car terms)))
        (define in-quote? (or quoted? (eq? tag 'quotes)))
        (when (eq? tag 'group)
          (for ([left (in-list (cdr terms))] [right (in-list (cddr terms))])
            (when (and (equal? (syntax->datum left) `(op ,symbol-operator))
                       (or (symbol? (syntax-e right)) (keyword? (syntax-e right)))
                       (syntax-position left) (syntax-position right) (syntax-span right))
              (collect! left right in-quote?))))
        (for-each (lambda (term) (walk term in-quote?)) (cdr terms))))
    (walk syntax #f)
    (hasheq 'revision revision 'ok #t 'literals (reverse literals))))

(module+ main
  (displayln "{\"ready\":true}")
  (flush-output)
  (for ([line (in-lines)])
    (write-json (inspect-source (string->jsexpr line)))
    (newline)
    (flush-output)))
