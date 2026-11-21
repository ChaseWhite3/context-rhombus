#lang racket/base

(require racket/file racket/list racket/match racket/path racket/port)
(provide (struct-out source) load-source pos-range raw imported-names top-forms redex-names source-rules)

(define language-rx #px"^#lang[ \t]+(racket(?:/base)?)[ \t]*(?:;[^\n]*)?$" )
(struct source (path text lang forms line-starts) #:transparent)
(define (load-source filename)
  (define file (simplify-path (path->complete-path filename)))
  (define text (regexp-replace* #rx"\r\n?" (regexp-replace #rx"^\uFEFF" (file->string file) "") "\n"))
  (define in (open-input-string text))
  (port-count-lines! in)
  (define line (read-line in))
  (define lang (and (string? line) (regexp-match language-rx line)))
  (unless lang (error 'source "Open a #lang racket or #lang racket/base module."))
  (define forms
    (parameterize ([read-accept-reader #f] [read-accept-lang #f] [read-accept-compiled #f] [read-accept-graph #f])
      (for/list ([s (in-port (lambda (p) (read-syntax file p)) in)]) s)))
  (source file text (string->symbol (cadr lang)) forms
          (list->vector (cons 0 (for/list ([c (in-string text)] [i (in-naturals 1)] #:when (char=? c #\newline)) i)))))

(define (point src offset)
  (define starts (source-line-starts src))
  (define line (let loop ([lo 0] [hi (vector-length starts)])
                 (if (= (add1 lo) hi) lo
                     (let ([mid (quotient (+ lo hi) 2)])
                       (if (<= (vector-ref starts mid) offset) (loop mid hi) (loop lo mid))))))
  (define units (for/sum ([c (in-string (source-text src) (vector-ref starts line) offset)])
                  (if (> (char->integer c) #xffff) 2 1)))
  (hasheq 'line line 'character units))
(define (pos-range src pos span)
  (define start (sub1 pos))
  (hasheq 'start (point src start) 'end (point src (+ start span))))
(define (raw src stx)
  (define start (sub1 (syntax-position stx)))
  (substring (source-text src) start (+ start (syntax-span stx))))

(define (imported-names spec modules name)
  (define (imported child) (imported-names child modules name))
  (match spec
    [(or (? symbol? module) (? string? module) (list 'file (? string? module)))
     (if (member module modules) (list name) '())]
    [(list 'combine-in children ...) (append-map imported children)]
    [(list 'prefix-in prefix child)
     (for/list ([id (in-list (imported child))]) (string->symbol (format "~a~a" prefix id)))]
    [(list 'only-in child names ...)
     (define exported (imported child))
     (for/list ([item (in-list names)] #:when (member (if (list? item) (car item) item) exported))
       (if (list? item) (cadr item) item))]
    [(list 'except-in child names ...) (remove* names (imported child))]
    [(list 'rename-in child renames ...)
     (for/list ([id (in-list (imported child))]) (cond [(assoc id renames) => cadr] [else id]))]
    [_ '()]))

;; Only top-level definitions (including definitions spliced by begin) inhabit
;; this module's grammar picker. Quoted data and commented-out examples do not.
(define (top-forms forms)
  (append-map (lambda (form)
                (define parts (syntax->list form))
                (if (and (pair? parts) (eq? 'begin (syntax-e (car parts))))
                    (top-forms (cdr parts)) (list form)))
              forms))

;; Resolve source-level Redex names through the same require combinators as the
;; grammar/stepper readers. Source discovery never expands or runs the module.
(define (redex-names forms name)
  (for*/list ([form (in-list forms)]
              [spec (in-list (match (syntax->datum form) [(list 'require imports ...) imports] [_ '()]))]
              [id (in-list (imported-names spec '(redex redex/main redex/reduction-semantics) name))])
    id))

(define (source-rules src)
  (define forms (top-forms (source-forms src)))
  (define relations (redex-names forms 'reduction-relation))
  (define arrows (redex-names forms '-->))
  (define (range stx) (pos-range src (syntax-position stx) (syntax-span stx)))
  (for*/list ([form (in-list forms)]
              [binding (in-value (syntax->list form))]
              #:when (and binding (= (length binding) 3) (eq? (syntax-e (car binding)) 'define)
                          (identifier? (cadr binding)))
              [body (in-value (syntax->list (caddr binding)))]
              #:when (and body (>= (length body) 3) (memq (syntax-e (car body)) relations) (identifier? (cadr body)))
              [domain (in-value (member '#:domain (map syntax-e (cddr body))))]
              [clause (in-list (cddr body))]
              [parts (in-value (syntax->list clause))]
              #:when (and parts (>= (length parts) 4) (memq (syntax-e (car parts)) arrows))
              [label (in-value (for/first ([s (in-list (drop parts 3))] #:when (or (identifier? s) (string? (syntax-e s))))
                                 (format "~a" (syntax-e s))))]
              #:when label)
    (hasheq 'relation (symbol->string (syntax-e (cadr binding))) 'language (symbol->string (syntax-e (cadr body)))
            'nonterminal (if (and domain (pair? (cdr domain)) (symbol? (cadr domain))) (symbol->string (cadr domain)) 'null)
            'name label 'range (range clause) 'lhsRange (range (cadr parts)) 'rhsRange (range (caddr parts)))))
