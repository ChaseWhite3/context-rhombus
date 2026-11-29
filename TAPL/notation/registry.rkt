#lang racket/base
;; What the notation has to remember while a module compiles: each judgment's
;; notation, and which language was defined last.
;;
;; math.rhm reads and writes these as it parses. The language and judgment
;; forms also expand to code that records the same facts whenever their module
;; is loaded for compiling something else, which is how a submodule (module
;; test) or an importing module comes to know them.
;;
;; Operators are not here: each language's operators live in that language's
;; own Rhombus space.
(require racket/treelist)
(provide last_language set_last_language notation_entries add_notation
         is_callable add_callable
         add_language language_names
         set_substitution substitution_of
         add_metafunction is_metafunction
         rescope)

;; The language tm(...) means when it names none.
(define last #f)
(define (last_language) last)
(define (set_last_language id) (set! last id))

;; (name-identifier items arity), newest first; an item is a string or #f
(define entries '())
(define (notation_entries)
  (list->treelist (for/list ([e entries]) (list->treelist (list (car e) (list->treelist (cadr e)) (caddr e))))))
(define (add_notation name items arity)
  (define item-list (if (treelist? items) (treelist->list items) items))
  (set! entries
        (cons (list name item-list arity)
              (filter (λ (e) (not (eq? (syntax-e (car e)) (syntax-e name)))) entries))))

;; Names that take bracketed arguments: metafunctions and judgments. In a
;; language with application by juxtaposition, f (a) applies f to a unless f
;; is one of these or a constructor of the grammar.
(define callables '())
(define (is_callable sym) (and (memq sym callables) #t))
(define (add_callable sym) (unless (memq sym callables) (set! callables (cons sym callables))))

;; Each language's nonterminals and the literal symbols of its grammar, so a
;; rule that uses any other name can be refused: Redex would read it, without
;; complaint, as a symbol standing for itself.
(define languages (make-hasheq))
(define (add_language name nonterminals literals)
  (hash-set! languages name (cons nonterminals literals)))
(define (language_names name) (hash-ref languages name #f))

;; The metafunction a language has said  [x ↦ s] t  means, if any.
(define substitutions (make-hasheq))
(define (set_substitution language name) (hash-set! substitutions language name))
(define (substitution_of language) (hash-ref substitutions language #f))

;; Metafunctions, so that a premise  a = f(b)  can be read as a step of f's
;; own clauses.
(define metafunctions '())
(define (add_metafunction name) (unless (memq name metafunctions) (set! metafunctions (cons name metafunctions))))
(define (is_metafunction name) (and (memq name metafunctions) #t))

;; A term with every name, operator and literal in it given the scopes of `like`, each
;; keeping its own place in the source. A language reads its terms this way,
;; as if written beside it, and an error about a name in a term still points
;; at that name.
(define (rescope stx like)
  (let loop ([s stx])
    (define e (syntax-e s))
    (cond [(null? e) s]
          [(pair? e)
           (datum->syntax s
                          (let walk ([e e])
                            (cond [(pair? e) (cons (loop (car e)) (walk (cdr e)))]
                                  [(null? e) '()]
                                  [else (loop e)]))
                          s s)]
          ;; names, operators, and literals too: how a number is read is
          ;; looked up where the number is written
          [else (datum->syntax like e s s)])))
