#lang racket

;; An operation's meaning, recovered from a reduction relation as it stands.
;;
;; Nothing is asked of the model's author. Two things are read from each rule:
;; its left-hand side, as the pattern Redex compiled (which names the form the
;; rule acts on, its roles, and the fact it looks at), and its behaviour, by
;; running it. A right-hand side is a procedure in Redex, so it cannot be read;
;; the rules are run instead, once for each status, on a term made from the
;; rule's own left-hand side. The recovered meaning is a table: for each
;; status, the rule that fired and the status it left.
;;
;; The left-hand sides come from Redex's private modules, which may change
;; between releases. Two things are told to `derive`: the statuses a fact may
;; have, and one specimen fact to make terms with.
(require redex/reduction-semantics
         (only-in redex/private/struct reduction-relation-make-procs
                  rewrite-proc-name rewrite-proc-side-conditions-rewritten))
(require racket/treelist)
(provide derive (struct-out operation) (struct-out row) terms-of model_of)

;; Every term of a finite nonterminal, in the language's own enumeration order.
(define-syntax-rule (terms-of language nonterminal)
  (let loop ([index 0] [found '()])
    (define next
      (with-handlers ([exn:fail? (lambda (_) #f)])
        (generate-term language nonterminal #:i-th index)))
    (if (and next (not (member next found)) (< index 64))
        (loop (add1 index) (cons next found))
        (reverse found))))

;; name    the form's own word, as the model spells it ("stop-alarm")
;; roles   the nonterminal of each role, in order ("alarm-id" "simulator-id")
;; rows    one per status some rule accepts
;; needs   the statuses some rule accepts: any other status is refused
;; leaves  the statuses a rule can leave
(struct operation (name roles rows needs leaves) #:transparent)
(struct row (before after rule) #:transparent)

(define (variable? pattern)
  (match pattern [`(name ,_ (nt ,_)) #t] [_ #f]))
(define (variable-name pattern) (second pattern))
(define (variable-nt pattern) (second (third pattern)))
(define (repeat? pattern)
  (match pattern [`(repeat . ,_) #t] [_ #f]))

;; Every (list ...) inside a compiled pattern, outermost first.
(define (lists-in pattern)
  (match pattern
    [`(list . ,parts) (cons pattern (append-map lists-in parts))]
    [`(repeat ,inner . ,_) (lists-in inner)]
    [_ '()]))

;; The fact a rule looks at: a list headed by a status, the rest variables.
(define (fact-pattern lhs statuses)
  (for/first ([candidate (in-list (lists-in lhs))]
              #:when (match candidate
                       [`(list ,(? symbol? head) ,(? variable?) ...)
                        (and (memq head statuses) #t)]
                       [_ #f]))
    candidate))

;; The form a rule acts on: the other list that names all of the fact's
;; variables. Its literal words name it; its variables are its roles.
(define (form-pattern lhs fact)
  (define wanted (map variable-name (cddr fact)))
  (for/first ([candidate (in-list (lists-in lhs))]
              #:when (and (not (eq? candidate fact))
                          (let ([named (map variable-name (filter variable? (cdr candidate)))])
                            (and (pair? named) (equal? (sort named symbol<?) (sort wanted symbol<?))))))
    candidate))

;; A term from a left-hand side: variables take the specimen's fillers, the
;; fact takes the given status, and whatever may repeat is left out.
(define (instantiate lhs fact status bindings)
  (let loop ([pattern lhs])
    (cond
      [(eq? pattern fact) (cons status (map loop (cddr pattern)))]
      [(variable? pattern)
       (hash-ref bindings (variable-name pattern)
                 (lambda () (error 'derive "the rule names ~a, which the specimen fact does not fill"
                                   (variable-name pattern))))]
      [else
       (match pattern
         [`(list . ,parts) (map loop (filter (negate repeat?) parts))]
         [_ pattern])])))

;; The status a term leaves the specimen's fact in, or #f when it holds none.
(define (status-in term fillers statuses)
  (let loop ([term term])
    (cond
      [(and (pair? term) (list? term) (memq (car term) statuses) (equal? (cdr term) fillers))
       (car term)]
      [(pair? term) (or (loop (car term)) (and (list? (cdr term)) (ormap loop (cdr term))))]
      [else #f])))

(define (derive relation statuses specimen)
  (define fillers (cdr specimen))
  ;; The rules that look at a fact's status, with the form each acts on.
  (define effect-rules
    (for*/list ([proc (in-list (reduction-relation-make-procs relation))]
                [lhs (in-value (rewrite-proc-side-conditions-rewritten proc))]
                [fact (in-value (fact-pattern lhs statuses))]
                #:when fact
                [form (in-value (form-pattern lhs fact))]
                #:when form)
      (list (rewrite-proc-name proc) lhs fact form)))
  (define (word form) (last (filter symbol? (cdr form))))
  (for/list ([name (in-list (remove-duplicates (map (lambda (rule) (word (fourth rule))) effect-rules)))])
    (match-define (list _ lhs fact form)
      (findf (lambda (rule) (eq? (word (fourth rule)) name)) effect-rules))
    (unless (= (length (cddr fact)) (length fillers))
      (error 'derive "the specimen fact ~s does not have the shape of ~a's fact" specimen name))
    (define bindings
      (for/hash ([variable (in-list (cddr fact))] [filler (in-list fillers)])
        (values (variable-name variable) filler)))
    ;; Run the whole relation, not only this form's rules: what the model does
    ;; is what counts, whichever rule does it.
    (define rows
      (for*/list ([status (in-list statuses)]
                  [fired (in-list (apply-reduction-relation/tag-with-names
                                   relation (instantiate lhs fact status bindings)))]
                  [after (in-value (status-in (second fired) fillers statuses))]
                  #:when after)
        (row status after (first fired))))
    (for ([status (in-list statuses)])
      (when (> (count (lambda (r) (eq? (row-before r) status)) rows) 1)
        (error 'derive "~a is not a function of the status: ~a has more than one successor" name status)))
    (operation (symbol->string name)
               (map (compose symbol->string variable-nt) (filter variable? (cdr form)))
               rows
               (remove-duplicates (map row-before rows))
               (remove-duplicates (map row-after rows)))))

;; What a model's rules say, for the Rhombus side:
;;   statuses    every status, in the language's order (a status's number)
;;   operations  for each command the rules give a meaning to
;;     name    the command's word ("stop-alarm")
;;     roles   the nonterminal of each role
;;     rows    [before, after, rule] for each status some rule accepts
;;     needs   the statuses some rule accepts
;;     leaves  the statuses a rule can leave
(define (model_of relation statuses specimen)
  (define (text value) (string->immutable-string (format "~a" value)))
  (define (texts values) (for/treelist ([value (in-list values)]) (text value)))
  (hashalw "statuses" (texts statuses)
           "operations"
           (for/treelist ([op (in-list (derive relation statuses specimen))])
             (hashalw "name" (text (operation-name op))
                      "roles" (texts (operation-roles op))
                      "rows" (for/treelist ([r (in-list (operation-rows op))])
                               (treelist (text (row-before r)) (text (row-after r)) (text (row-rule r))))
                      "needs" (texts (operation-needs op))
                      "leaves" (texts (operation-leaves op))))))
