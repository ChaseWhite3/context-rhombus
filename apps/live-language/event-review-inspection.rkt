#lang racket

;; A deliberately small editable Rhombus program, expanded and instantiated by
;; Rhombus. Shrubbery validates the lesson fragment and supplies source ranges;
;; it does not infer bindings or simulate the macro's meaning.
(require json shrubbery/parse racket/runtime-path redex/reduction-semantics
         (prefix-in events: "../../tutorials/2-reduction-languages/events/redex-events.rkt")
         (prefix-in rel: "../../tutorials/2-reduction-languages/allegory/redex-allegory.rkt")
         (prefix-in bridge: "../../tutorials/2-reduction-languages/bridge/bridge-model.rkt"))
(provide inspect-events)
(define-runtime-path source-path "examples/event-review.rhm")
(define-runtime-path macro-path "../../tutorials/2-reduction-languages/events/event-space.rhm")
(define scaffold
  '((group import (block
                    (group "../../../tutorials/2-reduction-languages/events/event-space.rhm" open)
                    (group "../../../tutorials/2-reduction-languages/events/redex-events.rkt" as model)))
    (group def alarm_1 (op =) model (op |.|) alarm_1)
    (group def alarm_2 (op =) model (op |.|) alarm_2)
    (group def simulator_1 (op =) model (op |.|) simulator_1)
    (group def simulator_2 (op =) model (op |.|) simulator_2)))
(define (need condition message) (unless condition (error 'event-review "~a" message)))
(define (pretty value) (pretty-format value 65 #:mode 'write))

(define (inspect-events request)
  (define revision (hash-ref request 'revision))
  (with-handlers ([exn:fail? (lambda (e) (hasheq 'ok #f 'revision revision 'message (exn-message e)))])
    (define source (regexp-replace* #rx"\r\n?" (hash-ref request 'source) "\n"))
    (need (regexp-match? #px"^#lang rhombus\n" source) "Use the lesson's #lang rhombus header.")
    (define body (regexp-replace #rx"^#lang rhombus" source (make-string 13 #\space)))
    (define in (open-input-string body))
    (port-count-lines! in)
    (define parsed (parse-all in #:source source-path))
    (define groups (cdr (syntax->list parsed)))
    (need (and (= (length groups) 8)
               (equal? (map syntax->datum (take groups 5)) scaffold)
               (equal? (syntax->datum (last groups)) '(group export (block (group first second)))))
          "Keep the imports, object bindings and exports; edit the two event declarations. Extra forms are outside this lesson.")
    (define offsets (make-vector (add1 (string-length source)) 0))
    (for/fold ([n 0]) ([ch (in-string source)] [i (in-naturals 1)])
      (define next (+ n (if (> (char->integer ch) #xFFFF) 2 1)))
      (vector-set! offsets i next) next)
    (define (range stx)
      (define leaves
        (let walk ([s stx])
          (cond [(and (syntax-position s) (syntax-span s)) (list s)]
                [(syntax->list s) => (lambda (parts) (append-map walk parts))]
                [else '()])))
      (need (pair? leaves) "No source range for this occurrence.")
      (define a (sub1 (apply min (map syntax-position leaves))))
      (define b (apply max (map (lambda (s) (+ (sub1 (syntax-position s)) (syntax-span s))) leaves)))
      (hasheq 'start (vector-ref offsets a) 'end (vector-ref offsets b)))
    (define anchors
      (for/list ([group (take (drop groups 5) 2)] [name '(first second)] [index (in-naturals 1)])
        (match (syntax->datum group)
          [`(group def ,binding (op =) event ,verb
                   (brackets (group ,role (block (group ,alarm)))
                             (group on (block (group ,sim)))))
           (need (and (eq? binding name) (memq verb '(silence inspect sound))
                      (memq role '(Acc Subj)) (memq alarm '(alarm_1 alarm_2))
                      (memq sim '(simulator_1 simulator_2)))
                 "Use first/second, silence/inspect/sound, Acc/Subj, and the declared alarm/simulator names.")]
          [_ (error 'event-review "Expected def ~a = event verb[Acc or Subj: alarm, on: simulator]" name)])
        (define parts (syntax->list group))
        (define brackets (syntax->list (list-ref parts 6)))
        (define role (syntax->list (second brackets)))
        (define on (syntax->list (third brackets)))
        (define (filler p) (second (syntax->list (second (syntax->list (third p))))))
        (hasheq 'id (format "event-~a" index) 'binding (symbol->string name)
                'ranges (hasheq 'verb (range (list-ref parts 5)) 'role (range (second role))
                                'target (range (filler role)) 'on (range (filler on))
                                'declaration (range group)))))
    ;; The complete submitted module is expanded/evaluated only after the strict
    ;; fragment check. A fresh namespace keeps successive revisions separate.
    (define ns (make-base-namespace))
    (define-values (values-list expansion)
      (parameterize ([current-namespace ns]
                     [current-directory (path-only source-path)]
                     [current-load-relative-directory (path-only source-path)]
                     [current-output-port (open-output-nowhere)]
                     [current-error-port (open-output-nowhere)] [read-accept-reader #t])
        (define input (open-input-string source))
        (port-count-lines! input)
        (define original (read-syntax source-path input))
        (define expanded (expand original))
        (define definitions '())
        (define (walk s)
          (when (syntax? s)
            (define p (syntax->list s))
            (when p
              (when (and (= (length p) 3) (eq? (syntax-e (car p)) 'define-values)
                         (ormap (lambda (x) (memq x '(first second))) (flatten (syntax->datum s))))
                (set! definitions (append definitions (list (syntax->datum s)))))
              (unless (and (pair? p) (memq (syntax-e (car p)) '(quote quote-syntax)))
                (for-each walk p)))))
        (walk expanded)
        (eval expanded)
        (define module-name (syntax-e (second (syntax->list original))))
        (values (for/list ([name '(first second)]) (dynamic-require `(quote ,module-name) name))
                (string-join (map pretty definitions) "\n\n"))))
    (define event-records
      (for/list ([value values-list] [anchor anchors])
        (match-define `(event ,verb (,role ,target) (on ,place)) value)
        (hash-set* anchor 'verb (symbol->string verb) 'role (symbol->string role)
                   'target (symbol->string target) 'on (symbol->string place))))
    (define facts
      (append-map (lambda (e)
                    (define id (hash-ref e 'id))
                    (list (list id "Verb" (hash-ref e 'verb))
                          (list id (hash-ref e 'role) (hash-ref e 'target))
                          (list id "On" (hash-ref e 'on)))) event-records))
    (define relation (bridge:facts->relation facts))
    (match-define (list `(rel ,pairs ...)) (apply-reduction-relation* rel:step relation))
    (define simulator (string->symbol (hash-ref request 'simulator "simulator-1")))
    (need (memq simulator '(simulator-1 simulator-2)) "Unknown simulator.")
    (define world '(world (sounding alarm-1 simulator-1) (sounding alarm-2 simulator-1)
                         (sounding alarm-1 simulator-2) (sounding alarm-2 simulator-2)))
    (define sentence
      (list events:silence_each
            `("reviewed objects" (NP Alarm) (objects-for ,simulator ,relation))
            (bridge:on_phrase simulator)))
    (define trace
      (let loop ([state (events:start sentence world)] [label "The object phrase contains a pending relation"] [fuel 400])
        (need (positive? fuel) "Trace exceeded the lesson bound.")
        (define row (hasheq 'rule label 'phase (symbol->string (car state)) 'term (pretty state)))
        (match (apply-reduction-relation/tag-with-names events:step state)
          ['() (list row)]
          [(list (list next-label next)) (cons row (loop next next-label (sub1 fuel)))]
          [_ (error 'event-review "This lesson expected a deterministic trace.")])))
    (define finals (events:normal_forms sentence world))
    (match-define (list `(done (world ,final-facts ...))) finals)
    (define selected-here (filter (lambda (p) (eq? (second p) simulator)) pairs))
    (hasheq 'ok #t 'revision revision 'source source 'events event-records
            'facts facts 'relation (pretty relation) 'expanded expansion
            'selectedPairs (map (lambda (p) (map symbol->string p)) pairs)
            'commands (for/list ([p selected-here]) (format "stop-alarm ~a ~a" (first p) (second p)))
            'world (for/list ([f final-facts])
                     (hasheq 'state (symbol->string (first f)) 'alarm (symbol->string (second f))
                             'simulator (symbol->string (third f))))
            'trace trace 'simulator (symbol->string simulator)
            'macro (hasheq 'path "tutorials/2-reduction-languages/events/event-space.rhm"
                           'source (file->string macro-path)))))

(module+ main
  (displayln "{\"ready\":true}") (flush-output)
  (for ([line (in-lines)])
    (write-json (inspect-events (string->jsexpr line))) (newline) (flush-output)))
