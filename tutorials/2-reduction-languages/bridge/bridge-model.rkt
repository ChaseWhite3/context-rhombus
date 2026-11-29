#lang racket

;; Closer supplies facts and formula answers. This adapter independently builds
;; a relation expression from the facts and lets the existing Redex rules run.
(require json racket/runtime-path redex/reduction-semantics
         (prefix-in rel: "../allegory/redex-allegory.rkt"))
(provide read_records record_at validate-record relation-expression facts->relation selected-pairs
         compare-record object_phrase on_phrase world_for show_comparison)

(define-runtime-path snapshot "records.json")
(define (read_records [path snapshot])
  (define records (call-with-input-file path read-json))
  (unless (and (list? records) (pair? records))
    (error 'bridge "expected a nonempty list of exchange records"))
  records)
(define (record_at records index) (list-ref records index))
(define (need condition message)
  (unless condition (error 'bridge "~a" message)))
(define (at h . keys) (for/fold ([v h]) ([key keys]) (hash-ref v key)))
(define (same-set? a b) (set=? (list->set a) (list->set b)))
(define (unique? xs) (= (length xs) (length (remove-duplicates xs))))
(define (named things kind)
  (sort (for/list ([(name k) (in-hash things)] #:when (equal? k kind))
          (symbol->string name)) string<?))
(define (atom e role target)
  (hasheq 'node "atom" 'kind "rel" 'subject e 'words role 'value target))
(define (target-tree ids silence?)
  (hasheq 'node "or" 'parts
          (for/list ([e ids])
            (hasheq 'node "and" 'parts
                    (append (list (atom e "Acc" "a"))
                            (if silence? (list (atom e "Verb" "silence")) '())
                            (list (atom e "On" "s")))))))

;; Support the shared query, plus its one explicitly unsupported property
;; restriction. Refuse other query shapes rather than silently dropping them.
(define (restriction? record)
  (define base (target-tree (at record 'query 'events) #t))
  (define tree (at record 'expanded 'SilenceTarget))
  (cond
    [(equal? tree base) #f]
    [(and (equal? (hash-ref tree 'node #f) "and")
          (match (hash-ref tree 'parts #f)
            [(list first extra)
             (and (equal? first base) (hash? extra)
                  (equal? (hash-ref extra 'node #f) "atom")
                  (equal? (hash-ref extra 'kind #f) "prop"))]
            [_ #f])) #t]
    [else (error 'bridge "unsupported selection query; no relational execution available")]))

(define (validate-record record)
  (need (and (equal? (hash-ref record 'schema #f) "closer.event-bridge")
             (equal? (hash-ref record 'version #f) 1)) "expected closer.event-bridge v1")
  (need (string? (at record 'source 'revision)) "source revision is required")
  (define events (at record 'input 'events))
  (define ids (map (lambda (e) (hash-ref e 'id)) events))
  (define things (at record 'input 'domain 'things))
  (define (typed? name kind)
    (and (string? name) (equal? (hash-ref things (string->symbol name) #f) kind)))
  (need (and (unique? ids) (<= (length ids) 2)
             (andmap (lambda (id) (and (member id '("event-1" "event-2"))
                                      (typed? id "Event"))) ids))
        "this lesson needs at most two distinct, typed event identities")
  (need (equal? ids (at record 'query 'events)) "query must enumerate precisely these events")
  (need (equal? (at record 'query 'canonical) "event-bridge.SilenceTarget") "unknown query")
  (define expected-facts
    (append-map
     (lambda (e)
       (define id (hash-ref e 'id))
       (define verb (hash-ref e 'verb))
       (need (typed? verb "Verb") "event verb needs an explicit Verb entity")
       (cons (list id "Verb" verb)
             (for/list ([(role filler) (in-hash (hash-ref e 'roles))])
               (need (and (memq role '(Acc Subj On))
                          (typed? filler (if (eq? role 'On) "Simulator" "Alarm")))
                     "role or filler is outside this lesson's typed fragment")
               (list id (symbol->string role) filler)))) events))
  (need (same-set? expected-facts (at record 'input 'facts)) "event descriptions and facts disagree")
  (define alarms (named things "Alarm"))
  (define simulators (named things "Simulator"))
  (need (and (andmap (lambda (a) (member a '("alarm-1" "alarm-2"))) alarms)
             (andmap (lambda (s) (member s '("simulator-1" "simulator-2"))) simulators))
        "named objects exceed the finite Redex lesson")
  (define pairs (for*/list ([a alarms] [s simulators]) (list a s)))
  (need (and (unique? (at record 'query 'pairs))
             (same-set? pairs (at record 'query 'pairs))) "query must cover every alarm/simulator pair")
  (need (equal? (at record 'expanded 'AnyEventTarget) (target-tree ids #f)) "unexpected AnyEventTarget formula")
  (restriction? record)
  (void))

(define (relation-expression record)
  (validate-record record)
  (facts->relation (at record 'input 'facts)))

(define (facts->relation facts)
  (define (edges role)
    (for/list ([f facts] #:when (equal? (second f) role))
      (list (string->symbol (first f)) (string->symbol (third f)))))
  (define identities
    (for/list ([f facts] #:when (and (equal? (second f) "Verb")
                                   (equal? (third f) "silence")))
      (define e (string->symbol (first f)))
      (list e e)))
  `(compose (compose (converse (rel ,@(edges "Acc"))) (rel ,@identities))
            (rel ,@(edges "On"))))

;; These are the relation's pairs BEFORE any extra property restriction.
(define (selected-pairs record)
  (match (apply-reduction-relation* rel:step (relation-expression record))
    [(list `(rel ,pairs ...)) (map (lambda (p) (map symbol->string p)) pairs)]
    [other (error 'bridge "relation did not finish uniquely: ~s" other)]))

(define (compare-record record)
  (define selected (selected-pairs record))
  (define restricted (restriction? record))
  (define expected
    (for/list ([pair (at record 'query 'pairs)])
      (hasheq 'alarm (first pair) 'simulator (second pair)
              'result (cond [(not (member pair selected)) "does not hold"]
                            [restricted "not shown"] [else "holds"]))))
  (define actual (at record 'truth 'pairs))
  (need (and (= (length actual) (length expected))
             (same-set? expected
                        (for/list ([p actual])
                          (hasheq 'alarm (hash-ref p 'alarm) 'simulator (hash-ref p 'simulator)
                                  'result (hash-ref p 'result)))))
        (format "relational/formula pair mismatch: ~a" (hash-ref record 'case)))
  (define confirmed (if restricted '() selected))
  (need (and (unique? (at record 'truth 'selected))
             (same-set? confirmed (at record 'truth 'selected))) "selected pair sets disagree")
  (define status (if (ormap (lambda (p) (equal? (hash-ref p 'result) "not shown")) expected)
                     "not shown" "complete"))
  (need (equal? status (at record 'truth 'status)) "concrete truth status disagrees")
  (hasheq 'case (hash-ref record 'case) 'status status
          'relation-pairs selected 'confirmed-pairs confirmed 'pairs expected))

;; A phrase retains the UNEVALUATED relation. The event model's P context
;; reduces it before forward application. Never turn an unsupported query into
;; an empty object list and accidentally claim successful execution.
(define (object_phrase record simulator)
  (compare-record record)
  (need (not (restriction? record)) "unsupported property restriction: commands are unavailable")
  (need (member (symbol->string simulator) (named (at record 'input 'domain 'things) "Simulator"))
        "simulator is outside the record's domain")
  `("objects from the Closer fixture" (NP Alarm)
    (objects-for ,simulator ,(relation-expression record))))
(define (on_phrase simulator)
  `(,(format "on ~a" simulator) (PP on DeviceSimulator) ,simulator))
(define (world_for record)
  (validate-record record)
  ;; Authored simulation setup, NOT a claim that Closer's event facts describe
  ;; sounding alarms. Every domain pair starts sounding for this demonstration.
  `(world ,@(for/list ([pair (at record 'query 'pairs)])
              `(sounding ,@(map string->symbol pair)))))
(define (show_comparison record)
  (pretty-write (compare-record record))
  (displayln "Refinement is a separate search over hypothetical worlds:")
  (pretty-write (hash-ref record 'refinement)))
