#lang racket
(require rackunit redex/reduction-semantics
         "bridge-model.rkt"
         (prefix-in events: "../events/redex-events.rkt")
         (prefix-in demo: "bridge-demo.rhm"))

(module+ test
  (define records (read_records))
  (define base (first records))
  ;; Handwritten expected relation results, including the unrestricted path in
  ;; the property case. That last path must NOT become a confirmed selection.
  (define expected
    '((("alarm-1" "simulator-1"))
      (("alarm-1" "simulator-2") ("alarm-2" "simulator-1"))
      () () (("alarm-1" "simulator-1"))
      (("alarm-1" "simulator-1")) (("alarm-1" "simulator-1"))))
  (check-equal? (length records) 7)
  (for ([record records] [pairs expected])
    (check-equal? (list->set (selected-pairs record)) (list->set pairs)
                  (hash-ref record 'case))
    (check-not-exn (lambda () (compare-record record))))
  (check-equal? (hash-ref (compare-record (last records)) 'status) "not shown")
  (check-exn #rx"commands are unavailable"
             (lambda () (object_phrase (last records) 'simulator-1)))

  (define (sentence record sim)
    (list events:silence_each (object_phrase record sim) (on_phrase sim)))
  (check-equal? demo:example (sentence base 'simulator-1))
  (check-equal? demo:initial_world (world_for base))
  (check-equal? (events:normal_forms demo:example demo:initial_world)
                '((done (world (silent alarm-1 simulator-1)
                               (sounding alarm-2 simulator-1)))))

  ;; Every supported case continues through CCG and world execution. The bound
  ;; case is included: bounded implication is independent of concrete selection.
  (for ([record (take records 6)] [pairs (take expected 6)])
    (define initial (world_for record))
    (define sims (remove-duplicates (map third (cdr initial))))
    (for ([sim sims])
      (define final
        `(world ,@(for/list ([fact (cdr initial)])
                    (match-define `(sounding ,alarm ,location) fact)
                    (if (and (eq? sim location)
                             (member (map symbol->string (list alarm location)) pairs))
                        `(silent ,alarm ,location) fact))))
      (check-equal? (events:normal_forms (sentence record sim) initial) `((done ,final)))))

  ;; Inspect the trace: the imported expression remains inside NP, and the
  ;; simulated world is unchanged until commands run. Duplicate witnesses queue
  ;; exactly one command for the object.
  (define duplicate (list-ref records 4))
  (define trace
    (let loop ([state (events:start (sentence duplicate 'simulator-1) (world_for duplicate))]
               [fuel 200])
      (when (zero? fuel) (error 'bridge-test "trace exceeded fuel"))
      (match (apply-reduction-relation events:step state)
        ['() (list state)]
        [(list next) (cons state (loop next (sub1 fuel)))]
        [other (error 'bridge-test "unexpected branching: ~s" other)])))
  (check-equal? (findf (lambda (t) (eq? (car t) 'run)) trace)
                `(run ((command stop-alarm alarm-1 simulator-1)) ,(world_for duplicate)))
  (for ([state trace] #:when (memq (car state) '(parse interpret)))
    (check-equal? (last state) (world_for duplicate)))
  (check-match (third (second (second (first trace))))
               `(objects-for simulator-1 (compose (compose (converse ,_) ,_) ,_)))

  ;; Boundary checks make stale/unsupported records fail instead of appearing
  ;; as successful empty queries. Source metadata is kept, not used as truth.
  (define (update-nested h key proc) (hash-update h key proc))
  (check-exn #rx"v1" (lambda () (compare-record (hash-set base 'version 2))))
  (check-exn #rx"facts disagree"
             (lambda () (compare-record
                         (update-nested base 'input (lambda (i) (hash-set i 'facts '()))))))
  (check-exn #rx"distinct"
             (lambda () (compare-record
                         (update-nested base 'input
                                        (lambda (i) (hash-set i 'events
                                                             (list (first (hash-ref i 'events))
                                                                   (first (hash-ref i 'events)))))))))
  (check-exn #rx"query"
             (lambda () (compare-record
                         (update-nested base 'expanded
                                        (lambda (e) (hash-set e 'SilenceTarget (hasheq 'node "and" 'parts '())))))))
  (check-exn #rx"pair mismatch"
             (lambda () (compare-record
                         (update-nested base 'truth
                                        (lambda (t) (hash-set t 'pairs '()))))))
  (check-exn #rx"domain" (lambda () (object_phrase base 'simulator-2)))
  (define subj (list-ref records 2))
  (define acc-occurrence
    (findf (lambda (o) (equal? (hash-ref o 'relation) "Acc")) (hash-ref subj 'occurrences)))
  (check-equal? (hash-ref acc-occurrence 'location) "")
  (check-equal? (hash-ref (hash-ref base 'source) 'revision) "event-bridge/1"))
