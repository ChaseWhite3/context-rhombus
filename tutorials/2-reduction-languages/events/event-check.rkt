#lang racket

(require rackunit redex/reduction-semantics
         (prefix-in model: "redex-events.rkt")
         (prefix-in demo: "event-demo.rhm"))

(module+ test
  (define initial model:initial_world)
  (define first-event '(event silence (Acc alarm-1) (on simulator-1)))
  (define finished-one
    '(done (world (silent alarm-1 simulator-1)
                  (sounding alarm-2 simulator-1))))
  (define finished-both
    '(done (world (silent alarm-1 simulator-1)
                  (silent alarm-2 simulator-1))))
  (define (sentence records [simulator model:simulator_1])
    (list model:silence_each (model:objects_from records simulator)
          model:on_simulator))
  (define (trace-of sentence [world initial])
    (let loop ([state (model:start sentence world)] [fuel 300])
      (when (zero? fuel) (error 'event-check "trace did not terminate"))
      (match (apply-reduction-relation model:step state)
        ['() (list state)]
        [(list next) (cons state (loop next (sub1 fuel)))]
        [_ (error 'event-check "expected this example to have one successor")])))
  (define (first-run trace)
    (findf (lambda (state) (eq? (first state) 'run)) trace))

  ;; Real Rhombus macros produce inert descriptions before the sentence runs.
  (check-equal? demo:first first-event)
  (check-equal? demo:unrelated '(event inspect (Acc alarm-2) (on simulator-1)))
  (check-equal? demo:source
                `(descriptions (event-1 ,demo:first) (event-2 ,demo:unrelated)))
  (check-equal? demo:example (sentence demo:source))
  (check-equal? demo:initial_world initial)
  (check-equal? (model:normal_forms demo:example initial) (list finished-one))
  (check-equal? (model:normal_forms demo:plural initial) (list finished-both))

  ;; A subject is not an accusative object, and a different event's verb does
  ;; not inherit "silence" merely because its alarm shares the simulator.
  (define subject-records
    (model:descriptions
     (model:event "silence" "Subj" model:alarm_1 model:simulator_1)))
  (check-equal? (model:normal_forms (sentence subject-records) initial)
                (list `(done ,initial)))
  (define other-simulator
    (model:descriptions
     demo:first
     (model:event "silence" "Acc" model:alarm_2 model:simulator_2)))
  (check-equal? (model:normal_forms (sentence other-simulator) initial)
                (list finished-one))
  ;; A simulator-2 PP is also a valid CCG value. Selecting its objects and
  ;; executing there preserves both the other alarm and the same alarm elsewhere.
  (check-equal?
   (model:normal_forms
    (list model:silence_each
          (model:objects_from other-simulator model:simulator_2)
          '("on simulator-2" (PP on DeviceSimulator) simulator-2))
    '(world (sounding alarm-1 simulator-1)
            (sounding alarm-2 simulator-1)
            (sounding alarm-2 simulator-2)))
   '((done (world (sounding alarm-1 simulator-1)
                  (sounding alarm-2 simulator-1)
                  (silent alarm-2 simulator-2)))))
  (check-equal?
   (model:normal_forms (sentence (model:descriptions demo:first) model:simulator_2)
                       initial)
   (list `(done ,initial)))
  (check-equal? (model:normal_forms (sentence (model:descriptions)) initial)
                (list `(done ,initial)))

  ;; Two event witnesses for one object must not create two commands.
  (define duplicate-trace
    (trace-of (sentence (model:descriptions demo:first demo:first))))
  (check-equal? (first-run duplicate-trace)
                `(run ((command stop-alarm alarm-1 simulator-1)) ,initial))
  (check-equal? (last duplicate-trace) finished-one)

  ;; Repeated objects are valid, but reused event IDs would accidentally join
  ;; one event's verb to another event's roles. Reject both public entry paths.
  (define duplicate-identities
    `(descriptions (event-1 ,demo:first) (event-1 ,demo:unrelated)))
  (check-exn #rx"distinct event identity"
             (lambda ()
               (model:objects_from duplicate-identities model:simulator_1)))
  (check-exn #rx"distinct event identity"
             (lambda ()
               (model:start
                (list model:silence_each
                      `("raw query" (NP Alarm)
                        (objects-for simulator-1 (role-path ,duplicate-identities)))
                      model:on_simulator)
                initial)))

  ;; Forward application still checks its category, including the PP marker.
  (for ([bad-sentence
         (list
          (list model:silence_each
                '("a simulator" (NP DeviceSimulator) (objects alarm-1))
                model:on_simulator)
          (list model:silence_each (model:objects_from demo:source model:simulator_1)
                '("at simulator-1" (PP at DeviceSimulator) simulator-1)))])
    (define trace (trace-of bad-sentence))
    (check-true
     (andmap (lambda (state)
               (match state [`(parse ,_ ,world) (equal? world initial)] [_ #f]))
             trace)))

  ;; Missing execution targets retain the world and report the target pair.
  (define missing-world '(world (sounding alarm-2 simulator-1)))
  (check-equal? (model:normal_forms demo:example missing-world)
                `((failed (missing-target alarm-1 simulator-1) ,missing-world)))

  ;; The evaluation context admits relational work only inside the NP meaning.
  ;; The resulting event is visible before commands are generated; neither
  ;; interpretation nor parsing changes any world facts.
  (define trace (trace-of demo:example))
  (define before-execution
    (takef trace (lambda (state) (memq (first state) '(parse interpret)))))
  (check-true
   (andmap (lambda (state) (equal? (last state) initial)) before-execution))
  (check-equal? (last before-execution)
                `(interpret each
                   (event silence (Acc (objects alarm-1)) (on simulator-1))
                   ,initial))
  (check-equal? (first-run trace)
                `(run ((command stop-alarm alarm-1 simulator-1)) ,initial))
  (check-equal? (last trace) finished-one)
  (define tagged
    (append-map (lambda (state)
                  (apply-reduction-relation/tag-with-names model:step state))
                trace))
  (check-not-false (member "converse: reverse the edges" (map first tagged)))
  (check-not-false
   (member '|converse: reverse the edges| (reduction-relation->rule-names model:step)))
  (define after-converse
    (second (assoc "converse: reverse the edges" tagged)))
  (check-match after-converse
    `(parse
      (,_
       (,_ (NP Alarm)
           (objects-for simulator-1
             (compose
               (compose (rel (alarm-1 event-1) (alarm-2 event-2))
                        (rel (event-1 event-1)))
               (rel (event-1 simulator-1) (event-2 simulator-1)))))
       ,_)
      ,_))
  (check-equal? (first-run (trace-of demo:plural))
                `(run ((command stop-alarm alarm-1 simulator-1)
                       (command stop-alarm alarm-2 simulator-1))
                      ,initial)))
