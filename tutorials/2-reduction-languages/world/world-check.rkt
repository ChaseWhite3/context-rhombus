#lang racket

(require rackunit redex/reduction-semantics
         (prefix-in ccg: "../ccg/redex-ccg.rkt")
         (prefix-in model: "redex-world.rkt")
         (prefix-in demo: "world-demo.rhm"))

(module+ test
  (define initial model:initial_world)
  (define finished
    '(done (world (silent alarm-1 simulator-1)
                  (sounding alarm-2 simulator-2))))
  (define (execute actions [world initial])
    (apply-reduction-relation* model:step `(run ,actions ,world)))
  (define stop-one '(command stop-alarm alarm-1 simulator-1))
  (define stop-two '(command stop-alarm alarm-2 simulator-2))

  ;; Both Rhombus routes construct commands that act on the same simulated world.
  (check-equal? demo:initial_world initial)
  (check-equal? demo:example
                (list model:silence_related ccg:follow
                      model:alarm_events model:event_simulators))
  (check-equal? demo:direct ccg:example)
  (check-equal? (model:normal_forms demo:example initial) (list finished))
  (check-equal? (model:normal_forms demo:direct initial) (list finished))

  ;; A target is the pair, not merely the alarm's name; unrelated facts survive.
  (check-equal?
   (execute (list stop-one)
            '(world (sounding alarm-1 simulator-1)
                    (sounding alarm-1 simulator-2)))
   '((done (world (silent alarm-1 simulator-1)
                  (sounding alarm-1 simulator-2)))))
  (check-equal? (execute (list stop-one stop-two))
                '((done (world (silent alarm-1 simulator-1)
                               (silent alarm-2 simulator-2)))))
  (check-equal?
   (execute '((command stop-related (rel (alarm-1 simulator-1)
                                        (alarm-2 simulator-2)))))
   '((done (world (silent alarm-1 simulator-1)
                  (silent alarm-2 simulator-2)))))
  (check-equal? (execute '()) (list `(done ,initial)))
  (check-equal? (execute '((command stop-related (rel))))
                (list `(done ,initial)))
  (check-equal? (execute (list stop-one) (second finished)) (list finished))

  ;; Missing targets fail explicitly. Earlier effects remain; no rollback is modeled.
  (for ([target '((alarm-1 simulator-2) (simulator-1 alarm-1))])
    (check-equal? (execute (list `(command stop-alarm ,@target)))
                  (list `(failed (missing-target ,@target) ,initial))))
  (check-equal?
   (execute (list stop-one '(command stop-alarm alarm-1 simulator-2)))
   `((failed (missing-target alarm-1 simulator-2) ,(second finished))))
  (define incomplete (list model:silence_related ccg:follow model:alarm_events))
  (define stuck (model:normal_forms incomplete initial))
  (check-true
   (and (pair? stuck)
        (andmap (lambda (state)
                  (match state [`(parse ,_ ,world) (equal? world initial)] [_ #f]))
                stuck)))
  (check-exn exn:fail?
             (lambda ()
               (model:start demo:example
                 '(world (sounding alarm-1 simulator-1)
                         (silent alarm-1 simulator-1)))))

  ;; Follow a complete trace: relational work happens inside parsing; execution
  ;; begins only after CCG has assembled a complete command, with the world intact.
  (define trace
    (let loop ([state (model:start demo:example initial)] [fuel 100])
      (when (zero? fuel) (error 'world-check "trace did not terminate"))
      (match (apply-reduction-relation model:step state)
        ['() (list state)]
        [(list next) (cons state (loop next (sub1 fuel)))]
        [_ (error 'world-check "expected this example to have one successor")])))
  (define parsed-states (takef trace (lambda (state) (eq? (first state) 'parse))))
  (check-true
   (andmap (lambda (state) (equal? (third state) initial)) parsed-states))
  (check-not-false
   (findf (lambda (state)
            (match state
              [`(parse ,phrases ,_)
               (ormap (lambda (phrase)
                        (match (third phrase) [`(join ,_ ,_ ...) #t] [_ #f]))
                      phrases)]
              [_ #f]))
          parsed-states))
  (check-equal? (first (drop trace (length parsed-states)))
                `(run ((command stop-related (rel (alarm-1 simulator-1)))) ,initial))
  (check-equal? (last trace) finished))
