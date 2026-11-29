#lang racket

(require redex/reduction-semantics
         (prefix-in bridge: "../integration/ccg-allegory-model.rkt"))
(provide World step start normal_forms show_steps initial_world
         silence_related alarm_events event_simulators)

(define-extended-language World bridge:Bridge
  [alarm-id alarm-1 alarm-2]
  [simulator-id simulator-1 simulator-2]
  [status sounding silent]
  [fact (status alarm-id simulator-id)]
  [w (world fact ...)]
  [action (command stop-alarm x x) (command stop-related r)]
  [configuration (parse sentence w) (run (action ...) w) (done w)
                 (failed (missing-target x x) w)])

(define (has-target? world alarm simulator)
  (for/or ([fact (in-list (cdr world))])
    (equal? (cdr fact) (list alarm simulator))))

(define step
  (reduction-relation
   World #:domain configuration
   ;; Keep the world unchanged while the existing CCG/relation model works.
   (--> (parse sentence w)
        (parse sentence_next w)
        (where (any_before ... (string_rule (ccg sentence_next)) any_after ...)
               ,(apply-reduction-relation/tag-with-names
                 bridge:embedded-step (term (ccg sentence))))
        (computed-name (term string_rule)))
   (--> (parse ((string_text S action)) w)
        (run (action) w)
        "execute: take the completed sentence's command")
   ;; Compile the computed pairs to the original concrete stop-alarm commands.
   (--> (run ((command stop-related (rel (x_alarm x_simulator) ...)) action_rest ...) w)
        (run ((command stop-alarm x_alarm x_simulator) ... action_rest ...) w)
        "execute: queue one stop-alarm command per related pair")
   (--> (run ((command stop-alarm alarm-id_target simulator-id_target) action_rest ...)
             (world fact_before ... (sounding alarm-id_target simulator-id_target) fact_after ...))
        (run (action_rest ...)
             (world fact_before ... (silent alarm-id_target simulator-id_target) fact_after ...))
        "execute: sounding -> silent")
   (--> (run ((command stop-alarm alarm-id_target simulator-id_target) action_rest ...)
             (world fact_before ... (silent alarm-id_target simulator-id_target) fact_after ...))
        (run (action_rest ...)
             (world fact_before ... (silent alarm-id_target simulator-id_target) fact_after ...))
        "execute: already silent")
   (--> (run ((command stop-alarm x_alarm x_simulator) action_rest ...) w)
        (failed (missing-target x_alarm x_simulator) w)
        (side-condition (not (has-target? (term w) (term x_alarm) (term x_simulator))))
        "execute: target is missing from this world")
   (--> (run () w) (done w) "execution complete")))

;; Lexical meanings use the same named objects as the world facts.
(define silence_related (term ("silence related" (S / Rel) silence-related)))
(define alarm_events (term ("alarm events" Rel (rel (alarm-1 event-1)))))
(define event_simulators (term ("event simulators" Rel (rel (event-1 simulator-1)))))
(define initial_world
  (term (world (sounding alarm-1 simulator-1)
               (sounding alarm-2 simulator-2))))

;; One fact per (alarm, simulator) pair makes updates unambiguous.
(define (start sentence world)
  (unless (redex-match? World sentence sentence)
    (raise-argument-error 'start "CCG sentence" sentence))
  (unless (redex-match? World w world)
    (raise-argument-error 'start "simulated world" world))
  (define keys (map cdr (cdr world)))
  (unless (= (length keys) (length (remove-duplicates keys)))
    (raise-arguments-error 'start "duplicate alarm/simulator pair in world" "world" world))
  (list 'parse sentence world))

(define (normal_forms sentence world)
  (apply-reduction-relation* step (start sentence world)))
(define (show_steps sentence world)
  ((dynamic-require 'redex/gui 'stepper) step (start sentence world)))
