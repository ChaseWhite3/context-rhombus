#lang racket

;; A second, smaller model, to show that a meaning is recovered from whatever
;; the rules do. It adds a status and two commands to the World language:
;; `toggle-alarm` leaves a status that depends on the one before, and
;; `acknowledge` has a rule for one status only.
(require redex/reduction-semantics
         (prefix-in world: "../world/redex-world.rkt")
         "derive.rkt")
(provide Toggle step rules)

(define-extended-language Toggle world:World
  [status .... acknowledged]
  [action .... (command toggle-alarm x x) (command acknowledge x x)])

(define step
  (reduction-relation
   Toggle
   (--> (run ((command toggle-alarm alarm-id_target simulator-id_target) action_rest ...)
             (world fact_before ... (sounding alarm-id_target simulator-id_target) fact_after ...))
        (run (action_rest ...)
             (world fact_before ... (silent alarm-id_target simulator-id_target) fact_after ...))
        "toggle: sounding -> silent")
   (--> (run ((command toggle-alarm alarm-id_target simulator-id_target) action_rest ...)
             (world fact_before ... (silent alarm-id_target simulator-id_target) fact_after ...))
        (run (action_rest ...)
             (world fact_before ... (sounding alarm-id_target simulator-id_target) fact_after ...))
        "toggle: silent -> sounding")
   (--> (run ((command toggle-alarm alarm-id_target simulator-id_target) action_rest ...)
             (world fact_before ... (acknowledged alarm-id_target simulator-id_target) fact_after ...))
        (run (action_rest ...)
             (world fact_before ... (acknowledged alarm-id_target simulator-id_target) fact_after ...))
        "toggle: acknowledged stays")
   (--> (run ((command acknowledge alarm-id_target simulator-id_target) action_rest ...)
             (world fact_before ... (sounding alarm-id_target simulator-id_target) fact_after ...))
        (run (action_rest ...)
             (world fact_before ... (acknowledged alarm-id_target simulator-id_target) fact_after ...))
        "acknowledge: sounding -> acknowledged")))

(define rules
  (model_of step (terms-of Toggle status) (car (terms-of Toggle fact))))
