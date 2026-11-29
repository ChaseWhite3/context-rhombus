#lang racket

;; The Redex side of the MLIR lesson. The world and event models stay the
;; source of meaning: this module only reads them. It asks the World language
;; which statuses exist, and it runs a sentence with the models' own rules to
;; find the commands the sentence makes and the world they leave.
(require racket/treelist
         redex/reduction-semantics
         (prefix-in world: "../world/redex-world.rkt")
         (prefix-in events: "../events/redex-events.rkt")
         "derive.rkt")
(provide rules statuses status_number operations run_world run_events)

;; What the World model's rules say: its statuses, in the language's own
;; enumeration order, and each command with the meaning recovered from the
;; rules as they stand (derive.rkt). Nothing here spells a status or a command.
(define rules
  (model_of world:step (terms-of world:World status) (car (terms-of world:World fact))))
(define statuses (hash-ref rules "statuses"))
(define operations (hash-ref rules "operations"))

;; A status's position in that order, or #f for a word that is no status.
(define (status_number name)
  (index-of (treelist->list statuses) name))

(define (text value) (string->immutable-string (format "~a" value)))

;; The model's own trace from a start state, one successor at a time.
(define (trace step state)
  (let loop ([state state] [fuel 500])
    (when (zero? fuel) (error 'redex-mlir "the trace did not terminate"))
    (match (apply-reduction-relation step state)
      ['() (list state)]
      [(list next) (cons state (loop next (sub1 fuel)))]
      [_ (error 'redex-mlir "expected one successor at each step")])))

(define (facts world)
  (for/treelist ([fact (in-list (cdr world))])
    (treelist (text (second fact)) (text (third fact)) (text (first fact)))))

;; What a run says, for the Rhombus side:
;;   commands  [alarm, simulator] for each stop-alarm the sentence makes, in order
;;   before    [alarm, simulator, status] for each fact of the starting world
;;   outcome   "done" or "failed"
;;   after     the facts of the final world (as far as execution got)
;;   missing   [alarm, simulator] of the target a failed run could not find
(define (said states world)
  (define commands
    (for/first ([state (in-list states)]
                #:when (match state
                         [`(run ((command stop-alarm ,_ ,_) ...) ,_) #t]
                         [_ #f]))
      (for/treelist ([action (in-list (second state))])
        (treelist (text (third action)) (text (fourth action))))))
  (define-values (outcome after missing)
    (match (last states)
      [`(done ,w) (values "done" w #f)]
      [`(failed (missing-target ,alarm ,simulator) ,w)
       (values "failed" w (treelist (text alarm) (text simulator)))]
      [other (error 'redex-mlir "the sentence did not run to an end: ~s" other)]))
  (hash "commands" (or commands (treelist))
        "before" (facts world)
        "outcome" outcome
        "after" (facts after)
        "missing" missing))

(define (run_world sentence world)
  (said (trace world:step (world:start sentence world)) world))
(define (run_events sentence world)
  (said (trace events:step (events:start sentence world)) world))
