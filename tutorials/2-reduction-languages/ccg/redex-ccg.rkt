#lang racket

(require redex/reduction-semantics
         (prefix-in rel: "../allegory/redex-allegory.rkt"))
(provide CCG step silence alarm location example wrong-kind wrong-marker
         follow R S report)

;; A small model of Closer's forward application: X/Y followed by Y gives X.
;; We start with already classified phrases, not raw English words.
;; Here (X / Y) is a category pattern, not Racket division.
;; stop-alarm names Closer's stop_alarm; underscores name Redex pattern captures.
;; Reuse the finite-relation grammar; CCG adds categories and phrase meanings.
(define-extended-language CCG rel:Relations
  [kind Alarm DeviceSimulator]
  [marker on at]
  [category S Rel (NP kind) (PP marker kind) (category / category)]
  [value alarm-1 simulator-1]
  [relation-expression r (compose relation-expression relation-expression)]
  [meaning value (command stop-alarm value ...) report (command report r)
           silence-related (command stop-related r)
           follow (after relation-expression) relation-expression]
  [phrase (string category meaning)]
  [sentence (phrase ...)])

;; Apply these small meaning-builders. `after` stores follow's first argument.
;; This models their application without introducing a general lambda evaluator.
(define-metafunction CCG
  apply-meaning : meaning meaning -> meaning or #f
  [(apply-meaning (command stop-alarm value_arg ...) value_next)
   (command stop-alarm value_arg ... value_next)]
  [(apply-meaning follow relation-expression_arg)
   (after relation-expression_arg)]
  [(apply-meaning (after relation-expression_left) relation-expression_right)
   (compose relation-expression_left relation-expression_right)]
  ;; The report command needs a computed relation, so it waits through compose.
  [(apply-meaning report r_arg) (command report r_arg)]
  [(apply-meaning silence-related r_arg) (command stop-related r_arg)]
  [(apply-meaning meaning_fun meaning_arg) #f])

;; Categories must match, and the meaning must accept the argument.
;; No relation composition is evaluated by this rule.
(define step
  (reduction-relation
   CCG #:domain sentence
   (--> (phrase_before ...
         (string_left (category_out / category_in) meaning_fun)
         (string_right category_in meaning_arg)
         phrase_after ...)
        (phrase_before ...
         (,(string-append (term string_left) " " (term string_right))
          category_out
          meaning_result)
         phrase_after ...)
        (where meaning_result (apply-meaning meaning_fun meaning_arg))
        "forward application: X/Y + Y -> X")))

(define silence
  (term ("silence" ((S / (PP on DeviceSimulator)) / (NP Alarm))
                   (command stop-alarm))))
(define alarm (term ("the alarm" (NP Alarm) alarm-1)))
(define location (term ("on the simulator" (PP on DeviceSimulator) simulator-1)))
(define example (term (,silence ,alarm ,location)))

;; The same CCG rule can construct a relation expression as its meaning.
(define follow (term ("follow" ((Rel / Rel) / Rel) follow)))
(define R (term ("R" Rel ,rel:R)))
(define S (term ("S" Rel ,rel:S)))
(define report (term ("report" (S / Rel) report)))

;; These get stuck: a category slot must match both kind and marker.
(define wrong-kind
  (term (,silence ("the simulator" (NP DeviceSimulator) simulator-1) ,location)))
(define wrong-marker
  (term (,silence ,alarm ("at the simulator" (PP at DeviceSimulator) simulator-1))))

;; Click Run in DrRacket. The resulting command is data, not an executed action.
;; To try another example in Interactions:
;;   (require redex/gui)
;;   (stepper step wrong-kind)
(module+ main
  (require redex/gui)
  (stepper step example))

(module+ test
  (require rackunit)
  (define partial
    (term ("silence the alarm" (S / (PP on DeviceSimulator))
                              (command stop-alarm alarm-1))))
  (define finished
    (term (("silence the alarm on the simulator" S
            (command stop-alarm alarm-1 simulator-1)))))
  (test--> step example (term (,partial ,location)))
  (test-->> step example finished)
  (test-->> step wrong-marker
           (term (,partial ("at the simulator" (PP at DeviceSimulator) simulator-1))))
  (check-equal? (apply-reduction-relation step wrong-kind) '())
  (check-equal? (apply-reduction-relation step (term (,alarm ,silence ,location))) '())
  (check-equal? (apply-reduction-relation step finished) '())
  (test-results))
