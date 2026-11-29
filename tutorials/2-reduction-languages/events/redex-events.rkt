#lang racket

(require redex/reduction-semantics
         (prefix-in rel: "../allegory/redex-allegory.rkt")
         (prefix-in world: "../world/redex-world.rkt"))
(provide Events step start normal_forms show_steps
         event descriptions objects_from silence_each on_simulator
         alarm_1 alarm_2 simulator_1 simulator_2 initial_world)

;; A description records roles; it does not execute an operation. The sentence
;; later constructs its own event, with an explicit collection in the Acc role.
(define-extended-language Events world:World
  [event-id event-1 event-2]
  [value .... alarm-2 simulator-2]
  [verb silence inspect sound]
  [role Acc Subj]
  [description (event verb (role alarm-id) (on simulator-id))]
  [ds (descriptions (event-id description) ...)]
  [os (objects alarm-id ...)]
  [ev (event silence (Acc os) (on simulator-id))]
  [query (objects-for simulator-id (role-path ds))
         (objects-for simulator-id expression)]
  [meaning .... silence-each (await-on os) os ev query]
  [configuration .... (interpret each ev w)]
  ;; P chooses one object phrase. The algebra's E chooses a position *inside*
  ;; its relation expression. Neither context changes that phrase's role.
  [P (parse (phrase ... (string (NP Alarm) (objects-for simulator-id hole)) phrase ...) w)])

(define-metafunction Events
  apply-event-meaning : meaning meaning -> meaning or #f
  [(apply-event-meaning silence-each os) (await-on os)]
  [(apply-event-meaning (await-on os) simulator-id)
   (event silence (Acc os) (on simulator-id))]
  [(apply-event-meaning meaning_fun meaning_arg) #f])

;; Acc goes event -> alarm. Converse reverses it. The middle relation is
;; identity restricted to silence events: it filters without moving endpoints.
(define (role-path records)
  (define acc
    (for/list ([record (in-list (cdr records))]
               #:when (eq? (first (third (second record))) 'Acc))
      (list (first record) (second (third (second record))))))
  (define silence
    (for/list ([record (in-list (cdr records))]
               #:when (eq? (second (second record)) 'silence))
      (list (first record) (first record))))
  (define on
    (for/list ([record (in-list (cdr records))])
      (list (first record) (second (fourth (second record))))))
  `(compose (compose (converse (rel ,@acc)) (rel ,@silence)) (rel ,@on)))

(define (objects-at relation simulator)
  (remove-duplicates
   (for/list ([pair (in-list (cdr relation))] #:when (eq? (second pair) simulator))
     (first pair))))

(define structural-step
  (reduction-relation
   Events #:domain configuration
   (--> (parse (phrase_before ...
                (string_text (NP Alarm) (objects-for simulator-id (role-path ds)))
                phrase_after ...) w)
        (parse (phrase_before ...
                (string_text (NP Alarm) (objects-for simulator-id expression))
                phrase_after ...) w)
        (where expression ,(role-path (term ds)))
        "roles: expose Acc, the silence filter, and on")
   (--> (parse (phrase_before ...
                (string_text (NP Alarm) (objects-for simulator-id r))
                phrase_after ...) w)
        (parse (phrase_before ... (string_text (NP Alarm) (objects alarm-id ...))
                phrase_after ...) w)
        (where (alarm-id ...) ,(objects-at (term r) (term simulator-id)))
        "object: select alarms at this simulator")
   ;; Only computed objects can fill the verb's Acc argument. This is ordinary
   ;; forward CCG application; converse above is a separate relational rule.
   (--> (parse (phrase_before ...
                (string_left (category_out / category_in) meaning_fun)
                (string_right category_in meaning_arg)
                phrase_after ...) w)
        (parse (phrase_before ...
                (,(string-append (term string_left) " " (term string_right))
                 category_out meaning_result)
                phrase_after ...) w)
        (where meaning_result (apply-event-meaning meaning_fun meaning_arg))
        "CCG: forward application")
   (--> (parse ((string_text S ev)) w)
        (interpret each ev w)
        "event: retain Acc and on before making commands")
   (--> (interpret each (event silence (Acc (objects alarm-id ...)) (on simulator-id)) w)
        (run ((command stop-alarm alarm-id simulator-id) ...) w)
        "objects: each means one command per member")
   ;; Reuse the previous lesson's execution semantics, including missing targets.
   (--> (run (action ...) w)
        configuration_next
        (where (any_before ... (string_rule configuration_next) any_after ...)
               ,(apply-reduction-relation/tag-with-names world:step (term (run (action ...) w))))
        "world: execute")))

;; The lifted rules retain their names, so converse and composition are also
;; available in the stepper's "Reduce until" menu.
(define relational-rules
  (extend-reduction-relation rel:step Events #:domain any))
(define step
  (union-reduction-relations structural-step (context-closure relational-rules Events P)))

;; Racket lists cross the Rhombus boundary. These helpers validate the finite
;; vocabulary so an invalid authored description fails at its construction.
(define alarm_1 'alarm-1)
(define alarm_2 'alarm-2)
(define simulator_1 'simulator-1)
(define simulator_2 'simulator-2)

(define (event verb-name role-name target simulator)
  (define result `(event ,(string->symbol verb-name)
                        (,(string->symbol role-name) ,target) (on ,simulator)))
  (unless (redex-match? Events description result)
    (raise-argument-error 'event "silence/inspect/sound with Acc/Subj, an alarm, and a simulator" result))
  result)

(define (descriptions . events)
  (unless (and (<= (length events) 2)
               (andmap (lambda (v) (redex-match? Events description v)) events))
    (raise-argument-error 'descriptions "at most two event descriptions in this finite lesson" events))
  `(descriptions ,@(map list (take '(event-1 event-2) (length events)) events)))

(define (check-descriptions who records)
  (unless (redex-match? Events ds records)
    (raise-argument-error who "event descriptions" records))
  (define ids (map first (cdr records)))
  (unless (= (length ids) (length (remove-duplicates ids)))
    (raise-arguments-error who "each description needs a distinct event identity" "descriptions" records)))

(define (objects_from records simulator)
  (check-descriptions 'objects_from records)
  (unless (redex-match? Events simulator-id simulator)
    (raise-argument-error 'objects_from "simulator-1 or simulator-2" simulator))
  `("the described silence objects" (NP Alarm) (objects-for ,simulator (role-path ,records))))

(define silence_each
  '("silence each" ((S / (PP on DeviceSimulator)) / (NP Alarm)) silence-each))
(define on_simulator '("on simulator-1" (PP on DeviceSimulator) simulator-1))
(define initial_world
  '(world (sounding alarm-1 simulator-1) (sounding alarm-2 simulator-1)))

(define (start sentence world)
  (unless (redex-match? Events sentence sentence)
    (raise-argument-error 'start "event lesson's CCG sentence" sentence))
  (world:start '() world) ; checks the world and uniqueness of alarm/simulator pairs
  (for ([phrase (in-list sentence)])
    (match (third phrase)
      [`(objects-for ,_ (role-path ,records)) (check-descriptions 'start records)]
      [_ (void)]))
  `(parse ,sentence ,world))
(define (normal_forms sentence world)
  (apply-reduction-relation* step (start sentence world)))
(define (show_steps sentence world)
  ((dynamic-require 'redex/gui 'stepper) step (start sentence world)))
