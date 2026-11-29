#lang racket

(require rackunit redex/reduction-semantics
         (prefix-in ccg: "../ccg/redex-ccg.rkt")
         (prefix-in rel: "../allegory/redex-allegory.rkt")
         (prefix-in bridge: "ccg-allegory-model.rkt")
         (prefix-in demo: "ccg-allegory-demo.rhm"))

(module+ test
  (define input (list ccg:follow ccg:R ccg:S))
  (define partial `(("follow R" (Rel / Rel) (after ,rel:R)) ,ccg:S))
  (define complete `(("follow R S" Rel ,rel:example)))

  (check-equal? demo:example input)
  (check-equal? (apply-reduction-relation ccg:step input) (list partial))
  (check-equal? (apply-reduction-relation ccg:step partial) (list complete))
  (check-equal? demo:meaning demo:direct)
  (check-equal? demo:meaning rel:example)
  (check-equal? (apply-reduction-relation bridge:step `(ccg ,complete))
                `((allegory ,rel:example)))
  (check-equal? (bridge:normal_forms input) '((allegory (rel (a d) (a e)))))
  (check-equal? (bridge:normal_forms demo:reversed) '((allegory (rel))))

  ;; CCG waits for the inner relation, then resumes and builds a command.
  (define waiting `(ccg (,ccg:report ,(first complete))))
  (define ready '(ccg (("report" (S / Rel) report)
                       ("follow R S" Rel (rel (a d) (a e))))))
  (define finished '(ccg (("report follow R S" S
                          (command report (rel (a d) (a e)))))))
  (check-equal? demo:command_example (cons ccg:report input))
  (check-equal? (apply-reduction-relation ccg:step (second waiting)) '())
  (check-equal? (bridge:embedded_normal_forms demo:command_example)
                (list finished))
  (check-equal? (apply-reduction-relation bridge:embedded-step ready)
                (list finished))
  (define pending-meaning (first (apply-reduction-relation rel:step rel:example)))
  (define pending-phrase `("pending" Rel ,pending-meaning))
  ;; The older sequential relation cannot process join inside a CCG phrase.
  (check-equal? (apply-reduction-relation bridge:step `(ccg (,pending-phrase))) '())
  ;; Embedded CCG still advances an independent pair beside the pending phrase.
  (check-not-false
   (member `(ccg (,pending-phrase ,@partial))
           (apply-reduction-relation bridge:embedded-step
             `(ccg (,pending-phrase ,@input)))))
  (check-equal? (bridge:embedded_normal_forms ccg:example)
                `((ccg (("silence the alarm on the simulator" S
                         (command stop-alarm alarm-1 simulator-1))))))

  ;; Every relation step changes only the selected phrase's meaning.
  (let loop ([state waiting])
    (unless (equal? state ready)
      (define next (apply-reduction-relation/tag-with-names bridge:embedded-step state))
      (check-equal? (length next) 1)
      (match-define (list (list label successor)) next)
      (check-regexp-match #rx"^relation inside phrase:" label)
      (check-equal? (first (second successor)) ccg:report)
      (check-equal? (take (second (second successor)) 2) '("follow R S" Rel))
      (loop successor)))

  ;; A matching category alone does not make an unsupported meaning callable.
  (check-equal? (apply-reduction-relation ccg:step
                 `(("bad" (Rel / Rel) alarm-1) ,ccg:R)) '())
  (for ([bad (list (list ccg:follow ccg:R)
                   (list ccg:follow ccg:alarm ccg:R)
                   ccg:example
                   '(("bad" Rel alarm-1)))])
    (check-exn #rx"expected one complete Rel phrase"
               (lambda () (bridge:extract_relation bad)))))
