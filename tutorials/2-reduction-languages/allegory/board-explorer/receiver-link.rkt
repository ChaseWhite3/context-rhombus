#lang racket/base
(require racket/string "hardware-cli.rkt")
(provide open_link exchange close_link)

(struct link (owner input output lock diagnostic))

(define (open_link host script hardware? stack peripherals?)
  (when (or (string=? (string-trim script) "") (string-prefix? script "-"))
    (raise-user-error 'receiver "Enter the receiver module’s path on the Pi."))
  (define args (ssh_arguments host (append (list "racket" script)
                                           (cond [hardware? (list "--hardware" "--stack" (number->string stack))]
                                                 [peripherals? (list "--peripherals")]
                                                 [else null]))))
  (define ssh (or (find-executable-path (ssh_program)) (raise-user-error 'receiver "Cannot find SSH.")))
  (define owner (make-custodian))
  (with-handlers ([exn? (lambda (e) (custodian-shutdown-all owner) (raise e))])
    (parameterize ([current-custodian owner] [current-subprocess-custodian-mode 'kill])
      (define-values (_proc in out err) (apply subprocess #f #f #f ssh args))
      (define diagnostic (box "SSH session ended."))
      (thread (lambda ()
                (for ([line (in-lines err)])
                  (unless (string=? line "") (set-box! diagnostic line)))))
      (link owner in out (make-semaphore 1) diagnostic))))

(define (close_link l) (custodian-shutdown-all (link-owner l)))

;; Closing an unanswered request also closes its stream, so a late reply can
;; never be consumed as the acknowledgement for a later write.
(define (exchange l line timeout)
  (call-with-semaphore
   (link-lock l)
   (lambda ()
     (when (custodian-shut-down? (link-owner l)) (raise-user-error 'receiver "Reconnect to the Pi."))
     (define reply (make-channel))
     (parameterize ([current-custodian (link-owner l)])
       (thread (lambda ()
                 (channel-put reply
                              (with-handlers ([exn:fail? values])
                                (displayln line (link-output l))
                                (flush-output (link-output l))
                                (read-line (link-input l) 'any))))))
     (define answer (sync/timeout timeout reply))
     (cond [(string? answer) answer]
           [else
            (close_link l)
            (raise-user-error 'receiver "~a" (cond [(exn? answer) (exn-message answer)]
                                                  [answer (unbox (link-diagnostic l))]
                                                  [else "Timed out waiting for the Pi."]))]))))
