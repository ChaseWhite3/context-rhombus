#lang racket/base

(require racket/cmdline racket/format racket/port racket/string)

(provide parse_device device_label read_mv write_mv)

(struct device (host executable stack) #:transparent)

(define (parse_device)
  (define hardware? #f)
  (define host #f)
  (define executable #f)
  (define stack #f)
  (command-line
   #:program "board-explorer"
   #:once-each
   [("--hardware") "Use the Sequent output executable" (set! hardware? #t)]
   [("--pi") destination "Pi SSH hostname or user@host (default: local)"
    (unless (regexp-match? #px"^(?:[a-zA-Z0-9_][a-zA-Z0-9_.-]*@)?[a-zA-Z0-9][a-zA-Z0-9.:-]*$" destination)
      (raise-user-error 'board-explorer "expected a Pi hostname or user@host"))
    (set! host destination)]
   [("--executable") path "Pi executable path (default: 16uout)"
    (when (or (string=? path "") (string-prefix? path "-"))
      (raise-user-error 'board-explorer "expected an executable name or path"))
    (set! executable path)]
   [("--stack") id "HAT stack ID, 0 through 7 (default: 0)"
    (unless (regexp-match? #px"^[0-7]$" id)
      (raise-user-error 'board-explorer "expected a stack number from 0 to 7"))
    (set! stack id)])
  (when (and (not hardware?) (or host executable stack))
    (raise-user-error 'board-explorer "use --hardware with Pi connection options"))
  (and hardware? (device host (or executable "16uout") (or stack "0"))))

(define (device_label d)
  (format "~a · stack ~a" (or (device-host d) "Local Pi") (device-stack d)))

;; SSH passes its trailing arguments to the remote login shell as one string.
(define (shell-word s)
  (string-append "'" (string-replace s "'" "'\\''") "'"))

(define (invoke d . args)
  (define argv (cons (device-stack d) args))
  (define host (device-host d))
  (define program (if host "ssh" (device-executable d)))
  (define path (or (find-executable-path program)
                   (raise-user-error '16uout "cannot find executable ~a" program)))
  (define arguments
    (if host
        (list "-T" "-o" "BatchMode=yes" "-o" "ConnectTimeout=5" "--" host
              (string-join (map shell-word (cons (device-executable d) argv)) " "))
        argv))
  (define owner (make-custodian))
  (dynamic-wind
   void
   (lambda ()
     (parameterize ([current-custodian owner] [current-subprocess-custodian-mode 'kill])
       (define-values (proc out in err) (apply subprocess #f #f #f path arguments))
       (close-output-port in)
       (define (drain port)
         (define reply (make-channel))
         (thread (lambda () (channel-put reply (port->string port))))
         reply)
       (define stdout (drain out))
       (define stderr (drain err))
       (define deadline (alarm-evt (+ (current-inexact-monotonic-milliseconds) 10000) #t))
       (define (await evt)
         (sync evt (handle-evt deadline (lambda (_)
                         (raise-user-error '16uout "~a timed out" (string-join args " "))))))
       (await proc)
       (define output (string-trim (await stdout)))
       (define diagnostic (string-trim (await stderr)))
       (unless (zero? (subprocess-status proc))
         (raise-user-error '16uout "~a exited ~a. ~a" (string-join args " ")
                           (subprocess-status proc) (if (string=? diagnostic "") output diagnostic)))
       output))
   (lambda () (custodian-shutdown-all owner))))

(define (read_mv d ch)
  (define output (invoke d "uoutrd" (number->string ch)))
  (define v (and (regexp-match? #px"^[0-9]+(?:[.][0-9]{1,3})?$" output)
                 (string->number (string-append "#e" output))))
  (unless (and v (<= 0 v 10))
    (raise-user-error '16uout "unexpected readback on output ~a: ~s" ch output))
  (* 1000 v))

(define (write_mv d ch mv)
  (invoke d "uoutwr" (number->string ch)
          (format "~a.~a" (quotient mv 1000) (~r (remainder mv 1000) #:min-width 3 #:pad-string "0")))
  (void))
