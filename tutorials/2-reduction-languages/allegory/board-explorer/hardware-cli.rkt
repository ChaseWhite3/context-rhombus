#lang racket/base

(require racket/cmdline racket/format racket/port racket/string)

(provide parse_device wifi_device device_label parse_voltage_mv read_mv write_mv)
(provide ssh_program ssh_arguments run_tool parse_receiver)

(struct device (host executable stack) #:transparent)

(define (pi-host value)
  (define host (string-trim value))
  (unless (regexp-match? #px"^(?:[a-zA-Z0-9_][a-zA-Z0-9_.-]*@)?[a-zA-Z0-9][a-zA-Z0-9.:-]*$" host)
    (raise-user-error 'board-explorer "Enter a Pi hostname, IP address or user@host."))
  host)

(define (wifi_device host stack)
  (unless (and (exact-integer? stack) (<= 0 stack 7))
    (raise-user-error 'board-explorer "Choose a stack number from 0 to 7."))
  (device (pi-host host) "16uout" (number->string stack)))

(define (parse-options receiver?)
  (define hardware? #f)
  (define peripherals? #f)
  (define host #f)
  (define executable #f)
  (define stack #f)
  (command-line
   #:program (if receiver? "board-receiver" "board-explorer")
   #:once-any
   [("--hardware") "Use the Sequent output executable" (set! hardware? #t)]
   [("--peripherals") "Receiver only: use live peripherals and simulate the HAT"
    (unless receiver? (raise-user-error 'board-explorer "use --peripherals with receiver.rhm"))
    (set! peripherals? #t)]
   #:once-each
   [("--pi") destination "Pi SSH hostname or user@host (default: local)"
    (set! host (pi-host destination))]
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
  (values (and hardware? (device host (or executable "16uout") (or stack "0")))
          (or hardware? peripherals?)))

(define (parse_device)
  (define-values (hat _) (parse-options #f))
  hat)

(define (parse_receiver) (parse-options #t))

(define (device_label d)
  (format "~a · stack ~a" (or (device-host d) "Local Pi") (device-stack d)))

;; SSH passes its trailing arguments to the remote login shell as one string.
(define (shell-word s)
  (string-append "'" (string-replace s "'" "'\\''") "'"))

(define (ssh_program) (if (eq? (system-type 'os) 'windows) "ssh.exe" "ssh"))
(define (ssh_arguments host words)
  (list "-T" "-o" "BatchMode=yes" "-o" "ConnectTimeout=5" "--" (pi-host host)
        (string-join (map shell-word words) " ")))

(define (invoke d . args)
  (define argv (cons (device-stack d) args))
  (define host (device-host d))
  (define program (if host (ssh_program) (device-executable d)))
  (define arguments
    (if host
        (ssh_arguments host (cons (device-executable d) argv))
        argv))
  (run_tool '16uout program arguments (string-join args " ")))

(define (run_tool who program arguments description)
  (define path (or (find-executable-path program)
                   (raise-user-error who "cannot find ~a on PATH" program)))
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
                         (raise-user-error who "~a timed out" description)))))
       (await proc)
       (define output (string-trim (await stdout)))
       (define diagnostic (string-trim (await stderr)))
       (unless (zero? (subprocess-status proc))
         (raise-user-error who "~a exited ~a. ~a" description
                           (subprocess-status proc) (if (string=? diagnostic "") output diagnostic)))
       output))
   (lambda () (custodian-shutdown-all owner))))

(define (parse_voltage_mv text)
  (define digits (string-trim text))
  (and (regexp-match? #px"^(?:[0-9]+(?:[.][0-9]{0,3})?|[.][0-9]{1,3})$" digits)
       (let ([volts (string->number (string-append "#e" digits))])
         (and volts (<= 0 volts 10) (* 1000 volts)))))

(define (read_mv d ch)
  (define output (invoke d "uoutrd" (number->string ch)))
  (define mv (parse_voltage_mv output))
  (unless mv
    (raise-user-error '16uout "unexpected readback on output ~a: ~s" ch output))
  mv)

(define (write_mv d ch mv)
  (invoke d "uoutwr" (number->string ch)
          (format "~a.~a" (quotient mv 1000) (~r (remainder mv 1000) #:min-width 3 #:pad-string "0")))
  (void))

(module+ test
  (require rackunit)
  (for ([input '("0" " .001 " "2.500" "9.999" "10." "10.000")]
        [expected '(0 1 2500 9999 10000 10000)])
    (check-equal? (parse_voltage_mv input) expected))
  (for ([input '("" "." "-1" "10.001" "0.1234" "1/2" "1e0" "NaN" "2 V")])
    (check-false (parse_voltage_mv input)))
  (check-equal? (device_label (wifi_device " pi@192.168.1.5 " 2)) "pi@192.168.1.5 · stack 2")
  (check-exn exn:fail:user? (lambda () (wifi_device "-p 22" 0))))
