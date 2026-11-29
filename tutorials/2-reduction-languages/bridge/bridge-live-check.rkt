#lang racket
;; Read-only integration against an explicitly selected Closer checkout.
;; No package relinking, compiler build, Mojo launch, or private inputs.
(require json racket/system "bridge-model.rkt")

(define (projection result)
  (for/hasheq ([key '(result searched holding world)] #:when (hash-has-key? result key))
    (values key
            (if (eq? key 'world)
                (let ([w (hash-ref result key)])
                  (hasheq 'states (hash-ref w 'states)
                          'given (list->set (hash-ref w 'given))
                          'derived (list->set (hash-ref w 'derived))))
                (hash-ref result key)))))

(module+ main
  (define python (or (find-executable-path "python3") "python3"))
  (define root
    (command-line
     #:once-each [("--python") path "Python executable for the Closer exporter" (set! python path)]
     #:args (closer-root) (path->complete-path closer-root)))
  (define exporter (build-path root "mojo" "exports" "event_bridge.py"))
  (define fixture-path (build-path root "mojo" "language" "fixtures" "event-bridge" "cases.json"))
  (define fixture (call-with-input-file fixture-path read-json))
  (define output (open-output-string))
  (define env (environment-variables-copy (current-environment-variables)))
  (environment-variables-set! env #"PYTHONDONTWRITEBYTECODE" #"1")
  (unless (parameterize ([current-output-port output] [current-environment-variables env])
            (system* python exporter))
    (error 'bridge-live "Closer exporter failed"))
  (define records (call-with-input-string (get-output-string output) read-json))
  (unless (equal? records (read_records))
    (error 'bridge-live "live records differ from the pinned tutorial snapshot; review the contract before refreshing records.json"))
  (define cases (hash-ref fixture 'cases))
  (unless (equal? (map (lambda (r) (hash-ref r 'case)) records)
                  (map (lambda (c) (hash-ref c 'name)) cases))
    (error 'bridge-live "fixture/record coverage differs"))
  ;; Reuse our independent specification, not Closer's production evaluator.
  (define model-check
    (dynamic-require (build-path root "models" "refinement_model.rkt") 'check-case))
  (define pair-count 0)
  (define refinement-count 0)
  (for ([record records] [case-data cases])
    (define report (compare-record record))
    (set! pair-count (+ pair-count (length (hash-ref report 'pairs))))
    (define refinements (hash-ref record 'refinement))
    (define expanded (hash-ref record 'expanded))
    (for ([direction '(forward reverse)])
      (define forward? (eq? direction 'forward))
      (define input
        (hasheq 'name (hash-ref record 'case)
                'kinds (hash-ref case-data 'kinds)
                'things (hash-ref (hash-ref refinements 'domain) 'things)
                'signatures (hash-ref case-data 'signatures)
                'child (hash-ref expanded (if forward? 'SilenceTarget 'AnyEventTarget))
                'parent (hash-ref expanded (if forward? 'AnyEventTarget 'SilenceTarget))
                'bound (hash-ref refinements 'bound)))
      (unless (equal? (projection (model-check input)) (projection (hash-ref refinements direction)))
        (error 'bridge-live "Redex/Closer refinement mismatch: ~a, ~a" (hash-ref record 'case) direction))
      (set! refinement-count (add1 refinement-count)))
    (printf "ok: ~a (~a)\n" (hash-ref report 'case) (hash-ref report 'status)))
  (printf "~a concrete pairs and ~a refinement results agree with Redex.\n" pair-count refinement-count))
