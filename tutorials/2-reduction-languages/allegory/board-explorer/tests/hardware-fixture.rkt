#lang racket/base

(require racket/file "../hardware-cli.rkt")
(provide with_cli_fixture)

;; Exercise the executable boundary with independent register files, including
;; a driver path containing shell metacharacters and a failing second write.
(define (with_cli_fixture remote? scenario)
  (define dir (make-temporary-file "board-cli-~a" 'directory))
  (define (file name) (build-path dir name))
  (define (script name body)
    (display-to-file body (file name))
    (file-or-directory-permissions (file name) #o755))
  (define name "16uout board's CLI")
  (dynamic-wind
   void
   (lambda ()
     (script name #<<SH
#!/bin/sh
set -eu
cd "${0%/*}"
printf '%s\n' "$*" >> calls
[ "$1" = 3 ]
case "$2" in
  uoutrd) cat "out-$3" ;;
  uoutwr) [ ! -f "fail-$3" ] || exit 17
          printf '%s\n' "$4" > "out-$3" ;;
  *) exit 99 ;;
esac
SH
             )
     (copy-file (file name) (file "16uout"))
     (script "ssh" #<<SH
#!/bin/sh
set -eu
[ "$1" = -T ] && [ "$2" = -o ] && [ "$3" = BatchMode=yes ] &&
[ "$4" = -o ] && [ "$5" = ConnectTimeout=5 ] && [ "$6" = -- ] &&
[ "$7" = pi@test-pi ] && [ "$#" = 8 ] || exit 99
exec /bin/sh -c "$8"
SH
             )
     (define (setting ch volts)
       (display-to-file volts (file (format "out-~a" ch)) #:exists 'replace))
     (for ([ch (in-range 1 17)]) (setting ch "0.000"))
     (parameterize ([current-environment-variables (environment-variables-copy (current-environment-variables))]
                    [current-command-line-arguments
                     (list->vector
                      (append (list "--hardware" "--stack" "3" "--executable" (path->string (file name)))
                              (if remote? '("--pi" "pi@test-pi") null)))])
       (putenv "PATH" (string-append (path->string dir) ":" (getenv "PATH")))
       (scenario (parse_device) setting
                 (lambda (ch) (display-to-file "" (file (format "fail-~a" ch))))
                 (lambda () (length (file->lines (file "calls")))))))
   (lambda () (delete-directory/files dir))))
