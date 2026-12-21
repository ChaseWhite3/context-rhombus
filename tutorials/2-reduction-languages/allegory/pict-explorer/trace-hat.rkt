#lang racket/base
;; Writes hat-traces.rhm: where each of the HAT's sixteen output channels
;; runs on the schematic of its pair, from the PWM signal to the terminal.
;;
;;   racket trace-hat.rkt folder > hat-traces.rhm
;;
;; `folder` holds the eight pictures as fetch-hat.sh cuts them from the
;; schematic, before the first four are turned over: raw-1.png, raw-3.png
;; ... raw-15.png. The places written for outputs 1 to 8 are those on the
;; pictures turned over.
(require racket/list racket/format "trace-schematic.rkt")

(define folder (vector-ref (current-command-line-arguments) 0))

;; Each signal comes in at the left, the first of a pair above the second,
;; and both leave by the connector at the right.
(define (channel n)
  (define first? (odd? n))
  (trace (build-path folder (format "raw-~a.png" (if first? n (sub1 n))))
         0.06 (if first? 0.33 0.77) 0.96 0.34
         #:mirror? (<= n 8)))

(define (number v) (~r v #:precision 4))
(define (listed items) (string-append "[" (apply string-append (add-between items ", ")) "]"))

(printf "#lang rhombus\n\n")
(printf "// Written by trace-hat.rkt from the maker's schematic. For each output\n")
(printf "// channel: the nets its signal passes through, each a list of segments\n")
(printf "// [x0, y0, x1, y1], and the middle of each component between two nets,\n")
(printf "// as fractions of the picture of its pair. The nets are PWMn, the node\n")
(printf "// between the two filter stages, PWMFn and 10V_OUTn; the components are\n")
(printf "// the two filter resistors and the amplifier.\n\n")
(printf "export: traces\n\n")
(printf "def traces :: Map:\n  {")
(for ([n (in-range 1 17)])
  (define found (channel n))
  (unless (and (= 4 (length (car found))) (= 3 (length (cadr found))))
    (error 'trace-hat "output ~a: expected four nets and three components, found ~a and ~a"
           n (length (car found)) (length (cadr found))))
  (printf "~a~a: [~a, ~a]"
          (if (= n 1) "" ",\n   ")
          n
          (listed (for/list ([net (in-list (car found))])
                    (listed (for/list ([s (in-list net)]) (listed (map number s))))))
          (listed (for/list ([p (in-list (cadr found))]) (listed (map number p))))))
(printf "}\n")
