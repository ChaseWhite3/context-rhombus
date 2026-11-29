#lang racket
;; A tour of racket-langserver features. Delete this file when you're done.
;; Wait a few seconds after opening for the first expansion to finish.

;; INLAY HINTS: the constructor calls below show field names, e.g. (point x 1 y 2).
;; If you don't see them, turn on "editor.inlayHints.enabled".
(struct point (x y) #:transparent)
(define origin (point 0 0))
(define p (point 3 4))

;; HOVER over `sqrt`, `match`, or `for/sum` -> signature and docs.
;; HOVER over `distance` -> how many places it is used.
;; F12 / Cmd-click on `distance` in `total-distance` -> jumps here.
;; Shift-F12 on `distance` -> all references.
;; F2 on `distance` -> renames every use (try it, then undo).
(define (distance a b)
  (match* (a b)
    [((point x1 y1) (point x2 y2))
     (sqrt (+ (sqr (- x2 x1)) (sqr (- y2 y1))))]))

;; SIGNATURE HELP: type `(distance ` on a blank line and watch the parameter hints.
(define (total-distance pts)
  (for/sum ([a (in-list pts)] [b (in-list (rest pts))])
    (distance a b)))

;; DIAGNOSTICS + QUICK FIX (Cmd-.):
;; `unused` is never used -> underline, quick fix adds a `_` prefix.
(define (greet name unused)
  (string-append "hello, " name))

;; RESYNTAX suggestions (blue squiggles; Cmd-. offers the rewrite):
(define (describe n)
  (if (> n 0)
      (begin (displayln "positive") n)
      (void)))                                    ; -> `when`

(define (largest xs)
  (let ([sorted (sort xs >)])                     ; -> internal `define`
    (first sorted)))

(define (both-empty? a b)
  (and (empty? a) (and (empty? b) #t)))           ; -> flattened `and`

;; FORMATTING: Shift-Alt-F re-indents this mess.
(define (messy x)
(cond [(> x 0)
         'pos]
            [else
  'non-pos]))

;; COMPLETION: inside a `(` type `dis` -> `distance`, `displayln`, ...
;; In `(require ` type `racket/li` -> module-path completion.

(total-distance (list origin p (point 6 8)))
(greet "you" 0)
(describe 1)
(largest '(3 1 2))
(both-empty? '() '())
(messy 1)
