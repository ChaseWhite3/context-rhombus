#lang racket/base

;; Turns a piece of a schematic over left to right and keeps its words
;; readable: the drawing is mirrored, then each word is put back the right
;; way round at the place its mirror image fell.
;;
;;   racket flip-schematic.rkt words.html dpi x y picture.png
;;
;; `words.html` is what `pdftotext -bbox` writes for the page: one box for
;; each word, in points. `picture.png` is the piece of that page, rendered at
;; `dpi`, whose top left corner is at pixel (x, y) of the page. It is
;; replaced by the flipped picture.

(require racket/class racket/draw racket/file racket/math racket/vector)

(define-values (words-path dpi left top picture-path)
  (let ([args (current-command-line-arguments)])
    (unless (= (vector-length args) 5)
      (error 'flip-schematic "expected: words.html dpi x y picture.png"))
    (values (vector-ref args 0)
            (string->number (vector-ref args 1))
            (string->number (vector-ref args 2))
            (string->number (vector-ref args 3))
            (vector-ref args 4))))

(define source (read-bitmap picture-path))
(define width (send source get-width))
(define height (send source get-height))

;; Each word's box in the picture's pixels, a little larger than the word:
;; (list x y w h).
(define boxes
  (for/list ([found (regexp-match*
                     #rx"xMin=\"([0-9.]+)\" yMin=\"([0-9.]+)\" xMax=\"([0-9.]+)\" yMax=\"([0-9.]+)\""
                     (file->string words-path)
                     #:match-select cdr)])
    (define-values (x0 y0 x1 y1)
      (apply values (map (lambda (s) (* (string->number s) (/ dpi 72.0))) found)))
    (define margin 2)
    (list (exact-floor (- x0 left margin)) (exact-floor (- y0 top margin))
          (exact-ceiling (+ (- x1 x0) (* 2 margin))) (exact-ceiling (+ (- y1 y0) (* 2 margin))))))

(define flipped (make-bitmap width height #f))
(define dc (new bitmap-dc% [bitmap flipped]))
(send dc set-smoothing 'unsmoothed)
(send dc set-scale -1 1)
(void (send dc draw-bitmap source (- width) 0))
(send dc set-scale 1 1)
(for ([box boxes])
  (define-values (x y w h) (apply values box))
  ;; Only words that lie wholly inside the picture.
  (when (and (>= x 0) (>= y 0) (<= (+ x w) width) (<= (+ y h) height))
    (send dc draw-bitmap-section source (- width x w) y x y w h)))
(send dc set-bitmap #f)
(void (send flipped save-file picture-path 'png))
