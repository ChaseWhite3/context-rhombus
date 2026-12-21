#lang racket/base
;; Finds the nets of a signal's path on a picture of a schematic, so that
;; the explorer can light the wires themselves.
;;
;;   racket trace-schematic.rkt picture.png from-x from-y to-x to-y
;;
;; The picture is a schematic drawn the usual way: wires green, along the
;; rows and columns, with components and junction dots red. `from` and `to`
;; are two points of it, as fractions of its width and height: a point of
;; the wire the signal comes in by, and the connector it leaves by. What is
;; written is one line of data:
;;
;;   ((net ...) (component ...))
;;
;; the nets the signal passes through in order, each a list of segments
;; (x0 y0 x1 y1), and the middle (x y) of each component between two of
;; them, all as fractions of the picture.
;;
;; It reads the picture as a schematic is read. Two wires are joined where
;; an end of one meets an end of the other, or where a junction dot is on
;; both. Wires that only cross are not joined. Two nets are neighbours when
;; one component has an end of each. The path is the shortest way from the
;; net at `from`, from neighbour to neighbour, to a net that ends at the
;; component nearest `to`.
;;
;; `trace` with `#:mirror? #t` gives the places as they are on the picture
;; turned over left to right, which is how flip-schematic.rkt leaves the
;; pictures of the outputs on the left edge of the board.
(require racket/class racket/draw racket/list racket/math)
(provide trace)

;; How big a red thing may be and still be a junction dot, in pixels.
(define dot-size 22)
;; A run of green shorter than this is not a wire: it is the width of one.
(define least-run 8)
;; How near two things are when they touch.
(define reach 4)

(define (trace file from-x from-y to-x to-y #:mirror? [mirror? #f])
  (define bm (read-bitmap file))
  (define w (send bm get-width))
  (define h (send bm get-height))
  (define pixels (make-bytes (* 4 w h)))
  (send bm get-argb-pixels 0 0 w h pixels)
  (define (channel x y k) (bytes-ref pixels (+ k (* 4 (+ x (* y w))))))
  ;; 1 for a wire, 2 for a component, 0 for anything else.
  (define kind (make-bytes (* w h) 0))
  (for* ([y (in-range h)] [x (in-range w)])
    (define r (channel x y 1))
    (define g (channel x y 2))
    (define b (channel x y 3))
    (cond [(and (> g (+ r 40)) (> g (+ b 40))) (bytes-set! kind (+ x (* y w)) 1)]
          [(and (> r (+ g 60)) (> r (+ b 60))) (bytes-set! kind (+ x (* y w)) 2)]))
  (define (kind-at x y) (if (and (<= 0 x (sub1 w)) (<= 0 y (sub1 h))) (bytes-ref kind (+ x (* y w))) 0))

  ;; The red things: each pixel's piece, and each piece's box.
  (define piece (make-vector (* w h) #f))
  (define boxes (make-hash))
  (define count 0)
  (for* ([y (in-range h)] [x (in-range w)])
    (define i (+ x (* y w)))
    (when (and (= 2 (bytes-ref kind i)) (not (vector-ref piece i)))
      (define id count)
      (set! count (add1 count))
      (vector-set! piece i id)
      (let loop ([todo (list i)] [x0 x] [y0 y] [x1 x] [y1 y])
        (cond
          [(null? todo) (hash-set! boxes id (list x0 y0 x1 y1))]
          [else
           (define j (car todo))
           (define jx (remainder j w))
           (define jy (quotient j w))
           (define more
             (for*/list ([dy (in-list '(-1 0 1))] [dx (in-list '(-1 0 1))]
                         #:when (let ([nx (+ jx dx)] [ny (+ jy dy)])
                                  (and (= 2 (kind-at nx ny)) (not (vector-ref piece (+ nx (* ny w)))))))
               (define n (+ (+ jx dx) (* (+ jy dy) w)))
               (vector-set! piece n id)
               n))
           (loop (append more (cdr todo)) (min x0 jx) (min y0 jy) (max x1 jx) (max y1 jy))]))))
  (define (dot? id)
    (define b (hash-ref boxes id))
    (and (<= (- (third b) (first b)) dot-size) (<= (- (fourth b) (second b)) dot-size)))
  ;; The red pieces within reach of a point.
  (define (pieces-near x y)
    (remove-duplicates
     (for*/list ([dy (in-range (- reach) (add1 reach))] [dx (in-range (- reach) (add1 reach))]
                 #:when (= 2 (kind-at (+ x dx) (+ y dy))))
       (vector-ref piece (+ (+ x dx) (* (+ y dy) w))))))

  ;; The wires: the long runs of green along a row or a column, those lying
  ;; side by side being one wire as thick as they are. Each is
  ;; (x0 y0 x1 y1) in pixels, from its left or upper end.
  (define (runs across?)
    (define-values (lines long) (if across? (values h w) (values w h)))
    (define (green? line along) (= 1 (if across? (kind-at along line) (kind-at line along))))
    (define found
      (for*/list ([line (in-range lines)]
                  [run (in-list
                        (let loop ([along 0] [from #f] [got '()])
                          (cond
                            [(= along long) (reverse (if from (cons (cons from (sub1 long)) got) got))]
                            [(green? line along) (loop (add1 along) (or from along) got)]
                            [from (loop (add1 along) #f (cons (cons from (sub1 along)) got))]
                            [else (loop (add1 along) #f got)])))]
                  #:when (>= (- (cdr run) (car run)) least-run))
        (list line (car run) (cdr run))))
    (let loop ([left found] [made '()])
      (cond
        [(null? left) made]
        [else
         (define first-run (car left))
         (define-values (same rest)
           (let gather ([last-line (car first-run)] [todo (cdr left)] [same (list first-run)] [rest '()])
             (cond
               [(null? todo) (values same (reverse rest))]
               [else
                (define r (car todo))
                (cond
                  [(and (<= (- (car r) last-line) 1)
                        (< (abs (- (cadr r) (cadr first-run))) 6)
                        (< (abs (- (caddr r) (caddr first-run))) 6))
                   (gather (car r) (cdr todo) (cons r same) rest)]
                  [else (gather last-line (cdr todo) same (cons r rest))])])))
         (define middle (quotient (+ (apply min (map car same)) (apply max (map car same))) 2))
         (define from (apply min (map cadr same)))
         (define to (apply max (map caddr same)))
         (loop rest (cons (if across? (list from middle to middle) (list middle from middle to)) made))])))
  (define wires (list->vector (append (runs #t) (runs #f))))
  (define n (vector-length wires))
  (define (ends i)
    (define s (vector-ref wires i))
    (list (list (first s) (second s)) (list (third s) (fourth s))))
  (define (near? p q) (and (<= (abs (- (first p) (first q))) reach) (<= (abs (- (second p) (second q))) reach)))

  ;; Wires joined end to end, or by a dot, are one net.
  (define up (build-vector n values))
  (define (root i) (if (= i (vector-ref up i)) i (root (vector-ref up i))))
  (define (join! i j) (vector-set! up (root i) (root j)))
  (for* ([i (in-range n)] [j (in-range (add1 i) n)])
    (when (for*/or ([p (in-list (ends i))] [q (in-list (ends j))]) (near? p q))
      (join! i j)))
  ;; The red pieces at the ends of each wire.
  (define at-ends
    (for/vector ([i (in-range n)])
      (remove-duplicates (append* (for/list ([p (in-list (ends i))]) (pieces-near (first p) (second p)))))))
  (define by-dot (make-hash))
  (for* ([i (in-range n)] [id (in-list (vector-ref at-ends i))] #:when (dot? id))
    (hash-set! by-dot id (cons i (hash-ref by-dot id '()))))
  (for ([(id joined) (in-hash by-dot)])
    (for ([other (in-list (cdr joined))]) (join! other (car joined))))

  ;; The components at the ends of a net, and the nets at a component's ends.
  (define parts-of (make-hash))
  (define nets-of (make-hash))
  (for* ([i (in-range n)] [id (in-list (vector-ref at-ends i))] #:unless (dot? id))
    (define net (root i))
    (hash-set! parts-of net (remove-duplicates (cons id (hash-ref parts-of net '()))))
    (hash-set! nets-of id (remove-duplicates (cons net (hash-ref nets-of id '())))))

  ;; The net of the wire nearest a point of the picture.
  (define (net-at fx fy)
    (define px (* fx w))
    (define py (* fy h))
    (define (far i)
      (define s (vector-ref wires i))
      (define x (max (first s) (min (third s) px)))
      (define y (max (second s) (min (fourth s) py)))
      (+ (sqr (- x px)) (sqr (- y py))))
    (when (zero? n) (error 'trace "no wire in ~a" file))
    (root (argmin far (range n))))
  (define start (net-at from-x from-y))
  (define connector
    (argmin (lambda (id)
              (define b (hash-ref boxes id))
              (+ (sqr (- (/ (+ (first b) (third b)) 2.0) (* to-x w))) (sqr (- (/ (+ (second b) (fourth b)) 2.0) (* to-y h)))))
            (hash-keys nets-of)))
  (define (goal? net) (and (memv connector (hash-ref parts-of net '())) #t))
  (define (wires-of net) (for/list ([i (in-range n)] #:when (= net (root i))) (vector-ref wires i)))
  (when (getenv "TRACE_DEBUG")
    (eprintf "~a by ~a, ~a wires; from ~a to the component in ~a\n" w h n (wires-of start) (hash-ref boxes connector))
    (for ([(id nets) (in-hash nets-of)])
      (eprintf "  component ~a has ~a nets\n" (hash-ref boxes id) (length nets))))

  ;; The shortest way from the first net to the last: net, component, net ...
  (define way
    (let loop ([edge (list (list start))] [seen (hash start #t)])
      (cond
        [(null? edge) (error 'trace "no way from one point to the other in ~a" file)]
        [(for/or ([path (in-list edge)]) (and (goal? (car path)) path)) => reverse]
        [else
         (define-values (next seen*)
           (for*/fold ([next '()] [seen seen]) ([path (in-list edge)]
                                                [part (in-list (hash-ref parts-of (car path) '()))]
                                                [net (in-list (hash-ref nets-of part '()))])
             (if (hash-ref seen net #f)
                 (values next seen)
                 (values (cons (list* net part path) next) (hash-set seen net #t)))))
         (loop (reverse next) seen*)])))
  (define (fraction v of) (/ (round (* 10000.0 (/ v of))) 10000.0))
  (define (across x) (if mirror? (- 1 (fraction x w)) (fraction x w)))
  (list (for/list ([net (in-list way)] [i (in-naturals)] #:when (even? i))
          (for/list ([s (in-list (wires-of net))])
            (list (across (first s)) (fraction (second s) h) (across (third s)) (fraction (fourth s) h))))
        (for/list ([part (in-list way)] [i (in-naturals)] #:when (odd? i))
          (define b (hash-ref boxes part))
          (list (across (/ (+ (first b) (third b)) 2.0)) (fraction (/ (+ (second b) (fourth b)) 2.0) h)))))

(module+ main
  (define args (current-command-line-arguments))
  (unless (= 5 (vector-length args))
    (error 'trace-schematic "expected: picture.png from-x from-y to-x to-y"))
  (write (apply trace (vector-ref args 0) (map string->number (cdr (vector->list args)))))
  (newline))
