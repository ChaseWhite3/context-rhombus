#lang racket/base
(require db racket/file racket/match racket/path)

(provide open_plan close_plan planned_counts change_plan move_plan)

(define (open_plan [path (or (and (getenv "REFLEX_INVENTORY_DB") (string->path (getenv "REFLEX_INVENTORY_DB")))
                             (build-path (find-system-path 'pref-dir) "reflex" "board-inventory.sqlite"))])
  (when (path? path) (make-parent-directory* path))
  (define db (sqlite3-connect #:database path #:mode 'create #:busy-retry-limit 10))
  (query-exec db "CREATE TABLE IF NOT EXISTS planned
                  (part TEXT NOT NULL, node TEXT NOT NULL, qty INTEGER NOT NULL CHECK(qty > 0),
                   PRIMARY KEY(part,node))")
  db)
(define close_plan disconnect)

;; part -> node -> planned quantity, also usable directly as Rhombus Maps.
(define (planned_counts db)
  (for/fold ([parts (hash)]) ([row (in-list (query-rows db "SELECT part,node,qty FROM planned"))])
    (match-define (vector part node qty) row)
    (hash-update parts (string->immutable-string part)
                 (lambda (nodes) (hash-set nodes (string->immutable-string node) qty)) hash)))

(define (adjust! db part node delta)
  (define current
    (or (query-maybe-value db "SELECT qty FROM planned WHERE part=? AND node=?" part node) 0))
  (define next (+ current delta))
  (cond [(negative? next) (raise-user-error 'inventory "No unit is planned here.")]
        [(zero? next) (query-exec db "DELETE FROM planned WHERE part=? AND node=?" part node)]
        [else (query-exec db "INSERT OR REPLACE INTO planned(part,node,qty) VALUES(?,?,?)"
                          part node next)]))

(define (change_plan db part node limit delta)
  (unless (and (string? node) (not (equal? node "")) (member delta '(-1 1)))
    (raise-user-error 'inventory "Choose a node and add or remove one part."))
  (call-with-transaction
   db
   (lambda ()
     (when (and (= delta 1) limit)
       (define total (query-value db "SELECT COALESCE(SUM(qty),0) FROM planned WHERE part=?" part))
       (when (>= total limit) (raise-user-error 'inventory "All units are already planned.")))
     (adjust! db part node delta)
     (planned_counts db))
   #:option 'immediate))

(define (move_plan db part source destination)
  (call-with-transaction
   db
   (lambda ()
     (adjust! db part source -1)
     (adjust! db part destination 1)
     (planned_counts db))
   #:option 'immediate))

(module+ test
  (require rackunit)
  (define db (open_plan 'memory))
  (check-equal? (change_plan db "pico" "pi_5" 1 1) (hash "pico" (hash "pi_5" 1)))
  (check-exn exn:fail:user? (lambda () (change_plan db "pico" "hat_0" 1 1)))
  (check-exn exn:fail:user? (lambda () (change_plan db "pico" "hat_0" 1 -1)))
  (check-equal? (change_plan db "pico" "pi_5" 1 -1) (hash))
  (for ([i (in-range 12)]) (change_plan db "resistor" "hat_0" #f 1))
  ;; Assignments saved before the resistor stock was counted use the same ID.
  (for ([i (in-range 88)]) (change_plan db "resistor" "pi5.board" 100 1))
  (check-equal? (planned_counts db) (hash "resistor" (hash "hat_0" 12 "pi5.board" 88)))
  (check-exn exn:fail:user? (lambda () (change_plan db "resistor" "hat_0" 100 1)))
  (change_plan db "resistor" "pi5.board" 100 -1)
  (check-equal? (change_plan db "resistor" "hat_0" 100 1) (hash "resistor" (hash "hat_0" 13 "pi5.board" 87)))
  (check-equal? (hash-ref (move_plan db "resistor" "pi5.board" "hat_0/channel_8") "resistor")
                (hash "hat_0" 13 "pi5.board" 86 "hat_0/channel_8" 1))
  (check-exn exn:fail:user? (lambda () (move_plan db "pico" "pi5.board" "pi5.usb")))
  (check-false (hash-has-key? (planned_counts db) "pico"))
  (close_plan db)
  (define path (make-temporary-file "reflex-inventory-~a.sqlite"))
  (dynamic-wind
   void
   (lambda ()
     (define first (open_plan path))
     (change_plan first "dac" "hat_0/channel_3" 8 1)
     (close_plan first)
     (define reopened (open_plan path))
     (check-equal? (planned_counts reopened) (hash "dac" (hash "hat_0/channel_3" 1)))
     (close_plan reopened))
   (lambda () (delete-file path))))
