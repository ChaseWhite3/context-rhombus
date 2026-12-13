#lang racket/base

(require rackunit
         racket/file
         racket/runtime-path
         racket/string
         racket/system)

(define-runtime-path proof "RelationFormula.v")
(define-runtime-path extracted "relation-formula-extracted.inc")

(module+ test
  ;; Compile in a scratch directory and check the code that Racket includes.
  (define rocq (find-executable-path "rocq"))
  (unless rocq (error 'relation-formula-proof-check "rocq must be on PATH"))
  (define build-dir (make-temporary-file "relation-formula~a" 'directory))
  (dynamic-wind
    void
    (lambda ()
      (parameterize ([current-directory build-dir])
        (copy-file proof "RelationFormula.v")
        (check-true (system* rocq "compile" "RelationFormula.v"))
        (check-equal? (string-trim (file->string "relation-formula-extracted.scm"))
                      (string-trim (file->string extracted))
                      "The renderer must use the code extracted from the checked proof.")))
    (lambda () (delete-directory/files build-dir))))
