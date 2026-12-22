#lang info
;; This repository as one collection, `context`, so that a module of another
;; checkout can import a module of this one by name, wherever the two are
;; kept. Once on each computer:
;;
;;   raco pkg install --link --no-setup -n context <this folder>
;;
;; and then, from anywhere:
;;
;;   import: lib("context/tutorials/2-reduction-languages/allegory/pict-explorer/picture.rhm") open
;;
;; --no-setup leaves the repository uncompiled, as it is when it is not a
;; package: `raco make` what is to start quickly. Modules of this repository
;; still import one another by relative path.
(define collection "context")
(define deps '("base" "gui-lib" "redex-lib" "rhombus-lib" "rhombus-draw-lib" "rhombus-gui-lib"
               "rhombus-json-lib" "rhombus-pict-lib" "rhombus-slideshow-lib"))
(define pkg-desc "Rhombus and Redex models, tutorials and explorers")
