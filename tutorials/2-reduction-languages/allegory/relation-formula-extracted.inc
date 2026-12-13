;; This extracted scheme code relies on some additional macros
;; available at http://www.pps.univ-paris-diderot.fr/~letouzey/scheme
(load "macros_extr.scm")


(define relation_to_formula (lambdas (term source target)
  (match term
     ((Literal atom) `(Member ,atom ,source ,target))
     ((Compose lhs rhs) `(Exists ,(lambda (middle) `(And
       ,(@ relation_to_formula lhs source middle)
       ,(@ relation_to_formula rhs middle target)))))
     ((Converse inner) (@ relation_to_formula inner target source)))))
