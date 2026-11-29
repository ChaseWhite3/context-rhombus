import basic from '../examples/occurrence.rkt?raw';

const program = (input: string, output: string, test: string, yes: string, no: string) => `#lang typed/racket/base

;; The macro supplies control flow. The type checker supplies the facts.
(define-syntax-rule (choose test yes no)
  (if test yes no))

(: measure (-> ${input} ${output}))
(define (measure value)
  (choose ${test}
    ${yes}
    ${no}))

(provide measure)
`;

export const occurrenceExamples = [
  { id: 'predicate', name: 'One predicate · P', source: basic,
    lesson: 'Start with value as Integer or String. The predicate gives each branch a different fact about the same binding.',
    experiment: 'Try changing integer? to string?. The branch operations will no longer fit their inputs.' },
  { id: 'not', name: 'Negation · ¬P',
    source: program('(U Integer String)', 'Integer', '(not (integer? value))', '(string-length value)', '(+ value 1)'),
    lesson: 'Negation reverses which branch receives the Integer fact and which receives the String fact.',
    experiment: 'Remove not, keeping the branches in place. Look at the type error before running anything.' },
  { id: 'and', name: 'Conjunction · P ∧ Q',
    source: program('(U Integer String)', '(U Integer String)', '(and (integer? value) (positive? value))', '(+ value 1)', 'value'),
    lesson: 'Both tests must succeed. If the combined test fails, value might still be an integer: it could fail positive?.',
    experiment: 'Change the false branch to (string-length value). A failed conjunction does not prove String.' },
  { id: 'or', name: 'Disjunction · P ∨ Q',
    source: program('(U Integer String Boolean)', '(U Integer String)', '(or (integer? value) (string? value))', '(ann value (U Integer String))', '(if value "true" "false")'),
    lesson: 'Either test can succeed. On failure, both are false, leaving Boolean from the original union.',
    experiment: 'Change the true branch annotation to (ann value Integer). The disjunction also admits strings.' },
];
