export const inferenceExamples = [
  { id: 'twice', name: 'Infer f(f(x))', source: `#lang rhombus

// No parameter annotations.
def subject = fun (f, x):
  f(f(x))
`, lesson: 'Γ (gamma) is the context: names and the types we currently assign to their bindings. α is an unknown parameter type; β is a fresh call result.', experiment: 'Change f(f(x)) to f(x). One call requirement disappears, along with one result variable.' },
  { id: 'macro', name: 'The same calls, from a macro', source: `#lang rhombus
import: rhombus/meta open

expr.macro 'twice($f, $x)':
  '$f($f($x))'

def subject = fun (f, x):
  twice(f, x)
`, lesson: 'Rhombus expands the twice macro before our inference pass sees the function body. The macro supplies code; the checker derives constraints from that code.', experiment: "Change the template to '$f($x)'. Compare the expansion and the requirements on αf." },
  { id: 'union', name: 'Two branches → a union', source: `#lang rhombus

def subject = fun (flag):
  if flag
  | 7
  | "seven"
`, lesson: 'The conditional can produce an Int or a String. Both are lower bounds of its result β1, so their union must fit β1. Rhombus tests truthiness: flag need not be a Bool.', experiment: 'Change "seven" to 10. The repeated Int lower bound is stored once.' },
  { id: 'scope', name: 'Two x bindings', source: `#lang rhombus

def subject = fun (x):
  (fun (x): x)(7)
`, lesson: 'The inner parameter shadows the outer x. They have separate lexical identities and separate unknowns, even though their spelling is the same.', experiment: 'Rename the inner parameter and its use to y. Their relationship stays the same. Step through Compare function types to see argument constraints reverse direction.' },
  { id: 'calls', name: 'Two uses → an intersection', source: `#lang rhombus

def subject = fun (f):
  f(7)
  f("seven")
`, lesson: 'The same f must support both calls. Its upper requirements combine with intersection. This is a monomorphic lesson: both uses share the same binding and type variable.', experiment: 'Change the second argument to 8. The argument types agree, although each call still has a fresh result variable.' },
];
