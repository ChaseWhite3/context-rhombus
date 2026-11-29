# Coq'Art in Rocq

Working through *Interactive Theorem Proving and Program Development*
(Bertot & Castéran, 2004) with the current Rocq Prover (9.1).

## Layout

- `Chapter01/getting_started.v`: checks the setup and shows the basic commands.
- One folder per chapter: `Chapter02/`, `Chapter03/`, ...

File and folder names must be valid Rocq identifiers: letters, digits and
underscores only, not starting with a digit. `Chapter02/sec_2_3.v` works;
`Chapter-2/2-3.v` does not compile.

## Running

In VS Code with the VsRocq extension, open a `.v` file and step through it:
Alt+Down runs the next sentence, Alt+Up undoes one, Alt+Right runs to the cursor.

From a terminal, in this folder:

    rocq compile -Q . CoqArt Chapter01/getting_started.v

`_CoqProject` gives every file here the prefix `CoqArt`, so one file can use
another with `From CoqArt.Chapter02 Require Import sec_2_3.` (compile the
imported file first).

## The book is from 2004: what to type instead

| In the book | Today |
|---|---|
| `Require Import Arith.` | `From Stdlib Require Import Arith.` (the old form works, with a deprecation warning) |
| `Eval compute in e.` | still works; `Compute e.` is shorter |
| `omega` | `lia` (after `From Stdlib Require Import Lia.`) |
| `auto with arith` failing | try `lia` |
| lemma names like `plus_comm`, `le_plus_l` | mostly renamed: `Nat.add_comm`, `Nat.le_add_r`. Find them with `Search`. |
| `intros; elim n` style | still works; `induction n` and `destruct n` are more common now |
| `Implicit Arguments f [A].` | `Arguments f {A}.` |
| `Set Implicit Arguments.` | still works |

When a lemma name from the book is not found, search by shape:

    Search (_ + _ = _ + _).
    Search "comm" nat.
