# CCG and relational reduction lessons

Start with [the simulated-world demo](world/world-demo.rhm). Open it in **DrRacket**, press **Run**, then use the stepper's **→** button. It follows CCG application, relation composition, command construction, and a simulated alarm changing from sounding to silent.

Continue with [the event-role demo](events/event-demo.rhm) to see `Acc`, backward relation traversal, and a calculation inside an object phrase.

Then open [the Closer bridge demo](bridge/bridge-demo.rhm) to compare that traversal with Closer's formula answers over the same event facts. [The bridge guide](bridge/README.md) explains the seven cases and the live integration check.

| Folder | Question | File to run |
|---|---|---|
| `allegory/` | Which endpoints connect through an intermediate point? | [allegory-space-demo.rhm](allegory/allegory-space-demo.rhm) |
| `ccg/` | Which categorized phrases combine, and what command do they build? | [ccg-space-demo.rhm](ccg/ccg-space-demo.rhm) |
| `integration/` | How can a phrase's relational meaning reduce before CCG continues? | [ccg-allegory-demo.rhm](integration/ccg-allegory-demo.rhm) |
| `world/` | What happens when the completed command executes in a simulated world? | [world-demo.rhm](world/world-demo.rhm) |
| `events/` | Which objects fill an event's roles, and where may their selection reduce? | [event-demo.rhm](events/event-demo.rhm) |
| `bridge/` | Do Closer's propositions and our relational traversal select the same objects? | [bridge-demo.rhm](bridge/bridge-demo.rhm) |
| `mlir/` | Does a solver, given only the command's declared meaning in MLIR, leave each alarm where the world model leaves it? | [mlir-demo.rhm](mlir/mlir-demo.rhm) |

The earlier arithmetic, binding, and `if` lessons remain in `../1-toy-requirement/`.

## The same commands as MLIR, held to the world model

Open [world-mlir.rhm](mlir/world-mlir.rhm). The Redex models stay the source of
meaning; this lesson writes what they produce a second way and checks that
nothing changed.

```rhombus
dialect_of_rules world("world")
```

Nothing about a command is written. [derive.rkt](mlir/derive.rkt) recovers each
command's meaning from the reduction rules as they stand. From a rule's
left-hand side, as Redex compiled it, it reads the form the rule acts on, its
roles, and the fact whose status it looks at. A right-hand side is a procedure
and cannot be read, so the rules are run instead: once per status of the World
language, on a term made from the rule's own left-hand side. The result is a
table, each row naming the rule that fired:

| before | after | rule |
| --- | --- | --- |
| sounding | silent | execute: sounding -> silent |
| silent | silent | execute: already silent |

`dialect_of_rules` expands, while the module compiles, to the declaration that
table means:

```rhombus
dialect world("world"):
  operation stop_alarm(before: i8) -> (after: i8):
    smt:
      after = bv.const(1, ~width: 8)
```

A status is its position in the model's own enumeration (`silent` is 1). The
table also gives what a command needs (the statuses some rule accepts) and
what it leaves. The left-hand sides come from Redex's private modules, which
may change between releases.

When the rules leave different statuses, the meaning is the table itself.
[toggle-model.rkt](mlir/toggle-model.rkt) is a second, smaller model with a
third status and two more commands, and
[toggle-mlir.rhm](mlir/toggle-mlir.rhm) is again one line. Its `toggle-alarm`
comes out as one `bv.if` per row:

```rhombus
operation toggle_alarm(before: i8) -> (after: i8):
  smt:
    after = bv.if(before == bv.const(0, ~width: 8), bv.const(1, ~width: 8),
                  bv.if(before == bv.const(1, ~width: 8), bv.const(0, ~width: 8),
                        bv.const(2, ~width: 8)))
```

The rules may not accept every status: `acknowledge` has a rule for a
sounding alarm only. So each generated operation also carries what the rules
need, as a requirement (`requires before == ... || ...`), which a query proves
of every use. `rows_held` asks the solver to reproduce every row of a table
from the generated declaration alone, and to refute the command at every
status no rule accepts.

[redex-mlir.rkt](mlir/redex-mlir.rkt) runs a sentence with the event or world
model's own rules and reads off the commands it makes and the world it ends in.
`program_of` writes those commands as an MLIR program, one value per world fact
and one `stop_alarm` per command naming it, which `mlir-opt` verifies against
the dialect. `held_to_redex` then asks Z3, for each fact, whether the
operation's declared meaning takes the fact's starting status to the status
Redex reached, and whether every other status is refuted.

The model's two rules, "sounding -> silent" and "already silent", are one
total function of the status, which is what the operation declares. Its third
rule is not a function: a command whose target is missing from the world
fails. No program is made for such a run, and the check holds that refusal to
the model's `failed` state.

This needs `mlir-opt`, `z3` and Pille's MLIR library:

```sh
export PLTCOLLECTS="/path/to/pille/pille-mlir-lib:"
export PILLE_MLIR_PREFIX=/opt/homebrew/opt/llvm
raco test tutorials/2-reduction-languages/mlir/mlir-check.rhm
racket tutorials/2-reduction-languages/mlir/mlir-demo.rhm
```

The direction is one way. The solver proving a status does not make it true of
the model; the Redex trace does. A disagreement would mean the declared meaning
or the translation is wrong. Only execution is covered: the CCG application,
the relation steps inside the object phrase and the role traversal are not
written as MLIR here.

## Roles and evaluation inside an object phrase

Open [event-demo.rhm](events/event-demo.rhm), press **Run**, and choose **Single Step**. The Rhombus expression macro constructs an event description:

```rhombus
def first = event silence[Acc: alarm_1, on: simulator_1]
```

```racket
(event silence (Acc alarm-1) (on simulator-1))
```

`Acc` and `on` label roles; their fillers are expressions whose ordinary lexical bindings survive expansion. Creating this data does not execute the event. The demo gives the descriptions local identities `event-1` and `event-2`; the second describes `inspect`, so its alarm must be excluded from a selection of silence objects. This finite lesson accepts up to two descriptions.

The sentence is:

```rhombus
def example = ccg(silence_each, objects_from(source, simulator_1), on_simulator)
```

Follow these stages:

1. **Expose the role relations.** `Acc` goes from event to alarm; `on` goes from event to simulator. The silence filter contains `(event-1 event-1)`, an identity edge for the silence event.
2. **Reverse `Acc`.** `(converse Acc)` goes from alarm to event. Compose it with the silence filter and then `on`, producing alarm–simulator pairs. The stepper menu includes **converse: reverse the edges**.
3. **Resolve the object phrase.** Select alarms paired with the requested simulator, producing `(objects alarm-1)`. The surrounding sentence and world remain unchanged.
4. **Apply CCG.** The verb consumes the computed objects and the `on` phrase, constructing `(event silence (Acc (objects alarm-1)) (on simulator-1))`.
5. **Interpret `each`.** The explicit distribution rule produces one stop-alarm command per object, then the previous world's execution rules change its state.

In [redex-events.rkt](events/redex-events.rkt), context `P` puts a hole in the relation expression inside `objects-for`, within an `(NP Alarm)` phrase. `context-closure` lifts the Allegory rules into that position while retaining their rule names. The Allegory context `E` selects the next calculation inside the relation expression. The roles say what the participants mean; the contexts say where a calculation may occur.

**Backward relation traversal is converse, not CCG backward application.** The sentence still uses forward application `X/Y, Y → X`. Neither operation reverses time or undoes a command.

Change the final call to `model.show_steps(plural, initial_world)` to select two alarms. The named `each` policy handles them individually; collective group execution is not defined in this lesson. Empty selections produce no commands, and repeated paths to the same alarm produce one object. Event-role and simulator filters are both applied before commands are constructed.

The Rhombus macro runs during expansion, its event constructor runs when the module evaluates, and Redex steps through the resulting data. These traces do not yet carry the persistent node/edge provenance needed for graph comments across edits.

## Execute a command in a simulated world

```rhombus
def example = ccg(silence_related, follow, alarm_events, event_simulators)
```

The two relations connect `alarm-1` to `event-1`, then `event-1` to `simulator-1`. Composition produces `(rel (alarm-1 simulator-1))`. The `silence_related` phrase has category `S / Rel` and waits for that computed relation before building a command.

The [world model](world/redex-world.rkt) keeps the world visible while it delegates CCG and relational steps to the earlier models. A completed sentence then supplies a command. Execution turns each related pair into the original `(command stop-alarm alarm-1 simulator-1)` form and updates the matching world fact:

```racket
(world (sounding alarm-1 simulator-1)
       (sounding alarm-2 simulator-2))
;; becomes
(world (silent alarm-1 simulator-1)
       (sounding alarm-2 simulator-2))
```

These facts are model data. The final stepper state is `(done (world ...))`. To try the original alarm sentence, change the demo's final call to `model.show_steps(direct, initial_world)`.

An empty relation completes without changes. An already-silent alarm stays silent. A missing target produces a `failed` state; execution is sequential, so earlier updates remain visible if a later target is missing. The entry point rejects duplicate facts for the same alarm/simulator pair.

## Follow the integrated example

```rhombus
def command_example = ccg(report, follow, R, S)
```

`report` has category `S / Rel`: it needs a relation phrase. Its meaning requires a computed `(rel ...)`, so it waits while composition is being evaluated. Commas separate lexical items in the Rhombus input.

```text
report · follow · R · S
→ report · [follow R : Rel/Rel, meaning after(R)] · S
→ report · [follow R S : Rel, meaning compose(R,S)]
→ report · [follow R S : Rel, meaning join(...)]
→ ...
→ report · [follow R S : Rel, meaning rel((a,d),(a,e))]
→ [report follow R S : S, meaning command(report, rel((a,d),(a,e)))]
```

The brackets above abbreviate the phrase records shown in the stepper. The command is data; it does not execute an external action.

In [ccg-allegory-model.rkt](integration/ccg-allegory-model.rkt), context `P` places a hole in a `Rel` phrase's meaning. The `in-hole` rule delegates one step to the existing allegory model and puts the new meaning back in the same phrase. Its spelling, category, and surrounding phrases stay visible. A separate rule applies CCG to adjacent phrases. Rule labels identify which calculation is happening.

For the earlier pipeline that finishes CCG and then hands off the meaning, replace the demo's final call with `bridge.show_steps(example)`. The default `bridge.show_embedded_steps(command_example)` shows reduction inside the phrase and CCG continuing afterward.

## Find the implementation

| Filename | Purpose |
|---|---|
| `*-demo.rhm` | Runnable lesson; start here. |
| `*-space.rhm` | Rhombus macros and their parsing spaces. |
| `redex-*.rkt` | Grammars and semantic reduction rules. |
| `*-model.rkt` | Constructors, adapters, and stepper entry points. The integration model also defines how the two reductions cooperate. |
| `*-check.rkt` | Checks of the frontend and model together. |

The models use a finite set of letters and named alarms, events, and simulators, with a few explicit meaning-builders. Rhombus expansion constructs their inputs; CCG, relational reduction, and simulated execution occur at runtime in Redex.

Run the checks from the repository root:

```sh
raco test tutorials/2-reduction-languages/allegory/redex-allegory.rkt \
          tutorials/2-reduction-languages/allegory/allegory-space-check.rkt \
          tutorials/2-reduction-languages/ccg/redex-ccg.rkt \
          tutorials/2-reduction-languages/ccg/ccg-space-check.rkt \
          tutorials/2-reduction-languages/integration/ccg-allegory-check.rkt \
          tutorials/2-reduction-languages/world/world-check.rkt \
          tutorials/2-reduction-languages/events/event-check.rkt \
          tutorials/2-reduction-languages/bridge/bridge-check.rkt
```
