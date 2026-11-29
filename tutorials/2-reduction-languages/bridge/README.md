# From Closer facts to relational reduction

Open **bridge-demo.rhm** in DrRacket and press **Run**. It first prints the
comparison and refinement results, then opens the existing event stepper.
Choose **Single Step** to follow the relation inside the object phrase.

```rhombus
def example = ccg(silence_each,
                  bridge_objects(record, simulator),
                  host(bridge.on_phrase(simulator)))
```

`ccg` parses its arguments in the custom `phrase` space. The `bridge_objects`
macro lives in that space; its arguments are ordinary expressions. It expands
to a constructor for an `(NP Alarm)` phrase containing a pending relational
query. The record is a runtime value, not something the macro reads while
expanding. `Acc`, `On`, and `Verb` in the record are semantic relation names.

The imported facts independently produce:

```text
converse(Acc) ; identity-on-silence-events ; On
```

The base case has a silence event for alarm-1 and an inspect event for alarm-2,
both on simulator-1. Redex reduces the path to `(rel (alarm-1 simulator-1))`.
Closer independently expands and evaluates:

```text
OR over the explicitly named events e:
  Acc(e, alarm-1) AND Verb(e, silence) AND On(e, simulator-1)
```

Every condition within one disjunct names the same event. The comparison checks
each alarm/simulator pair, including pairs that do not hold. It does not build
the relation from Closer's precomputed `selected` answer.

In the stepper, the event model's context `P` permits relation reduction inside
the pending object phrase. The relational context `E` picks the inner
calculation. Then forward CCG application constructs an explicit event, `each`
queues one command per selected object, and execution silences alarm-1.
Alarm-2 remains sounding. Converse is backward Acc traversal; there is no CCG
backward application in this lesson.

## Concrete facts and hypothetical worlds

The Closer event facts describe which participants belong to each event. For
the execution demonstration, `world_for` separately initializes every
alarm/simulator pair as sounding. That is an authored simulation setup, not a
state inferred from an event description. A `said` template asserts no event.

Concrete selection and refinement answer different questions:

- Concrete selection evaluates the supplied facts and chooses targets.
- Refinement searches admissible hypothetical worlds for a counterexample to
  `SilenceTarget(a,s) => AnyEventTarget(a,s)`, or the reverse.

The reverse counterexample contains Acc and On edges but no silence Verb edge.
It need not assert an inspect event: the refinement domain permits that sparse
world. The forward result's 15 holding worlds out of 64 are not counts of
selected objects or a confidence score.

The finite event domain is enumerated into ordinary formula nodes. This bridge
adds no quantifiers. The relation's identity filter is constructed from Verb
facts; it is not asserted as a base self-edge in the refinement engine.

## Try the cases

Change the index in `bridge.record_at(records, 0)`:

| Index | Case | What to notice |
|---|---|---|
| 0 | Silence and inspect | Only alarm-1 is selected on simulator-1 |
| 1 | Different event/location pairings | On simulator-1, only alarm-2 is selected; try `model.simulator_2` for alarm-1 |
| 2 | Subj instead of Acc | No selected object; world unchanged |
| 3 | No events | Empty relation; no commands |
| 4 | Repeated witnesses | Two events select one pair and queue one command |
| 5 | Refinement bound exhausted | Concrete selection still finishes; refinement remains `not shown` |
| 6 | Unsupported property restriction | The matching pair is `not shown`; command construction refuses it |

For case 6, use `(compare-record (record_at (read_records) 6))` from Racket to
inspect the result without constructing a command. The relation supplies only
the unrestricted candidate pairs. It cannot decide the extra property.

Source revision, fixture locations and formula occurrence paths remain in each
record. An Acc condition with no source Acc occurrence has an empty location;
it must not be attributed to Subj. Mapping these locations onto interactive
graph comments is a later step; this lesson does not claim durable identities
across source edits.

## Check and reproduce

From the context repository:

```sh
raco test tutorials/2-reduction-languages/bridge/bridge-check.rkt
racket tutorials/2-reduction-languages/bridge/bridge-live-check.rkt /path/to/closer
```

The first command checks the pinned records, independent relational reduction,
Rhombus phrase expansion, CCG execution, unsupported inputs, and command
deduplication. It needs Racket/Rhombus but no Closer checkout or Python.

The live command runs Closer's Python exporter read-only, compares its records
to the snapshot, checks all pair results through relational reduction, and
compares both refinement directions with Closer's independent Redex
`models/refinement_model.rkt`. Use `--python /path/to/python3` before the Closer
path to choose its Python executable. The Redex specification must be present;
the bridge commit alone does not contain those previously uncommitted files.
The live command does not rebuild or rerun Mojo; Closer's own parity check
covers that implementation.

`records.json` was captured from Closer commit
`25889bf3443e5b8d72f8757cd06d5e5825997805`, fixture revision `event-bridge/1`,
using `python3 mojo/exports/event_bridge.py`. All seven records use
`closer.event-bridge` v1. A live/snapshot difference is an error requiring
review, not an automatic update to expected results.

The adapter deliberately retains the existing finite tutorial vocabulary (two
events, two alarms, two simulators). It validates event identity, typed roles,
event/fact agreement, pair coverage and the supported query shape. General
Closer expressions, inherited kinds, arbitrary predicates and collective
execution are outside this lesson. Redex remains a test/tutorial dependency.
