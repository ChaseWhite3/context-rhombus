# CCG and relational reduction lessons

Start with [the simulated-world demo](world/world-demo.rhm). Open it in **DrRacket**, press **Run**, then use the stepper's **→** button. It follows CCG application, relation composition, command construction, and a simulated alarm changing from sounding to silent.

Continue with [the event-role demo](events/event-demo.rhm) to see `Acc`, backward relation traversal, and a calculation inside an object phrase.

Then open [the Closer bridge demo](bridge/bridge-demo.rhm) to compare that traversal with Closer's formula answers over the same event facts. [The bridge guide](bridge/README.md) explains the seven cases and the live integration check.

| Folder | Question | File to run |
|---|---|---|
| `allegory/` | Which endpoints connect through an intermediate point? | [allegory-space-demo.rhm](allegory/allegory-space-demo.rhm) |
| `allegory/` | Which PITCH CV readings fit the active DFAM step’s knob setting? | [dfam-pitch-cv.rhm](allegory/dfam-pitch-cv.rhm) |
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

## Read a relation as a formula

Import [allegory-space.rhm](allegory/allegory-space.rhm) with `open` to
use the relation and math forms.

```rhombus
println(math(allegory(R then S)))
// ∃ b. R(a, b) ∧ S(b, c)
```

The formula describes when the relation connects the free endpoints `a`
and `c`. Each composition binds a fresh intermediate variable. A converse
swaps its endpoints. The renderer uses `R` and `S` for the lesson's two
relation tables and shows other relation tables as sets of pairs.

For an existing relation value, use `math(host(value))`. Both forms render
the relation expression as a string before any Redex reduction.

[RelationFormula.v](allegory/RelationFormula.v) proves that translating a
relation literal, composition, or converse into a structured formula
preserves exactly the endpoint pairs that satisfy it. The renderer uses
the translation extracted from that proof. The Racket checks exercise
the conversion from Redex terms and the display of the formula.

With Rocq on the path, run the proof check from the repository root. It
compiles the proof and compares fresh extraction output with the Scheme
code the renderer includes.

```sh
raco test tutorials/2-reduction-languages/allegory/relation-formula-proof-check.rkt
```

## From a DFAM knob position to a voltage

On the Moog DFAM, the active sequencer step selects the PITCH knob that controls the PITCH CV output. The tutorial follows three steps from a knob’s clock position on the front panel to a voltage at the output jack. [Moog DFAM manual, pp. 22 and 29](https://cdn.inmusicbrands.com/Moog/DFAM/DFAM_Manual.pdf#page=22)

```rhombus
def knob_voltage = allegory(knob_setting then pitch_cv)
relation.macro 'knob_voltage': 'host(knob_voltage)'

def step_voltage = allegory(active_knob then knob_voltage)
```

Run `racket tutorials/2-reduction-languages/allegory/dfam-pitch-cv.rhm`. Suppose your patch notes put knob 1 at either nine or ten o’clock. The illustrative conversion table assigns those positions −3 V and −2 V respectively. The program prints both possible readings and traces −2 V back to the ten o’clock setting. To model your own DFAM, substitute measured values in the table.

Start at `step_voltage` to read the route from a sequencer step to its PITCH CV. Open the definition of `knob_voltage` to see how the knob’s clock position connects the patch notes to the voltage table. The `relation.macro` lets you write that saved relation as a bare operand of `then`. To see the mathematical formula for the whole route, use `math(host(step_voltage))`.

### Finding a composition in Reflex

Open `allegory/dfam-pitch-cv.rhm` in VS Code and place the cursor after `active_knob then ` in the definition of `step_voltage`. Press **Ctrl+Space**. The completed left operand ends at `PitchKnob`, so Reflex suggests `knob_setting` (to a clock position) and `knob_voltage` (straight to PITCH CV). Each `relation_table` declares its source and target using `named_domain` values. Composing tables carries their outer endpoints into the resulting definition.

You can also start with just the endpoints. On a new line below the relation definitions, type `allegory(SequencerStep -> PitchCV, )` and request completion just before the closing parenthesis. Choosing `active_knob then knob_setting then pitch_cv` inserts the whole route. The two endpoint labels match the names passed to `named_domain`. The completed form checks the resulting arrow against those names when you run it. Several routes can connect the same domains, so the editor leaves the choice to you.

### Checking a Sequent output setting in Rhombus

The DFAM relation describes possible CVs. The [16uout module](allegory/sequent-16uout.rhm) sends one chosen setting to the Sequent HAT. Its public methods use exact integer millivolts. The setter checks the stack level (0–7), output channel (1–16), and setting (0–10000 mV) before opening the bus. The getter checks the value returned by the output register. Reading the DFAM's PITCH jack requires a separate analog input.

On the Pi, enable I²C and build the vendor's communication routines as a shared library. Run this from the root of a [Sequent 16uout driver checkout](https://github.com/SequentMicrosystems/16uout-rpi).

```sh
cc -fPIC -shared src/comm.c -o lib16uout.so
```

From a Rhombus module next to `sequent-16uout.rhm`, supply the path to that library. This example reads the current output setting and tests two candidates without changing the channel.

```rhombus
import "sequent-16uout.rhm" as sequent
def board = sequent.load_16uout("/absolute/path/to/lib16uout.so")
def current_mv = board.read_output_setting_mv(0, 1)
check 2500 is_a sequent.OutputMillivolts ~is #true
check (-2000) is_a sequent.OutputMillivolts ~is #false
```

An explicit call to `board.set_output_mv(0, 1, 2500)` requests 2.5 V on output 1 of stack 0. Run `raco test tutorials/2-reduction-languages/allegory/sequent-16uout.rhm` to exercise the same range checks with an in-memory output register.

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

## Explore a Raspberry Pi 5 by following bindings

From the repository root, open the native Rhombus window with

```sh
racket tutorials/2-reduction-languages/allegory/board-explorer/explorer.rhm
```

Click the Pi, then scroll up over the black **RP1** chip or click its label. The camera moves to the package and the photo dissolves into a functional schematic of I²C bus 1. Choose **SDA** to follow data through GPIO 2 (header pin 3), or **SCL** to follow the clock through GPIO 3 (pin 5). The header’s `i2c_1` binding offers another entrance to the same circuit. [Watch the animated route](allegory/board-explorer/rp1-route.mp4)

Follow a socket or its binding card to reach the Sequent 16uout HAT and output channel 1. The Rhombus expression below the picture grows with each connection. Scroll down, press Escape, or use **Back** to retrace the camera path and try another branch. Clear **Animate zoom** for instant changes of view. The diagram illustrates the connectivity in the example and runs with the board disconnected. [Editable route](allegory/board-explorer/patch.rhm) · [Raspberry Pi’s RP1 documentation](https://www.raspberrypi.com/documentation/computers/io-controllers.html)

At output channel 1, the explorer evaluates the completed expression and displays a witness from the composed relation. Following SDA gives `bus_1 → gpio_2 → hat_0 → channel_1`. Following SCL gives `bus_1 → gpio_3 → hat_0 → channel_1`. When several witnesses exist, **Next witness** cycles through them. When the domains fit but no rows connect, the result reads **No matching rows**.

Pick a numbered terminal on the **16uout HAT** map beside the Pi photo to zoom into its output schematic. You can also open **Outputs**, pick a terminal on the larger map, or use the **Output** menu and **Open schematic**. At the completed channel 1 witness, **Outputs** follows that channel directly. **Terminal map** zooms back out. **Back to board** returns to the binding you were exploring with your two terminals highlighted.

The **Parts inventory** on the right lists eight DFR1230 GP8630N DAC modules, eight SN74AHCT125N buffers, one DataPoint MIDI serial interface, one Pico 2 W, and 100 EDGELEC 1 kΩ metal-film resistors (¼ W, ±1%). Click an attachment card, double-click an inventory row, or select **Inspect part** to open its photo, connections and controls. While inspecting, select another inventory row to try that part. **Back to explorer** restores the diagram. [DFRobot DFR1230 module](https://wiki.dfrobot.com/dfr1230/) · [TI SN74AHCT125 buffer](https://www.ti.com/product/SN74AHCT125)

Set the DAC voltage and I²C address, send a MIDI Control Change, or toggle the Pico LED in the inspector. The buffer and resistor run local simulations even with the Pi connected. On the buffer, toggle each gate’s **A high** and **OE low** boxes to see its **Y** output switch between LOW, HIGH and high impedance (Z). On the resistor, move **Voltage A − B** to see signed current and dissipated power. At 5 V, the nominal 1 kΩ resistor carries 5 mA and dissipates 25 mW.

Drag the selected inventory photo onto a compatible card under **Planned attachments**. The bench and Pi views pair the DAC with I²C, MIDI with UART, Pico with USB, and buffers and resistors with GPIO. Inside the I²C view you can place a DAC on the bus. On the SDA or SCL view you can place a resistor at the resolved pin. On a HAT map or live schematic, drop a resistor directly on a numbered output. Route checks, trace replay and comparisons are read-only for placement.

Each card shows how many units you have assigned there. Drag a card with a positive count to another compatible target to move one unit, or back onto the inventory photo or stock list to return it. **Plan here** and **Remove one** also work without dragging. The **Free** column tracks remaining stock across the whole plan.

The explorer saves this wiring plan between launches in `reflex/board-inventory.sqlite` under Racket’s preferences directory. Set `REFLEX_INVENTORY_DB` to use another plan file. The viewer derives route witnesses from the circuit model in the patch. Planning a loose part records an intended attachment and sends zero electrical commands.

In the live schematic, click the voltage field under either **OUT** label and press **Enter** to set that channel. Enter volts from 0 to 10 with up to three decimal places, such as `2.375`. Leaving the field discards an unsubmitted edit. The same fields work in simulation and on a connected Pi.

Choose **Set to 5 V** for a quick write to the selected output, or **Broadcast 5 V** to update all 16 simulated outputs with one command. **Write all 16 individually** issues one write per channel in numerical order. The command trace includes repeated writes to outputs already at 5 V.

**Compare traces** runs the broadcast and the 16 writes on separate copies of the current settings. Both finish with every output at 5 V. Move **Replay step** to zero to see their common starting point, then advance it or select a trace row to inspect the intermediate settings. **Back to outputs** returns to the settings and trace you were editing. **Reset simulation** clears that trace and returns every channel to 0 V.

To try a reversible command, select **Output** and a different channel under **Swap with**. For example, start at 0 V, set output 1 to 5 V, then swap outputs 1 and 2. The pair goes from `(5 V, 0 V)` to `(0 V, 5 V)`. Choose **Swap outputs** again to restore the starting settings. Each swap appears in the trace, including swaps of equal values.

Click a swap in the command trace to watch its recorded voltage readings trade places under the fixed terminal labels. Try a broadcast after the swap, then replay the older swap to see the values it actually exchanged. **Replay again** repeats the selected step. **Return to live** restores your current channel selections and readings. Clear **Animate zoom** on the board for instant navigation and replay with the before-and-after values shown.

To control the HAT over Wi-Fi, enable SSH and I²C on the Pi and install the Sequent `16uout` command there. From your computer, sign in once with `ssh pi@raspberrypi.local` using your Pi username and hostname or Wi-Fi IP address. The explorer uses your SSH client and key or agent. To check access, run the following read-only command from the same computer, substituting your destination and HAT stack number. It should print output 1's setting in volts without prompting. [Sequent driver setup](https://github.com/SequentMicrosystems/16uout-rpi#usage)

```sh
ssh -o BatchMode=yes pi@raspberrypi.local 16uout 0 uoutrd 1
```

In **Outputs**, choose **Connect to Pi…**, enter that SSH destination, choose the HAT stack and click **Connect**. When all 16 readings arrive, the window title shows the Pi and stack. An error keeps the connection form open for correction. **Disconnect** returns to your previous simulation.

To select the hardware destination at launch, run

```sh
racket tutorials/2-reduction-languages/allegory/board-explorer/explorer.rhm --hardware --pi pi@raspberrypi.local --stack 0
```

Omit `--pi` when running the explorer directly on the Pi. The executable defaults to `16uout` on its PATH. Use `--executable /absolute/path/to/16uout` for a custom build with the same command interface. Stack 0 is the default. The window title identifies the hardware destination and stack.

The HAT in the example has the model name `hat_0`. Launch options bind that name to a simulator or to a particular Pi and stack. Following either the SDA or SCL route opens the device identified by its witness. The assembly's **Outputs** shortcut enters the same HAT directly. Inside its panel, **Set** addresses the selected channel and **Swap** addresses two channels on that device. The label beneath the schematic shows the binding and destination. During replay it shows the origin saved with that step.

On connection the explorer reads all 16 output registers. Submitting a voltage field reads that channel, writes the entered voltage, and reads its setting back. **Swap outputs** reads both settings, writes the exchanged values one channel at a time, and reads both back. The two writes are sequential, so one output can change even if the second write fails. An **Unconfirmed** trace entry keeps the observed outcome and the error. **Unknown** means the readback was unavailable. These readings are the HAT's programmed settings. Selecting a trace entry or clicking **Replay again** uses the stored observations and sends zero Pi commands.

### Run the same commands in a headless Rhombus program

With this checkout and Rhombus installed on the Pi, open **Outputs → Connect to Pi…**, choose **Rhombus receiver · simulation**, and enter the receiver module’s path on the Pi. Relative paths start in the SSH account’s home directory. **Connect** starts the module over SSH and keeps its standard input and output open for the session. You can use this mode with all the parts still in their packages. **Rhombus receiver · HAT** uses the installed Sequent driver and selected stack for writes and swaps. **Sequent driver** retains direct driver access.

The desktop shares the current attachment plan on connection and after each edit. The Pi receives stable part and node IDs such as `gp8630n`, `pi5.i2c1`, and `hat_0/channel_11`. A failed sync leaves the saved desktop plan available to resend. **Disconnect** ends the receiver session and restores the desktop simulation.

You can also run the receiver directly on the Pi from the repository root.

```sh
racket tutorials/2-reduction-languages/allegory/board-explorer/receiver.rhm
```

Enter one JSON array per line. Voltages are integer millivolts. This simulated session plans a DAC at the I²C header, sets output 2 to 2.375 V, swaps it with output 3, and queries the resulting state.

```jsonl
["plan",{"gp8630n":{"pi5.i2c1":1}}]
["write",2,2375]
["swap",2,3]
["snapshot"]
```

Each output command returns its before and after settings and any readback problem. Simulation also accepts `["broadcast",5000]`. A snapshot includes the plan, hardware mode, protocol version, and all 16 settings. EOF ends the session. Supply `--hardware --stack 0` when launching the receiver directly to address a connected HAT.

To receive the same commands in your own Rhombus module, save it beside the supplied receiver and enter its path in the connection form. This example logs which parts are planned at the destination of each HAT write and records the receipt for each peripheral command. It sends diagnostics to standard error and protocol replies to standard output.

```rhombus
#lang rhombus
import:
  "receiver.rhm".serve
  "hardware-cli.rkt" as cli
  "hardware-output.rhm".bind_outputs
  "peripheral-signals.rkt".deliver_signal
  "output-simulation.rhm".WriteOutput

def mutable attachments = {}
fun receive_plan(plan): attachments := plan
fun handle(bound,command):
  when command is_a WriteOutput
  | def node = to_string(bound.binding) ++ "/channel_" +& command.channel
    for ((part,nodes) in attachments):
      when nodes.has_key(node)
      | Port.Output.current_error().println(command.description() ++ " · planned " ++ part)
  bound.interpret([command])

fun handle_signal(command,live):
  def receipt = deliver_signal(command,live)
  Port.Output.current_error().println(receipt)
  receipt

module main:
  def (device,live) = cli.parse_receiver()
  serve(bind_outputs(#'hat_0,device),~live_signals: live,
        ~on_plan: receive_plan,~interpret: handle,~signal: handle_signal)
```

### Send a signal from the parts inventory

Select **DFR1230 DAC**, **DataPoint MIDI**, or **Pico 2 W** in the right-hand inventory, then open **Device controls…**. Each editor shows your photo, the physical destination and links to the maker’s board images, pinout or software. **Simulate signal** works on the desktop with the parts unwired.

For a live command, use **Connect Pi…** in that editor. Choose **Rhombus receiver · peripherals**, enter the Pi’s SSH address and the path to the updated `receiver.rhm` on the Pi, then connect. This mode works with the Sequent HAT disconnected. **Rhombus receiver · HAT** can drive both a connected HAT and the peripherals. **Rhombus receiver · simulation** lets you test the same messages over Wi-Fi. Check the address or port shown for the part before pressing **Send signal**. The inventory tracks your intended wiring separately from the physical destination you enter.

| Device | What to prepare on the Pi | What **Send signal** does |
| --- | --- | --- |
| DFRobot DFR1230 / GP8630N | Enable the wired I²C bus and install `i2c-tools` for `i2cset`. Match the address to the module’s DIP switches. Eight modules on a single bus need distinct addresses from `0x58` to `0x5f`. [Board photo and switch table](https://wiki.dfrobot.com/dfr1230/) · [Vendor Pi example](https://github.com/DFRobot/DFRobot_GP8XXX/blob/master/python/raspberryPi/examples/gp8630N_output_data.py) | Selects the positive 0–10 V range, then writes a volatile 16-bit output setting. If the second write fails, the range may already have changed. Use a meter at OUT to measure the actual voltage. |
| DataPoint MIDI Serial Interface Rev 3.0 | Check the supply marking against the maker’s 3.3 V and 5 V versions before wiring the Pi UART. Enable the UART routed to the header you use and free it from the serial console. On Pi 5, `/dev/serial0` normally points to the debug connector. Install `python3-serial`. [3.3 V board photo](https://lectronz.com/products/midi-serial-interface-3-3v) · [5 V board photo](https://lectronz.com/products/midi-serial-interface-5v) · [Maker’s sketches](https://github.com/jamesleesaunders/arduino_midi) · [Pi UARTs](https://www.raspberrypi.com/documentation/computers/configuration.html#configure-uarts) | Runs [midi-cc.py](allegory/board-explorer/midi-cc.py) on the Pi. It sends three bytes through the selected UART at 31,250 baud, 8N1. Connect the board’s MIDI OUT to the receiving instrument’s MIDI IN and select its channel and controller. |
| Raspberry Pi Pico 2 W | Install the **Pico 2 W** MicroPython UF2 on the Pico. Connect it to the Pi with a USB data cable. Install `mpremote` on the Pi and run `mpremote connect list` to identify its port. The USB REPL interrupts an executing program. [Official pinout](https://pip-assets.raspberrypi.com/categories/1088-raspberry-pi-pico-2-w/documents/RP-008305-DS-1-pico-2-w-pinout.pdf) · [Board firmware](https://micropython.org/download/RPI_PICO2_W/) · [mpremote setup](https://docs.micropython.org/en/latest/reference/mpremote.html) | Sends a MicroPython command over USB to turn the onboard LED on or off. Wi-Fi carries the command from the desktop to the Pi 5. |
| Sequent 16uout HAT | Enable I²C and install the vendor’s `16uout` executable on the Pi. Its existing **Outputs** view takes the stack ID and output number. [Board photos](https://sequentmicrosystems.com/products/sixteen-0-10v-analog-outputs) · [Executable and installation](https://github.com/SequentMicrosystems/16uout-rpi) | Writes the selected channel and reads back its programmed setting. |

### Set up the Pi receiver tools

From the desktop repository root, copy the [standalone setup script](allegory/board-explorer/setup-pi.sh) to the Pi. Replace `pi@raspberrypi.local` with the same SSH destination you use in the viewer.

```sh
scp tutorials/2-reduction-languages/allegory/board-explorer/setup-pi.sh pi@raspberrypi.local:setup-pi.sh
ssh -t pi@raspberrypi.local 'bash ~/setup-pi.sh'
```

If the Pi reports `bash\r` or `$'\r': command not found`, run `sed -i 's/\r$//' ~/setup-pi.sh` on the Pi, then run setup again.

Run the script as the SSH user. It checks each tool, uses sudo for system installs, and installs the receiver’s missing Racket packages for that account. To preview the checks, run `bash ~/setup-pi.sh --check` on the Pi. Exit code 0 means the checks passed. Exit code 1 means a requirement is missing or a check failed. Running setup again skips passing checks.

On a fresh 64-bit or 32-bit Raspberry Pi OS system the script downloads the checksum-verified Racket 9.3 and Rhombus 1.1 bundle. It checks JSON, FFI, Redex, pySerial, `i2cset`, `mpremote`, the Sequent `16uout` executable and rsync. The Sequent binary is built from a pinned vendor revision. If the receiver source is already on the Pi, setup requests a simulation snapshot and prints the module path for the UI. [Rhombus installers and checksums](https://download.rhombus-lang.org/releases/1.1/index.html) · [Sequent driver source](https://github.com/SequentMicrosystems/16uout-rpi/tree/300e042b1d51df02371a470f0d10557f3e5055da)

If the changes are only on your desktop, you can copy the working tree to the Pi over SSH with Git and rsync. Run this from the repository root, replacing the SSH destination. Enter `board-receiver/tutorials/2-reduction-languages/allegory/board-explorer/receiver.rhm` as the **Module path on Pi**.

```sh
git ls-files -co --exclude-standard -z | rsync -a --from0 --files-from=- ./ pi@raspberrypi.local:board-receiver/
```

After copying the project, run `bash ~/setup-pi.sh --check --receiver ~/board-receiver/tutorials/2-reduction-languages/allegory/board-explorer/receiver.rhm` on the Pi to verify the desktop’s entry point. For live signals, enable the physical I²C bus or UART you wired, grant the SSH account access to its device file, and flash MicroPython onto the Pico when using its USB control.

From a headless program, send one JSON array per line to the same receiver. These examples run in simulation by default.

```sh
racket tutorials/2-reduction-languages/allegory/board-explorer/receiver.rhm <<'COMMANDS'
["signal","midi","/dev/ttyAMA0",1,1,64]
["signal","pico","/dev/ttyACM0",true]
["signal","gp8630n",1,88,2500]
COMMANDS
```

The DAC address here is decimal 88 (`0x58`) and the requested setting is 2500 mV. The MIDI request sets controller 1 on channel 1 to value 64. Pass `--peripherals` on the Pi to deliver commands to wired devices. A successful reply includes the requested setting and a `mode` of `simulation` or `live`. For a live request, it confirms the host program completed. A failed command returns an `error` and the receiver continues accepting requests.

### Compare and inspect output traces

**Compare swap and write** applies two swaps to one copy of the settings, and sets the same two outputs to 5 V twice on another copy. The display shows the start, first application, and second application. The fixed swap and the identity act as the two-element group C₂. Setting both outputs to 5 V overwrites their earlier values. If the selected outputs have equal voltages, the comparison opens with a labeled 0 V / 5 V example. Choose **Current output settings** to inspect your own pair. Both choices leave your live simulation and trace intact.

**Check all routes** opens the board-to-schematic mapping. Pick a board route and choose **Zoom into route**. The brackets in the schematic group the contacts belonging to each board arrow. Pick any path in the **Schematic path** menu and choose **Trace back to board** to recover its route from the contacts. Opening the check at a completed circuit witness selects that path. **Close route check** returns to the binding you were exploring.

The board category consists of directed paths between the bus, HAT, and output ports. SDA and SCL are parallel arrows from the bus to the HAT. Output 1 runs from the HAT to the channel. The zoom fixes these three ports and expands each arrow using the hardware relation’s witness. Schematic paths are equal when their ordered contact sequences agree. A path with one contact is an identity. Paths compose by joining at the shared contact.

The checker enumerates both finite graphs. It verifies unique recovery for **all eight board routes**, preservation of **three identities** and **15 composable pairs**, and coverage of every schematic path between board ports. Recovering each route from its expansion gives a left inverse on every hom-set, which makes the zoom functor faithful. At an intermediate GPIO pin the explorer shows the board wire in progress. The check covers this declared RP1/HAT circuit. Run it directly with

```sh
racket tutorials/2-reduction-languages/allegory/board-explorer/route-functor.rhm
```

Choose **Trace sources** at the terminal to query `bus_to_output`, the join of the modeled SDA and SCL routes. Both reach channel 1 from `bus_1`, so the lookup lists the bus once with two witnesses. **Back** returns to the terminal and the witness you were viewing. A second **Back** resumes the trail toward the HAT.

If a binding starts at the requested target, its card stays available beside the completed witness. You can inspect the source trace or follow the card to extend the route.

The explorer asks the Reflex completion backend which bindings are visible at the dot in that expression. Each space can supply an optional `~picture_key` for a binding. The view maps that key to a caption and outline. For a space without a picture, it draws the available typed connections directly. To extend the circuit, define a relation with matching endpoints and import it into the route module. To illustrate another binding on this photo, supply a key in its operand reporter and add its caption and polygon to the picture table. [Space declarations](allegory/board-explorer/hardware.rhm) · [Navigation and picture table](allegory/board-explorer/navigation.rhm)

The Pi 5 photograph is from Raspberry Pi Ltd’s documentation, licensed under CC BY-SA 4.0. The explorer crops and annotates the photograph for navigation. The adapted views of the photograph, including those in the animated preview, carry the same license. [Original photograph](https://github.com/raspberrypi/documentation/blob/master/documentation/asciidoc/computers/sbcs/images/rpi5.jpg) · [License](https://creativecommons.org/licenses/by-sa/4.0/)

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
          tutorials/2-reduction-languages/allegory/allegory-space-demo.rhm \
          tutorials/2-reduction-languages/allegory/allegory-space-check.rkt \
          tutorials/2-reduction-languages/ccg/redex-ccg.rkt \
          tutorials/2-reduction-languages/ccg/ccg-space-check.rkt \
          tutorials/2-reduction-languages/integration/ccg-allegory-check.rkt \
          tutorials/2-reduction-languages/world/world-check.rkt \
          tutorials/2-reduction-languages/events/event-check.rkt \
          tutorials/2-reduction-languages/bridge/bridge-check.rkt
```
