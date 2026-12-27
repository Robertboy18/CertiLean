# `certified_decide` on goals that `native_decide` proves

[**Results**](native/results.md): how many goals `native_decide`, `decide +kernel` and three modes of
`certified_decide` prove, by which route and at what cost, with a line for every goal.

## The goals

- **Public goals** are real uses of `native_decide` in the tests of Lean and Mathlib and in other
  public repositories. [`corpus.json`](native/corpus.json) has the 609 goals that `native_decide`
  proves there on Lean 4.37.0. It lists 70 others with their messages: `native_decide` fails on 69, and
  one has a universe parameter, which this runner does not take. We measure 350 of the 609, at most
  four of a use and eight of a file ([`goals.json`](native/goals.json)). A hash of their names fixes
  the order. We measured the first 92 while we developed the tactic. The next 60 and the last 198 were
  listed before the tactic ran on them. Later we also worked on some of the 60.
- **Lean's own tests**, the controls, are the 124 single-line goals of seven
  [test files of Lean 4.37.0](https://github.com/leanprover/lean4/tree/8ace68f13a4e75a6379035dc8cb6366221ca8c1d/tests/elab)
  that use `native_decide`. [`corpus.json`](corpus.json) has them with the imports and `open` lines
  they need. We used all of them to develop the tactic. The same lines gave 23 of the last 198 public
  goals too, and 18 more of these have the statement of an earlier goal. The other 157 played no part
  in the development, and nothing was tuned on them. Most of these come from files that also have a
  goal we used, so the results count them apart from those of other files.

Some goals that `native_decide` proves do not count. Two of the public goals are false for their
Lean definitions: their files give a function other compiled code, and `certified_decide` proves the
negation. The others compute with `partial` or opaque definitions, for which Lean states no
equation, so we know of no proof. The results list all of them with the reason. We found fourteen of
them only after a first run, when we looked at the goals that it did not prove.

The [Lean 4.37 JSON experiment](lean-4.37-json/README.md) tries eight of the controls
with patched Lean sources. Its results are separate from the benchmark on stock Lean.

## How a goal is measured

Each goal runs in a Lean process of its own. A public goal stays in its source file, where
[`audit_decide`](native/CertiLeanAudit.lean) takes the place of that one `native_decide`. So every
tactic meets the same goal under the options of the file. A control is a theorem in a file of its
own with Lean's default options.

A goal is proved when Lean's kernel accepts the proof as a theorem and its axioms are among
`propext`, `Classical.choice` and `Quot.sound`. For `native_decide` and `certified_decide +native`, exactly one extra axiom is required.
It must be new in that run and state that the goal’s decision is true or that the run’s
program exits with the recorded success status, respectively. The [paired trial](native/paired.md) checks this condition. The historical full-corpus
JSON files predate that check. The current `run.py check` rejects those native rows and
reports any results measured on different code. Use a fresh output directory to repeat them.

A run is stopped after 600 s of CPU time or 2,400 s of wall time. It has 16 GiB of memory. When
it reaches that, the goal runs again with 36 GiB. Four goals have 36 GiB from the start (`memory` in
[`goals.json`](native/goals.json)).

The CPU time is that of the tactic and the kernel check of its proof. The memory is the peak of the
process with its imports. `Elab.async` is off, so the kernel check counts for the goal that needs it.
The machine is shared, so times vary between runs.

## Run it

You need a built checkout of CertiLean and the projects of [`sources.json`](native/sources.json),
cloned at the recorded commits into `CORPUS_DIR` (by default `~/.cache/certilean-decide-corpus`).
The controls need no clone.

```bash
cd audit/decide/native
python3 run.py build                          # the measuring tactic and the projects' own modules
python3 run.py measure certified fast         # or c, kernel, native
python3 run.py measure certified --goals controls
python3 run.py measure async --goals old new rest      # the default mode with Elab.async on
python3 run.py measure observed --goals old --first 43 # certified_decide +native
python3 run.py report                         # writes results.md
python3 run.py check                          # every goal has a row, the controls and the main README agree
python3 run.py lost DIR                       # goals proved in the results files of DIR and not here
python3 run.py code                           # the hash of the measured code
```

A run that the results file already has is kept, so an interrupted measurement continues where it
stopped. `--force` repeats runs, `--only TEXT` takes the goals with `TEXT` in their name, `--first N`
takes the first `N` of the order, and `--jobs` sets how many run at once, at most four. With
`--out DIR` the results files and `results.md` are in `DIR`, so your runs do not replace ours.
`certified_decide +native` needs the package [`Asm`](../../packages/Asm), built in the same checkout.

Lean processes start in `systemd` scopes with these limits, and only while the machine has 400 GB of
free memory and 15% of idle CPU. `AUDIT_SLICE` can name a slice for them. On a cluster use `--plain`. The scheduler then limits the memory,
and the runner reads CPU time and memory from `/proc`.

## Files

Each tactic has a results file in [`native`](native) with the limits and one row per goal. A row has
the outcome, the route, the axioms, the times, the peak memory and the processor. The rows of our own
tactics also name the measured code. It is a hash of the module of the tactic and of all modules of
this repository that it imports, without their comments. `python3 run.py code` prints the hash for
your checkout, so you can see whether the results are about the same tactic.

| File | Tactic |
| --- | --- |
| [`results-native-decide.json`](native/results-native-decide.json) | `native_decide` |
| [`results-kernel.json`](native/results-kernel.json) | `decide +kernel` |
| [`results-default.json`](native/results-default.json) | `certified_decide` |
| [`results-fast.json`](native/results-fast.json) | `certified_decide +fast` |
| [`results-c.json`](native/results-c.json) | `certified_decide (share := 0)`, which tries only certified C |
| [`results-native.json`](native/results-native.json) | `certified_decide +native` on the first 43 goals |

[`corpus.json`](native/corpus.json) has every goal that `native_decide` proves in the sources. The
measured ones come from it. [`sample.json`](native/sample.json) records how
[`sample.py`](native/sample.py) chose the repositories.
