# `certified_decide` on closed goals of Lean's tests

[`corpus.json`](corpus.json) holds the 124 single-line goals of the form
`example : … := by native_decide` of seven test files of Lean 4.37.0
([tests/elab](https://github.com/leanprover/lean4/tree/8ace68f13a4e75a6379035dc8cb6366221ca8c1d/tests/elab)),
with the imports and `open` lines each file needs. The eight goals of `1985` are labeled
impossible in the corpus because their decisions need partial definitions.

At `b32cace04c`, `certified_decide` proved **116 of 116 eligible goals**.
Lean's kernel decision proved 33, the run route proved 0 and the kernel route proved 83.
The proved goal IDs match the previous results at `41802623e8` exactly. See the
[per-file counts](results.md) and the [public-project benchmark](native/results.md).

The run used the default `maxHeartbeats` of 200,000 and `certified.kernelShare` of 10.
The first kernel decision gets 10 percent of the heartbeat budget. If it stops at its limit
and the C routes leave the goal open, the tactic can try kernel decision again with the full
budget. At this commit the runner classified proofs by the constants in their terms.
The current runner reads the route recorded by the tactic.

[`run.py`](run.py) checks each goal as `theorem auditGoal : … := by certified_decide` in a file
of its own, at the default maxHeartbeats 200000 and a recursion depth limit of 4,000. By default each Lean
process runs in its own `systemd-run --user --scope` with a memory cap (16 GB by default), at
most two at a time. A goal is proved when Lean reports no error and `auditGoal` depends on no
axiom other than `propext`, `Classical.choice` and `Quot.sound`. The route is the
one that `certified_decide` recorded: `decide` (Lean's kernel decision, with no claim about C
code), `run` (the run route) or `kernel` (the kernel route).

```bash
python3 audit/decide/run.py run --slice <slice>   # writes results.json and results.md
python3 audit/decide/run.py run --resume          # runs the goals without a result
python3 audit/decide/run.py check                 # results agree with corpus.json
```

All 124 rows were measured afresh with `--plain --jobs 1`, one goal per 36 GB allocation.
Each row records its processor in `cpu`. The counts above compare proof outcomes only.
In this mode the scheduler enforces memory limits, so `--memory` has no effect. The runner
skips launch waits and samples process group CPU time and resident memory from `/proc`.
Peak RSS is the highest sample. The limits are 600 CPU seconds and 2,400 wall seconds.
The native runner starts these budgets at the target tactic. The closed-goal runner counts
the entire process group from launch. In plain mode `--jobs` also permits more than two
concurrent goals if the allocation has sufficient memory.

The runner writes both files after each goal. `--min-available-gb` and `--max-busy` hold each
launch until the machine has the memory and idle CPU time.

[`results.md`](results.md) is the table of [`results.json`](results.json), which records the
commit of the run and the time and peak memory of each goal. The runner refuses a checkout with
uncommitted Lean files, and `--resume` or `--only` on results of another commit.
