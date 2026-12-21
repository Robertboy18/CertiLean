# `certified_decide` on closed goals of Lean's tests

[`corpus.json`](corpus.json) holds the 124 single-line goals of the form
`example : … := by native_decide` of seven test files of Lean 4.37.0
([tests/elab](https://github.com/leanprover/lean4/tree/8ace68f13a4e75a6379035dc8cb6366221ca8c1d/tests/elab)),
with the imports and `open` lines each file needs. Each goal is expected to be proved, except
the eight goals of `1985`, which are labeled impossible with the reason, and the goals labeled
heartbeats, which reach the heartbeat limit at the default maxHeartbeats 200000. Those have the
reason too, and the exact first line of Lean's error as `message`. At the default maxHeartbeats
200000, 90 goals are proved (16 on the run route, 74 on the kernel route), 26 reach the heartbeat
limit and 8 are impossible ([results.md](results.md)).

[`run.py`](run.py) checks each goal as `theorem auditGoal : … := by certified_decide` in a file
of its own, at the default maxHeartbeats 200000 and a recursion depth limit of 4,000. Each Lean
process runs in its own `systemd-run --user --scope` with a memory cap (16 GB by default), at
most two at a time. A goal is proved when Lean reports no error and `auditGoal` depends on no
axiom other than `propext`, `Classical.choice` and `Quot.sound`. The route is read from the
proof term: `Replay.of_checkRounds` (the run route) or `TotalCorrect.of_totalCorrect_true` (the
kernel route).

```bash
python3 audit/decide/run.py run --slice <slice>   # writes results.json and results.md
python3 audit/decide/run.py run --resume          # runs the goals without a result
python3 audit/decide/run.py check                 # results agree with corpus.json
```

The runner writes both files after each goal. `--min-available-gb` and `--max-busy` hold each
launch until the machine has the memory and idle CPU time.

[`results.md`](results.md) is the table of [`results.json`](results.json), which records the
commit of the run and the time and peak memory of each goal. The runner refuses a checkout with
uncommitted Lean files, and `--resume` or `--only` on results of another commit.
