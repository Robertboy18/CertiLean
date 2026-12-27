# `certified_decide` on goals that `native_decide` proves

Written by `python3 run.py report` from the results files in this directory. Each goal runs in a Lean process of its own and is stopped after 600 s of CPU time. Public goals keep the options of their source files, and the goals from Lean's own tests of `native_decide` (the controls) have Lean's defaults. [How to run it](../README.md).

| Tactic | Results | Measured code | Processor |
| --- | --- | --- | --- |
| `native_decide` | [results-native-decide.json](results-native-decide.json) | Lean 4.37.0 | Intel(R) Xeon(R) Platinum 8275CL CPU @ 3.00GHz |
| `decide +kernel` | [results-kernel.json](results-kernel.json) | Lean 4.37.0 | Intel(R) Xeon(R) Platinum 8275CL CPU @ 3.00GHz |
| `certified_decide` | [results-default.json](results-default.json) | 2026-12-26, `e345e7145eab4148` (474 goals) | Intel(R) Xeon(R) Platinum 8275CL CPU @ 3.00GHz |
| `certified_decide +fast` | [results-fast.json](results-fast.json) | 2026-12-26, `e345e7145eab4148` (474 goals) | Intel(R) Xeon(R) Platinum 8275CL CPU @ 3.00GHz |
| `certified_decide (share := 0)` | [results-c.json](results-c.json) | 2026-12-26, `352158feb75ebb4b` (405 goals); 2026-12-26, `18a21178e9cc50c1` (69 goals) | Intel(R) Xeon(R) Platinum 8275CL CPU @ 3.00GHz |

For `certified_decide`, the measured code is a hash of the modules of this repository that the tactic imports, without their comments. `python3 run.py code` prints it for a checkout. `native_decide` and `decide +kernel` are tactics of Lean itself.

The default and `+fast` rows measure code hash `e345e7145eab4148` from `5e4f218745`. The `(share := 0)` and `+native` rows measure older code. These measurements predate the check of the type and freshness of native axioms. The saved `native_decide` rows do not establish freshness.

Some goals of `(share := 0)` ran on an earlier version, `18a21178e9cc50c1`, which differs from `352158feb75ebb4b` in one file, [`CertiLean/Tactic/Decide/Source.lean`](../../../CertiLean/Tactic/Decide/Source.lean). In the newer one a goal that rewriting turns into a false one counts as false only with a checked proof that the two are equal, and the rewriting rules also apply in a file that has a lemma of the same name. Only goals with such a rule and false goals can end differently. These 26 public goals and all 124 controls ran on the newer version.

## Goals proved

`native_decide` proves every goal of the benchmark. The table leaves out those that are [false or have no known proof](#goals-that-do-not-count).

| Goals | `native_decide` | `decide +kernel` | `certified_decide` | `certified_decide +fast` | `certified_decide (share := 0)` |
| --- | ---: | ---: | ---: | ---: | ---: |
| Public goals | 312 / 312 | 216 / 312 | 290 / 312 | 290 / 312 | 125 / 312 |
| First 92 public goals | 88 / 88 | 61 / 88 | 82 / 88 | 82 / 88 | 41 / 88 |
| of these, outside Lean and Mathlib | 55 / 55 | 42 / 55 | 49 / 55 | 49 / 55 | 17 / 55 |
| The other 258 public goals | 224 / 224 | 155 / 224 | 208 / 224 | 208 / 224 | 84 / 224 |
| of these, 157 never used to develop the tactic | 136 / 136 | 96 / 136 | 124 / 136 | 124 / 136 | 33 / 136 |
| Lean's own tests | 116 / 116 | 33 / 116 | 116 / 116 | 116 / 116 | 116 / 116 |

![Eligible public goals proved and routes taken by the default tactic](goals.svg)

Of the goals never used to develop the tactic, 104 lie in a file that also has a goal we used, and `certified_decide` proves 94 of these. It proves 30 of the 32 from other files.

## Replacement by project

A use counts as replaced when the default tactic proves every sampled goal at that source location. This column includes all sampled uses, even those with an excluded goal. The goal counts omit [excluded goals](#goals-that-do-not-count). Samples cover selected files in each project.

Times are median CPU milliseconds for the tactic and kernel check on the same goals solved by all three tactics. Imports and failures are excluded from these medians. See [Cost](#cost) for the cost of unsuccessful attempts.

![Share of uses replaced by project](replacement.svg)

![Cumulative share of matched proofs by CPU time](timing.svg)

| Project | Uses replaced | Eligible goals | Default | +fast | Timed goals | Native ms | Default ms | +fast ms |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| All projects | 284 / 344 | 312 | 290 | 290 | 290 | 13.3 | 50.0 | 50.0 |
| [lean4](https://github.com/leanprover/lean4) | 92 / 114 | 100 | 95 | 95 | 95 | 15.1 | 50.0 | 50.0 |
| [leanprover/LNSym](https://github.com/leanprover/LNSym) | 41 / 41 | 41 | 41 | 41 | 41 | 15.7 | 40.0 | 40.0 |
| [cedar-policy/cedar-spec](https://github.com/cedar-policy/cedar-spec) | 16 / 16 | 16 | 16 | 16 | 16 | 20.0 | 3,765.0 | 3,830.0 |
| [mathlib4](https://github.com/leanprover-community/mathlib4) | 5 / 13 | 8 | 8 | 8 | 8 | 9.0 | 81,935.5 | 78,570.0 |
| [arr-research/arr-research.github.io](https://github.com/arr-research/arr-research.github.io) | 11 / 15 | 11 | 11 | 11 | 11 | 11.6 | 77.5 | 72.9 |
| [V-Sekai-archive/interactor-tool-godot-curvenet](https://github.com/V-Sekai-archive/interactor-tool-godot-curvenet) | 14 / 14 | 14 | 14 | 14 | 14 | 17.8 | 775.0 | 850.0 |
| [O6lvl4/lean-lang-sandbox](https://github.com/O6lvl4/lean-lang-sandbox) | 11 / 11 | 11 | 11 | 11 | 11 | 10.2 | 30.0 | 30.7 |
| [cirosantilli/project-euler-solutions](https://github.com/cirosantilli/project-euler-solutions) | 11 / 11 | 11 | 11 | 11 | 11 | 10.0 | 30.0 | 30.0 |
| [Brahmastra-Labs/logicaffeine](https://github.com/Brahmastra-Labs/logicaffeine) | 9 / 10 | 10 | 9 | 9 | 9 | 12.5 | 50.0 | 40.0 |
| [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures) | 9 / 9 | 9 | 9 | 9 | 9 | 10.0 | 20.0 | 20.0 |
| [SurmountSystems/beastdb](https://github.com/SurmountSystems/beastdb) | 8 / 8 | 8 | 8 | 8 | 8 | 13.0 | 27.5 | 30.0 |
| [V-Sekai-fire/interactor-drape-guest](https://github.com/V-Sekai-fire/interactor-drape-guest) | 8 / 8 | 8 | 8 | 8 | 8 | 12.2 | 65.1 | 65.3 |
| [V-Sekai/TOOL_cloth_dynamics](https://github.com/V-Sekai/TOOL_cloth_dynamics) | 8 / 8 | 8 | 8 | 8 | 8 | 10.8 | 66.5 | 76.9 |
| [yanyanzheng96/VeriWorld-release](https://github.com/yanyanzheng96/VeriWorld-release) | 0 / 8 | 0 | 0 | 0 | 0 | — | — | — |
| [sergei-shteiner/differential-symmetric-max-tsp](https://github.com/sergei-shteiner/differential-symmetric-max-tsp) | 1 / 7 | 7 | 1 | 1 | 1 | 12.4 | 64,240.0 | 69,210.0 |
| [elliotglazer/busy-beaver](https://github.com/elliotglazer/busy-beaver) | 4 / 5 | 5 | 4 | 4 | 4 | 30.6 | 59,630.0 | 103,800.0 |
| [ChurilovMaksim/BGS](https://github.com/ChurilovMaksim/BGS) | 4 / 4 | 4 | 4 | 4 | 4 | 25.0 | 45.5 | 42.8 |
| [MoonshotAI/TCSExam](https://github.com/MoonshotAI/TCSExam) | 3 / 4 | 4 | 3 | 3 | 3 | 10.0 | 372.9 | 370.0 |
| [aomussi/perfect-cuboid-lean](https://github.com/aomussi/perfect-cuboid-lean) | 0 / 4 | 4 | 0 | 0 | 0 | — | — | — |
| [hardenedlinux/cedar-poo-spec](https://github.com/hardenedlinux/cedar-poo-spec) | 4 / 4 | 4 | 4 | 4 | 4 | 21.9 | 139.3 | 128.0 |
| [sharmaeklavya2/lean-projects](https://github.com/sharmaeklavya2/lean-projects) | 4 / 4 | 4 | 4 | 4 | 4 | 31.2 | 27.6 | 30.4 |
| [spitters/catcrypt-compiler](https://github.com/spitters/catcrypt-compiler) | 4 / 4 | 4 | 4 | 4 | 4 | 12.8 | 35.0 | 30.0 |
| [csells/freecell-verified](https://github.com/csells/freecell-verified) | 0 / 3 | 3 | 0 | 0 | 0 | — | — | — |
| [guoshaoyang-pku/lean-poincare](https://github.com/guoshaoyang-pku/lean-poincare) | 3 / 3 | 3 | 3 | 3 | 3 | 15.4 | 31.8 | 31.6 |
| [plasma-ai/erdos](https://github.com/plasma-ai/erdos) | 2 / 3 | 2 | 2 | 2 | 2 | 11.6 | 22.4 | 28.5 |
| [tacogips/raven](https://github.com/tacogips/raven) | 3 / 3 | 3 | 3 | 3 | 3 | 14.8 | 34.7 | 24.3 |
| [IT-Help-San-Diego/tetrasemaphore](https://github.com/IT-Help-San-Diego/tetrasemaphore) | 2 / 2 | 2 | 2 | 2 | 2 | 16.1 | 56.0 | 55.6 |
| [lecopivo/NumLean](https://github.com/lecopivo/NumLean) | 2 / 2 | 2 | 2 | 2 | 2 | 15.0 | 65.0 | 50.1 |
| [noodlemind/pstack-plugin](https://github.com/noodlemind/pstack-plugin) | 2 / 2 | 2 | 2 | 2 | 2 | 11.8 | 33.1 | 31.7 |
| [SNAPKITTYWEST/aes-formal](https://github.com/SNAPKITTYWEST/aes-formal) | 1 / 1 | 1 | 1 | 1 | 1 | 4.6 | 20.0 | 10.0 |
| [Tialo/skills](https://github.com/Tialo/skills) | 1 / 1 | 1 | 1 | 1 | 1 | 10.0 | 26.1 | 30.0 |
| [math-proof/lemma](https://github.com/math-proof/lemma) | 0 / 1 | 1 | 0 | 0 | 0 | — | — | — |
| [qqq-wisc/tzap](https://github.com/qqq-wisc/tzap) | 1 / 1 | 1 | 1 | 1 | 1 | 10.0 | 30.0 | 30.0 |

## Routes

The direct check, symbolic evaluation and rewriting prove the goal in Lean. The C routes prove it from [certified C](../../../docs/COVERAGE.md#how-the-decision-proof-works): the root route from the function of the whole decision, the run route from one run of a function that takes the literals of the goal.

| Goals and tactic | direct check | symbolic evaluation | rewriting | C, root route | C, run route |
| --- | ---: | ---: | ---: | ---: | ---: |
| Public goals, `certified_decide` | 208 | 70 | 12 | 0 | 0 |
| First 92 public goals, `certified_decide` | 60 | 21 | 1 | 0 | 0 |
| of these, outside Lean and Mathlib, `certified_decide` | 41 | 7 | 1 | 0 | 0 |
| The other 258 public goals, `certified_decide` | 148 | 49 | 11 | 0 | 0 |
| of these, 157 never used to develop the tactic, `certified_decide` | 92 | 27 | 5 | 0 | 0 |
| Lean's own tests, `certified_decide` | 32 | 76 | 8 | 0 | 0 |
| Public goals, `certified_decide +fast` | 208 | 70 | 12 | 0 | 0 |
| First 92 public goals, `certified_decide +fast` | 60 | 21 | 1 | 0 | 0 |
| of these, outside Lean and Mathlib, `certified_decide +fast` | 41 | 7 | 1 | 0 | 0 |
| The other 258 public goals, `certified_decide +fast` | 148 | 49 | 11 | 0 | 0 |
| of these, 157 never used to develop the tactic, `certified_decide +fast` | 92 | 27 | 5 | 0 | 0 |
| Lean's own tests, `certified_decide +fast` | 32 | 76 | 8 | 0 | 0 |
| Public goals, `certified_decide (share := 0)` | 0 | 0 | 0 | 114 | 11 |
| First 92 public goals, `certified_decide (share := 0)` | 0 | 0 | 0 | 38 | 3 |
| of these, outside Lean and Mathlib, `certified_decide (share := 0)` | 0 | 0 | 0 | 16 | 1 |
| The other 258 public goals, `certified_decide (share := 0)` | 0 | 0 | 0 | 76 | 8 |
| of these, 157 never used to develop the tactic, `certified_decide (share := 0)` | 0 | 0 | 0 | 33 | 0 |
| Lean's own tests, `certified_decide (share := 0)` | 0 | 0 | 0 | 100 | 16 |

## Cost

CPU seconds of the tactic with the kernel check of its proof, and peak memory in MiB of the whole process, with the imports. The columns have the least value that half of the goals, nine in ten and all of them do not exceed, rounded up. When the memory of a run was not recorded, the memory columns leave it out and say how many goals they have.

| Goals and tactic | Goals | CPU, half | nine in ten | all | Memory, half | nine in ten | all |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Public goals, `native_decide`, proved | 312 | 0.014 | 0.033 | 341 | 1,969 | 2,439 | 5,507 |
| Public goals, `decide +kernel`, proved | 216 | 0.018 | 0.760 | 149 | 2,000 | 3,373 | 16,681 |
| Public goals, `decide +kernel`, not proved | 96 | 0.020 | 0.430 | 495 | 1,995 | 3,054 | 36,864 |
| Public goals, `certified_decide`, proved | 290 | 0.050 | 3.9 | 431 | 2,000 | 2,841 | 16,664 |
| Public goals, `certified_decide`, not proved | 22 | 171 | 601 | 601 | 3,358 (15 goals) | 7,902 | 8,047 |
| Public goals, `certified_decide +fast`, proved | 290 | 0.050 | 4.1 | 197 | 2,000 | 2,828 | 16,739 |
| Public goals, `certified_decide +fast`, not proved | 22 | 28.0 | 601 | 601 | 2,129 (17 goals) | 3,332 | 3,332 |
| Public goals, `certified_decide (share := 0)`, proved | 125 | 14.3 | 127 | 470 | 2,647 | 8,090 | 21,121 |
| Public goals, `certified_decide (share := 0)`, not proved | 187 | 122 | 601 | 601 | 3,657 (161 goals) | 7,725 | 9,578 |
| Lean's own tests, `native_decide`, proved | 116 | 0.020 | 0.030 | 0.055 | 1,984 | 1,989 | 1,995 |
| Lean's own tests, `decide +kernel`, proved | 33 | 0.014 | 0.020 | 0.020 | 1,969 | 1,974 | 1,975 |
| Lean's own tests, `decide +kernel`, not proved | 83 | 0.012 | 0.020 | 98.0 | 1,970 | 1,974 | 10,204 |
| Lean's own tests, `certified_decide`, proved | 116 | 0.080 | 0.300 | 0.650 | 1,986 | 1,997 | 2,003 |
| Lean's own tests, `certified_decide +fast`, proved | 116 | 0.080 | 0.310 | 0.620 | 1,989 | 2,000 | 2,006 |
| Lean's own tests, `certified_decide (share := 0)`, proved | 116 | 35.9 | 96.4 | 170 | 3,259 | 5,616 | 8,936 |

## What stops `certified_decide`

Nothing rules out a proof in Lean of these goals, and most are only too large for the limits today. The results files have the messages of the other tactics too.

| Goal | Outcome | What stopped it |
| --- | --- | --- |
| `sergei-shteiner__differential-symmetric-max-tsp/upper-bound/4699111-4718592-parity-graph/rewired.lean#3.0` | failed | direct check: the kernel does not reduce the decision to `true`, and the search for the constant that stops it needs more than 20000 heartbeats (option `maxHear…; symbolic evaluation: the recursion is deeper than 65536; rewriting: more than 20000 heartbeats (option `maxHeartbeats`); rewriting: the recursion is deeper than 65536; C: certify rejects the root RewiredPredicate.score_total.certified_decide_1: S (selection): the kernel rejects the readiness check: (kernel) deep recursion dete… |
| `csells__freecell-verified/Examples/Ms32000/Chunk05.lean#0.0` | failed | direct check: stopped at `String.splitOnAux`, which is defined by well-founded recursion; symbolic evaluation: the recursion is deeper than 65536; rewriting: no rule applies; C: certify rejects the root FreeCell.Examples.Ms32000.chunk05.certified_decide_1: R (record): too large: FreeCell.Examples.Ms32000.chunk05.certified_decide_1 ha… |
| `MoonshotAI__TCSExam/tasks/construction/graph-tsp-gap/solution/Basic.lean#0.0` | timeout | no result within 600 s of CPU time |
| `csells__freecell-verified/Examples/Ms32000/Chunk06.lean#0.0` | failed | direct check: stopped at `String.splitOnAux`, which is defined by well-founded recursion; symbolic evaluation: the recursion is deeper than 65536; rewriting: no rule applies; C: certify rejects the root FreeCell.Examples.Ms32000.chunk06.certified_decide_1: R (record): too large: FreeCell.Examples.Ms32000.chunk06.certified_decide_1 ha… |
| `aomussi__perfect-cuboid-lean/CuboidCurves/CuspCounting.lean#1.0` | failed | direct check: the kernel does not reduce the decision to `true`, and the search for the constant that stops it needs more than 20000 heartbeats (option `maxHear…; symbolic evaluation: more than 200000 heartbeats (option `maxHeartbeats`); rewriting: no rule applies; C: certify rejects the root _private.Goal.0.CuboidCurves.Cusps.lambdaCuspTable_size.certified_decide_1: S (selection): no fragment accepts the body of _private.… |
| `aomussi__perfect-cuboid-lean/CuboidCurves/GeodesicSample.lean#0.0` | failed | rewriting: more than 20000 heartbeats (option `maxHeartbeats`); direct check: stopped at `EuclideanDomain.gcd`, which is defined by well-founded recursion; symbolic evaluation: more than 200000 heartbeats (option `maxHeartbeats`); rewriting: more than 200000 heartbeats (option `maxHeartbeats`); C: certify rejects the root CuboidCurves.GeodesicSample.sweep_data.certified_decide_1: S (selection): no fragment accepts the body of CuboidCurves.GeodesicSampl… |
| `sergei-shteiner__differential-symmetric-max-tsp/upper-bound/4699111-4718592-parity-graph/rewired.lean#2.0` | failed | rewriting: the rules leave `(RewiredPredicate.rows.all fun x => x.snd &&& x.fst == x.snd && RewiredPredicate.edges.all fun x_1 …` (direct check: stopped at `Str…; direct check: stopped at `String.splitOnAux`, which is defined by well-founded recursion; symbolic evaluation: the recursion is deeper than 65536; C: certify rejects the root RewiredPredicate.independent_witnesses.certified_decide_1: S (selection): the kernel rejects the readiness check: (kernel) deep recu… |
| `sergei-shteiner__differential-symmetric-max-tsp/upper-bound/14520871599-14581760000-two-values/graph_certificate.lean#0.0` | timeout | no result within 600 s of CPU time |
| `elliotglazer__busy-beaver/research-notes/nf-replication-20261119/NF_AxCount_194/lean/upstream/P196CarryFinite.lean#0.0` | timeout | no result within 600 s of CPU time |
| `lean4/tests/verif/Verif/runtime/RC.lean#2.0` | failed | direct check: stopped at `System.Platform.numBits`, the word size of the platform (32 or 64); symbolic evaluation: ended without a message; rewriting: no rule applies; C: certify rejects the root _example.certified_decide_1: S (selection): no fragment accepts the body of _example.certified_decide_1:…; C, with the literals as parameters: the decision function has no total correctness certificate: the counted route states no total; _example.certified_decide_1.c… |
| `Brahmastra-Labs__logicaffeine/crates/logicaffeine_tests/tests/fixtures/lean_semantics/LN_NativeDecide.lean#4.0` | timeout | no result within 600 s of CPU time |
| `lean4/tests/verif/Verif/runtime/RC.lean#1.0` | failed | direct check: stopped at `System.Platform.numBits`, the word size of the platform (32 or 64); symbolic evaluation: ended without a message; rewriting: no rule applies; C: certify rejects the root _example.certified_decide_1: G (residual): callee: the body validator leaves 1 hole in the body of _example.certified_decide_1 (witn…; C, with the literals as parameters: the decision function has no total correctness certificate: the counted route states no total; _example.certified_decide_1.c… |
| `lean4/tests/verif/Verif/runtime/RC.lean#0.0` | failed | direct check: stopped at `System.Platform.numBits`, the word size of the platform (32 or 64); symbolic evaluation: ended without a message; rewriting: no rule applies; C: certify rejects the root _example.certified_decide_1: S (selection): no fragment accepts the body of _example.certified_decide_1:…; C, with the literals as parameters: the decision function has no total correctness certificate: the counted route states no total; _example.certified_decide_1.c… |
| `csells__freecell-verified/Examples/Ms32000/Chunk09.lean#0.0` | failed | direct check: stopped at `String.splitOnAux`, which is defined by well-founded recursion; symbolic evaluation: the recursion is deeper than 65536; rewriting: no rule applies; C: certify rejects the root FreeCell.Examples.Ms32000.chunk09.certified_decide_1: R (record): too large: FreeCell.Examples.Ms32000.chunk09.certified_decide_1 ha… |
| `sergei-shteiner__differential-symmetric-max-tsp/upper-bound/4699111-4718592-parity-graph/rewired.lean#0.0` | failed | rewriting: more than 20000 heartbeats (option `maxHeartbeats`); direct check: stopped at `String.splitOnAux`, which is defined by well-founded recursion; symbolic evaluation: the recursion is deeper than 65536; rewriting: the rules leave `RewiredPredicate.edges.length = 45 ∧ RewiredPredicate.rows.length = 2048 ∧ (RewiredPredicate.edges.…` (direct check: stopped at `Str…; C: certify rejects the root RewiredPredicate.dimensions.certified_decide_1: S (selection): the kernel rejects the readiness check: (kernel) deep recursion detec… |
| `aomussi__perfect-cuboid-lean/CuboidCurves/CuspCounting.lean#2.0` | failed | rewriting: no rule applies; direct check: the kernel does not reduce the decision to `true`, and the search for the constant that stops it needs more than 20000 heartbeats (option `maxHear…; symbolic evaluation: more than 200000 heartbeats (option `maxHeartbeats`); C: (deterministic) timeout at `whnf`, maximum number of heartbeats (200000) has been reached |
| `lean4/tests/verif/Verif/runtime/RC.lean#5.0` | failed | direct check: stopped at `System.Platform.numBits`, the word size of the platform (32 or 64); symbolic evaluation: ended without a message; rewriting: no rule applies; C: certify rejects the root _example.certified_decide_1: S (selection): no fragment accepts the body of _example.certified_decide_1:… |
| `math-proof__lemma/Theorem/v1/Atlas/NumberTheoryI/code/GroupCounts/Part2.lean#0.0` | timeout | no result within 600 s of CPU time |
| `sergei-shteiner__differential-symmetric-max-tsp/upper-bound/14520871599-14581760000-two-values/graph_certificate.lean#1.0` | timeout | no result within 600 s of CPU time |
| `aomussi__perfect-cuboid-lean/CuboidCurves/CuspCounting.lean#0.0` | failed | rewriting: no rule applies; direct check: the kernel does not reduce the decision to `true`, and the search for the constant that stops it needs more than 20000 heartbeats (option `maxHear…; symbolic evaluation: more than 200000 heartbeats (option `maxHeartbeats`); C: `_private.Goal.0.CuboidCurves.Cusps.cusp_image_table.certified_decide_1.certified.evaluation_eq`: (deterministic) timeout at `isDefEq`, maximum number of hea… |
| `sergei-shteiner__differential-symmetric-max-tsp/upper-bound/14520871599-14581760000-two-values/graph_certificate.lean#2.0` | timeout | no result within 600 s of CPU time |
| `lean4/tests/verif/Verif/runtime/RC.lean#4.0` | failed | direct check: stopped at `System.Platform.numBits`, the word size of the platform (32 or 64); symbolic evaluation: ended without a message; rewriting: no rule applies; C: certify rejects the root _example.certified_decide_1: S (selection): no fragment accepts the body of _example.certified_decide_1:…; C, with the literals as parameters: the decision function has no total correctness certificate: the counted route states no total; _example.certified_decide_1.c… |

## `certified_decide +native`

This mode runs the executable of a compiled goal and trusts the run. On the first 41 public goals that count, it proves [6](results-native.json) (2026-12-26, `0356d1df430199d1` (43 goals)), in 27.8 to 30.2 s of CPU time each. Such a proof uses the axiom of its run besides `propext`, `Classical.choice` and `Quot.sound`.

## Goals that do not count

`native_decide` proves these too. They are false for their Lean definitions, or they compute with partial or opaque operations, for which Lean 4.37.0 states no equation, so we know of no proof:

- `lean4/tests/elab/nativeReflBackdoor.lean#0.0`: false: it says `f true = false` for `def f b := b`; `native_decide` runs the replacement that `implemented_by` names, and the kernel proves the negation.
- `lean4/tests/elab/dynamic.lean#0.0`, `lean4/tests/elab/dynamic.lean#1.0`: `Dynamic.mk` and `Dynamic.get?` are opaque (Init/Dynamic.lean), and Lean states no theorem about them.
- `mathlib4/MathlibTest/Algebra/Polynomial.lean#1.0`, `mathlib4/MathlibTest/Algebra/Polynomial.lean#7.0`, `mathlib4/MathlibTest/Algebra/Polynomial.lean#11.0`, `mathlib4/MathlibTest/Algebra/Polynomial.lean#14.0`, `mathlib4/MathlibTest/Algebra/Polynomial.lean#9.0`, `mathlib4/MathlibTest/Algebra/Polynomial.lean#16.0`, `mathlib4/MathlibTest/Algebra/Polynomial.lean#10.0`, `mathlib4/MathlibTest/Algebra/Polynomial.lean#13.0`: needs the string that `Std.Format.be` prints, a private partial definition of Init/Data/Format/Basic.lean of which Lean states no equation.
- `lean4/tests/elab/1985.lean#4.0`, `lean4/tests/elab/1985.lean#7.0`, `lean4/tests/elab/1985.lean#0.0`, `lean4/tests/elab/1985.lean#6.0`, `lean4/tests/elab/1985.lean#5.0`, `lean4/tests/elab/1985.lean#1.0`, `controls/1985:9`, `controls/1985:10`, `controls/1985:14`, `controls/1985:15`, `controls/1985:16`, `controls/1985:17`: needs the JSON parser, whose loop `Lean.Json.Parser.anyCore` is a partial definition of which Lean states no equation.
- `arr-research__arr-research.github.io/papers/2026/10/4C/ARR-2026-4CFDWEQNKA9F69BX/versions/v2/supplement/Green22.lean#6.0`, `arr-research__arr-research.github.io/papers/2026/10/4C/ARR-2026-4CFDWEQNKA9F69BX/versions/v2/supplement/Green22.lean#9.0`, `arr-research__arr-research.github.io/papers/2026/10/4C/ARR-2026-4CFDWEQNKA9F69BX/versions/v2/supplement/Green22.lean#8.0`, `arr-research__arr-research.github.io/papers/2026/10/4C/ARR-2026-4CFDWEQNKA9F69BX/versions/v2/supplement/Green22.lean#7.0`: needs the value of `search`, a partial definition of the file, and Lean states no equation for it.
- `yanyanzheng96__VeriWorld-release/veriworld/benchmark/computational_physics/drop_to_target/lean_verify/DropToTarget.lean#1.0`, `yanyanzheng96__VeriWorld-release/veriworld/benchmark/computational_physics/drop_to_target/lean_verify/DropToTarget.lean#0.0`, `yanyanzheng96__VeriWorld-release/veriworld/benchmark/computational_physics/drop_to_target/lean_verify/DropToTarget.lean#5.0`, `yanyanzheng96__VeriWorld-release/veriworld/benchmark/computational_physics/drop_to_target/lean_verify/DropToTarget.lean#9.0`, `yanyanzheng96__VeriWorld-release/veriworld/benchmark/computational_physics/drop_to_target/lean_verify/DropToTarget.lean#6.0`, `yanyanzheng96__VeriWorld-release/veriworld/benchmark/computational_physics/drop_to_target/lean_verify/DropToTarget.lean#3.0`, `yanyanzheng96__VeriWorld-release/veriworld/benchmark/computational_physics/drop_to_target/lean_verify/DropToTarget.lean#4.0`, `yanyanzheng96__VeriWorld-release/veriworld/benchmark/computational_physics/drop_to_target/lean_verify/DropToTarget.lean#2.0`: needs values of `Float.sin` and `Float.cos`, which are opaque (Init/Data/Float/Float.lean), and Lean states no theorem about them.
- `lean4/tests/elab/1985.lean#2.0`, `lean4/tests/elab/1985.lean#3.0`, `controls/1985:12`, `controls/1985:13`: needs the string that `Format.pretty` makes from the `Format` of `Lean.Json.render`, a partial definition of Lean/Data/Json/Printer.lean of which Lean states no equation.
- `lean4/tests/elab/reduce1.lean#0.0`, `lean4/tests/elab/reduce1.lean#1.0`: needs a value of `fact`, a partial definition of the file, and Lean states no equation for it.
- `lean4/tests/elab/dynamic.lean#2.0`: `Dynamic.mk` and `Dynamic.typeName` are opaque (Init/Dynamic.lean), and Lean states no theorem about them.
- `plasma-ai__erdos/lean/scripts/selftest/source_swaps_code.lean#0.0`: false: it says `probeSeven 0 = true` for `def probeSeven n := n == 7`; a command of the file replaces the compiled code of `probeSeven` by that of another function, and the kernel proves the negation.
- `lean4/tests/elab/subexpr.lean#0.0`, `lean4/tests/elab/subexpr.lean#1.0`, `lean4/tests/elab/subexpr.lean#2.0`: needs a value of `Lean.SubExpr.Pos.foldl`, a partial definition of Lean/SubExpr.lean of which Lean states no equation.

`certified_decide` proves the negation of 2 of these goals: `lean4/tests/elab/nativeReflBackdoor.lean#0.0` and `plasma-ai__erdos/lean/scripts/selftest/source_swaps_code.lean#0.0`.

## Where the public goals come from

Lean's `tests/` and Mathlib's `MathlibTest/` are taken whole. The first 1,000 results of GitHub's code search for `native_decide` in Lean files lie in 289 other repositories. In a random order (seed 20261221), 62 of them were looked at until 30 had a file with uses whose imports exist on Lean 4.37.0. 5 more were chosen by name. Of a repository, at most 3 files were taken at random, or 8 of one chosen by name.

`native_decide` proves 609 goals there, from 544 uses. It fails on 69 others, which [corpus.json](corpus.json) lists with its message: 45 need a definition that does not compile on Lean 4.37.0, 16 are false, and 8 are not closed or do not compile. The list has 1 more, which `native_decide` proves. It has a universe parameter, and this runner takes none.

Of a use, at most 4 goals were taken at random, and of a file at most 8. A hash of its name puts each goal in a fixed order. The first 92 goals of that order were measured while the tactic was developed. The next 60 and the last 198 were listed in [goals.json](goals.json) before `certified_decide` was run on them. Later we also worked on some of the 60. 31 of these 258 are also controls, since the same line of a test file of Lean was taken twice. So the goals never used to develop the tactic are the last 198 without the 23 that are controls and 18 more with the statement of an earlier goal.

A file is read when its imports build on Lean 4.37.0.

| Project | Commit | Files | Files read / taken | Goals |
| --- | --- | --- | ---: | ---: |
| [lean4](https://github.com/leanprover/lean4) | `8ace68f13a` | every file of tests/ with a native_decide use | 41 / 41 | 223 |
| [mathlib4](https://github.com/leanprover-community/mathlib4) | `b19a33db33` | every file of MathlibTest/ with a native_decide use | 3 / 3 | 68 |
| [strata-org__Strata](https://github.com/strata-org/Strata) | `f4cb732617` | 3 of the 4 files with uses and resolvable imports, at random (seed 20261221/strata-org/Strata) | 0 / 3 | 0 |
| [qqq-wisc__tzap](https://github.com/qqq-wisc/tzap) | `09964fcd10` | 3 of the 4 files with uses and resolvable imports, at random (seed 20261221/qqq-wisc/tzap) | 1 / 3 | 1 |
| [math-proof__lemma](https://github.com/math-proof/lemma) | `cd8b073e5a` | 3 of the 28 files with uses and resolvable imports, at random (seed 20261221/math-proof/lemma) | 1 / 3 | 1 |
| [arr-research__arr-research.github.io](https://github.com/arr-research/arr-research.github.io) | `17b32c8158` | 3 of the 6 files with uses and resolvable imports, at random (seed 20261221/arr-research/arr-research.github.io) | 3 / 3 | 17 |
| [tacogips__raven](https://github.com/tacogips/raven) | `2edbba0598` | 3 of the 3 files with uses and resolvable imports, at random (seed 20261221/tacogips/raven) | 3 / 3 | 3 |
| [plasma-ai__erdos](https://github.com/plasma-ai/erdos) | `5c555a89c6` | 3 of the 3 files with uses and resolvable imports, at random (seed 20261221/plasma-ai/erdos) | 3 / 3 | 3 |
| [SNAPKITTYWEST__aes-formal](https://github.com/SNAPKITTYWEST/aes-formal) | `2ed3d33034` | 3 of the 7 files with uses and resolvable imports, at random (seed 20261221/SNAPKITTYWEST/aes-formal) | 3 / 3 | 1 |
| [guoshaoyang-pku__lean-poincare](https://github.com/guoshaoyang-pku/lean-poincare) | `c67d9a4986` | 3 of the 52 files with uses and resolvable imports, at random (seed 20261221/guoshaoyang-pku/lean-poincare) | 3 / 3 | 3 |
| [yanyanzheng96__VeriWorld-release](https://github.com/yanyanzheng96/VeriWorld-release) | `118fe3ad21` | 3 of the 3 files with uses and resolvable imports, at random (seed 20261221/yanyanzheng96/VeriWorld-release) | 3 / 3 | 10 |
| [aomussi__perfect-cuboid-lean](https://github.com/aomussi/perfect-cuboid-lean) | `c95c2665b4` | 3 of the 18 files with uses and resolvable imports, at random (seed 20261221/aomussi/perfect-cuboid-lean) | 2 / 3 | 4 |
| [lecopivo__NumLean](https://github.com/lecopivo/NumLean) | `2d54625a2a` | 3 of the 9 files with uses and resolvable imports, at random (seed 20261221/lecopivo/NumLean) | 1 / 3 | 2 |
| [V-Sekai-archive__interactor-tool-godot-curvenet](https://github.com/V-Sekai-archive/interactor-tool-godot-curvenet) | `85de1be632` | 3 of the 40 files with uses and resolvable imports, at random (seed 20261221/V-Sekai-archive/interactor-tool-godot-curvenet) | 3 / 3 | 51 |
| [SurmountSystems__beastdb](https://github.com/SurmountSystems/beastdb) | `9f24be4f6e` | 2 of the 2 files with uses and resolvable imports, at random (seed 20261221/SurmountSystems/beastdb) | 1 / 2 | 44 |
| [ajtaurence__2x2x2x2-gods-number-stm-29-upper-bound](https://github.com/ajtaurence/2x2x2x2-gods-number-stm-29-upper-bound) | `cdf9c67f16` | 3 of the 25 files with uses and resolvable imports, at random (seed 20261221/ajtaurence/2x2x2x2-gods-number-stm-29-upper-bound) | 0 / 3 | 0 |
| [noodlemind__pstack-plugin](https://github.com/noodlemind/pstack-plugin) | `24a8070621` | 2 of the 2 files with uses and resolvable imports, at random (seed 20261221/noodlemind/pstack-plugin) | 2 / 2 | 2 |
| [ChurilovMaksim__BGS](https://github.com/ChurilovMaksim/BGS) | `416ed91851` | 3 of the 42 files with uses and resolvable imports, at random (seed 20261221/ChurilovMaksim/BGS) | 3 / 3 | 4 |
| [hardenedlinux__cedar-poo-spec](https://github.com/hardenedlinux/cedar-poo-spec) | `cd832a51b6` | 3 of the 13 files with uses and resolvable imports, at random (seed 20261221/hardenedlinux/cedar-poo-spec) | 1 / 3 | 4 |
| [V-Sekai-fire__interactor-drape-guest](https://github.com/V-Sekai-fire/interactor-drape-guest) | `8f0a1bba7e` | 3 of the 4 files with uses and resolvable imports, at random (seed 20261221/V-Sekai-fire/interactor-drape-guest) | 3 / 3 | 8 |
| [Brahmastra-Labs__logicaffeine](https://github.com/Brahmastra-Labs/logicaffeine) | `29044109e0` | 3 of the 10 files with uses and resolvable imports, at random (seed 20261221/Brahmastra-Labs/logicaffeine) | 3 / 3 | 10 |
| [Tialo__skills](https://github.com/Tialo/skills) | `503ce2f55d` | 1 of the 1 files with uses and resolvable imports, at random (seed 20261221/Tialo/skills) | 1 / 1 | 1 |
| [MoonshotAI__TCSExam](https://github.com/MoonshotAI/TCSExam) | `83f365be4b` | 3 of the 16 files with uses and resolvable imports, at random (seed 20261221/MoonshotAI/TCSExam) | 3 / 3 | 4 |
| [sharmaeklavya2__lean-projects](https://github.com/sharmaeklavya2/lean-projects) | `e899638e23` | 3 of the 4 files with uses and resolvable imports, at random (seed 20261221/sharmaeklavya2/lean-projects) | 3 / 3 | 4 |
| [elliotglazer__busy-beaver](https://github.com/elliotglazer/busy-beaver) | `b49433bb83` | 3 of the 32 files with uses and resolvable imports, at random (seed 20261221/elliotglazer/busy-beaver) | 3 / 3 | 5 |
| [Tianshi-Xu__tainverify_lean](https://github.com/Tianshi-Xu/tainverify_lean) | `9cfbfc7804` | 3 of the 565 files with uses and resolvable imports, at random (seed 20261221/Tianshi-Xu/tainverify_lean) | 0 / 3 | 0 |
| [V-Sekai__TOOL_cloth_dynamics](https://github.com/V-Sekai/TOOL_cloth_dynamics) | `94b8356cea` | 3 of the 3 files with uses and resolvable imports, at random (seed 20261221/V-Sekai/TOOL_cloth_dynamics) | 3 / 3 | 8 |
| [IT-Help-San-Diego__tetrasemaphore](https://github.com/IT-Help-San-Diego/tetrasemaphore) | `a77172366d` | 2 of the 2 files with uses and resolvable imports, at random (seed 20261221/IT-Help-San-Diego/tetrasemaphore) | 2 / 2 | 2 |
| [csells__freecell-verified](https://github.com/csells/freecell-verified) | `8600da611f` | 3 of the 37 files with uses and resolvable imports, at random (seed 20261221/csells/freecell-verified) | 3 / 3 | 3 |
| [sergei-shteiner__differential-symmetric-max-tsp](https://github.com/sergei-shteiner/differential-symmetric-max-tsp) | `c3acff3f5b` | 3 of the 15 files with uses and resolvable imports, at random (seed 20261221/sergei-shteiner/differential-symmetric-max-tsp) | 3 / 3 | 7 |
| [spitters__catcrypt-compiler](https://github.com/spitters/catcrypt-compiler) | `77674c6780` | 3 of the 149 files with uses and resolvable imports, at random (seed 20261221/spitters/catcrypt-compiler) | 2 / 3 | 4 |
| [watany-dev__chokkin](https://github.com/watany-dev/chokkin) | `eb05c94a55` | 3 of the 8 files with uses and resolvable imports, at random (seed 20261221/watany-dev/chokkin) | 1 / 3 | 0 |
| [O6lvl4__lean-lang-sandbox](https://github.com/O6lvl4/lean-lang-sandbox) | `20be2fd61b` | 3 of the 3 files with uses and resolvable imports, at random (seed 20261221/O6lvl4/lean-lang-sandbox) | 3 / 3 | 11 |
| [google-deepmind__formal-conjectures](https://github.com/google-deepmind/formal-conjectures) | `280e5a84ca` | 2 of the 2 files with uses and resolvable imports, at random (seed 20261221/google-deepmind/formal-conjectures) | 2 / 2 | 9 |
| [leanprover__LNSym](https://github.com/leanprover/LNSym) | `9dbef107d4` | 8 of the 12 files with uses and resolvable imports, at random (seed 20261221/leanprover/LNSym) | 8 / 8 | 65 |
| [cedar-policy__cedar-spec](https://github.com/cedar-policy/cedar-spec) | `b182068fb5` | 2 of the 2 files with uses and resolvable imports, at random (seed 20261221/cedar-policy/cedar-spec) | 2 / 2 | 16 |
| [cirosantilli__project-euler-solutions](https://github.com/cirosantilli/project-euler-solutions) | `aee1926b83` | 8 of the 25 files with uses and resolvable imports, at random (seed 20261221/cirosantilli/project-euler-solutions) | 7 / 8 | 11 |

## Every goal

CPU seconds of a proof and its route, or the outcome.

| Goal | `native_decide` | `decide +kernel` | `certified_decide` | `certified_decide +fast` | `certified_decide (share := 0)` |
| --- | --- | --- | --- | --- | --- |
| `cirosantilli__project-euler-solutions/ProjectEulerSolutions/P10.lean#0.0` | 0.006 | 0.020 | 0.030, direct check | 0.017, direct check | 48.4, C, root route |
| `arr-research__arr-research.github.io/papers/2026/10/2H/ARR-2026-2HHHW35HE98QVA5B/supplement/lean/Gowers.lean#4.0` | 0.009 | 0.012 | 0.031, direct check | 0.042, direct check | 109, C, root route |
| `lean4/tests/elab/array_isEqvAux.lean#10.0` | 0.020 | 0.020 | 0.030, direct check | 0.050, direct check | 16.7, C, root route |
| `ChurilovMaksim__BGS/formalization/Bgs/NativeFarClockScaleGuard.lean#0.0` | 0.020 | 0.012 | 0.032, direct check | 0.030, direct check | 74.7, C, root route |
| `V-Sekai-fire__interactor-drape-guest/lean/Cloth/Avbd/Coloring.lean#2.0` | 0.030 | 0.103 | 0.096, direct check | 0.110, direct check | failed |
| `lean4/tests/elab/array_isEqvAux.lean#7.0` | 0.020 | 0.020 | 0.080, direct check | 0.070, direct check | 22.4, C, root route |
| `leanprover__LNSym/Tests/BranchTest.lean#8.0` | 0.010 | 0.014 | 0.023, direct check | 0.030, direct check | timeout |
| `Brahmastra-Labs__logicaffeine/crates/logicaffeine_tests/tests/fixtures/lean_conformance/cases/t11_adversarial/T11-005_normalize_fuel_exhaustion.lean#3.0` | 0.011 | failed | 0.050, symbolic evaluation | 0.040, symbolic evaluation | 112, C, root route |
| `V-Sekai__TOOL_cloth_dynamics/lean/Cloth/Avbd/AdjacencyKwise.lean#1.0` | 0.014 | 0.050 | 0.063, direct check | 0.060, direct check | failed |
| `leanprover__LNSym/Tests/LDSTTest.lean#0.0` | 0.016 | 0.021 | 0.040, direct check | 0.034, direct check | failed |
| `lean4/tests/elab/issue7318.lean#7.0` | 0.010 | 0.010 | 0.024, direct check | 0.025, direct check | 0.970, C, root route |
| `lean4/tests/elab/state12.lean#0.0` | 0.023 | 0.870 | 0.900, direct check | 0.810, direct check | timeout |
| `Brahmastra-Labs__logicaffeine/crates/logicaffeine_tests/tests/fixtures/lean_semantics/LN_NativeDecide.lean#1.0` | 0.010 | 0.010 | 0.020, direct check | 0.023, direct check | 1.0, C, root route |
| `lean4/tests/elab/sint_conversions.lean#4.0` | 0.013 | 0.012 | 0.020, direct check | 0.040, direct check | 2.7, C, run route |
| `sharmaeklavya2__lean-projects/BinPack/Harmonic/Core.lean#0.0` | 0.040 | 0.014 | 0.030, direct check | 0.090, direct check | failed |
| `mathlib4/MathlibTest/Linter/TextBased.lean#0.6` | 0.012 | 134 | 164, direct check | 160, direct check | failed |
| `ChurilovMaksim__BGS/formalization/Bgs/NativeFarClockScaleGuard.lean#1.0` | 0.020 | 0.015 | 0.041, direct check | 0.047, direct check | failed |
| `leanprover__LNSym/Tests/XZRTest.lean#10.0` | 0.020 | 0.020 | 0.040, direct check | 0.037, direct check | timeout |
| `V-Sekai-archive__interactor-tool-godot-curvenet/lean/Curvenet/HarmonicSolve.lean#0.0` | 0.016 | failed | 20.6, symbolic evaluation | 20.1, symbolic evaluation | failed |
| `lean4/tests/elab/lean_nat_powmod.lean#0.0` | 0.015 | 0.011 | 0.030, direct check | 0.022, direct check | 7.2, C, root route |
| `O6lvl4__lean-lang-sandbox/LeanLangSandbox/ProjectEuler0.lean#1.0` | 0.013 | 0.128 | 0.126, direct check | 0.180, direct check | failed |
| `cirosantilli__project-euler-solutions/ProjectEulerSolutions/P5.lean#0.0` | 0.010 | 0.010 | 0.026, direct check | 0.020, direct check | 29.8, C, root route |
| `lean4/tests/elab/issue7318.lean#5.0` | 0.013 | 0.010 | 0.032, direct check | 0.028, direct check | 1.1, C, root route |
| `lean4/tests/elab/reduce1.lean#6.0` | 0.011 | 0.011 | 0.025, direct check | 0.017, direct check | 1.1, C, root route |
| `lean4/tests/elab/grind_mon_order.lean#0.0` | 0.020 | failed | 0.100, symbolic evaluation | 0.130, symbolic evaluation | 74.5, C, root route |
| `sergei-shteiner__differential-symmetric-max-tsp/upper-bound/4699111-4718592-parity-graph/rewired.lean#3.0` | 0.758 | failed | failed | failed | failed |
| `lean4/tests/elab/array_isEqvAux.lean#3.0` | 0.017 | 0.010 | 0.021, direct check | 0.030, direct check | 12.9, C, root route |
| `csells__freecell-verified/Examples/Ms32000/Chunk05.lean#0.0` | 1.4 | failed | failed | failed | failed |
| `lean4/tests/elab/grind_mon_order.lean#8.0` | 0.013 | failed | 0.100, symbolic evaluation | 0.100, symbolic evaluation | 146, C, root route |
| `leanprover__LNSym/Tests/SMovUMovTest.lean#6.0` | 0.013 | 0.014 | 0.036, direct check | 0.046, direct check | timeout |
| `O6lvl4__lean-lang-sandbox/LeanLangSandbox/ProjectEuler0.lean#2.0` | 0.010 | 0.007 | 0.030, direct check | 0.022, direct check | 14.3, C, root route |
| `lean4/tests/elab/grind_spoly.lean#9.0` | 0.020 | failed | 0.770, symbolic evaluation | 0.750, symbolic evaluation | failed |
| `lean4/tests/elab/issue7318.lean#10.0` | 0.020 | 0.010 | 0.031, direct check | 0.030, direct check | 1.1, C, root route |
| `arr-research__arr-research.github.io/papers/2026/10/4C/ARR-2026-4CFDWEQNKA9F69BX/versions/v2/supplement/Green22.lean#5.0` | 0.020 | 0.310 | 1.2, rewriting | 1.1, rewriting | failed |
| `spitters__catcrypt-compiler/CatCrypt/Crypto/SecureCompilation/VIR/DataDependentControlFlow.lean#1.0` | 0.016 | 0.011 | 0.021, direct check | 0.030, direct check | failed |
| `lean4/tests/elab/utf8英語.lean#0.6` | 0.010 | 0.010 | 0.030, direct check | 0.060, direct check | 8.9, C, root route |
| `lean4/tests/elab/array_isEqvAux.lean#4.0` | 0.014 | 0.013 | 0.030, direct check | 0.030, direct check | 18.4, C, root route |
| `cedar-policy__cedar-spec/cedar-lean/UnitTest/Decimal.lean#5.0` | 0.023 | failed | 4.0, symbolic evaluation | 4.3, symbolic evaluation | failed |
| `elliotglazer__busy-beaver/research-notes/nf-replication-20261119/NF_AxCount_194/lean/src/P194MachineSourceBounds.lean#1.0` | 0.030 | 57.2 | 46.2, direct check | 63.9, direct check | failed |
| `SurmountSystems__beastdb/beastdb/Engine.lean#3.0` | 0.013 | 0.011 | 0.020, direct check | 0.034, direct check | 37.2, C, root route |
| `MoonshotAI__TCSExam/tasks/construction/graph-tsp-gap/solution/Basic.lean#0.0` | 341 | memory | timeout | timeout | failed |
| `cirosantilli__project-euler-solutions/ProjectEulerSolutions/P7.lean#0.0` | 0.004 | 0.004 | 0.030, direct check | 0.030, direct check | 82.4, C, root route |
| `lean4/tests/elab/grind_mon_order.lean#1.0` | 0.012 | failed | 0.110, symbolic evaluation | 0.080, symbolic evaluation | 81.1, C, root route |
| `lean4/tests/elab/1921.lean#0.0` | 0.010 | failed | 0.140, symbolic evaluation | 0.160, symbolic evaluation | failed |
| `arr-research__arr-research.github.io/papers/2026/10/4C/ARR-2026-4CFDWEQNKA9F69BX/versions/v2/supplement/Green22.lean#1.0` | 0.010 | 0.350 | 0.323, direct check | 0.338, direct check | 1.6, C, root route |
| `cirosantilli__project-euler-solutions/ProjectEulerSolutions/P19.lean#0.0` | 0.010 | failed | 2.8, symbolic evaluation | 2.5, symbolic evaluation | failed |
| `lean4/tests/elab/grind_spoly.lean#3.0` | 0.020 | failed | 0.520, symbolic evaluation | 0.450, symbolic evaluation | failed |
| `plasma-ai__erdos/lean/scripts/selftest/compiler_record.lean#0.0` | 0.011 | 0.013 | 0.021, direct check | 0.033, direct check | 0.940, C, root route |
| `lean4/tests/elab/rangePolymorphic.lean#65.0` | 0.016 | failed | 0.100, symbolic evaluation | 0.080, symbolic evaluation | 127, C, root route |
| `google-deepmind__formal-conjectures/FormalConjecturesForMathlib/Data/Nat/Squarefree.lean#4.0` | 0.010 | 0.008 | 0.016, direct check | 0.016, direct check | failed |
| `MoonshotAI__TCSExam/tasks/construction/graph-tsp-gap/solution/Basic.lean#1.0` | 0.020 | 9.5 | 181, direct check | 179, direct check | failed |
| `spitters__catcrypt-compiler/CatCrypt/Crypto/SecureCompilation/VIR/Sha256DwordRoundWords.lean#0.0` | 0.020 | 0.020 | 0.030, direct check | 0.030, direct check | 236, C, root route |
| `lean4/tests/elab/rangePolymorphic.lean#4.0` | 0.020 | failed | 0.050, symbolic evaluation | 0.100, symbolic evaluation | 73.8, C, root route |
| `lean4/tests/elab/grind_mon_order.lean#3.0` | 0.008 | failed | 0.110, symbolic evaluation | 0.100, symbolic evaluation | 109, C, root route |
| `O6lvl4__lean-lang-sandbox/LeanLangSandbox/ProjectEuler1.lean#2.0` | 0.014 | 0.140 | 0.161, direct check | 0.240, direct check | failed |
| `guoshaoyang-pku__lean-poincare/artifacts/worktrees/D6_weekly_release/negcontrol/NegativeControl.lean#0.0` | 0.015 | 0.011 | 0.032, direct check | 0.032, direct check | 1.4, C, root route |
| `lean4/tests/elab/reduce1.lean#4.0` | 0.010 | 0.010 | 0.020, direct check | 0.040, direct check | 1.0, C, root route |
| `cedar-policy__cedar-spec/cedar-lean/UnitTest/IPAddr.lean#3.0` | 0.030 | failed | 3.0, symbolic evaluation | 3.0, symbolic evaluation | failed |
| `lean4/tests/elab/mergeSort.lean#6.0` | 0.020 | failed | 0.220, symbolic evaluation | 0.260, symbolic evaluation | failed |
| `csells__freecell-verified/Examples/Ms32000/Chunk06.lean#0.0` | 1.5 | failed | failed | failed | failed |
| `mathlib4/MathlibTest/Linter/TextBased.lean#0.18` | 0.010 | 129 | 166, direct check | 197, direct check | failed |
| `lean4/tests/elab/rangePolymorphic.lean#28.0` | 0.020 | failed | 0.060, symbolic evaluation | 0.045, symbolic evaluation | 138, C, root route |
| `elliotglazer__busy-beaver/research-notes/nf-replication-20261119/NF_AxCount_194/lean/upstream/P196MachineSourceBounds.lean#1.0` | 0.031 | 54.8 | 50.9, direct check | 48.8, direct check | failed |
| `lean4/tests/bench/states35.lean#0.0` | 0.080 | 105 | 110, direct check | 82.1, direct check | timeout |
| `SurmountSystems__beastdb/beastdb/Engine.lean#21.0` | 0.011 | 0.018 | 0.030, direct check | 0.041, direct check | 304, C, root route |
| `lean4/tests/elab/rangePolymorphic.lean#31.0` | 0.011 | failed | 0.210, symbolic evaluation | 0.210, symbolic evaluation | 16.0, C, root route |
| `lean4/tests/elab/issue7318.lean#9.1` | 0.009 | 0.010 | 0.030, direct check | 0.033, direct check | 1.0, C, root route |
| `leanprover__LNSym/Tests/XZRTest.lean#17.0` | 0.016 | 0.021 | 0.040, direct check | 0.034, direct check | timeout |
| `leanprover__LNSym/Tests/BranchTest.lean#0.0` | 0.020 | 0.020 | 0.040, direct check | 0.050, direct check | timeout |
| `O6lvl4__lean-lang-sandbox/LeanLangSandbox/ProjectEuler1.lean#0.0` | 0.010 | 0.020 | 0.030, direct check | 0.031, direct check | failed |
| `aomussi__perfect-cuboid-lean/CuboidCurves/CuspCounting.lean#1.0` | 32.1 | failed | failed | failed | failed |
| `lean4/tests/elab/decideNative.lean#0.0` | 0.011 | 0.006 | 0.030, direct check | 0.018, direct check | 1.0, C, root route |
| `tacogips__raven/tests/adversarial/bridge/fixtures/ShadowNs.lean#0.0` | 0.015 | 0.010 | 0.018, direct check | 0.023, direct check | 2.0, C, run route |
| `lecopivo__NumLean/NumLean/Interfaces/MachinePrecision.lean#1.0` | 0.010 | 0.024 | 0.060, direct check | 0.050, direct check | failed |
| `arr-research__arr-research.github.io/papers/2026/10/4C/ARR-2026-4CFDWEQNKA9F69BX/versions/v2/supplement/G3k.lean#0.0` | 0.012 | 0.031 | 0.040, direct check | 0.051, direct check | 1.1, C, root route |
| `cedar-policy__cedar-spec/cedar-lean/UnitTest/IPAddr.lean#7.0` | 0.020 | failed | 1.8, symbolic evaluation | 1.9, symbolic evaluation | failed |
| `sharmaeklavya2__lean-projects/BinTree/Build.lean#0.0` | 0.030 | 0.014 | 0.041, direct check | 0.024, direct check | 181, C, root route |
| `hardenedlinux__cedar-poo-spec/Tests/Gateway/OAuthPAR.lean#0.0` | 0.030 | 0.057 | 0.060, direct check | 0.070, direct check | failed |
| `lean4/tests/elab/trivial_uint.lean#0.0` | 0.020 | 0.010 | 0.020, direct check | 0.032, direct check | 1.7, C, run route |
| `MoonshotAI__TCSExam/tasks/construction/kissing-d9/solution/Basic.lean#0.0` | 0.010 | 0.090 | 0.200, direct check | 0.180, direct check | failed |
| `V-Sekai-archive__interactor-tool-godot-curvenet/lean/Curvenet/Features/KnownKnowns/ScaledFrames.lean#0.0` | 0.020 | 0.367 | 0.389, direct check | 0.280, direct check | failed |
| `cirosantilli__project-euler-solutions/ProjectEulerSolutions/Equiv/P33.lean#0.0` | 0.070 | 8.7 | 7.7, direct check | 7.6, direct check | failed |
| `leanprover__LNSym/Tests/BranchTest.lean#10.0` | 0.011 | 0.020 | 0.030, direct check | 0.040, direct check | timeout |
| `lean4/tests/elab/mergeSort.lean#4.0` | 0.020 | failed | 0.180, symbolic evaluation | 0.230, symbolic evaluation | failed |
| `leanprover__LNSym/Tests/XZRTest.lean#19.0` | 0.020 | 0.012 | 0.040, direct check | 0.040, direct check | timeout |
| `lean4/tests/elab/sint_conversions.lean#3.0` | 0.020 | failed | 0.220, symbolic evaluation | 0.210, symbolic evaluation | 9.7, C, root route |
| `V-Sekai-archive__interactor-tool-godot-curvenet/lean/Curvenet/HarmonicSolve.lean#4.0` | 0.040 | failed | 26.9, symbolic evaluation | 25.1, symbolic evaluation | failed |
| `aomussi__perfect-cuboid-lean/CuboidCurves/GeodesicSample.lean#0.0` | 9.5 | failed | failed | failed | failed |
| `leanprover__LNSym/Tests/LDSTTest.lean#12.0` | 0.011 | 0.032 | 0.046, direct check | 0.051, direct check | failed |
| `lean4/tests/elab/grind_spoly.lean#5.0` | 0.014 | failed | 0.590, symbolic evaluation | 0.690, symbolic evaluation | failed |
| `lean4/tests/elab/array_isEqvAux.lean#2.0` | 0.020 | 0.010 | 0.060, rewriting | 0.060, rewriting | 19.9, C, root route |
| `lean4/tests/elab/collectAxioms.lean#0.0` | 0.010 | 0.010 | 0.022, direct check | 0.030, direct check | 0.990, C, root route |
| `leanprover__LNSym/Tests/BranchTest.lean#4.0` | 0.012 | 0.013 | 0.043, direct check | 0.040, direct check | timeout |
| `lean4/tests/elab/grind_mon_order.lean#4.0` | 0.014 | failed | 0.090, symbolic evaluation | 0.120, symbolic evaluation | 99.9, C, root route |
| `SNAPKITTYWEST__aes-formal/lean/ReversedRelativeState.lean#1.0` | 0.005 | 0.003 | 0.020, direct check | 0.010, direct check | 1.4, C, root route |
| `V-Sekai__TOOL_cloth_dynamics/lean/Cloth/Avbd/AdjacencySpring.lean#0.0` | 0.020 | 0.040 | 0.050, direct check | 0.043, direct check | failed |
| `noodlemind__pstack-plugin/plugins/pstack/upstream/pstack/skills/statechart/scripts/test/lean-corpus/NativeDecide/NativeDecide.lean#0.0` | 0.010 | 0.010 | 0.030, direct check | 0.030, direct check | 1.1, C, root route |
| `IT-Help-San-Diego__tetrasemaphore/proofs/attacks/a15_full_chain/TetrasemaphoreAlgebra.lean#0.0` | 0.012 | 0.017 | 0.060, rewriting | 0.061, rewriting | 51.4, C, root route |
| `cedar-policy__cedar-spec/cedar-lean/UnitTest/Decimal.lean#6.0` | 0.017 | failed | 3.9, symbolic evaluation | 4.1, symbolic evaluation | failed |
| `cedar-policy__cedar-spec/cedar-lean/UnitTest/Decimal.lean#3.0` | 0.014 | failed | 4.7, symbolic evaluation | 4.5, symbolic evaluation | failed |
| `lean4/tests/elab/mergeSort.lean#1.0` | 0.020 | failed | 0.200, symbolic evaluation | 0.200, symbolic evaluation | failed |
| `V-Sekai-fire__interactor-drape-guest/lean/Cloth/Avbd/AdjacencyKwise.lean#1.0` | 0.010 | 0.100 | 0.060, direct check | 0.060, direct check | failed |
| `lean4/tests/elab/reduce1.lean#3.0` | 0.010 | 0.010 | 0.040, direct check | 0.030, direct check | 1.1, C, root route |
| `lean4/tests/elab/grind_spoly.lean#6.0` | 0.012 | failed | 0.710, symbolic evaluation | 0.640, symbolic evaluation | failed |
| `cedar-policy__cedar-spec/cedar-lean/UnitTest/Decimal.lean#0.0` | 0.020 | failed | 4.3, symbolic evaluation | 3.6, symbolic evaluation | failed |
| `V-Sekai-archive__interactor-tool-godot-curvenet/lean/Curvenet/CutAlgorithm.lean#38.0` | 0.011 | 0.030 | 0.075, direct check | 0.040, direct check | failed |
| `lean4/tests/elab/mergeSort.lean#5.0` | 0.020 | failed | 0.290, symbolic evaluation | 0.210, symbolic evaluation | failed |
| `sergei-shteiner__differential-symmetric-max-tsp/upper-bound/4699111-4718592-parity-graph/rewired.lean#2.0` | 0.062 | failed | failed | failed | failed |
| `lean4/tests/elab/grind_spoly.lean#2.0` | 0.020 | failed | 0.680, symbolic evaluation | 0.670, symbolic evaluation | failed |
| `sharmaeklavya2__lean-projects/BinPack/NextFit.lean#0.0` | 0.032 | 0.020 | 0.025, direct check | 0.031, direct check | failed |
| `google-deepmind__formal-conjectures/FormalConjecturesForMathlib/Data/Nat/Squarefree.lean#2.0` | 0.004 | 0.010 | 0.020, direct check | 0.018, direct check | failed |
| `lean4/tests/elab/mergeSort.lean#3.0` | 0.020 | failed | 0.260, symbolic evaluation | 0.220, symbolic evaluation | failed |
| `mathlib4/MathlibTest/Linter/TextBased.lean#0.30` | 0.011 | 131 | 165, direct check | 157, direct check | failed |
| `Brahmastra-Labs__logicaffeine/crates/logicaffeine_tests/tests/fixtures/lean_conformance/cases/t11_adversarial/T11-008_nat_peano_bridge_boundary.lean#0.0` | 0.020 | 1.2 | 1.2, direct check | 1.0, direct check | failed |
| `tacogips__raven/tests/adversarial/bridge/fixtures/PrivateNative.lean#0.0` | 0.020 | 0.011 | 0.040, direct check | 0.030, direct check | 2.3, C, run route |
| `Brahmastra-Labs__logicaffeine/crates/logicaffeine_tests/tests/fixtures/lean_conformance/cases/t11_adversarial/T11-005_normalize_fuel_exhaustion.lean#1.0` | 0.013 | 0.760 | 0.714, direct check | 0.552, direct check | failed |
| `guoshaoyang-pku__lean-poincare/artifacts/worktrees/L4-C4-constant-curvature-rauch/negcontrol/NegativeControl.lean#0.0` | 0.020 | 0.020 | 0.020, direct check | 0.025, direct check | 1.2, C, root route |
| `SurmountSystems__beastdb/beastdb/Engine.lean#27.0` | 0.010 | 0.011 | 0.022, direct check | 0.030, direct check | failed |
| `cedar-policy__cedar-spec/cedar-lean/UnitTest/IPAddr.lean#0.0` | 0.020 | failed | 2.1, symbolic evaluation | 1.9, symbolic evaluation | failed |
| `lean4/tests/elab/rangePolymorphic.lean#21.0` | 0.015 | failed | 0.075, symbolic evaluation | 0.050, symbolic evaluation | 113, C, root route |
| `leanprover__LNSym/Tests/BranchTest.lean#3.0` | 0.010 | 0.020 | 0.050, direct check | 0.030, direct check | timeout |
| `lean4/tests/elab/trivial_uint.lean#2.0` | 0.010 | 0.010 | 0.025, direct check | 0.032, direct check | 2.0, C, run route |
| `O6lvl4__lean-lang-sandbox/LeanLangSandbox/ProjectEuler2.lean#2.0` | 0.008 | 0.011 | 0.020, direct check | 0.020, direct check | 50.2, C, root route |
| `sergei-shteiner__differential-symmetric-max-tsp/upper-bound/14520871599-14581760000-two-values/graph_certificate.lean#0.0` | 5.6 | failed | timeout | failed | timeout |
| `lean4/tests/elab/sint_conversions.lean#7.0` | 0.016 | failed | 0.220, symbolic evaluation | 0.230, symbolic evaluation | 9.6, C, root route |
| `SurmountSystems__beastdb/beastdb/Engine.lean#17.0` | 0.020 | 0.013 | 0.027, direct check | 0.030, direct check | 148, C, root route |
| `elliotglazer__busy-beaver/research-notes/nf-replication-20261119/NF_AxCount_194/lean/upstream/P196CarryFinite.lean#0.0` | 1.0 | memory | timeout | timeout | failed |
| `mathlib4/MathlibTest/Linter/DeprecatedSyntax.lean#0.0` | 0.010 | 0.010 | 0.007, direct check | 0.007, direct check | 1.1, C, root route |
| `O6lvl4__lean-lang-sandbox/LeanLangSandbox/ProjectEuler2.lean#1.0` | 0.013 | 0.010 | 0.033, direct check | 0.050, direct check | 27.9, C, root route |
| `lean4/tests/verif/Verif/runtime/RC.lean#2.0` | 0.012 | failed | failed | failed | failed |
| `lean4/tests/elab/11773.lean#3.0` | 0.020 | 0.013 | 0.033, direct check | 0.031, direct check | 28.1, C, root route |
| `SurmountSystems__beastdb/beastdb/Engine.lean#39.0` | 0.012 | 0.010 | 0.030, direct check | 0.030, direct check | failed |
| `cirosantilli__project-euler-solutions/ProjectEulerSolutions/P7.lean#1.0` | 0.005 | 0.070 | 0.079, direct check | 0.080, direct check | failed |
| `lean4/tests/elab/array_isEqvAux.lean#1.0` | 0.022 | 0.010 | 0.050, direct check | 0.030, direct check | 17.5, C, root route |
| `cirosantilli__project-euler-solutions/ProjectEulerSolutions/P17.lean#0.0` | 0.010 | 0.010 | 0.030, direct check | 0.012, direct check | 70.1, C, root route |
| `leanprover__LNSym/Tests/BranchTest.lean#7.0` | 0.020 | 0.010 | 0.050, direct check | 0.033, direct check | timeout |
| `V-Sekai-archive__interactor-tool-godot-curvenet/lean/Curvenet/CutAlgorithm.lean#21.0` | 0.011 | failed | 1.1, symbolic evaluation | 1.2, symbolic evaluation | failed |
| `tacogips__raven/tests/lean_negative/Reduce.lean#0.0` | 0.013 | 0.013 | 0.035, direct check | 0.024, direct check | 2.5, C, run route |
| `lean4/tests/elab/issue7318.lean#6.0` | 0.012 | 0.010 | 0.040, direct check | 0.033, direct check | 1.2, C, root route |
| `lean4/tests/elab/numChars.lean#1.0` | 0.010 | failed | 0.080, symbolic evaluation | 0.100, symbolic evaluation | failed |
| `V-Sekai-archive__interactor-tool-godot-curvenet/lean/Curvenet/CutAlgorithm.lean#3.0` | 0.012 | failed | 0.690, symbolic evaluation | 0.770, symbolic evaluation | failed |
| `lean4/tests/elab/sint_conversions.lean#12.0` | 0.030 | 0.012 | 0.030, direct check | 0.023, direct check | 3.1, C, run route |
| `SurmountSystems__beastdb/beastdb/Engine.lean#20.0` | 0.013 | 0.014 | 0.028, direct check | 0.030, direct check | 92.7, C, root route |
| `lean4/tests/elab/reduce1.lean#5.0` | 0.011 | 0.011 | 0.030, direct check | 0.020, direct check | 1.1, C, root route |
| `leanprover__LNSym/Tests/BranchTest.lean#1.0` | 0.012 | 0.020 | 0.026, direct check | 0.034, direct check | timeout |
| `V-Sekai-archive__interactor-tool-godot-curvenet/lean/Curvenet/HarmonicSolve.lean#1.0` | 0.040 | failed | 24.6, symbolic evaluation | 25.9, symbolic evaluation | failed |
| `lean4/tests/elab/trivial_uint.lean#1.0` | 0.012 | 0.012 | 0.030, direct check | 0.020, direct check | 1.9, C, run route |
| `O6lvl4__lean-lang-sandbox/LeanLangSandbox/ProjectEuler2.lean#0.0` | 0.013 | 0.010 | 0.030, direct check | 0.030, direct check | failed |
| `leanprover__LNSym/Arm/Insts/Common.lean#0.0` | 0.016 | 0.010 | 0.030, direct check | 0.031, direct check | 8.4, C, root route |
| `leanprover__LNSym/Tests/SMovUMovTest.lean#1.0` | 0.020 | 0.021 | 0.039, direct check | 0.040, direct check | timeout |
| `SurmountSystems__beastdb/beastdb/Engine.lean#8.0` | 0.020 | 0.020 | 0.019, direct check | 0.031, direct check | 21.8, C, root route |
| `Brahmastra-Labs__logicaffeine/crates/logicaffeine_tests/tests/fixtures/lean_semantics/LN_NativeDecide.lean#4.0` | 19.0 | failed | timeout | timeout | failed |
| `lean4/tests/elab/reduce1.lean#2.0` | 0.013 | 0.011 | 0.040, direct check | 0.020, direct check | 0.950, C, root route |
| `V-Sekai__TOOL_cloth_dynamics/lean/Cloth/Avbd/Coloring.lean#2.0` | 0.011 | 0.120 | 0.103, direct check | 0.150, direct check | failed |
| `lean4/tests/elab/ugetBorrowed.lean#0.0` | 0.020 | failed | 0.060, rewriting | 0.055, rewriting | 12.0, C, root route |
| `cirosantilli__project-euler-solutions/ProjectEulerSolutions/P33.lean#1.0` | 0.010 | 1.8 | 1.5, direct check | 2.0, direct check | failed |
| `lean4/tests/verif/Verif/runtime/RC.lean#1.0` | 0.013 | failed | failed | failed | failed |
| `spitters__catcrypt-compiler/CatCrypt/Crypto/SecureCompilation/VIR/Sha256DwordRoundWords.lean#1.0` | 0.010 | 0.030 | 0.040, direct check | 0.031, direct check | 190, C, root route |
| `hardenedlinux__cedar-poo-spec/Tests/Gateway/OAuthPAR.lean#2.0` | 0.020 | 0.162 | 0.230, direct check | 0.171, direct check | failed |
| `lean4/tests/elab/rangePolymorphic.lean#18.0` | 0.012 | failed | 0.054, symbolic evaluation | 0.120, symbolic evaluation | 88.5, C, root route |
| `lean4/tests/elab/grind_spoly.lean#0.0` | 0.018 | failed | 0.780, symbolic evaluation | 0.600, symbolic evaluation | failed |
| `leanprover__LNSym/Tests/SMovUMovTest.lean#4.0` | 0.020 | 0.020 | 0.050, direct check | 0.044, direct check | timeout |
| `V-Sekai__TOOL_cloth_dynamics/lean/Cloth/Avbd/AdjacencySpring.lean#1.0` | 0.010 | 0.061 | 0.070, direct check | 0.110, direct check | failed |
| `lean4/tests/verif/Verif/runtime/RC.lean#0.0` | 0.010 | failed | failed | failed | failed |
| `lean4/tests/elab/utf8英語.lean#0.11` | 0.020 | 0.020 | 0.030, direct check | 0.026, direct check | 8.9, C, root route |
| `lean4/tests/elab/decideNativePanic.lean#0.0` | 0.230 | 0.011 | 0.029, direct check | 0.024, direct check | failed |
| `arr-research__arr-research.github.io/papers/2026/10/2H/ARR-2026-2HHHW35HE98QVA5B/supplement/lean/Gowers.lean#3.0` | 0.012 | 0.062 | 0.078, direct check | 0.073, direct check | failed |
| `leanprover__LNSym/Tests/LDSTTest.lean#8.0` | 0.013 | 0.020 | 0.033, direct check | 0.040, direct check | failed |
| `V-Sekai-fire__interactor-drape-guest/lean/Cloth/Avbd/Coloring.lean#1.0` | 0.010 | 0.100 | 0.100, direct check | 0.150, direct check | failed |
| `cedar-policy__cedar-spec/cedar-lean/UnitTest/Decimal.lean#2.0` | 0.020 | failed | 4.9, symbolic evaluation | 4.5, symbolic evaluation | failed |
| `lean4/tests/elab/computedFields.lean#0.0` | 0.020 | 0.012 | 0.035, direct check | 0.032, direct check | 21.7, C, root route |
| `csells__freecell-verified/Examples/Ms32000/Chunk09.lean#0.0` | 1.4 | failed | failed | failed | failed |
| `MoonshotAI__TCSExam/tasks/construction/kissing-d13/solution/Basic.lean#0.0` | 0.010 | 0.200 | 0.373, direct check | 0.370, direct check | failed |
| `V-Sekai__TOOL_cloth_dynamics/lean/Cloth/Avbd/AdjacencyKwise.lean#2.0` | 0.020 | 0.081 | 0.076, direct check | 0.106, direct check | failed |
| `sergei-shteiner__differential-symmetric-max-tsp/upper-bound/4699111-4718592-parity-graph/rewired.lean#0.0` | 0.040 | failed | failed | failed | failed |
| `mathlib4/MathlibTest/Linter/DeprecatedSyntax.lean#1.0` | 0.003 | 0.010 | 0.020, direct check | 0.013, direct check | 1.3, C, root route |
| `cedar-policy__cedar-spec/cedar-lean/UnitTest/Decimal.lean#1.0` | 0.020 | failed | 4.3, symbolic evaluation | 4.3, symbolic evaluation | failed |
| `Brahmastra-Labs__logicaffeine/crates/logicaffeine_tests/tests/fixtures/lean_conformance/cases/t11_adversarial/T11-005_normalize_fuel_exhaustion.lean#2.0` | 0.012 | 0.100 | 0.100, direct check | 0.130, direct check | failed |
| `google-deepmind__formal-conjectures/FormalConjecturesForMathlib/Data/Nat/Squarefree.lean#0.0` | 0.012 | 0.012 | 0.030, direct check | 0.060, direct check | failed |
| `leanprover__LNSym/Tests/SMovUMovTest.lean#5.0` | 0.012 | 0.020 | 0.031, direct check | 0.050, direct check | timeout |
| `sergei-shteiner__differential-symmetric-max-tsp/upper-bound/4699111-4718592-parity-graph/rewired.lean#1.0` | 0.012 | failed | 64.2, symbolic evaluation | 69.2, symbolic evaluation | failed |
| `cedar-policy__cedar-spec/cedar-lean/UnitTest/IPAddr.lean#5.0` | 0.013 | failed | 3.1, symbolic evaluation | 3.2, symbolic evaluation | failed |
| `lean4/tests/elab/try_panic.lean#0.0` | 0.010 | 0.011 | 0.027, direct check | 0.030, direct check | 1.2, C, root route |
| `V-Sekai-archive__interactor-tool-godot-curvenet/lean/Curvenet/CutAlgorithm.lean#9.0` | 0.020 | 0.020 | 0.040, direct check | 0.032, direct check | failed |
| `mathlib4/MathlibTest/Linter/TextBased.lean#0.8` | 0.008 | 125 | 430, direct check | 162, direct check | failed |
| `google-deepmind__formal-conjectures/FormalConjecturesForMathlib/Data/Nat/Squarefree.lean#3.0` | 0.010 | 0.010 | 0.012, direct check | 0.014, direct check | failed |
| `V-Sekai-fire__interactor-drape-guest/lean/Cloth/Avbd/Coloring.lean#0.0` | 0.011 | 0.040 | 0.060, direct check | 0.050, direct check | failed |
| `V-Sekai-archive__interactor-tool-godot-curvenet/lean/Curvenet/CutAlgorithm.lean#15.0` | 0.011 | failed | 0.860, symbolic evaluation | 0.930, symbolic evaluation | failed |
| `leanprover__LNSym/Tests/SMovUMovTest.lean#3.0` | 0.020 | 0.017 | 0.042, direct check | 0.050, direct check | timeout |
| `O6lvl4__lean-lang-sandbox/LeanLangSandbox/ProjectEuler2.lean#3.0` | 0.010 | 0.020 | 0.040, direct check | 0.050, direct check | 139, C, root route |
| `leanprover__LNSym/Tests/XZRTest.lean#1.0` | 0.010 | 0.020 | 0.024, direct check | 0.034, direct check | timeout |
| `leanprover__LNSym/Tests/SMovUMovTest.lean#2.0` | 0.010 | 0.020 | 0.037, direct check | 0.037, direct check | timeout |
| `lean4/tests/elab/sint_conversions.lean#17.0` | 0.012 | failed | 0.380, symbolic evaluation | 0.340, symbolic evaluation | 9.7, C, root route |
| `aomussi__perfect-cuboid-lean/CuboidCurves/CuspCounting.lean#2.0` | 31.6 | failed | failed | failed | failed |
| `lean4/tests/verif/Verif/runtime/RC.lean#5.0` | 0.020 | failed | failed | failed | failed |
| `elliotglazer__busy-beaver/research-notes/nf-replication-20261119/NF_AxCount_194/lean/src/P194MachineSourceBounds.lean#0.0` | 0.040 | 148 | 68.4, direct check | 145, direct check | failed |
| `mathlib4/MathlibTest/Linter/DeprecatedSyntax.lean#3.0` | 0.003 | 0.020 | 0.010, direct check | 0.020, direct check | 1.3, C, root route |
| `leanprover__LNSym/Tests/SMovUMovTest.lean#0.0` | 0.020 | 0.030 | 0.033, direct check | 0.050, direct check | timeout |
| `V-Sekai__TOOL_cloth_dynamics/lean/Cloth/Avbd/AdjacencyKwise.lean#0.0` | 0.007 | 0.040 | 0.032, direct check | 0.050, direct check | failed |
| `lean4/tests/elab/grind_spoly.lean#4.0` | 0.016 | failed | 0.590, symbolic evaluation | 0.600, symbolic evaluation | failed |
| `leanprover__LNSym/Arm/Insts/Common.lean#2.0` | 0.010 | 0.020 | 0.035, direct check | 0.030, direct check | 16.9, C, root route |
| `sharmaeklavya2__lean-projects/BinPack/NextFit.lean#1.0` | 0.030 | 0.013 | 0.020, direct check | 0.030, direct check | 469, C, root route |
| `lean4/tests/elab/grind_mon_order.lean#6.0` | 0.014 | failed | 0.110, symbolic evaluation | 0.110, symbolic evaluation | 193, C, root route |
| `V-Sekai-archive__interactor-tool-godot-curvenet/lean/Curvenet/CutAlgorithm.lean#42.0` | 0.012 | 0.012 | 0.034, direct check | 0.030, direct check | failed |
| `V-Sekai-fire__interactor-drape-guest/lean/Cloth/Avbd/AdjacencyKwise.lean#2.0` | 0.020 | 0.070 | 0.130, direct check | 0.071, direct check | failed |
| `lean4/tests/elab/decideNative.lean#1.0` | 0.020 | 0.012 | 0.023, direct check | 0.023, direct check | failed |
| `lean4/tests/elab/sint_conversions.lean#13.0` | 0.011 | 0.010 | 0.050, direct check | 0.020, direct check | 2.9, C, run route |
| `leanprover__LNSym/Tests/XZRTest.lean#18.0` | 0.020 | 0.021 | 0.040, direct check | 0.040, direct check | timeout |
| `leanprover__LNSym/Tests/SHA2/SHA512ProgramTest.lean#0.0` | 0.360 | 74.2 | 61.9, direct check | 63.8, direct check | failed |
| `lean4/tests/elab/issue7318.lean#2.0` | 0.010 | 0.010 | 0.028, direct check | 0.026, direct check | failed |
| `lean4/tests/elab/mergeSort.lean#2.0` | 0.020 | failed | 0.210, symbolic evaluation | 0.230, symbolic evaluation | failed |
| `leanprover__LNSym/Arm/Insts/Common.lean#1.0` | 0.020 | 0.012 | 0.030, direct check | 0.033, direct check | 14.3, C, root route |
| `lean4/tests/elab/string_slice.lean#1.0` | 0.012 | failed | 0.280, rewriting | 0.280, rewriting | 15.4, C, root route |
| `lean4/tests/elab/5818.lean#0.0` | 0.012 | 0.012 | 0.022, direct check | 0.035, direct check | 14.3, C, root route |
| `google-deepmind__formal-conjectures/FormalConjecturesForMathlib/Data/Nat/PerfectPower.lean#1.0` | 0.050 | 0.012 | 0.030, direct check | 0.020, direct check | failed |
| `guoshaoyang-pku__lean-poincare/artifacts/worktrees/L1-C4-p5-hash-gate/negcontrol/NegativeControl.lean#0.0` | 0.014 | 0.012 | 0.040, direct check | 0.034, direct check | 1.4, C, root route |
| `math-proof__lemma/Theorem/v1/Atlas/NumberTheoryI/code/GroupCounts/Part2.lean#0.0` | 6.0 | failed | timeout | timeout | failed |
| `leanprover__LNSym/Specs/GCMV8.lean#0.0` | 0.012 | 0.072 | 0.067, direct check | 0.113, direct check | failed |
| `arr-research__arr-research.github.io/papers/2026/10/2H/ARR-2026-2HHHW35HE98QVA5B/supplement/lean/Gowers.lean#1.0` | 0.012 | 0.011 | 0.043, rewriting | 0.050, rewriting | 66.9, C, root route |
| `lean4/tests/elab/sint_conversions.lean#2.0` | 0.013 | 0.014 | 0.030, direct check | 0.030, direct check | 3.0, C, run route |
| `cirosantilli__project-euler-solutions/ProjectEulerSolutions/P17.lean#1.0` | 0.004 | 0.006 | 0.011, direct check | 0.020, direct check | 44.9, C, root route |
| `Brahmastra-Labs__logicaffeine/crates/logicaffeine_tests/tests/fixtures/lean_semantics/LN_NativeDecide.lean#0.0` | 0.020 | 0.013 | 0.030, direct check | 0.030, direct check | 1.2, C, root route |
| `SurmountSystems__beastdb/beastdb/Engine.lean#34.0` | 0.013 | 0.011 | 0.050, direct check | 0.020, direct check | 57.6, C, root route |
| `sergei-shteiner__differential-symmetric-max-tsp/upper-bound/14520871599-14581760000-two-values/graph_certificate.lean#1.0` | 5.6 | failed | timeout | timeout | failed |
| `mathlib4/MathlibTest/Linter/DeprecatedSyntax.lean#2.0` | 0.004 | 0.010 | 0.007, direct check | 0.010, direct check | 1.3, C, root route |
| `lean4/tests/elab/lean_nat_powmod.lean#1.0` | 0.011 | 0.020 | 0.021, direct check | 0.036, direct check | 7.6, C, root route |
| `V-Sekai-archive__interactor-tool-godot-curvenet/lean/Curvenet/HarmonicSolve.lean#3.0` | 0.021 | failed | 19.6, symbolic evaluation | 19.6, symbolic evaluation | failed |
| `V-Sekai-archive__interactor-tool-godot-curvenet/lean/Curvenet/CutAlgorithm.lean#34.0` | 0.021 | 0.013 | 0.052, rewriting | 0.052, rewriting | failed |
| `Tialo__skills/tstack/skills/statechart/scripts/test/lean-corpus/NativeDecide/NativeDecide.lean#0.0` | 0.010 | 0.013 | 0.026, direct check | 0.030, direct check | 1.2, C, root route |
| `arr-research__arr-research.github.io/papers/2026/10/2H/ARR-2026-2HHHW35HE98QVA5B/supplement/lean/Gowers.lean#0.0` | 0.020 | 0.010 | 0.062, rewriting | 0.050, rewriting | 54.6, C, root route |
| `spitters__catcrypt-compiler/CatCrypt/Crypto/SecureCompilation/VIR/DataDependentControlFlow.lean#0.0` | 0.010 | 0.020 | 0.040, direct check | 0.020, direct check | failed |
| `google-deepmind__formal-conjectures/FormalConjecturesForMathlib/Data/Nat/Squarefree.lean#1.0` | 0.010 | 0.010 | 0.020, direct check | 0.066, direct check | failed |
| `lean4/tests/elab/rangePolymorphic.lean#3.0` | 0.015 | failed | 0.050, symbolic evaluation | 0.041, symbolic evaluation | 35.9, C, root route |
| `google-deepmind__formal-conjectures/FormalConjecturesForMathlib/Data/Nat/PerfectPower.lean#0.0` | 0.010 | 0.010 | 0.014, direct check | 0.030, direct check | failed |
| `V-Sekai-fire__interactor-drape-guest/lean/Cloth/Avbd/AdjacencySpring.lean#1.0` | 0.013 | 0.060 | 0.070, direct check | 0.074, direct check | failed |
| `O6lvl4__lean-lang-sandbox/LeanLangSandbox/ProjectEuler0.lean#0.0` | 0.010 | 0.020 | 0.032, direct check | 0.030, direct check | failed |
| `arr-research__arr-research.github.io/papers/2026/10/4C/ARR-2026-4CFDWEQNKA9F69BX/versions/v2/supplement/Green22.lean#2.0` | 0.010 | 0.385 | 0.590, direct check | 0.350, direct check | failed |
| `leanprover__LNSym/Tests/XZRTest.lean#2.0` | 0.020 | 0.020 | 0.040, direct check | 0.040, direct check | timeout |
| `lean4/tests/elab/grind_mon_order.lean#5.0` | 0.008 | failed | 0.140, symbolic evaluation | 0.110, symbolic evaluation | 182, C, root route |
| `arr-research__arr-research.github.io/papers/2026/10/4C/ARR-2026-4CFDWEQNKA9F69BX/versions/v2/supplement/Green22.lean#3.0` | 0.392 | 148 | 202, direct check | 191, direct check | failed |
| `cirosantilli__project-euler-solutions/ProjectEulerSolutions/P33.lean#0.0` | 0.012 | 1.9 | 1.9, rewriting | 1.8, rewriting | failed |
| `lean4/tests/elab/array_isEqvAux.lean#8.0` | 0.025 | 0.012 | 0.031, direct check | 0.021, direct check | 14.6, C, root route |
| `lean4/tests/elab/sint_conversions.lean#19.0` | 0.040 | failed | 0.340, symbolic evaluation | 0.260, symbolic evaluation | 12.1, C, root route |
| `lean4/tests/elab/16205.lean#1.0` | 0.012 | 0.010 | 0.030, direct check | 0.030, direct check | failed |
| `V-Sekai-fire__interactor-drape-guest/lean/Cloth/Avbd/AdjacencySpring.lean#0.0` | 0.013 | 0.040 | 0.054, direct check | 0.050, direct check | failed |
| `lean4/tests/elab/utf8英語.lean#0.7` | 0.014 | 0.020 | 0.040, direct check | 0.032, direct check | 10.1, C, root route |
| `V-Sekai__TOOL_cloth_dynamics/lean/Cloth/Avbd/Coloring.lean#0.0` | 0.011 | 0.040 | 0.060, direct check | 0.050, direct check | failed |
| `hardenedlinux__cedar-poo-spec/Tests/Gateway/OAuthPAR.lean#3.0` | 0.024 | 0.185 | 0.186, direct check | 0.200, direct check | failed |
| `aomussi__perfect-cuboid-lean/CuboidCurves/CuspCounting.lean#0.0` | 25.6 | failed | failed | failed | failed |
| `cedar-policy__cedar-spec/cedar-lean/UnitTest/IPAddr.lean#2.0` | 0.012 | failed | 1.3, symbolic evaluation | 1.4, symbolic evaluation | failed |
| `cedar-policy__cedar-spec/cedar-lean/UnitTest/Decimal.lean#7.0` | 0.012 | failed | 4.7, symbolic evaluation | 4.6, symbolic evaluation | failed |
| `lean4/tests/verif/Verif/runtime/RC.lean#6.0` | 0.020 | 0.011 | 0.021, direct check | 0.040, direct check | 9.0, C, root route |
| `leanprover__LNSym/Arm/Insts/Common.lean#3.0` | 0.030 | 0.020 | 0.041, direct check | 0.036, direct check | 24.6, C, root route |
| `lean4/tests/elab/string_slice.lean#0.0` | 0.012 | failed | 0.170, rewriting | 0.200, rewriting | 6.1, C, root route |
| `Brahmastra-Labs__logicaffeine/crates/logicaffeine_tests/tests/fixtures/lean_conformance/cases/t11_adversarial/T11-005_normalize_fuel_exhaustion.lean#0.0` | 0.020 | 0.200 | 0.167, direct check | 0.210, direct check | failed |
| `lean4/tests/elab/rangePolymorphic.lean#42.0` | 0.016 | failed | 0.150, symbolic evaluation | 0.180, symbolic evaluation | 60.5, C, root route |
| `leanprover__LNSym/Tests/SHA2/SHA512ProgramTest.lean#3.0` | 0.014 | 2.2 | 1.4, direct check | 1.6, direct check | failed |
| `leanprover__LNSym/Tests/LDSTTest.lean#3.0` | 0.010 | 0.030 | 0.050, direct check | 0.048, direct check | failed |
| `lean4/tests/elab/utf8英語.lean#0.13` | 0.010 | 0.010 | 0.031, direct check | 0.030, direct check | 7.9, C, root route |
| `ChurilovMaksim__BGS/formalization/Bgs/MidpointHolonomyGuard.lean#0.0` | 0.030 | 0.040 | 0.050, direct check | 0.039, direct check | failed |
| `lean4/tests/elab/trivial_uint.lean#3.0` | 0.020 | 0.020 | 0.021, direct check | 0.040, direct check | 1.8, C, run route |
| `lean4/tests/elab/numChars.lean#0.0` | 0.020 | failed | 0.110, symbolic evaluation | 0.120, symbolic evaluation | failed |
| `leanprover__LNSym/Tests/LDSTTest.lean#11.0` | 0.016 | 0.031 | 0.050, direct check | 0.043, direct check | failed |
| `lean4/tests/elab/issue7318.lean#4.0` | 0.012 | 0.010 | 0.030, direct check | 0.029, direct check | 1.2, C, root route |
| `IT-Help-San-Diego__tetrasemaphore/proofs/attacks/a5_macro_decide_native/TetrasemaphoreAlgebra.lean#0.0` | 0.020 | 0.013 | 0.052, rewriting | 0.050, rewriting | 53.2, C, root route |
| `leanprover__LNSym/Tactics/PruneUpdatesLogic.lean#0.0` | 0.011 | failed | 0.400, symbolic evaluation | 0.370, symbolic evaluation | 225, C, root route |
| `V-Sekai-fire__interactor-drape-guest/lean/Cloth/Avbd/AdjacencyKwise.lean#0.0` | 0.010 | 0.040 | 0.054, direct check | 0.051, direct check | failed |
| `cedar-policy__cedar-spec/cedar-lean/UnitTest/Decimal.lean#4.0` | 0.011 | failed | 3.6, symbolic evaluation | 4.2, symbolic evaluation | failed |
| `O6lvl4__lean-lang-sandbox/LeanLangSandbox/ProjectEuler1.lean#1.0` | 0.010 | 0.030 | 0.030, direct check | 0.040, direct check | failed |
| `V-Sekai__TOOL_cloth_dynamics/lean/Cloth/Avbd/Coloring.lean#1.0` | 0.010 | 0.095 | 0.150, direct check | 0.094, direct check | failed |
| `lean4/tests/elab/array_isEqvAux.lean#5.0` | 0.020 | 0.013 | 0.033, direct check | 0.040, direct check | 19.8, C, root route |
| `leanprover__LNSym/Tests/LDSTTest.lean#5.0` | 0.018 | 0.025 | 0.040, direct check | 0.027, direct check | failed |
| `V-Sekai-archive__interactor-tool-godot-curvenet/lean/Curvenet/HarmonicSolve.lean#2.0` | 0.020 | failed | 17.9, symbolic evaluation | 16.0, symbolic evaluation | failed |
| `lean4/tests/elab/specbug.lean#0.0` | 0.013 | 0.012 | 0.020, direct check | 0.020, direct check | failed |
| `lean4/tests/elab/trivial_uint.lean#4.0` | 0.020 | failed | 0.140, symbolic evaluation | 0.170, symbolic evaluation | 2.5, C, root route |
| `lean4/tests/elab/grind_spoly.lean#8.0` | 0.020 | failed | 0.780, symbolic evaluation | 0.680, symbolic evaluation | failed |
| `leanprover__LNSym/Tests/SHA2/SHA512ProgramTest.lean#2.0` | 0.310 | 77.2 | 62.1, direct check | 125, direct check | failed |
| `hardenedlinux__cedar-poo-spec/Tests/Gateway/OAuthPAR.lean#1.0` | 0.014 | 0.090 | 0.093, direct check | 0.085, direct check | failed |
| `noodlemind__pstack-plugin/plugins/pstack/skills/statechart/scripts/test/lean-corpus/NativeDecide/NativeDecide.lean#0.0` | 0.014 | 0.012 | 0.036, direct check | 0.033, direct check | 1.1, C, root route |
| `lean4/tests/elab/grind_mon_order.lean#2.0` | 0.008 | failed | 0.110, symbolic evaluation | 0.090, symbolic evaluation | 89.7, C, root route |
| `cirosantilli__project-euler-solutions/ProjectEulerSolutions/P17.lean#2.0` | 0.005 | 0.008 | 0.020, direct check | 0.016, direct check | 37.8, C, root route |
| `lean4/tests/verif/Verif/runtime/RC.lean#3.0` | 0.020 | failed | 0.080, symbolic evaluation | 0.080, symbolic evaluation | failed |
| `cedar-policy__cedar-spec/cedar-lean/UnitTest/IPAddr.lean#4.0` | 0.020 | failed | 5.1, symbolic evaluation | 4.8, symbolic evaluation | failed |
| `lean4/tests/elab/string_slice.lean#2.0` | 0.012 | failed | 0.310, rewriting | 0.320, rewriting | 27.4, C, root route |
| `cedar-policy__cedar-spec/cedar-lean/UnitTest/IPAddr.lean#1.0` | 0.020 | failed | 1.0, symbolic evaluation | 1.3, symbolic evaluation | failed |
| `leanprover__LNSym/Tests/SHA2/SHA512ProgramTest.lean#1.0` | 0.325 | 26.8 | 19.1, direct check | 16.8, direct check | failed |
| `lean4/tests/elab/11773.lean#1.0` | 0.021 | 0.016 | 0.040, direct check | 0.028, direct check | 17.0, C, root route |
| `V-Sekai-archive__interactor-tool-godot-curvenet/lean/Curvenet/CutAlgorithm.lean#28.0` | 0.008 | failed | 0.440, symbolic evaluation | 0.430, symbolic evaluation | failed |
| `lean4/tests/elab/foldlUnsafe_bug.lean#2.0` | 0.020 | 0.014 | 0.030, direct check | 0.037, direct check | 17.7, C, root route |
| `cedar-policy__cedar-spec/cedar-lean/UnitTest/IPAddr.lean#6.0` | 0.014 | failed | 1.8, symbolic evaluation | 1.8, symbolic evaluation | failed |
| `leanprover__LNSym/Tests/BranchTest.lean#2.0` | 0.013 | 0.010 | 0.030, direct check | 0.030, direct check | timeout |
| `leanprover__LNSym/Tests/XZRTest.lean#16.0` | 0.008 | 0.020 | 0.030, direct check | 0.040, direct check | timeout |
| `lean4/tests/elab/issue7318.lean#0.0` | 0.011 | 0.006 | 0.040, direct check | 0.040, direct check | failed |
| `leanprover__LNSym/Tests/LDSTTest.lean#7.0` | 0.010 | 0.025 | 0.040, direct check | 0.060, direct check | failed |
| `Brahmastra-Labs__logicaffeine/crates/logicaffeine_tests/tests/fixtures/lean_semantics/LN_NativeDecide.lean#3.0` | 0.010 | 0.010 | 0.040, direct check | 0.040, direct check | 1.0, C, root route |
| `O6lvl4__lean-lang-sandbox/LeanLangSandbox/ProjectEuler1.lean#3.0` | 0.011 | 0.010 | 0.025, direct check | 0.030, direct check | 20.3, C, root route |
| `lecopivo__NumLean/NumLean/Interfaces/MachinePrecision.lean#0.0` | 0.020 | 0.035 | 0.070, direct check | 0.050, direct check | failed |
| `arr-research__arr-research.github.io/papers/2026/10/2H/ARR-2026-2HHHW35HE98QVA5B/supplement/lean/Gowers.lean#2.0` | 0.010 | 0.047 | 0.090, direct check | 0.080, direct check | failed |
| `elliotglazer__busy-beaver/research-notes/nf-replication-20261119/NF_AxCount_194/lean/upstream/P196MachineSourceBounds.lean#0.0` | 0.021 | 144 | 111, direct check | 144, direct check | failed |
| `lean4/tests/elab/mergeSort.lean#0.0` | 0.011 | failed | 0.190, symbolic evaluation | 0.220, symbolic evaluation | failed |
| `sergei-shteiner__differential-symmetric-max-tsp/upper-bound/14520871599-14581760000-two-values/graph_certificate.lean#2.0` | 5.7 | failed | timeout | failed | failed |
| `arr-research__arr-research.github.io/papers/2026/10/2H/ARR-2026-2HHHW35HE98QVA5B/supplement/lean/Gowers.lean#5.0` | 0.011 | 0.012 | 0.036, direct check | 0.040, direct check | 56.7, C, root route |
| `qqq-wisc__tzap/lean/TzapLean/GF128.lean#0.0` | 0.010 | 0.010 | 0.030, direct check | 0.030, direct check | 12.9, C, root route |
| `lean4/tests/elab/slice.lean#0.0` | 0.031 | failed | 0.090, symbolic evaluation | 0.100, symbolic evaluation | 33.1, C, root route |
| `google-deepmind__formal-conjectures/FormalConjecturesForMathlib/Data/Nat/Squarefree.lean#5.0` | 0.010 | 0.011 | 0.020, direct check | 0.020, direct check | failed |
| `plasma-ai__erdos/lean/scripts/selftest/native_decide_admitted.lean#0.0` | 0.012 | 0.010 | 0.024, direct check | 0.024, direct check | 1.1, C, root route |
| `google-deepmind__formal-conjectures/FormalConjecturesForMathlib/Data/Nat/PerfectPower.lean#2.0` | 0.007 | 0.010 | 0.020, direct check | 0.020, direct check | failed |
| `lean4/tests/verif/Verif/runtime/RC.lean#4.0` | 0.020 | failed | failed | failed | failed |
| `Brahmastra-Labs__logicaffeine/crates/logicaffeine_tests/tests/fixtures/lean_semantics/LN_NativeDecide.lean#2.0` | 0.010 | 0.011 | 0.032, direct check | 0.023, direct check | 0.960, C, root route |
| `ChurilovMaksim__BGS/formalization/Bgs/MagneticTraceSmall.lean#0.0` | 0.120 | 38.3 | 23.4, direct check | 24.2, direct check | failed |
| `leanprover__LNSym/Tests/XZRTest.lean#11.0` | 0.011 | 0.022 | 0.032, direct check | 0.045, direct check | timeout |
| `leanprover__LNSym/Tests/LDSTTest.lean#13.0` | 0.020 | 0.057 | 0.121, direct check | 0.130, direct check | failed |
| `controls/rangePolymorphic:100` | 0.020 | failed | 0.050, symbolic evaluation | 0.060, symbolic evaluation | 76.0, C, root route |
| `controls/rangePolymorphic:101` | 0.020 | failed | 0.090, symbolic evaluation | 0.060, symbolic evaluation | 87.9, C, root route |
| `controls/rangePolymorphic:107` | 0.020 | failed | 0.050, symbolic evaluation | 0.090, symbolic evaluation | 66.0, C, root route |
| `controls/rangePolymorphic:108` | 0.020 | failed | 0.054, symbolic evaluation | 0.050, symbolic evaluation | 33.1, C, root route |
| `controls/rangePolymorphic:109` | 0.030 | failed | 0.070, symbolic evaluation | 0.050, symbolic evaluation | 74.8, C, root route |
| `controls/rangePolymorphic:110` | 0.030 | failed | 0.080, symbolic evaluation | 0.080, symbolic evaluation | 96.3, C, root route |
| `controls/rangePolymorphic:111` | 0.021 | failed | 0.050, symbolic evaluation | 0.070, symbolic evaluation | 64.9, C, root route |
| `controls/rangePolymorphic:112` | 0.021 | failed | 0.050, symbolic evaluation | 0.060, symbolic evaluation | 51.5, C, root route |
| `controls/rangePolymorphic:113` | 0.020 | failed | 0.060, rewriting | 0.050, rewriting | 1.0, C, root route |
| `controls/rangePolymorphic:115` | 0.020 | failed | 0.070, symbolic evaluation | 0.060, symbolic evaluation | 66.9, C, root route |
| `controls/rangePolymorphic:116` | 0.015 | failed | 0.042, symbolic evaluation | 0.037, symbolic evaluation | 33.0, C, root route |
| `controls/rangePolymorphic:117` | 0.022 | failed | 0.070, symbolic evaluation | 0.070, symbolic evaluation | 78.8, C, root route |
| `controls/rangePolymorphic:118` | 0.030 | failed | 0.130, symbolic evaluation | 0.140, symbolic evaluation | 79.3, C, root route |
| `controls/rangePolymorphic:119` | 0.020 | failed | 0.060, symbolic evaluation | 0.055, symbolic evaluation | 67.6, C, root route |
| `controls/rangePolymorphic:120` | 0.020 | failed | 0.040, symbolic evaluation | 0.060, symbolic evaluation | 78.3, C, root route |
| `controls/rangePolymorphic:121` | 0.054 | failed | 0.050, rewriting | 0.070, rewriting | 1.2, C, root route |
| `controls/rangePolymorphic:123` | 0.020 | failed | 0.060, symbolic evaluation | 0.080, symbolic evaluation | 78.1, C, root route |
| `controls/rangePolymorphic:124` | 0.014 | failed | 0.046, symbolic evaluation | 0.050, symbolic evaluation | 35.8, C, root route |
| `controls/rangePolymorphic:125` | 0.021 | failed | 0.060, symbolic evaluation | 0.080, symbolic evaluation | 90.2, C, root route |
| `controls/rangePolymorphic:126` | 0.023 | failed | 0.130, symbolic evaluation | 0.140, symbolic evaluation | 92.4, C, root route |
| `controls/rangePolymorphic:127` | 0.020 | failed | 0.070, symbolic evaluation | 0.080, symbolic evaluation | 79.3, C, root route |
| `controls/rangePolymorphic:128` | 0.022 | failed | 0.060, symbolic evaluation | 0.060, symbolic evaluation | 108, C, root route |
| `controls/rangePolymorphic:129` | 0.013 | 0.011 | 0.040, direct check | 0.033, direct check | 1.2, C, root route |
| `controls/rangePolymorphic:131` | 0.020 | failed | 0.052, symbolic evaluation | 0.060, symbolic evaluation | 71.6, C, root route |
| `controls/rangePolymorphic:132` | 0.022 | failed | 0.050, symbolic evaluation | 0.050, symbolic evaluation | 37.9, C, root route |
| `controls/rangePolymorphic:133` | 0.022 | failed | 0.090, symbolic evaluation | 0.080, symbolic evaluation | 85.8, C, root route |
| `controls/rangePolymorphic:134` | 0.016 | failed | 0.140, symbolic evaluation | 0.120, symbolic evaluation | 90.3, C, root route |
| `controls/rangePolymorphic:135` | 0.020 | failed | 0.055, symbolic evaluation | 0.060, symbolic evaluation | 77.9, C, root route |
| `controls/rangePolymorphic:136` | 0.030 | failed | 0.070, symbolic evaluation | 0.070, symbolic evaluation | 146, C, root route |
| `controls/rangePolymorphic:137` | 0.015 | 0.020 | 0.031, direct check | 0.024, direct check | 1.2, C, root route |
| `controls/rangePolymorphic:139` | 0.020 | failed | 0.250, symbolic evaluation | 0.230, symbolic evaluation | 44.2, C, root route |
| `controls/rangePolymorphic:140` | 0.022 | failed | 0.170, symbolic evaluation | 0.220, symbolic evaluation | 16.9, C, root route |
| `controls/rangePolymorphic:141` | 0.030 | failed | 0.250, symbolic evaluation | 0.240, symbolic evaluation | 52.5, C, root route |
| `controls/rangePolymorphic:142` | 0.024 | failed | 0.300, symbolic evaluation | 0.340, symbolic evaluation | 54.2, C, root route |
| `controls/rangePolymorphic:143` | 0.022 | failed | 0.250, symbolic evaluation | 0.220, symbolic evaluation | 45.0, C, root route |
| `controls/rangePolymorphic:146` | 0.020 | failed | 0.100, symbolic evaluation | 0.110, symbolic evaluation | 8.8, C, root route |
| `controls/rangePolymorphic:152` | 0.030 | failed | 0.230, symbolic evaluation | 0.210, symbolic evaluation | 73.8, C, root route |
| `controls/rangePolymorphic:153` | 0.020 | failed | 0.150, symbolic evaluation | 0.170, symbolic evaluation | 98.1, C, root route |
| `controls/rangePolymorphic:154` | 0.030 | failed | 0.220, symbolic evaluation | 0.200, symbolic evaluation | 86.0, C, root route |
| `controls/rangePolymorphic:155` | 0.024 | failed | 0.170, symbolic evaluation | 0.190, symbolic evaluation | 117, C, root route |
| `controls/rangePolymorphic:156` | 0.030 | failed | 0.072, symbolic evaluation | 0.082, symbolic evaluation | 37.8, C, root route |
| `controls/rangePolymorphic:157` | 0.030 | failed | 0.160, symbolic evaluation | 0.150, symbolic evaluation | 66.0, C, root route |
| `controls/rangePolymorphic:158` | 0.015 | failed | 0.100, symbolic evaluation | 0.090, symbolic evaluation | 53.7, C, root route |
| `controls/rangePolymorphic:159` | 0.020 | failed | 0.090, rewriting | 0.102, rewriting | 18.6, C, root route |
| `controls/rangePolymorphic:161` | 0.030 | failed | 0.160, symbolic evaluation | 0.160, symbolic evaluation | 74.8, C, root route |
| `controls/rangePolymorphic:162` | 0.026 | failed | 0.190, symbolic evaluation | 0.170, symbolic evaluation | 96.4, C, root route |
| `controls/rangePolymorphic:163` | 0.020 | failed | 0.160, symbolic evaluation | 0.170, symbolic evaluation | 91.1, C, root route |
| `controls/rangePolymorphic:164` | 0.026 | failed | 0.180, symbolic evaluation | 0.180, symbolic evaluation | 88.3, C, root route |
| `controls/rangePolymorphic:165` | 0.027 | failed | 0.097, symbolic evaluation | 0.092, symbolic evaluation | 61.4, C, root route |
| `controls/rangePolymorphic:166` | 0.030 | failed | 0.140, symbolic evaluation | 0.160, symbolic evaluation | 63.2, C, root route |
| `controls/rangePolymorphic:167` | 0.018 | failed | 0.100, symbolic evaluation | 0.100, symbolic evaluation | 25.9, C, root route |
| `controls/rangePolymorphic:168` | 0.020 | 0.015 | 0.024, direct check | 0.040, direct check | 20.8, C, root route |
| `controls/rangePolymorphic:170` | 0.022 | failed | 0.190, symbolic evaluation | 0.180, symbolic evaluation | 80.1, C, root route |
| `controls/rangePolymorphic:171` | 0.030 | failed | 0.160, symbolic evaluation | 0.180, symbolic evaluation | 102, C, root route |
| `controls/rangePolymorphic:172` | 0.030 | failed | 0.150, symbolic evaluation | 0.180, symbolic evaluation | 87.5, C, root route |
| `controls/rangePolymorphic:173` | 0.025 | failed | 0.210, symbolic evaluation | 0.180, symbolic evaluation | 88.4, C, root route |
| `controls/rangePolymorphic:174` | 0.030 | failed | 0.100, symbolic evaluation | 0.110, symbolic evaluation | 99.0, C, root route |
| `controls/rangePolymorphic:175` | 0.030 | failed | 0.180, symbolic evaluation | 0.160, symbolic evaluation | 68.7, C, root route |
| `controls/rangePolymorphic:176` | 0.022 | failed | 0.086, symbolic evaluation | 0.080, symbolic evaluation | 26.0, C, root route |
| `controls/rangePolymorphic:177` | 0.020 | 0.010 | 0.030, direct check | 0.040, direct check | 23.5, C, root route |
| `controls/rangePolymorphic:179` | 0.020 | failed | 0.180, symbolic evaluation | 0.180, symbolic evaluation | 77.0, C, root route |
| `controls/rangePolymorphic:180` | 0.024 | failed | 0.190, symbolic evaluation | 0.190, symbolic evaluation | 113, C, root route |
| `controls/rangePolymorphic:181` | 0.026 | failed | 0.150, symbolic evaluation | 0.180, symbolic evaluation | 90.7, C, root route |
| `controls/rangePolymorphic:182` | 0.023 | failed | 0.180, symbolic evaluation | 0.170, symbolic evaluation | 90.7, C, root route |
| `controls/rangePolymorphic:183` | 0.023 | failed | 0.080, symbolic evaluation | 0.100, symbolic evaluation | 128, C, root route |
| `controls/rangePolymorphic:184` | 0.021 | failed | 0.170, symbolic evaluation | 0.180, symbolic evaluation | 63.5, C, root route |
| `controls/rangePolymorphic:185` | 0.020 | failed | 0.091, symbolic evaluation | 0.110, symbolic evaluation | 29.1, C, root route |
| `controls/rangePolymorphic:186` | 0.020 | 0.014 | 0.032, direct check | 0.032, direct check | 22.8, C, root route |
| `controls/rangePolymorphic:188` | 0.021 | failed | 0.470, symbolic evaluation | 0.480, symbolic evaluation | 86.0, C, root route |
| `controls/rangePolymorphic:189` | 0.030 | failed | 0.600, symbolic evaluation | 0.620, symbolic evaluation | 170, C, root route |
| `controls/rangePolymorphic:190` | 0.025 | failed | 0.540, symbolic evaluation | 0.530, symbolic evaluation | 116, C, root route |
| `controls/rangePolymorphic:191` | 0.030 | failed | 0.630, symbolic evaluation | 0.550, symbolic evaluation | 118, C, root route |
| `controls/rangePolymorphic:192` | 0.024 | failed | 0.650, symbolic evaluation | 0.540, symbolic evaluation | 59.4, C, root route |
| `controls/rangePolymorphic:193` | 0.030 | failed | 0.450, symbolic evaluation | 0.440, symbolic evaluation | 47.9, C, root route |
| `controls/rangePolymorphic:194` | 0.020 | failed | 0.290, symbolic evaluation | 0.310, symbolic evaluation | 26.8, C, root route |
| `controls/sint_conversions:1` | 0.010 | 0.015 | 0.024, direct check | 0.040, direct check | 2.7, C, run route |
| `controls/sint_conversions:3` | 0.011 | 0.014 | 0.040, direct check | 0.030, direct check | 2.7, C, run route |
| `controls/sint_conversions:5` | 0.022 | 0.010 | 0.022, direct check | 0.026, direct check | 3.0, C, run route |
| `controls/sint_conversions:7` | 0.010 | failed | 0.210, symbolic evaluation | 0.310, symbolic evaluation | 9.8, C, root route |
| `controls/sint_conversions:11` | 0.014 | 0.011 | 0.040, direct check | 0.024, direct check | 2.9, C, run route |
| `controls/sint_conversions:13` | 0.020 | 0.020 | 0.040, direct check | 0.040, direct check | 3.0, C, run route |
| `controls/sint_conversions:15` | 0.010 | 0.010 | 0.034, direct check | 0.033, direct check | 2.9, C, run route |
| `controls/sint_conversions:17` | 0.010 | failed | 0.230, symbolic evaluation | 0.220, symbolic evaluation | 9.6, C, root route |
| `controls/sint_conversions:21` | 0.009 | 0.011 | 0.034, direct check | 0.040, direct check | 3.0, C, run route |
| `controls/sint_conversions:23` | 0.010 | 0.020 | 0.020, direct check | 0.030, direct check | 3.0, C, run route |
| `controls/sint_conversions:25` | 0.010 | 0.011 | 0.030, direct check | 0.040, direct check | 2.8, C, run route |
| `controls/sint_conversions:27` | 0.012 | failed | 0.120, symbolic evaluation | 0.150, symbolic evaluation | 8.9, C, root route |
| `controls/sint_conversions:30` | 0.020 | 0.012 | 0.040, direct check | 0.030, direct check | 2.9, C, run route |
| `controls/sint_conversions:32` | 0.015 | 0.020 | 0.030, direct check | 0.030, direct check | 2.8, C, run route |
| `controls/sint_conversions:34` | 0.013 | 0.020 | 0.025, direct check | 0.040, direct check | 3.0, C, run route |
| `controls/sint_conversions:36` | 0.020 | failed | 0.290, symbolic evaluation | 0.230, symbolic evaluation | 12.1, C, root route |
| `controls/sint_conversions:40` | 0.020 | failed | 0.380, symbolic evaluation | 0.290, symbolic evaluation | 10.7, C, root route |
| `controls/sint_conversions:43` | 0.010 | failed | 0.320, symbolic evaluation | 0.280, symbolic evaluation | 11.0, C, root route |
| `controls/sint_conversions:46` | 0.020 | failed | 0.270, symbolic evaluation | 0.290, symbolic evaluation | 9.9, C, root route |
| `controls/sint_conversions:49` | 0.020 | failed | 0.380, symbolic evaluation | 0.340, symbolic evaluation | 11.1, C, root route |
| `controls/array_isEqvAux:20` | 0.041 | failed | 0.040, rewriting | 0.037, rewriting | 1.0, C, root route |
| `controls/array_isEqvAux:30` | 0.022 | 0.020 | 0.043, direct check | 0.040, direct check | 16.8, C, root route |
| `controls/array_isEqvAux:33` | 0.020 | 0.011 | 0.065, rewriting | 0.055, rewriting | 20.3, C, root route |
| `controls/array_isEqvAux:36` | 0.020 | 0.020 | 0.021, direct check | 0.030, direct check | 13.5, C, root route |
| `controls/array_isEqvAux:39` | 0.017 | 0.011 | 0.023, direct check | 0.030, direct check | 20.6, C, root route |
| `controls/array_isEqvAux:42` | 0.011 | 0.020 | 0.040, direct check | 0.036, direct check | 20.0, C, root route |
| `controls/array_isEqvAux:45` | 0.017 | 0.020 | 0.060, direct check | 0.060, direct check | 16.0, C, root route |
| `controls/array_isEqvAux:48` | 0.020 | 0.020 | 0.056, direct check | 0.062, direct check | 20.7, C, root route |
| `controls/array_isEqvAux:51` | 0.020 | 0.013 | 0.039, direct check | 0.024, direct check | 14.6, C, root route |
| `controls/array_isEqvAux:54` | 0.025 | 0.013 | 0.044, direct check | 0.050, direct check | 24.9, C, root route |
| `controls/array_isEqvAux:57` | 0.014 | 0.014 | 0.032, direct check | 0.042, direct check | 17.1, C, root route |
| `controls/trivial_uint:18` | 0.012 | 0.010 | 0.020, direct check | 0.040, direct check | 2.0, C, run route |
| `controls/trivial_uint:20` | 0.011 | 0.016 | 0.030, direct check | 0.028, direct check | 1.8, C, run route |
| `controls/trivial_uint:22` | 0.014 | 0.010 | 0.037, direct check | 0.028, direct check | 2.1, C, run route |
| `controls/trivial_uint:24` | 0.015 | 0.010 | 0.032, direct check | 0.040, direct check | 1.9, C, run route |
| `controls/trivial_uint:29` | 0.010 | failed | 0.200, symbolic evaluation | 0.180, symbolic evaluation | 2.4, C, root route |
| `controls/string_slice:267` | 0.011 | failed | 0.190, rewriting | 0.180, rewriting | 6.4, C, root route |
| `controls/string_slice:268` | 0.020 | failed | 0.300, rewriting | 0.310, rewriting | 14.6, C, root route |
| `controls/string_slice:269` | 0.017 | failed | 0.360, rewriting | 0.310, rewriting | 27.6, C, root route |
| `controls/11773:15` | 0.021 | 0.015 | 0.023, direct check | 0.026, direct check | 16.3, C, root route |
| `controls/11773:29` | 0.020 | 0.010 | 0.041, direct check | 0.032, direct check | 26.2, C, root route |
