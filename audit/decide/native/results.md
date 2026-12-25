# The native_decide benchmark: results

The earlier runs measured tree 1769de8ae8128aa9b35dc4539a7597843c7bba8a 7a3211b6f7b878092467de711efafd432bebdbaa (commit d911189aa100fc92f5f573566caa45c734a07bd0) on Intel(R) Xeon(R) Platinum 8275CL CPU @ 3.00GHz, 96 hardware threads; the column `certified, fix` is certified_decide on tree 1d5225bf2a0f1edba0eafbf3d72de1a144e8368b 7a3211b6f7b878092467de711efafd432bebdbaa (commit db494115592366a23f7082c3b979bf1961fa4a6c), which gives each synchronous kernel check a heartbeat count of its own. Each goal is measured in its own Lean process, at most two at once, with a 36 GB memory cap and LEAN_NUM_THREADS=6; the runs recorded here ran at nice 5, in scopes of CPU weight 100 and, in the later runs, 300, where the runner now uses nice 19 and the default weight (100), which change the wall clock of a run more than its CPU time. The imports and the file before the goal are not timed. A time is that of the tactic plus the kernel check of its proof as a theorem, in CPU time: of the measuring thread (µs), or of the process with its threads and child processes (10 ms ticks) when that is larger. CPU time is used because the jobs of the box share a quota of 7 cores, so that a run got between a fifth and all of a core depending on the other jobs; wall-clock times are in results.json. A goal is stopped when it has used 600 s of CPU time, or 2400 s of wall clock, since it started. Lean runs with `Elab.async` off, and the goal starts from a heartbeat count of zero, as a proof that Lean elaborates in a task of its own does; the elaboration's limit is measured from the tactic's start either way, and the kernel's limit counts its steps on a counter of its own, which `addDecl` restarts for each check. The first run of each method uses the options of the source file; a run that hits a heartbeat or recursion limit may be repeated with `maxHeartbeats 0` and `maxRecDepth 100000`, under the same caps; for certified_decide these reruns are of the checkout with the fix, and stand for both columns, since at `maxHeartbeats 0` the fix changes nothing. A run that the kernel's OOM killer stops at the memory cap is recorded as such, with its peak; a run that something outside the runner killed is repeated (results-rerun.json).

## Goals that no proof reaches

Lean 4.37.0 has no proof of these 4 of the 92 measured goals. They are in no count and no percentage below, which are over the other 88. A goal that is only hard, or that stops at a limit, is not one of them.

- lean4/tests/elab/dynamic.lean#0.0: `Dynamic.mk` and `Dynamic.get?` are opaque (Init/Dynamic.lean), and Lean states no theorem about them.
- lean4/tests/elab/nativeReflBackdoor.lean#0.0: false: it says `f true = false` for `def f b := b`; `native_decide` runs the replacement that `implemented_by` names, and the kernel proves the negation.
- mathlib4/MathlibTest/Algebra/Polynomial.lean#1.0: needs the string that `Std.Format.be` prints, a private partial definition of Init/Data/Format/Basic.lean of which Lean states no equation.
- mathlib4/MathlibTest/Algebra/Polynomial.lean#7.0: needs the string that `Std.Format.be` prints, a private partial definition of Init/Data/Format/Basic.lean of which Lean states no equation.

## Symbolic fallback

Commit 249ced914e08d1d06bbfed87b617e1f88525e973 (results-symbolic.json) measured 92 goals. On the eligible goals shared with results-kfirst.json, `certified_decide` proved 76 of 88 goals (86%) at the files' original limits. It gained 5 and lost 0.

Source proofs came from direct kernel reduction (61) and symbolic evaluation (5). Proofs from certified C used the run route (0) and the kernel route (10). When direct reduction gets stuck, the tactic tries symbolic evaluation with the unused decision budget after the C routes fail.

## certified_decide with Lean's kernel decision first

Commit b32cace04ce92f8a8f1cf675dab27bd0eb5dd775 (results-kfirst.json). `certified_decide` tries Lean's kernel decision, the proof of `decide +kernel`, with `certified.kernelShare` set to 10 percent of `maxHeartbeats`, then its two routes from C code with the budgets that they had, and then the kernel decision with all of `maxHeartbeats` when it had stopped at its limit. Every proof uses only `propext`, `Classical.choice` and `Quot.sound`. The new runs used one goal per 36 GB job. Each row records its processor in `cpu`. The timing comparisons below use only the earlier runs.

- 66 goals on Intel(R) Xeon(R) Gold 6130 CPU @ 2.10GHz
- 9 goals on Intel(R) Xeon(R) Platinum 8276 CPU @ 2.20GHz
- 9 goals on Intel(R) Xeon(R) Platinum 8352Y CPU @ 2.20GHz
- 8 goals on AMD EPYC 7543 32-Core Processor

| method | proved, of 88 | proved, of all 92 measured | CPU time / native, median | CPU time / native, p90 |
|---|---|---|---|---|
| `native_decide` | 88 (100%) | 92 | 1.00× | 1.00× |
| `decide +kernel` | 61 (69%) | 61 | 1.00× | 93.8× |
| `certified_decide` before, from C code only (`certified, fix`) | 40 (45%) | 40 | 2,109× | 21,584× |
| `certified_decide` now (`certified, kernel first`) | 71 (81%) | 71 | - | - |

Against `results.json` under the files' original options, `certified_decide` gained 45 goals and lost 0.

- Gained `Brahmastra-Labs__logicaffeine/crates/logicaffeine_tests/tests/fixtures/lean_conformance/cases/t11_adversarial/T11-005_normalize_fuel_exhaustion.lean#3.0`
- Gained `ChurilovMaksim__BGS/formalization/Bgs/NativeFarClockScaleGuard.lean#0.0`
- Gained `ChurilovMaksim__BGS/formalization/Bgs/NativeFarClockScaleGuard.lean#1.0`
- Gained `MoonshotAI__TCSExam/tasks/construction/graph-tsp-gap/solution/Basic.lean#1.0`
- Gained `MoonshotAI__TCSExam/tasks/construction/kissing-d9/solution/Basic.lean#0.0`
- Gained `O6lvl4__lean-lang-sandbox/LeanLangSandbox/ProjectEuler0.lean#1.0`
- Gained `O6lvl4__lean-lang-sandbox/LeanLangSandbox/ProjectEuler1.lean#0.0`
- Gained `O6lvl4__lean-lang-sandbox/LeanLangSandbox/ProjectEuler1.lean#2.0`
- Gained `SurmountSystems__beastdb/beastdb/Engine.lean#21.0`
- Gained `V-Sekai-archive__interactor-tool-godot-curvenet/lean/Curvenet/Features/KnownKnowns/ScaledFrames.lean#0.0`
- Gained `V-Sekai-fire__interactor-drape-guest/lean/Cloth/Avbd/Coloring.lean#2.0`
- Gained `V-Sekai__TOOL_cloth_dynamics/lean/Cloth/Avbd/AdjacencyKwise.lean#1.0`
- Gained `arr-research__arr-research.github.io/papers/2026/10/2H/ARR-2026-2HHHW35HE98QVA5B/supplement/lean/Gowers.lean#4.0`
- Gained `arr-research__arr-research.github.io/papers/2026/10/4C/ARR-2026-4CFDWEQNKA9F69BX/versions/v2/supplement/Green22.lean#5.0`
- Gained `cirosantilli__project-euler-solutions/ProjectEulerSolutions/Equiv/P33.lean#0.0`
- Gained `cirosantilli__project-euler-solutions/ProjectEulerSolutions/P10.lean#0.0`
- Gained `cirosantilli__project-euler-solutions/ProjectEulerSolutions/P5.lean#0.0`
- Gained `cirosantilli__project-euler-solutions/ProjectEulerSolutions/P7.lean#0.0`
- Gained `elliotglazer__busy-beaver/research-notes/nf-replication-20261119/NF_AxCount_194/lean/src/P194MachineSourceBounds.lean#1.0`
- Gained `elliotglazer__busy-beaver/research-notes/nf-replication-20261119/NF_AxCount_194/lean/upstream/P196MachineSourceBounds.lean#1.0`
- Gained `google-deepmind__formal-conjectures/FormalConjecturesForMathlib/Data/Nat/Squarefree.lean#4.0`
- Gained `hardenedlinux__cedar-poo-spec/Tests/Gateway/OAuthPAR.lean#0.0`
- Gained `lean4/tests/bench/states35.lean#0.0`
- Gained `lean4/tests/elab/grind_mon_order.lean#0.0`
- Gained `lean4/tests/elab/grind_mon_order.lean#1.0`
- Gained `lean4/tests/elab/grind_mon_order.lean#3.0`
- Gained `lean4/tests/elab/grind_mon_order.lean#8.0`
- Gained `lean4/tests/elab/rangePolymorphic.lean#28.0`
- Gained `lean4/tests/elab/rangePolymorphic.lean#65.0`
- Gained `lean4/tests/elab/state12.lean#0.0`
- Gained `leanprover__LNSym/Tests/BranchTest.lean#0.0`
- Gained `leanprover__LNSym/Tests/BranchTest.lean#10.0`
- Gained `leanprover__LNSym/Tests/BranchTest.lean#8.0`
- Gained `leanprover__LNSym/Tests/LDSTTest.lean#0.0`
- Gained `leanprover__LNSym/Tests/SMovUMovTest.lean#6.0`
- Gained `leanprover__LNSym/Tests/XZRTest.lean#10.0`
- Gained `leanprover__LNSym/Tests/XZRTest.lean#17.0`
- Gained `leanprover__LNSym/Tests/XZRTest.lean#19.0`
- Gained `lecopivo__NumLean/NumLean/Interfaces/MachinePrecision.lean#1.0`
- Gained `mathlib4/MathlibTest/Linter/TextBased.lean#0.18`
- Gained `mathlib4/MathlibTest/Linter/TextBased.lean#0.6`
- Gained `sharmaeklavya2__lean-projects/BinPack/Harmonic/Core.lean#0.0`
- Gained `sharmaeklavya2__lean-projects/BinTree/Build.lean#0.0`
- Gained `spitters__catcrypt-compiler/CatCrypt/Crypto/SecureCompilation/VIR/DataDependentControlFlow.lean#1.0`
- Gained `spitters__catcrypt-compiler/CatCrypt/Crypto/SecureCompilation/VIR/Sha256DwordRoundWords.lean#0.0`

Against `results-after.json` under the files' original options, `certified_decide` gained 31 goals and lost 0.


The table below gives the route of each proof, read from its proof term.

- Lean's kernel decision (no claim about C code): 61.
- the run route: 0.
- the kernel route: 10 (Brahmastra-Labs__logicaffeine/crates/logicaffeine_tests/tests/fixtures/lean_conformance/cases/t11_adversarial/T11-005_normalize_fuel_exhaustion.lean#3.0, lean4/tests/elab/grind_mon_order.lean#0.0, lean4/tests/elab/grind_mon_order.lean#1.0, lean4/tests/elab/grind_mon_order.lean#3.0, lean4/tests/elab/grind_mon_order.lean#8.0, lean4/tests/elab/rangePolymorphic.lean#28.0, lean4/tests/elab/rangePolymorphic.lean#31.0, lean4/tests/elab/rangePolymorphic.lean#4.0, lean4/tests/elab/rangePolymorphic.lean#65.0, lean4/tests/elab/sint_conversions.lean#3.0).

The remaining 17 goals have no proof in this run.

## Corpus

GitHub: the first 1000 results of code search for `native_decide` in Lean files come from 289 repositories (without leanprover/lean4 and leanprover-community/mathlib4, taken whole). In a random order (seed 20261221), 62 were looked at until 30 were taken; skipped: 28 no use in code (only in comments or strings); 4 no file with uses has imports available on Lean 4.37.0. Of a taken repository, at most 3 files with uses are chosen at random, and every use of a chosen file is in the corpus.

| project | commit | selection | files scanned / chosen | uses | goals native_decide proves |
|---|---|---|---|---|---|
| lean4 | 8ace68f13a | every file of tests/ with a native_decide use | 41 / 41 | 225 | 223 |
| mathlib4 | b19a33db33 | every file of MathlibTest/ with a native_decide use | 3 / 3 | 22 | 68 |
| strata-org__Strata | f4cb732617 | 3 of the 4 files with uses and resolvable imports, at random (seed 20261221/strata-org/Strata) | 0 / 3 | 0 | 0 |
| qqq-wisc__tzap | 09964fcd10 | 3 of the 4 files with uses and resolvable imports, at random (seed 20261221/qqq-wisc/tzap) | 1 / 3 | 1 | 1 |
| math-proof__lemma | cd8b073e5a | 3 of the 28 files with uses and resolvable imports, at random (seed 20261221/math-proof/lemma) | 1 / 3 | 1 | 1 |
| arr-research__arr-research.github.io | 17b32c8158 | 3 of the 6 files with uses and resolvable imports, at random (seed 20261221/arr-research/arr-research.github.io) | 3 / 3 | 17 | 17 |
| tacogips__raven | 2edbba0598 | 3 of the 3 files with uses and resolvable imports, at random (seed 20261221/tacogips/raven) | 3 / 3 | 3 | 3 |
| plasma-ai__erdos | 5c555a89c6 | 3 of the 3 files with uses and resolvable imports, at random (seed 20261221/plasma-ai/erdos) | 3 / 3 | 3 | 3 |
| SNAPKITTYWEST__aes-formal | 2ed3d33034 | 3 of the 7 files with uses and resolvable imports, at random (seed 20261221/SNAPKITTYWEST/aes-formal) | 3 / 3 | 15 | 1 |
| guoshaoyang-pku__lean-poincare | c67d9a4986 | 3 of the 52 files with uses and resolvable imports, at random (seed 20261221/guoshaoyang-pku/lean-poincare) | 3 / 3 | 3 | 3 |
| yanyanzheng96__VeriWorld-release | 118fe3ad21 | 3 of the 3 files with uses and resolvable imports, at random (seed 20261221/yanyanzheng96/VeriWorld-release) | 3 / 3 | 46 | 10 |
| aomussi__perfect-cuboid-lean | c95c2665b4 | 3 of the 18 files with uses and resolvable imports, at random (seed 20261221/aomussi/perfect-cuboid-lean) | 2 / 3 | 4 | 4 |
| lecopivo__NumLean | 2d54625a2a | 3 of the 9 files with uses and resolvable imports, at random (seed 20261221/lecopivo/NumLean) | 1 / 3 | 2 | 2 |
| V-Sekai-archive__interactor-tool-godot-curvenet | 85de1be632 | 3 of the 40 files with uses and resolvable imports, at random (seed 20261221/V-Sekai-archive/interactor-tool-godot-curvenet) | 3 / 3 | 51 | 51 |
| SurmountSystems__beastdb | 9f24be4f6e | 2 of the 2 files with uses and resolvable imports, at random (seed 20261221/SurmountSystems/beastdb) | 1 / 2 | 44 | 44 |
| ajtaurence__2x2x2x2-gods-number-stm-29-upper-bound | cdf9c67f16 | 3 of the 25 files with uses and resolvable imports, at random (seed 20261221/ajtaurence/2x2x2x2-gods-number-stm-29-upper-bound) | 0 / 3 | 0 | 0 |
| noodlemind__pstack-plugin | 24a8070621 | 2 of the 2 files with uses and resolvable imports, at random (seed 20261221/noodlemind/pstack-plugin) | 2 / 2 | 2 | 2 |
| ChurilovMaksim__BGS | 416ed91851 | 3 of the 42 files with uses and resolvable imports, at random (seed 20261221/ChurilovMaksim/BGS) | 3 / 3 | 4 | 4 |
| hardenedlinux__cedar-poo-spec | cd832a51b6 | 3 of the 13 files with uses and resolvable imports, at random (seed 20261221/hardenedlinux/cedar-poo-spec) | 1 / 3 | 4 | 4 |
| V-Sekai-fire__interactor-drape-guest | 8f0a1bba7e | 3 of the 4 files with uses and resolvable imports, at random (seed 20261221/V-Sekai-fire/interactor-drape-guest) | 3 / 3 | 8 | 8 |
| Brahmastra-Labs__logicaffeine | 29044109e0 | 3 of the 10 files with uses and resolvable imports, at random (seed 20261221/Brahmastra-Labs/logicaffeine) | 3 / 3 | 10 | 10 |
| Tialo__skills | 503ce2f55d | 1 of the 1 files with uses and resolvable imports, at random (seed 20261221/Tialo/skills) | 1 / 1 | 1 | 1 |
| MoonshotAI__TCSExam | 83f365be4b | 3 of the 16 files with uses and resolvable imports, at random (seed 20261221/MoonshotAI/TCSExam) | 3 / 3 | 17 | 4 |
| sharmaeklavya2__lean-projects | e899638e23 | 3 of the 4 files with uses and resolvable imports, at random (seed 20261221/sharmaeklavya2/lean-projects) | 3 / 3 | 4 | 4 |
| elliotglazer__busy-beaver | b49433bb83 | 3 of the 32 files with uses and resolvable imports, at random (seed 20261221/elliotglazer/busy-beaver) | 3 / 3 | 5 | 5 |
| Tianshi-Xu__tainverify_lean | 9cfbfc7804 | 3 of the 565 files with uses and resolvable imports, at random (seed 20261221/Tianshi-Xu/tainverify_lean) | 0 / 3 | 0 | 0 |
| V-Sekai__TOOL_cloth_dynamics | 94b8356cea | 3 of the 3 files with uses and resolvable imports, at random (seed 20261221/V-Sekai/TOOL_cloth_dynamics) | 3 / 3 | 8 | 8 |
| IT-Help-San-Diego__tetrasemaphore | a77172366d | 2 of the 2 files with uses and resolvable imports, at random (seed 20261221/IT-Help-San-Diego/tetrasemaphore) | 2 / 2 | 2 | 2 |
| csells__freecell-verified | 8600da611f | 3 of the 37 files with uses and resolvable imports, at random (seed 20261221/csells/freecell-verified) | 3 / 3 | 3 | 3 |
| sergei-shteiner__differential-symmetric-max-tsp | c3acff3f5b | 3 of the 15 files with uses and resolvable imports, at random (seed 20261221/sergei-shteiner/differential-symmetric-max-tsp) | 3 / 3 | 10 | 7 |
| spitters__catcrypt-compiler | 77674c6780 | 3 of the 149 files with uses and resolvable imports, at random (seed 20261221/spitters/catcrypt-compiler) | 2 / 3 | 4 | 4 |
| watany-dev__chokkin | eb05c94a55 | 3 of the 8 files with uses and resolvable imports, at random (seed 20261221/watany-dev/chokkin) | 1 / 3 | 2 | 0 |
| O6lvl4__lean-lang-sandbox | 20be2fd61b | 3 of the 3 files with uses and resolvable imports, at random (seed 20261221/O6lvl4/lean-lang-sandbox) | 3 / 3 | 11 | 11 |
| google-deepmind__formal-conjectures | 280e5a84ca | 2 of the 2 files with uses and resolvable imports, at random (seed 20261221/google-deepmind/formal-conjectures) | 2 / 2 | 9 | 9 |
| leanprover__LNSym | 9dbef107d4 | 8 of the 12 files with uses and resolvable imports, at random (seed 20261221/leanprover/LNSym) | 8 / 8 | 65 | 65 |
| cedar-policy__cedar-spec | b182068fb5 | 2 of the 2 files with uses and resolvable imports, at random (seed 20261221/cedar-policy/cedar-spec) | 2 / 2 | 16 | 16 |
| cirosantilli__project-euler-solutions | aee1926b83 | 8 of the 25 files with uses and resolvable imports, at random (seed 20261221/cirosantilli/project-euler-solutions) | 7 / 8 | 11 | 11 |

Files not scanned:

- strata-org__Strata/StrataTest/DL/Imperative/PathConditionsFoldTest.lean: local import Strata.DL.Imperative.EvalContext: a local import failed
- strata-org__Strata/StrataTest/DL/Imperative/StepStmtTest.lean: local import Strata.DL.Imperative.StmtSemantics: a local import failed
- strata-org__Strata/StrataTest/DL/Lambda/Denote/Tautologies.lean: local import Strata.DL.Lambda.Denote.LExprDenote: a local import failed
- lecopivo__NumLean/Tests/HTupleCoercions.lean: local import NumLean.Data.FinHTuple.FinHTupleMap: a local import failed
- lecopivo__NumLean/Tests/VectorRangeIterators.lean: local import NumLean.Data.Vector: a local import failed
- SurmountSystems__beastdb/beastdb/Persist.lean: local import beastdb.Engine: does not compile: beastdb/Engine.lean:913:53: error: Type mismatch: After simplification, term
- ajtaurence__2x2x2x2-gods-number-stm-29-upper-bound/STM29/H1/Covers/H1HomePartitionData.lean: local import STM29.H1.Covers.H1HomePartition: a local import failed
- ajtaurence__2x2x2x2-gods-number-stm-29-upper-bound/STM29/H1/Orientation/H1SevenShortcutEntries.lean: local import STM29.H1.Orientation.H1SevenShortcuts: a local import failed
- ajtaurence__2x2x2x2-gods-number-stm-29-upper-bound/STM29/PermutationSearch/WordActions/WordPackingSoundness.lean: local import STM29.PermutationSearch.Coordinates.WordSignatures: a local import failed
- Tianshi-Xu__tainverify_lean/trainverify/denote/yoco_goals/L17ZigzagMoERouter.lean: local import denote.yoco_goals.L17ZigzagMoENormRouter: a local import failed
- Tianshi-Xu__tainverify_lean/trainverify/denote/yoco_goals/L23FaithfulLossGoals.lean: local import denote.yoco_goals.L23FaithfulHead: a local import failed
- Tianshi-Xu__tainverify_lean/trainverify/denote/yoco_goals/SDFSL12C.lean: local import denote.MultirefGeneral: a local import failed
- spitters__catcrypt-compiler/CatCrypt/Crypto/SecureCompilation/X86Backend/IndexedAddrEmit.lean: local import CatCrypt.Crypto.SecureCompilation.X86Backend.AsmPrinter: does not compile: CatCrypt/Crypto/SecureCompilation/X86Backend/AsmPrinter.lean:115:15: error: Tactic `rewrite` failed: Did not find an occurrence of the pattern
- watany-dev__chokkin/docs/dev/formal/lean/marker_naming/MarkerNaming/Proofs.lean: local import MarkerNaming.Pep440: does not compile: MarkerNaming/Pep440.lean:56:31: error(lean.invalidField): Invalid field `toLower`: The environment does not contain `String.Slice.toLower`, so it is not possible to project the field `toLower` from an expression
- watany-dev__chokkin/docs/dev/formal/lean/shell/ShellSpec/Proofs.lean: local import ShellSpec.Exec: a local import failed
- cirosantilli__project-euler-solutions/ProjectEulerSolutions/P2.lean: local import ProjectEulerStatements.P2: does not compile: ProjectEulerStatements/P2.lean:208:14: error: Function expected at
- qqq-wisc__tzap/lean/TzapLean/Decompose.lean: local import TzapLean.Pass: a local import failed
- qqq-wisc__tzap/lean/TzapLean/GF128Bridge.lean: local import TzapLean.GF128Field: a local import failed
- math-proof__lemma/Lemma/LaurentSeries/LaurentSeries.lean: local import Initialize.Tactic.Attr.Basic: a local import failed
- math-proof__lemma/Lemma/Matrix/DeterminantsBasic.lean: local import Initialize.Tactic.Attr.Basic: a local import failed
- aomussi__perfect-cuboid-lean/CuboidCurves/NegativeUnitOrbits.lean: local import CuboidCurves.InteriorMirrorStrata: a local import failed
- hardenedlinux__cedar-poo-spec/Tests/Data/ProtectedStorage.lean: local import Productions.Data.ProtectedStorageFixture: a local import failed
- hardenedlinux__cedar-poo-spec/Tests/Health/ModelStewardship.lean: local import Examples.Health.ModelStewardship.Admission: a local import failed

Scanned files where native_decide did not prove every invocation (those invocations are not goals of the corpus: tests that expect failure, or errors under Lean 4.37.0):

- mathlib4/MathlibTest/Linter/TextBased.lean: 47 of 48 invocations proved; first error: cannot evaluate code because 'allLinterDefinedCharacterLists' uses 'sorry' and/or contains errors
- lean4/tests/elab/10213.lean: 0 of 1 invocations proved; first error: audit_decide: native failed
- lean4/tests/elab/11773.lean: 2 of 4 invocations proved; first error: audit_decide: native failed
- lean4/tests/elab/16205.lean: 1 of 2 invocations proved; first error: audit_decide: native failed
- lean4/tests/elab/4306.lean: 0 of 1 invocations proved; first error: audit_decide: native failed
- lean4/tests/elab/compiler_bug_neutral.lean: 0 of 2 invocations proved; first error: audit_decide: native failed
- lean4/tests/elab/decideNative.lean: 2 of 9 invocations proved; first error: ❌️ Docstring on `#guard_msgs` does not match generated message:
- lean4/tests/elab/foldlUnsafe_bug.lean: 1 of 3 invocations proved; first error: audit_decide: native failed
- lean4/tests/elab/issue7318.lean: 14 of 16 invocations proved; first error: -
- lean4/tests/elab/lcnfCache.lean: 0 of 1 invocations proved; first error: audit_decide: native failed
- lean4/tests/elab/noncomputable_decide.lean: 0 of 1 invocations proved; first error: audit_decide: native failed
- lean4/tests/elab/withPtrEq.lean: 0 of 1 invocations proved; first error: audit_decide: native failed
- lean4/tests/elab_fail/1825.lean: 0 of 1 invocations proved; first error: audit_decide: native failed
- SNAPKITTYWEST__aes-formal/lean/Phase12_ConjectureClosures.lean: 0 of 5 invocations proved; first error: Application type mismatch: The argument let S := fun x => ⟨(let x := let x := let x := let x := let x := let x := [176, 84, 187, 22]; 65 :: 153 :: 45 :: 15 :: x
- SNAPKITTYWEST__aes-formal/lean/ReversedRelativeState.lean: 1 of 2 invocations proved; first error: Tactic `native_decide` evaluated that the proposition QuantumDigitalOperator.aes_low_rank_input_count * 10 < QuantumDigitalOperator.aes_sbox_input_space is fals
- yanyanzheng96__VeriWorld-release/veriworld/benchmark/interactive_control/mazenavfps/lean_verify/MazeConnectivity.lean: 0 of 21 invocations proved; first error: Tactic `native_decide` failed: Could not evaluate decidable instance. Error: cannot evaluate code because 'generateGrid' uses 'sorry' and/or contains errors
- yanyanzheng96__VeriWorld-release/veriworld/benchmark/interactive_control/tunnel_nav3d/lean_verify/TunnelConnectivity.lean: 0 of 15 invocations proved; first error: Tactic `native_decide` failed: Could not evaluate decidable instance. Error: cannot evaluate code because 'generateBaseGrid' uses 'sorry' and/or contains errors
- watany-dev__chokkin/docs/dev/formal/lean/patterns/Patterns/Setuptools.lean: 0 of 2 invocations proved; first error: Tactic `native_decide` failed: Could not evaluate decidable instance. Error: cannot evaluate code because 'Patterns.Setuptools.under' uses 'sorry' and/or contai
- sergei-shteiner__differential-symmetric-max-tsp/upper-bound/696997416973-699924480000-two-values/doubled_graph.lean: 0 of 3 invocations proved; first error: Tactic `native_decide` failed: Could not evaluate decidable instance. Error: cannot evaluate code because 'DoubledParityCertificate.edges' uses 'sorry' and/or c

609 goals from 544 uses in 115 files of 33 projects; 505 distinct statements. Measured: every goal of a use that makes at most 4 goals, else 4 of them at random (seeded by the use), then of a file every goal so chosen when there are at most 8, else 8 of them at random (seeded by the file). The goals are measured in a seeded order, in which the place of a goal is a hash of its name; 92 goals have runs of every method (88 without the 4 that no proof reaches), exactly the first 92 goals of that order over the 350 chosen. The corpus was not fixed before the measurement: it grew while the measurement ran (353 goals at commit 60db51a987, 609 goals at commit 79f7548ee9), and it is a selection (the GitHub repositories in a seeded order, the named projects by name, and only files whose imports resolve on Lean 4.37.0), not a sample of every use.

## Outcomes

The kernel-first measurements use only the original file options. There are no unlimited reruns for this column.

| method | proved | failed | of which at a limit | stopped at the time cap | stopped at the memory cap | crashed | proved, without limits too |
|---|---|---|---|---|---|---|---|
| native | 88 (100%) | 0 | 0 | 0 | 0 | 0 | 88 (100%) |
| kernel | 61 (69%) | 26 | 0 | 0 | 1 | 0 | 61 (69%) |
| certified | 26 (30%) | 58 | 45 | 2 | 0 | 2 | 27 (31%) |
| certified, fix | 40 (45%) | 44 | 14 | 2 | 0 | 2 | 41 (47%) |
| certified, kernel first | 71 (81%) | 15 | 5 | 0 | 0 | 2 | 71 (81%) |

certified: routes of the proofs: 3 run route (Lean source → C claim of the decision function and a checked run of its C code), 23 kernel route (the kernel evaluates the decision in the certificate of `decide p`).

certified, fix: routes of the proofs: 3 run route (Lean source → C claim of the decision function and a checked run of its C code), 37 kernel route (the kernel evaluates the decision in the certificate of `decide p`).

certified, kernel first: routes of the proofs: 61 Lean's kernel decision, 0 run route (Lean source → C claim of the decision function and a checked run of its C code), 10 kernel route (the kernel evaluates the decision in the certificate of `decide p`).

## certified_decide against decide +kernel

- certified, under the file's options: both prove 23; only certified 3 (lean4/tests/elab/rangePolymorphic.lean#4.0, lean4/tests/elab/rangePolymorphic.lean#31.0, lean4/tests/elab/sint_conversions.lean#3.0); only kernel 38; neither 24.
- certified, without limits where a limit was hit: both prove 24; only certified 3 (lean4/tests/elab/rangePolymorphic.lean#4.0, lean4/tests/elab/rangePolymorphic.lean#31.0, lean4/tests/elab/sint_conversions.lean#3.0); only kernel 37; neither 24.
- certified, fix, under the file's options: both prove 30; only certified, fix 10 (lean4/tests/elab/grind_mon_order.lean#0.0, lean4/tests/elab/grind_mon_order.lean#1.0, lean4/tests/elab/grind_mon_order.lean#3.0, lean4/tests/elab/grind_mon_order.lean#8.0, lean4/tests/elab/rangePolymorphic.lean#4.0, lean4/tests/elab/rangePolymorphic.lean#28.0, lean4/tests/elab/rangePolymorphic.lean#31.0, lean4/tests/elab/rangePolymorphic.lean#65.0, lean4/tests/elab/sint_conversions.lean#3.0, Brahmastra-Labs__logicaffeine/crates/logicaffeine_tests/tests/fixtures/lean_conformance/cases/t11_adversarial/T11-005_normalize_fuel_exhaustion.lean#3.0); only kernel 31; neither 17.
- certified, fix, without limits where a limit was hit: both prove 31; only certified, fix 10 (lean4/tests/elab/grind_mon_order.lean#0.0, lean4/tests/elab/grind_mon_order.lean#1.0, lean4/tests/elab/grind_mon_order.lean#3.0, lean4/tests/elab/grind_mon_order.lean#8.0, lean4/tests/elab/rangePolymorphic.lean#4.0, lean4/tests/elab/rangePolymorphic.lean#28.0, lean4/tests/elab/rangePolymorphic.lean#31.0, lean4/tests/elab/rangePolymorphic.lean#65.0, lean4/tests/elab/sint_conversions.lean#3.0, Brahmastra-Labs__logicaffeine/crates/logicaffeine_tests/tests/fixtures/lean_conformance/cases/t11_adversarial/T11-005_normalize_fuel_exhaustion.lean#3.0); only kernel 30; neither 17.
- certified, kernel first, under the file's options: both prove 61; only certified, kernel first 10 (lean4/tests/elab/grind_mon_order.lean#0.0, lean4/tests/elab/grind_mon_order.lean#1.0, lean4/tests/elab/grind_mon_order.lean#3.0, lean4/tests/elab/grind_mon_order.lean#8.0, lean4/tests/elab/rangePolymorphic.lean#4.0, lean4/tests/elab/rangePolymorphic.lean#28.0, lean4/tests/elab/rangePolymorphic.lean#31.0, lean4/tests/elab/rangePolymorphic.lean#65.0, lean4/tests/elab/sint_conversions.lean#3.0, Brahmastra-Labs__logicaffeine/crates/logicaffeine_tests/tests/fixtures/lean_conformance/cases/t11_adversarial/T11-005_normalize_fuel_exhaustion.lean#3.0); only kernel 0; neither 17.

## Weightings

| method | per goal | per use (every goal of the use) | per distinct statement | mean over projects |
|---|---|---|---|---|
| native | 88/88 (100%) | 87/87 (100%) | 83/83 (100%) | 100% |
| kernel | 61/88 (69%) | 60/87 (69%) | 56/83 (67%) | 76% |
| certified | 26/88 (30%) | 26/87 (30%) | 23/83 (28%) | 21% |
| certified, fix | 40/88 (45%) | 40/87 (46%) | 37/83 (45%) | 32% |
| certified, kernel first | 71/88 (81%) | 70/87 (80%) | 66/83 (80%) | 79% |

## Times for the earlier runs

Ratios of CPU times over the goals that both methods prove under the file's options (a time under 1 µs counts as 1 µs).

| ratio | goals | min | p10 | p25 | median | p75 | p90 | max |
|---|---|---|---|---|---|---|---|---|
| certified / native | 26 | 52.0× | 130× | 187× | 433× | 1,950× | 3,261× | 13,977× |
| certified, fix / native | 40 | 69.7× | 128× | 262× | 2,109× | 7,774× | 21,584× | 58,843× |
| kernel / native | 61 | 0.15× | 0.47× | 0.81× | 1.00× | 4.77× | 93.8× | 7,407× |
| certified / kernel | 23 | 8.43× | 73.8× | 163× | 357× | 1,933× | 4,075× | 10,922× |
| certified, fix / kernel | 30 | 7.29× | 93.2× | 283× | 1,172× | 9,520× | 24,504× | 69,763× |
| certified, fix / certified | 26 | 0.33× | 0.78× | 0.94× | 0.98× | 1.10× | 1.19× | 1.34× |

The same ratios in wall-clock time:

| ratio | goals | min | p10 | p25 | median | p75 | p90 | max |
|---|---|---|---|---|---|---|---|---|
| certified / native | 26 | 51.6× | 240× | 316× | 700× | 2,881× | 7,731× | 25,976× |
| certified, fix / native | 40 | 131× | 399× | 556× | 4,227× | 20,550× | 34,805× | 93,881× |
| kernel / native | 61 | 0.17× | 0.67× | 0.82× | 1.21× | 15.2× | 64.4× | 19,150× |
| certified / kernel | 23 | 8.15× | 124× | 254× | 554× | 2,586× | 6,692× | 10,785× |
| certified, fix / kernel | 30 | 9.49× | 157× | 469× | 1,872× | 13,621× | 33,546× | 111,238× |
| certified, fix / certified | 26 | 0.37× | 0.71× | 1.03× | 1.16× | 1.55× | 2.28× | 3.23× |

| CPU time of the proved goals | goals | min | p25 | median | p75 | max | total |
|---|---|---|---|---|---|---|---|
| native | 88 | 0.00 s | 0.01 s | 0.01 s | 0.02 s | 264.46 s | 303.02 s |
| kernel | 61 | 0.00 s | 0.01 s | 0.01 s | 0.05 s | 87.76 s | 308.79 s |
| certified | 26 | 0.87 s | 1.23 s | 3.01 s | 20.81 s | 139.77 s | 399.45 s |
| certified, fix | 40 | 0.86 s | 1.47 s | 22.34 s | 75.16 s | 308.91 s | 1900.51 s |

## Failure classes of certified_decide

IMPOSSIBLE: the proposition is false (decide +kernel proves its negation), or its decision needs the value of a partial or opaque definition, which the kernel cannot unfold and of which Lean's logic states nothing the decision can use. A run of decide +kernel that gets stuck does not make a goal IMPOSSIBLE: Lean test 1921 gets stuck at the word size, of which the logic states that it is 32 or 64, and the test proves it. At a limit: the run stopped at a limit of Lean (each such run names it: every heartbeat limit here is the elaboration's, none the kernel's; the kernel's recursion depth), or at the 600 s CPU cap. A failure at a limit is classed by its rerun without limits when there is one: at a limit when that is proved (it gives how far off the limit was) or stopped at the cap, else the class of its failure. Unsupported construct: certify rejects the decision function or states no Lean source → C claim of it, with its reason. The classes are read from the messages.

| class | certified: goals, uses, projects | certified, fix: goals, uses, projects | certified, kernel first: goals, uses, projects |
|---|---|---|---|
| unsupported construct | 19, 18, 11 | 35, 34, 19 | 9, 9, 5 |
| at a limit | 41, 41, 18 | 11, 11, 5 | 6, 6, 4 |
| other | 2, 2, 1 | 2, 2, 1 | 2, 2, 1 |
| (not proved) | 62 of 88 | 48 of 88 | 17 of 88 |

### certified: at a limit

- 14: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after N s; with the fix: proved in N s (e.g. lean4/tests/elab/grind_mon_order.lean#0.0, lean4/tests/elab/grind_mon_order.lean#1.0, lean4/tests/elab/grind_mon_order.lean#3.0)
- 10: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after N s; with the fix: unsupported construct, G (residual): callee: the body valid (e.g. lean4/tests/elab/grind_spoly.lean#3.0, lean4/tests/elab/grind_spoly.lean#9.0, ChurilovMaksim__BGS/formalization/Bgs/NativeFarClockScaleGuard.lean#1.0)
- 6: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after N s; with the fix: unsupported construct, S (selection): no fragment accepts t (e.g. lean4/tests/elab/mergeSort.lean#4.0, lean4/tests/elab/mergeSort.lean#6.0, sharmaeklavya2__lean-projects/BinPack/Harmonic/Core.lean#0.0)
- 5: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after N s; without limits: no result within N s of CPU time (e.g. leanprover__LNSym/Tests/BranchTest.lean#10.0, leanprover__LNSym/Tests/LDSTTest.lean#0.0, leanprover__LNSym/Tests/SMovUMovTest.lean#6.0)
- 2: the time cap: no result within N s of CPU time under the file's options; with the fix: timeout (e.g. lean4/tests/bench/states35.lean#0.0, lean4/tests/elab/state12.lean#0.0)
- 2: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after N s; with the fix: failed at a limit (e.g. V-Sekai-archive__interactor-tool-godot-curvenet/lean/Curvenet/HarmonicSolve.lean#4.0, leanprover__LNSym/Tests/XZRTest.lean#19.0)
- 1: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after N s; proved without limits in N s (N× that time) (e.g. SurmountSystems__beastdb/beastdb/Engine.lean#21.0)
- 1: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after N s; with the fix: at a limit, the kernel's recursion depth (deep recursion),  (e.g. sergei-shteiner__differential-symmetric-max-tsp/upper-bound/4699111-4718592-parity-graph/rewired.lean#3.0)

### certified: unsupported construct

- 8: G (residual): callee: the body validator leaves N hole in the body of … (e.g. arr-research__arr-research.github.io/papers/2026/10/4C/ARR-2026-4CFDWEQNKA9F69BX/versions/v2/supplement/Green22.lean#5.0, MoonshotAI__TCSExam/tasks/construction/kissing-d9/solution/Basic.lean#0.0, O6lvl4__lean-lang-sandbox/LeanLangSandbox/ProjectEuler0.lean#1.0)
- 6: R (record): too large: the impure LCNF body of … has a chain of N `…`s, more than certify's limit of N (`…`), so certify starts no kernel check on it (e.g. mathlib4/MathlibTest/Linter/TextBased.lean#0.6, mathlib4/MathlibTest/Linter/TextBased.lean#0.18, MoonshotAI__TCSExam/tasks/construction/graph-tsp-gap/solution/Basic.lean#0.0)
- 4: S (selection): no fragment accepts the body of … (e.g. V-Sekai-archive__interactor-tool-godot-curvenet/lean/Curvenet/HarmonicSolve.lean#0.0, cedar-policy__cedar-spec/cedar-lean/UnitTest/IPAddr.lean#3.0, cedar-policy__cedar-spec/cedar-lean/UnitTest/IPAddr.lean#7.0)
- 1: no level-N claim: the ground route states no total; _example.certified_decide_1.certified.refines has the premise that the caller world places the ground static (e.g. lean4/tests/elab/1921.lean#0.0)

### certified: other

- 2: crashed: exit status N (e.g. csells__freecell-verified/Examples/Ms32000/Chunk05.lean#0.0, csells__freecell-verified/Examples/Ms32000/Chunk06.lean#0.0)

### certified, fix: unsupported construct

- 18: G (residual): callee: the body validator leaves N hole in the body of … (e.g. lean4/tests/elab/grind_spoly.lean#3.0, lean4/tests/elab/grind_spoly.lean#9.0, arr-research__arr-research.github.io/papers/2026/10/4C/ARR-2026-4CFDWEQNKA9F69BX/versions/v2/supplement/Green22.lean#5.0)
- 10: S (selection): no fragment accepts the body of … (e.g. lean4/tests/elab/mergeSort.lean#4.0, lean4/tests/elab/mergeSort.lean#6.0, V-Sekai-archive__interactor-tool-godot-curvenet/lean/Curvenet/HarmonicSolve.lean#0.0)
- 6: R (record): too large: the impure LCNF body of … has a chain of N `…`s, more than certify's limit of N (`…`), so certify starts no kernel check on it (e.g. mathlib4/MathlibTest/Linter/TextBased.lean#0.6, mathlib4/MathlibTest/Linter/TextBased.lean#0.18, MoonshotAI__TCSExam/tasks/construction/graph-tsp-gap/solution/Basic.lean#0.0)
- 1: no level-N claim: the ground route states no total; _example.certified_decide_1.certified.refines has the premise that the caller world places the ground static (e.g. lean4/tests/elab/1921.lean#0.0)

### certified, fix: at a limit

- 5: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after N s; without limits: no result within N s of CPU time (e.g. leanprover__LNSym/Tests/BranchTest.lean#10.0, leanprover__LNSym/Tests/LDSTTest.lean#0.0, leanprover__LNSym/Tests/SMovUMovTest.lean#6.0)
- 2: the time cap: no result within N s of CPU time under the file's options (no rerun without limits) (e.g. lean4/tests/bench/states35.lean#0.0, lean4/tests/elab/state12.lean#0.0)
- 2: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after N s (no rerun without limits) (e.g. V-Sekai-archive__interactor-tool-godot-curvenet/lean/Curvenet/HarmonicSolve.lean#4.0, leanprover__LNSym/Tests/XZRTest.lean#19.0)
- 1: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after N s; proved without limits in N s (N× that time) (e.g. SurmountSystems__beastdb/beastdb/Engine.lean#21.0)
- 1: the kernel's recursion depth (deep recursion), in S (selection): the kernel rejects the readiness check: (kernel) deep recursion detected, use `…` to increase t (e.g. sergei-shteiner__differential-symmetric-max-tsp/upper-bound/4699111-4718592-parity-graph/rewired.lean#3.0)

### certified, fix: other

- 2: crashed: exit status N (e.g. csells__freecell-verified/Examples/Ms32000/Chunk05.lean#0.0, csells__freecell-verified/Examples/Ms32000/Chunk06.lean#0.0)

### certified, kernel first: unsupported construct

- 4: S (selection): no fragment accepts the body of … (e.g. lean4/tests/elab/mergeSort.lean#4.0, lean4/tests/elab/mergeSort.lean#6.0, cedar-policy__cedar-spec/cedar-lean/UnitTest/Decimal.lean#5.0)
- 3: G (residual): callee: the body validator leaves N hole in the body of … (e.g. lean4/tests/elab/grind_spoly.lean#3.0, lean4/tests/elab/grind_spoly.lean#9.0, cirosantilli__project-euler-solutions/ProjectEulerSolutions/P19.lean#0.0)
- 1: no level-N claim: the ground route states no total; _example.certified_decide_1.certified.refines has the premise that the caller world places the ground static (e.g. lean4/tests/elab/1921.lean#0.0)
- 1: R (record): too large: the impure LCNF body of … has a chain of N `…`s, more than certify's limit of N (`…`), so certify starts no kernel check on it (e.g. MoonshotAI__TCSExam/tasks/construction/graph-tsp-gap/solution/Basic.lean#0.0)

### certified, kernel first: at a limit

- 5: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after N s (no rerun without limits) (e.g. V-Sekai-archive__interactor-tool-godot-curvenet/lean/Curvenet/HarmonicSolve.lean#0.0, V-Sekai-archive__interactor-tool-godot-curvenet/lean/Curvenet/HarmonicSolve.lean#4.0, cedar-policy__cedar-spec/cedar-lean/UnitTest/IPAddr.lean#3.0)
- 1: the kernel's recursion depth (deep recursion), in S (selection): the kernel rejects the readiness check: (kernel) deep recursion detected, use `…` to increase t (e.g. sergei-shteiner__differential-symmetric-max-tsp/upper-bound/4699111-4718592-parity-graph/rewired.lean#3.0)

### certified, kernel first: other

- 2: crashed: exit status -N (e.g. csells__freecell-verified/Examples/Ms32000/Chunk05.lean#0.0, csells__freecell-verified/Examples/Ms32000/Chunk06.lean#0.0)

## certified_decide before and after the fix

| before | after | goals |
|---|---|---|
| crashed | crashed | 2 |
| failed | failed | 13 |
| failed at a limit | failed | 17 |
| failed at a limit | failed at a limit | 14 |
| failed at a limit | proved | 14 |
| proved | proved | 26 |
| timeout | timeout | 2 |

Proved after: 40 of 88 (before: 26); of those, decide +kernel proves 30.

- CPU time after / before, on the goals proved before: 26 goals, median 0.98×, p10 0.78×, p90 1.19×, max 1.34×.

Goals whose outcome changed:

| goal | before | after | after, message |
|---|---|---|---|
| Brahmastra-Labs__logicaffeine/crates/logicaffeine_tests/tests/fixtures/lean_conformance/cases/t11_adversarial/T11-005_normalize_fuel_exhaustion.lean#3.0 | failed at a limit | 107.84 s |  |
| ChurilovMaksim__BGS/formalization/Bgs/NativeFarClockScaleGuard.lean#0.0 | failed at a limit | 100.47 s |  |
| ChurilovMaksim__BGS/formalization/Bgs/NativeFarClockScaleGuard.lean#1.0 | failed at a limit | failed | certified_decide: certify rejects the root Bgs.NativeFarClockScaleGuard.shrinking_carrier_exponents.certified_decide_1:  |
| V-Sekai-archive__interactor-tool-godot-curvenet/lean/Curvenet/Features/KnownKnowns/ScaledFrames.lean#0.0 | failed at a limit | failed | certified_decide: certify rejects the root Curvenet.Features.KnownKnowns._example.certified_decide_1: G (residual): call |
| V-Sekai-fire__interactor-drape-guest/lean/Cloth/Avbd/Coloring.lean#2.0 | failed at a limit | failed | certified_decide: certify rejects the root Cloth.Avbd.Coloring._example.certified_decide_1: G (residual): callee: the bo |
| V-Sekai__TOOL_cloth_dynamics/lean/Cloth/Avbd/AdjacencyKwise.lean#1.0 | failed at a limit | failed | certified_decide: certify rejects the root Cloth.Avbd.AdjacencyKwise._example.certified_decide_1: G (residual): callee:  |
| aomussi__perfect-cuboid-lean/CuboidCurves/GeodesicSample.lean#0.0 | failed at a limit | failed | certified_decide: certify rejects the root CuboidCurves.GeodesicSample.sweep_data.certified_decide_1: S (selection): no  |
| arr-research__arr-research.github.io/papers/2026/10/2H/ARR-2026-2HHHW35HE98QVA5B/supplement/lean/Gowers.lean#4.0 | failed at a limit | 134.99 s |  |
| cedar-policy__cedar-spec/cedar-lean/UnitTest/Decimal.lean#5.0 | failed at a limit | failed | certified_decide: certify rejects the root UnitTest.Decimal.test6.certified_decide_1: S (selection): no fragment accepts |
| cirosantilli__project-euler-solutions/ProjectEulerSolutions/Equiv/P33.lean#0.0 | failed at a limit | failed | certified_decide: certify rejects the root ProjectEulerSolutions.P33.equiv.certified_decide_1: S (selection): no fragmen |
| cirosantilli__project-euler-solutions/ProjectEulerSolutions/P10.lean#0.0 | failed at a limit | 97.12 s |  |
| cirosantilli__project-euler-solutions/ProjectEulerSolutions/P5.lean#0.0 | failed at a limit | 47.56 s |  |
| cirosantilli__project-euler-solutions/ProjectEulerSolutions/P7.lean#0.0 | failed at a limit | 132.69 s |  |
| google-deepmind__formal-conjectures/FormalConjecturesForMathlib/Data/Nat/Squarefree.lean#4.0 | failed at a limit | failed | certified_decide: certify rejects the root Nat._example.certified_decide_1: G (residual): callee: the body validator lea |
| hardenedlinux__cedar-poo-spec/Tests/Gateway/OAuthPAR.lean#0.0 | failed at a limit | failed | certified_decide: certify rejects the root Tests.Gateway.OAuthPAR._example.certified_decide_1: G (residual): callee: the |
| lean4/tests/elab/grind_mon_order.lean#0.0 | failed at a limit | 67.03 s |  |
| lean4/tests/elab/grind_mon_order.lean#1.0 | failed at a limit | 60.64 s |  |
| lean4/tests/elab/grind_mon_order.lean#3.0 | failed at a limit | 70.65 s |  |
| lean4/tests/elab/grind_mon_order.lean#8.0 | failed at a limit | 117.16 s |  |
| lean4/tests/elab/grind_spoly.lean#3.0 | failed at a limit | failed | certified_decide: certify rejects the root _example.certified_decide_1: G (residual): callee: the body validator leaves  |
| lean4/tests/elab/grind_spoly.lean#9.0 | failed at a limit | failed | certified_decide: certify rejects the root _example.certified_decide_1: G (residual): callee: the body validator leaves  |
| lean4/tests/elab/mergeSort.lean#4.0 | failed at a limit | failed | certified_decide: certify rejects the root _example.certified_decide_1: S (selection): no fragment accepts the body of _ |
| lean4/tests/elab/mergeSort.lean#6.0 | failed at a limit | failed | certified_decide: certify rejects the root _example.certified_decide_1: S (selection): no fragment accepts the body of _ |
| lean4/tests/elab/rangePolymorphic.lean#28.0 | failed at a limit | 110.11 s |  |
| lean4/tests/elab/rangePolymorphic.lean#65.0 | failed at a limit | 88.71 s |  |
| lecopivo__NumLean/NumLean/Interfaces/MachinePrecision.lean#1.0 | failed at a limit | failed | certified_decide: certify rejects the root NumLean.instMachinePrecisionFloat32.certified_decide_1: G (residual): callee: |
| sergei-shteiner__differential-symmetric-max-tsp/upper-bound/4699111-4718592-parity-graph/rewired.lean#3.0 | failed at a limit | failed | certified_decide: certify rejects the root RewiredPredicate.score_total.certified_decide_1: S (selection): the kernel re |
| sharmaeklavya2__lean-projects/BinPack/Harmonic/Core.lean#0.0 | failed at a limit | failed | certified_decide: certify rejects the root _example.certified_decide_1: S (selection): no fragment accepts the body of _ |
| sharmaeklavya2__lean-projects/BinTree/Build.lean#0.0 | failed at a limit | 141.03 s |  |
| spitters__catcrypt-compiler/CatCrypt/Crypto/SecureCompilation/VIR/DataDependentControlFlow.lean#1.0 | failed at a limit | failed | certified_decide: certify rejects the root CatCrypt.Crypto.SecureCompilation.VIR.DataDependentControlFlow.condStep_kat_c |
| spitters__catcrypt-compiler/CatCrypt/Crypto/SecureCompilation/VIR/Sha256DwordRoundWords.lean#0.0 | failed at a limit | 308.91 s |  |

## certified_decide on the final form of the fix

Tree fe794b1bbae94defef84a34aef0abf4b19c6bece 7a3211b6f7b878092467de711efafd432bebdbaa (commit e54ee8c7c484972d0ce83bb9cbd8c94292577967), on 26 goals (results-final.json), against the column `fix`. These 26 goals are the only ones run on this tree: the column `fix` (40 of 88 proved) is measured on the tree of the column, not on this one.

| fix | final | goals |
|---|---|---|
| failed at a limit | failed at a limit | 12 |
| proved | proved | 14 |

- CPU time final / fix, on the goals both prove: 14 goals, median 0.90×, p10 0.69×, p90 1.11×, min 0.67×, max 1.29×.

## certified_decide +native

Measured on another checkout, tree 0f5bbaee0ab5fdc8bb08412c34cc7568ccd6d48a b506dbc21c81a368322f1a1b5a9326898e0718f4 169e18ded43120ec (commit cb16f2c3349a482b36f509848a3c47af9e8763bf), with a copy of this runner that adds the method `certified-native` (`certified_decide +native`, its goal file importing CertiLeanAsm.Native), on the same goals, under the same caps, in a measurement slot of its own: 41 of the 88 goals. A proof of this method rests on one axiom besides the three, `<root>.native.observed`: that the compiled code of the decision function, run, returned what was observed. Its route is `native`.

| method, on these goals | proved | failed | of which at a limit | stopped at the time cap | stopped at the memory cap | crashed |
|---|---|---|---|---|---|---|
| native | 41 (100%) | 0 | 0 | 0 | 0 | 0 |
| kernel | 32 (78%) | 8 | 0 | 0 | 1 | 0 |
| certified | 14 (34%) | 25 | 20 | 1 | 0 | 1 |
| certified, fix | 21 (51%) | 18 | 5 | 1 | 0 | 1 |
| certified, kernel first | 35 (85%) | 5 | 1 | 0 | 0 | 1 |
| certified +native | 6 (15%) | 35 | 15 | 0 | 0 | 0 |

Of the goals it proves, decide +kernel does not prove 0 (with reruns without limits), and certified_decide does not prove 0.

| ratio of CPU times | goals | min | p10 | median | p90 | max |
|---|---|---|---|---|---|---|
| certified +native / native | 6 | 2,133× | 3,198× | 6,537× | 8,681× | 8,926× |
| certified +native / kernel | 6 | 2,132× | 2,887× | 7,497× | 12,106× | 12,452× |
| certified +native / certified | 6 | 11.0× | 20.4× | 31.2× | 37.0× | 41.0× |
| certified +native / certified, fix | 6 | 13.3× | 21.9× | 35.5× | 42.4× | 44.3× |

| class of the failures | goals |
|---|---|
| unsupported construct | 20 |
| at a limit | 15 |

unsupported construct:

- 13: G (residual): callee: the body validator leaves N hole in the body of … (e.g. lean4/tests/elab/array_isEqvAux.lean#7.0, lean4/tests/elab/array_isEqvAux.lean#10.0, lean4/tests/elab/grind_mon_order.lean#0.0)
- 4: S (selection): no fragment accepts the body of … (e.g. lean4/tests/elab/array_isEqvAux.lean#3.0, lean4/tests/elab/array_isEqvAux.lean#4.0, lean4/tests/elab/lean_nat_powmod.lean#0.0)
- 3: R (record): too large: the impure LCNF body of … has a chain of N `…`s, more than certify's limit of N (`…`), so certify starts no kernel check on it (e.g. mathlib4/MathlibTest/Linter/TextBased.lean#0.6, MoonshotAI__TCSExam/tasks/construction/graph-tsp-gap/solution/Basic.lean#0.0, elliotglazer__busy-beaver/research-notes/nf-replication-20261119/NF_AxCount_194/lean/src/P194MachineSourceBounds.lean#1.0)

at a limit:

- 15: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after N s (no rerun without limits) (e.g. lean4/tests/elab/grind_spoly.lean#9.0, arr-research__arr-research.github.io/papers/2026/10/2H/ARR-2026-2HHHW35HE98QVA5B/supplement/lean/Gowers.lean#4.0, ChurilovMaksim__BGS/formalization/Bgs/NativeFarClockScaleGuard.lean#1.0)

## Per project

| project | goals | native | kernel | certified | certified, fix | certified, kernel first | certified, run route | certified, fix, run route | certified, kernel first, run route |
|---|---|---|---|---|---|---|---|---|---|
| Brahmastra-Labs__logicaffeine | 2 | 2 | 1 | 1 | 2 | 2 | 0 | 0 | 0 |
| ChurilovMaksim__BGS | 2 | 2 | 2 | 0 | 1 | 2 | 0 | 0 | 0 |
| MoonshotAI__TCSExam | 3 | 3 | 2 | 0 | 0 | 2 | 0 | 0 | 0 |
| O6lvl4__lean-lang-sandbox | 4 | 4 | 4 | 1 | 1 | 4 | 0 | 0 | 0 |
| SurmountSystems__beastdb | 2 | 2 | 2 | 1 | 1 | 2 | 0 | 0 | 0 |
| V-Sekai-archive__interactor-tool-godot-curvenet | 3 | 3 | 1 | 0 | 0 | 1 | 0 | 0 | 0 |
| V-Sekai-fire__interactor-drape-guest | 1 | 1 | 1 | 0 | 0 | 1 | 0 | 0 | 0 |
| V-Sekai__TOOL_cloth_dynamics | 1 | 1 | 1 | 0 | 0 | 1 | 0 | 0 | 0 |
| aomussi__perfect-cuboid-lean | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| arr-research__arr-research.github.io | 4 | 4 | 4 | 2 | 3 | 4 | 0 | 0 | 0 |
| cedar-policy__cedar-spec | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| cirosantilli__project-euler-solutions | 5 | 5 | 4 | 0 | 3 | 4 | 0 | 0 | 0 |
| csells__freecell-verified | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| elliotglazer__busy-beaver | 2 | 2 | 2 | 0 | 0 | 2 | 0 | 0 | 0 |
| google-deepmind__formal-conjectures | 1 | 1 | 1 | 0 | 0 | 1 | 0 | 0 | 0 |
| guoshaoyang-pku__lean-poincare | 1 | 1 | 1 | 1 | 1 | 1 | 0 | 0 | 0 |
| hardenedlinux__cedar-poo-spec | 1 | 1 | 1 | 0 | 0 | 1 | 0 | 0 | 0 |
| lean4 | 31 | 31 | 17 | 18 | 24 | 26 | 2 | 2 | 0 |
| leanprover__LNSym | 8 | 8 | 8 | 0 | 0 | 8 | 0 | 0 | 0 |
| lecopivo__NumLean | 1 | 1 | 1 | 0 | 0 | 1 | 0 | 0 | 0 |
| mathlib4 | 2 | 2 | 2 | 0 | 0 | 2 | 0 | 0 | 0 |
| plasma-ai__erdos | 1 | 1 | 1 | 1 | 1 | 1 | 0 | 0 | 0 |
| sergei-shteiner__differential-symmetric-max-tsp | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| sharmaeklavya2__lean-projects | 2 | 2 | 2 | 0 | 1 | 2 | 0 | 0 | 0 |
| spitters__catcrypt-compiler | 2 | 2 | 2 | 0 | 1 | 2 | 0 | 0 | 0 |
| tacogips__raven | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 0 |

## Goals

Times are CPU times; a run that hit a limit shows its rerun without limits when there is one; `-` is a goal without a run of that method.

| goal | line | native | kernel | certified | certified, fix | certified, kernel first | certified +native | certified: route or class | certified, fix: route or class | certified, kernel first: route or class | certified +native: route or class |
|---|---|---|---|---|---|---|---|---|---|---|---|
| Brahmastra-Labs__logicaffeine/crates/logicaffeine_tests/tests/fixtures/lean_conformance/cases/t11_adversarial/T11-005_normalize_fuel_exhaustion.lean#3.0 | 127 | 0.00 s | failed | failed at a limit | 107.84 s | proved | failed | at a limit: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after 109.39 s; with the fix: proved in 107.84 s | kernel | kernel | unsupported construct: G (residual): callee: the body validator leaves 1 hole in the body of T11_005._example.certified_decide_1 (witness value (value (hole)), without node checks): l |
| Brahmastra-Labs__logicaffeine/crates/logicaffeine_tests/tests/fixtures/lean_semantics/LN_NativeDecide.lean#1.0 | 14 | 0.01 s | 0.02 s | 1.36 s | 0.96 s | proved | 42.63 s | kernel | kernel | decide | native |
| ChurilovMaksim__BGS/formalization/Bgs/NativeFarClockScaleGuard.lean#0.0 | 9 | 0.02 s | 0.01 s | failed at a limit | 100.47 s | proved | failed | at a limit: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after 93.85 s; with the fix: proved in 100.47 s | kernel | decide | unsupported construct: G (residual): callee: the body validator leaves 1 hole in the body of Bgs.NativeFarClockScaleGuard.geometric_power_margin.certified_decide_1 (witness value (hol |
| ChurilovMaksim__BGS/formalization/Bgs/NativeFarClockScaleGuard.lean#1.0 | 21 | 0.02 s | 0.02 s | failed at a limit | failed | proved | failed at a limit | at a limit: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after 65.03 s; with the fix: unsupported construct, G (residual): callee: the body v | unsupported construct: G (residual): callee: the body validator leaves 1 hole in the body of Bgs.NativeFarClockScaleGuard.shrinking_carrier_exponents.certified_decide_1 (witness value | decide | at a limit: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after 52.40 s (no rerun without limits) |
| MoonshotAI__TCSExam/tasks/construction/graph-tsp-gap/solution/Basic.lean#0.0 | 972 | 264.46 s | stopped at the memory cap | failed | failed | failed | failed | unsupported construct: R (record): too large: the impure LCNF body of GraphTSPGap.certDistA._closed_0 has a chain of 410 `let`s, more than certify's limit of 300 (`Tactic.Certify.Size | unsupported construct: R (record): too large: the impure LCNF body of GraphTSPGap.certDistA._closed_0 has a chain of 410 `let`s, more than certify's limit of 300 (`Tactic.Certify.Size | unsupported construct: R (record): too large: the impure LCNF body of GraphTSPGap.certDistA._closed_0 has a chain of 410 `let`s, more than certify's limit of 300 (`Tactic.Certify.Size | unsupported construct: R (record): too large: the impure LCNF body of GraphTSPGap.certDistA._closed_0 has a chain of 410 `let`s, more than certify's limit of 300 (`Tactic.Certify.Size |
| MoonshotAI__TCSExam/tasks/construction/graph-tsp-gap/solution/Basic.lean#1.0 | 976 | 0.01 s | 5.22 s | failed | failed | proved | - | unsupported construct: R (record): too large: the impure LCNF body of GraphTSPGap.certYA._closed_0 has a chain of 405 `let`s, more than certify's limit of 300 (`Tactic.Certify.Size.ma | unsupported construct: R (record): too large: the impure LCNF body of GraphTSPGap.certYA._closed_0 has a chain of 405 `let`s, more than certify's limit of 300 (`Tactic.Certify.Size.ma | decide |  |
| MoonshotAI__TCSExam/tasks/construction/kissing-d9/solution/Basic.lean#0.0 | 132 | 0.01 s | 0.08 s | failed | failed | proved | - | unsupported construct: G (residual): callee: the body validator leaves 1 hole in the body of KD9.submission_lower.certified_decide_1 (witness value (read (hole)), without node checks) | unsupported construct: G (residual): callee: the body validator leaves 1 hole in the body of KD9.submission_lower.certified_decide_1 (witness value (read (hole)), without node checks) | decide |  |
| O6lvl4__lean-lang-sandbox/LeanLangSandbox/ProjectEuler0.lean#1.0 | 69 | 0.02 s | 0.10 s | failed | failed | proved | failed | unsupported construct: G (residual): callee: the body validator leaves 1 hole in the body of ProjectEuler.formula_eq_sum_1000.certified_decide_1 (witness value (hole), without node ch | unsupported construct: G (residual): callee: the body validator leaves 1 hole in the body of ProjectEuler.formula_eq_sum_1000.certified_decide_1 (witness value (hole), without node ch | decide | unsupported construct: G (residual): callee: the body validator leaves 1 hole in the body of ProjectEuler.formula_eq_sum_1000.certified_decide_1 (witness value (hole), without node ch |
| O6lvl4__lean-lang-sandbox/LeanLangSandbox/ProjectEuler0.lean#2.0 | 77 | 0.02 s | 0.00 s | 33.18 s | 36.42 s | proved | failed | kernel | kernel | decide | unsupported construct: G (residual): callee: the body validator leaves 1 hole in the body of ProjectEuler.euler_problem_zero.certified_decide_1 (witness value (hole), without node che |
| O6lvl4__lean-lang-sandbox/LeanLangSandbox/ProjectEuler1.lean#0.0 | 43 | 0.00 s | 0.02 s | failed | failed | proved | - | unsupported construct: G (residual): callee: the body validator leaves 1 hole in the body of ProjectEuler1.sum_below_100.certified_decide_1 (witness value (hole), without node checks) | unsupported construct: G (residual): callee: the body validator leaves 1 hole in the body of ProjectEuler1.sum_below_100.certified_decide_1 (witness value (hole), without node checks) | decide |  |
| O6lvl4__lean-lang-sandbox/LeanLangSandbox/ProjectEuler1.lean#2.0 | 69 | 0.00 s | 0.07 s | failed | failed | proved | - | unsupported construct: G (residual): callee: the body validator leaves 1 hole in the body of ProjectEuler1.formula_eq_1000.certified_decide_1 (witness value (hole), without node check | unsupported construct: G (residual): callee: the body validator leaves 1 hole in the body of ProjectEuler1.formula_eq_1000.certified_decide_1 (witness value (hole), without node check | decide |  |
| SurmountSystems__beastdb/beastdb/Engine.lean#21.0 | 3266 | 0.01 s | 0.01 s | 390.10 s | 390.10 s | proved | - | at a limit: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after 82.89 s; proved without limits in 390.10 s (4.71× that time) | at a limit: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after 215.28 s; proved without limits in 390.10 s (1.81× that time) | decide |  |
| SurmountSystems__beastdb/beastdb/Engine.lean#3.0 | 2504 | 0.01 s | 0.01 s | 43.40 s | 42.23 s | proved | failed | kernel | kernel | decide | unsupported construct: G (residual): callee: the body validator leaves 1 hole in the body of _private.Goal.0.beastdb.Concurrency.wellFormed?_reader_during_write.certified_decide_1 (wi |
| V-Sekai-archive__interactor-tool-godot-curvenet/lean/Curvenet/Features/KnownKnowns/ScaledFrames.lean#0.0 | 13 | 0.01 s | 0.23 s | failed at a limit | failed | proved | - | at a limit: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after 100.60 s; with the fix: unsupported construct, G (residual): callee: the body  | unsupported construct: G (residual): callee: the body validator leaves 1 hole in the body of Curvenet.Features.KnownKnowns._example.certified_decide_1 (witness hole): let _x.1 := Curv | decide |  |
| V-Sekai-archive__interactor-tool-godot-curvenet/lean/Curvenet/HarmonicSolve.lean#0.0 | 103 | 0.01 s | failed | failed | failed | failed at a limit | failed at a limit | unsupported construct: S (selection): no fragment accepts the body of Curvenet.HarmonicSolveExamples._example.certified_decide_1:… | unsupported construct: S (selection): no fragment accepts the body of Curvenet.HarmonicSolveExamples._example.certified_decide_1:… | at a limit: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after 187.04 s (no rerun without limits) | at a limit: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after 164.23 s (no rerun without limits) |
| V-Sekai-archive__interactor-tool-godot-curvenet/lean/Curvenet/HarmonicSolve.lean#4.0 | 154 | 0.03 s | failed | failed at a limit | failed at a limit | failed at a limit | - | at a limit: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after 181.23 s; with the fix: failed at a limit | at a limit: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after 218.01 s (no rerun without limits) | at a limit: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after 176.44 s (no rerun without limits) |  |
| V-Sekai-fire__interactor-drape-guest/lean/Cloth/Avbd/Coloring.lean#2.0 | 161 | 0.01 s | 0.08 s | failed at a limit | failed | proved | failed at a limit | at a limit: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after 43.58 s; with the fix: unsupported construct, G (residual): callee: the body v | unsupported construct: G (residual): callee: the body validator leaves 1 hole in the body of Cloth.Avbd.Coloring._example.certified_decide_1 (witness read (read (hole)), without node  | decide | at a limit: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after 42.28 s (no rerun without limits) |
| V-Sekai__TOOL_cloth_dynamics/lean/Cloth/Avbd/AdjacencyKwise.lean#1.0 | 125 | 0.02 s | 0.03 s | failed at a limit | failed | proved | failed at a limit | at a limit: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after 45.76 s; with the fix: unsupported construct, G (residual): callee: the body v | unsupported construct: G (residual): callee: the body validator leaves 1 hole in the body of Cloth.Avbd.AdjacencyKwise._example.certified_decide_1 (witness read (read (hole)), without | decide | at a limit: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after 41.60 s (no rerun without limits) |
| aomussi__perfect-cuboid-lean/CuboidCurves/CuspCounting.lean#1.0 | 306 | 25.45 s | failed | failed | failed | failed at a limit | - | unsupported construct: S (selection): no fragment accepts the body of _private.Goal.0.CuboidCurves.Cusps.lambdaCuspTable_size.certified_decide_1:… | unsupported construct: S (selection): no fragment accepts the body of _private.Goal.0.CuboidCurves.Cusps.lambdaCuspTable_size.certified_decide_1:… | at a limit: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after 21.11 s (no rerun without limits) |  |
| aomussi__perfect-cuboid-lean/CuboidCurves/GeodesicSample.lean#0.0 | 113 | 9.46 s | failed | failed at a limit | failed | failed | - | at a limit: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after 83.83 s; with the fix: unsupported construct, S (selection): no fragment accep | unsupported construct: S (selection): no fragment accepts the body of CuboidCurves.GeodesicSample.sweep_data.certified_decide_1:… | unsupported construct: S (selection): no fragment accepts the body of CuboidCurves.GeodesicSample.sweep_data.certified_decide_1:… |  |
| arr-research__arr-research.github.io/papers/2026/10/2H/ARR-2026-2HHHW35HE98QVA5B/supplement/lean/Gowers.lean#4.0 | 25 | 0.01 s | 0.01 s | failed at a limit | 134.99 s | proved | failed at a limit | at a limit: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after 49.32 s; with the fix: proved in 134.99 s | kernel | decide | at a limit: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after 40.45 s (no rerun without limits) |
| arr-research__arr-research.github.io/papers/2026/10/4C/ARR-2026-4CFDWEQNKA9F69BX/versions/v2/supplement/G3k.lean#0.0 | 12 | 0.01 s | 0.03 s | 1.34 s | 1.29 s | proved | - | kernel | kernel | decide |  |
| arr-research__arr-research.github.io/papers/2026/10/4C/ARR-2026-4CFDWEQNKA9F69BX/versions/v2/supplement/Green22.lean#1.0 | 13 | 0.00 s | 0.21 s | 1.77 s | 1.53 s | proved | - | kernel | kernel | decide |  |
| arr-research__arr-research.github.io/papers/2026/10/4C/ARR-2026-4CFDWEQNKA9F69BX/versions/v2/supplement/Green22.lean#5.0 | 17 | 0.01 s | 0.22 s | failed | failed | proved | failed | unsupported construct: G (residual): callee: the body validator leaves 1 hole in the body of w3_range.certified_decide_1 (witness value (hole), without node checks): let _x.18 := Stri | unsupported construct: G (residual): callee: the body validator leaves 1 hole in the body of w3_range.certified_decide_1 (witness value (hole), without node checks): let _x.18 := Stri | decide | unsupported construct: G (residual): callee: the body validator leaves 1 hole in the body of w3_range.certified_decide_1 (witness value (hole), without node checks): let _x.18 := Stri |
| cedar-policy__cedar-spec/cedar-lean/UnitTest/Decimal.lean#5.0 | 31 | 0.01 s | failed | failed at a limit | failed | failed | failed at a limit | at a limit: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after 54.26 s; with the fix: unsupported construct, S (selection): no fragment accep | unsupported construct: S (selection): no fragment accepts the body of UnitTest.Decimal.test6.certified_decide_1:… | unsupported construct: S (selection): no fragment accepts the body of UnitTest.Decimal.test6.certified_decide_1:… | at a limit: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after 52.94 s (no rerun without limits) |
| cedar-policy__cedar-spec/cedar-lean/UnitTest/IPAddr.lean#3.0 | 30 | 0.01 s | failed | failed | failed | failed at a limit | - | unsupported construct: S (selection): no fragment accepts the body of UnitTest.IPAddr.test4.certified_decide_1:… | unsupported construct: S (selection): no fragment accepts the body of UnitTest.IPAddr.test4.certified_decide_1:… | at a limit: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after 46.25 s (no rerun without limits) |  |
| cedar-policy__cedar-spec/cedar-lean/UnitTest/IPAddr.lean#7.0 | 34 | 0.01 s | failed | failed | failed | failed at a limit | - | unsupported construct: S (selection): no fragment accepts the body of UnitTest.IPAddr.test8.certified_decide_1:… | unsupported construct: S (selection): no fragment accepts the body of UnitTest.IPAddr.test8.certified_decide_1:… | at a limit: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after 43.59 s (no rerun without limits) |  |
| cirosantilli__project-euler-solutions/ProjectEulerSolutions/Equiv/P33.lean#0.0 | 4 | 0.07 s | 6.81 s | failed at a limit | failed | proved | - | at a limit: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after 40.12 s; with the fix: unsupported construct, S (selection): no fragment accep | unsupported construct: S (selection): no fragment accepts the body of ProjectEulerSolutions.P33.equiv.certified_decide_1:… | decide |  |
| cirosantilli__project-euler-solutions/ProjectEulerSolutions/P10.lean#0.0 | 43 | 0.00 s | 0.01 s | failed at a limit | 97.12 s | proved | failed at a limit | at a limit: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after 43.99 s; with the fix: proved in 97.12 s | kernel | decide | at a limit: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after 43.33 s (no rerun without limits) |
| cirosantilli__project-euler-solutions/ProjectEulerSolutions/P19.lean#0.0 | 54 | 0.01 s | failed | failed | failed | failed | - | unsupported construct: G (residual): callee: the body validator leaves 1 hole in the body of ProjectEulerSolutions.P19._example.certified_decide_1 (witness value (value (hole)), witho | unsupported construct: G (residual): callee: the body validator leaves 1 hole in the body of ProjectEulerSolutions.P19._example.certified_decide_1 (witness value (value (hole)), witho | unsupported construct: G (residual): callee: the body validator leaves 1 hole in the body of ProjectEulerSolutions.P19._example.certified_decide_1 (witness value (value (hole)), witho |  |
| cirosantilli__project-euler-solutions/ProjectEulerSolutions/P5.lean#0.0 | 20 | 0.00 s | 0.00 s | failed at a limit | 47.56 s | proved | failed | at a limit: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after 48.98 s; with the fix: proved in 47.56 s | kernel | decide | unsupported construct: G (residual): callee: the body validator leaves 1 hole in the body of ProjectEulerSolutions.P5._example.certified_decide_1 (witness value (hole), without node c |
| cirosantilli__project-euler-solutions/ProjectEulerSolutions/P7.lean#0.0 | 107 | 0.00 s | 0.00 s | failed at a limit | 132.69 s | proved | - | at a limit: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after 51.31 s; with the fix: proved in 132.69 s | kernel | decide |  |
| csells__freecell-verified/Examples/Ms32000/Chunk05.lean#0.0 | 12 | 1.03 s | failed | crashed | crashed | crashed | failed | other: crashed: exit status 134 | other: crashed: exit status 134 | other: crashed: exit status -6 | unsupported construct: G (residual): callee: the body validator leaves 1 hole in the body of FreeCell.Examples.Ms32000.chunk05.certified_decide_1 (witness value (value (value (value ( |
| csells__freecell-verified/Examples/Ms32000/Chunk06.lean#0.0 | 12 | 0.99 s | failed | crashed | crashed | crashed | - | other: crashed: exit status 134 | other: crashed: exit status 134 | other: crashed: exit status -6 |  |
| elliotglazer__busy-beaver/research-notes/nf-replication-20261119/NF_AxCount_194/lean/src/P194MachineSourceBounds.lean#1.0 | 25 | 0.02 s | 29.50 s | failed | failed | proved | failed | unsupported construct: R (record): too large: the impure LCNF body of P194.Source.packedSites has a chain of 434 `let`s, more than certify's limit of 300 (`Tactic.Certify.Size.maxChai | unsupported construct: R (record): too large: the impure LCNF body of P194.Source.packedSites has a chain of 434 `let`s, more than certify's limit of 300 (`Tactic.Certify.Size.maxChai | decide | unsupported construct: R (record): too large: the impure LCNF body of P194.Source.packedSites has a chain of 434 `let`s, more than certify's limit of 300 (`Tactic.Certify.Size.maxChai |
| elliotglazer__busy-beaver/research-notes/nf-replication-20261119/NF_AxCount_194/lean/upstream/P196MachineSourceBounds.lean#1.0 | 25 | 0.02 s | 33.60 s | failed | failed | proved | - | unsupported construct: R (record): too large: the impure LCNF body of P196.Source.packedSites has a chain of 434 `let`s, more than certify's limit of 300 (`Tactic.Certify.Size.maxChai | unsupported construct: R (record): too large: the impure LCNF body of P196.Source.packedSites has a chain of 434 `let`s, more than certify's limit of 300 (`Tactic.Certify.Size.maxChai | decide |  |
| google-deepmind__formal-conjectures/FormalConjecturesForMathlib/Data/Nat/Squarefree.lean#4.0 | 48 | 0.00 s | 0.01 s | failed at a limit | failed | proved | - | at a limit: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after 56.16 s; with the fix: unsupported construct, G (residual): callee: the body v | unsupported construct: G (residual): callee: the body validator leaves 1 hole in the body of Nat._example.certified_decide_1 (witness value (hole), without node checks): let _x.15 :=  | decide |  |
| guoshaoyang-pku__lean-poincare/artifacts/worktrees/D6_weekly_release/negcontrol/NegativeControl.lean#0.0 | 27 | 0.01 s | 0.01 s | 0.97 s | 1.05 s | proved | - | kernel | kernel | decide |  |
| hardenedlinux__cedar-poo-spec/Tests/Gateway/OAuthPAR.lean#0.0 | 28 | 0.02 s | 0.05 s | failed at a limit | failed | proved | - | at a limit: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after 55.12 s; with the fix: unsupported construct, G (residual): callee: the body v | unsupported construct: G (residual): callee: the body validator leaves 1 hole in the body of Tests.Gateway.OAuthPAR._example.certified_decide_1 (witness read (value (value (value (val | decide |  |
| lean4/tests/bench/states35.lean#0.0 | 1266 | 0.10 s | 87.76 s | timeout | timeout | proved | - | at a limit: the time cap: no result within 600 s of CPU time under the file's options; with the fix: timeout | at a limit: the time cap: no result within 600 s of CPU time under the file's options (no rerun without limits) | decide |  |
| lean4/tests/elab/1921.lean#0.0 | 6 | 0.02 s | failed | failed | failed | failed | - | unsupported construct: no Lean source → C claim: the ground route states no total; _example.certified_decide_1.certified.refines has the premise that the caller world places the ground static | unsupported construct: no Lean source → C claim: the ground route states no total; _example.certified_decide_1.certified.refines has the premise that the caller world places the ground static | unsupported construct: no Lean source → C claim: the ground route states no total; _example.certified_decide_1.certified.refines has the premise that the caller world places the ground static |  |
| lean4/tests/elab/array_isEqvAux.lean#10.0 | 57 | 0.01 s | 0.01 s | 22.15 s | 21.88 s | proved | failed | kernel | kernel | decide | unsupported construct: G (residual): callee: the body validator leaves 1 hole in the body of _example.certified_decide_1 (witness value (value (value (value (hole)))), without node ch |
| lean4/tests/elab/array_isEqvAux.lean#3.0 | 36 | 0.01 s | 0.00 s | 20.61 s | 19.40 s | proved | failed | kernel | kernel | decide | unsupported construct: S (selection): no fragment accepts the body of _example.certified_decide_1:… |
| lean4/tests/elab/array_isEqvAux.lean#4.0 | 39 | 0.01 s | 0.01 s | 22.93 s | 28.87 s | proved | failed | kernel | kernel | decide | unsupported construct: S (selection): no fragment accepts the body of _example.certified_decide_1:… |
| lean4/tests/elab/array_isEqvAux.lean#7.0 | 48 | 0.01 s | 0.01 s | 23.66 s | 22.81 s | proved | failed | kernel | kernel | decide | unsupported construct: G (residual): callee: the body validator leaves 1 hole in the body of _example.certified_decide_1 (witness value (value (value (value (hole)))), without node ch |
| lean4/tests/elab/decideNative.lean#0.0 | 11 | 0.01 s | 0.00 s | 1.26 s | 1.22 s | proved | - | kernel | kernel | decide |  |
| lean4/tests/elab/grind_mon_order.lean#0.0 | 95 | 0.01 s | failed | failed at a limit | 67.03 s | proved | failed | at a limit: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after 64.66 s; with the fix: proved in 67.03 s | kernel | kernel | unsupported construct: G (residual): callee: the body validator leaves 1 hole in the body of _example.certified_decide_1 (witness value (value (value (value (value (value (value (valu |
| lean4/tests/elab/grind_mon_order.lean#1.0 | 96 | 0.00 s | failed | failed at a limit | 60.64 s | proved | - | at a limit: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after 64.22 s; with the fix: proved in 60.64 s | kernel | kernel |  |
| lean4/tests/elab/grind_mon_order.lean#3.0 | 98 | 0.01 s | failed | failed at a limit | 70.65 s | proved | - | at a limit: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after 203.34 s; with the fix: proved in 70.65 s | kernel | kernel |  |
| lean4/tests/elab/grind_mon_order.lean#8.0 | 103 | 0.01 s | failed | failed at a limit | 117.16 s | proved | failed | at a limit: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after 135.52 s; with the fix: proved in 117.16 s | kernel | kernel | unsupported construct: G (residual): callee: the body validator leaves 1 hole in the body of _example.certified_decide_1 (witness value (value (value (value (value (value (value (valu |
| lean4/tests/elab/grind_spoly.lean#3.0 | 39 | 0.00 s | failed | failed at a limit | failed | failed | - | at a limit: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after 85.64 s; with the fix: unsupported construct, G (residual): callee: the body v | unsupported construct: G (residual): callee: the body validator leaves 1 hole in the body of _example.certified_decide_1 (witness hole): let _x.40 := x; the search has no case for thi | unsupported construct: G (residual): callee: the body validator leaves 1 hole in the body of _example.certified_decide_1 (witness hole): let _x.40 := x; the search has no case for thi |  |
| lean4/tests/elab/grind_spoly.lean#9.0 | 46 | 0.01 s | failed | failed at a limit | failed | failed | failed at a limit | at a limit: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after 92.92 s; with the fix: unsupported construct, G (residual): callee: the body v | unsupported construct: G (residual): callee: the body validator leaves 1 hole in the body of _example.certified_decide_1 (witness value (hole)): let _x.41 := Int.ofNat _uniq.40; the s | unsupported construct: G (residual): callee: the body validator leaves 1 hole in the body of _example.certified_decide_1 (witness value (hole)): let _x.41 := Int.ofNat _uniq.40; the s | at a limit: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after 94.50 s (no rerun without limits) |
| lean4/tests/elab/issue7318.lean#10.0 | 52 | 0.00 s | 0.01 s | 1.22 s | 0.98 s | proved | 36.43 s | kernel | kernel | decide | native |
| lean4/tests/elab/issue7318.lean#5.0 | 38 | 0.00 s | 0.00 s | 1.14 s | 1.11 s | proved | 37.64 s | kernel | kernel | decide | native |
| lean4/tests/elab/issue7318.lean#7.0 | 40 | 0.01 s | 0.01 s | 1.12 s | 0.86 s | proved | 34.71 s | kernel | kernel | decide | native |
| lean4/tests/elab/issue7318.lean#9.1 | 49 | 0.01 s | 0.00 s | 1.41 s | 1.68 s | proved | - | kernel | kernel | decide |  |
| lean4/tests/elab/lean_nat_powmod.lean#0.0 | 32 | 0.01 s | 0.01 s | 16.51 s | 16.78 s | proved | failed | kernel | kernel | decide | unsupported construct: S (selection): no fragment accepts the body of _example.certified_decide_1:… |
| lean4/tests/elab/mergeSort.lean#4.0 | 17 | 0.01 s | failed | failed at a limit | failed | failed | - | at a limit: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after 76.51 s; with the fix: unsupported construct, S (selection): no fragment accep | unsupported construct: S (selection): no fragment accepts the body of _example.certified_decide_1:… | unsupported construct: S (selection): no fragment accepts the body of _example.certified_decide_1:… |  |
| lean4/tests/elab/mergeSort.lean#6.0 | 23 | 0.01 s | failed | failed at a limit | failed | failed | - | at a limit: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after 60.13 s; with the fix: unsupported construct, S (selection): no fragment accep | unsupported construct: S (selection): no fragment accepts the body of _example.certified_decide_1:… | unsupported construct: S (selection): no fragment accepts the body of _example.certified_decide_1:… |  |
| lean4/tests/elab/rangePolymorphic.lean#28.0 | 136 | 0.02 s | failed | failed at a limit | 110.11 s | proved | - | at a limit: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after 176.45 s; with the fix: proved in 110.11 s | kernel | kernel |  |
| lean4/tests/elab/rangePolymorphic.lean#31.0 | 140 | 0.01 s | failed | 18.79 s | 18.33 s | proved | - | kernel | kernel | kernel |  |
| lean4/tests/elab/rangePolymorphic.lean#4.0 | 109 | 0.01 s | failed | 139.77 s | 45.55 s | proved | - | kernel | kernel | kernel |  |
| lean4/tests/elab/rangePolymorphic.lean#65.0 | 183 | 0.01 s | failed | failed at a limit | 88.71 s | proved | - | at a limit: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after 96.75 s; with the fix: proved in 88.71 s | kernel | kernel |  |
| lean4/tests/elab/reduce1.lean#4.0 | 24 | 0.00 s | 0.00 s | 0.87 s | 0.96 s | proved | - | kernel | kernel | decide |  |
| lean4/tests/elab/reduce1.lean#6.0 | 40 | 0.02 s | 0.00 s | 0.88 s | 1.18 s | proved | 36.12 s | kernel | kernel | decide | native |
| lean4/tests/elab/sint_conversions.lean#3.0 | 7 | 0.01 s | failed | 20.87 s | 24.94 s | proved | - | kernel | kernel | kernel |  |
| lean4/tests/elab/sint_conversions.lean#4.0 | 11 | 0.01 s | 0.00 s | 4.36 s | 3.60 s | proved | 47.78 s | run | run | decide | native |
| lean4/tests/elab/state12.lean#0.0 | 185 | 0.01 s | 0.64 s | timeout | timeout | proved | failed | at a limit: the time cap: no result within 600 s of CPU time under the file's options; with the fix: timeout | at a limit: the time cap: no result within 600 s of CPU time under the file's options (no rerun without limits) | decide | unsupported construct: G (residual): callee: the body validator leaves 1 hole in the body of _example.certified_decide_1 (witness value (value (value (value (value (value (value (valu |
| lean4/tests/elab/trivial_uint.lean#0.0 | 18 | 0.01 s | 0.01 s | 3.02 s | 3.27 s | proved | - | run | run | decide |  |
| lean4/tests/elab/utf8英語.lean#0.6 | 29 | 0.01 s | 0.01 s | 12.75 s | 14.11 s | proved | failed | kernel | kernel | decide | unsupported construct: S (selection): no fragment accepts the body of _private.Goal.0.certified_decide_6:… |
| leanprover__LNSym/Tests/BranchTest.lean#0.0 | 28 | 0.01 s | 0.01 s | failed | failed | proved | - | unsupported construct: G (residual): callee: the body validator leaves 1 hole in the body of _example.certified_decide_1 (witness value (value (value (hole))), without node checks): l | unsupported construct: G (residual): callee: the body validator leaves 1 hole in the body of _example.certified_decide_1 (witness value (value (value (hole))), without node checks): l | decide |  |
| leanprover__LNSym/Tests/BranchTest.lean#10.0 | 43 | 0.01 s | 0.01 s | timeout | timeout | proved | - | at a limit: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after 50.07 s; without limits: no result within 600 s of CPU time | at a limit: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after 53.63 s; without limits: no result within 600 s of CPU time | decide |  |
| leanprover__LNSym/Tests/BranchTest.lean#8.0 | 40 | 0.01 s | 0.01 s | failed | failed | proved | failed at a limit | unsupported construct: G (residual): callee: the body validator leaves 1 hole in the body of _example.certified_decide_1 (witness value (value (value (hole))), without node checks): l | unsupported construct: G (residual): callee: the body validator leaves 1 hole in the body of _example.certified_decide_1 (witness value (value (value (hole))), without node checks): l | decide | at a limit: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after 59.77 s (no rerun without limits) |
| leanprover__LNSym/Tests/LDSTTest.lean#0.0 | 40 | 0.01 s | 0.02 s | timeout | timeout | proved | failed at a limit | at a limit: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after 63.07 s; without limits: no result within 600 s of CPU time | at a limit: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after 57.83 s; without limits: no result within 600 s of CPU time | decide | at a limit: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after 55.67 s (no rerun without limits) |
| leanprover__LNSym/Tests/SMovUMovTest.lean#6.0 | 35 | 0.02 s | 0.01 s | timeout | timeout | proved | failed at a limit | at a limit: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after 70.17 s; without limits: no result within 600 s of CPU time | at a limit: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after 58.01 s; without limits: no result within 600 s of CPU time | decide | at a limit: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after 56.25 s (no rerun without limits) |
| leanprover__LNSym/Tests/XZRTest.lean#10.0 | 45 | 0.01 s | 0.01 s | timeout | timeout | proved | failed at a limit | at a limit: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after 68.15 s; without limits: no result within 600 s of CPU time | at a limit: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after 59.67 s; without limits: no result within 600 s of CPU time | decide | at a limit: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after 58.11 s (no rerun without limits) |
| leanprover__LNSym/Tests/XZRTest.lean#17.0 | 57 | 0.02 s | 0.02 s | timeout | timeout | proved | - | at a limit: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after 65.79 s; without limits: no result within 600 s of CPU time | at a limit: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after 62.98 s; without limits: no result within 600 s of CPU time | decide |  |
| leanprover__LNSym/Tests/XZRTest.lean#19.0 | 59 | 0.01 s | 0.01 s | failed at a limit | failed at a limit | proved | - | at a limit: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after 63.36 s; with the fix: failed at a limit | at a limit: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after 73.44 s (no rerun without limits) | decide |  |
| lecopivo__NumLean/NumLean/Interfaces/MachinePrecision.lean#1.0 | 27 | 0.01 s | 0.02 s | failed at a limit | failed | proved | - | at a limit: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after 108.38 s; with the fix: unsupported construct, G (residual): callee: the body  | unsupported construct: G (residual): callee: the body validator leaves 1 hole in the body of NumLean.instMachinePrecisionFloat32.certified_decide_1 (witness value (hole)): let _x.2 := | decide |  |
| mathlib4/MathlibTest/Linter/TextBased.lean#0.18 | 191 | 0.01 s | 69.69 s | failed | failed | proved | - | unsupported construct: R (record): too large: the impure LCNF body of _private.Mathlib.Tactic.Linter.TextBased.UnicodeLinter.0.Mathlib.Linter.TextBased.UnicodeLinter.withVSCodeAbbrev  | unsupported construct: R (record): too large: the impure LCNF body of _private.Mathlib.Tactic.Linter.TextBased.UnicodeLinter.0.Mathlib.Linter.TextBased.UnicodeLinter.withVSCodeAbbrev  | decide |  |
| mathlib4/MathlibTest/Linter/TextBased.lean#0.6 | 191 | 0.01 s | 74.07 s | failed | failed | proved | failed | unsupported construct: R (record): too large: the impure LCNF body of _private.Mathlib.Tactic.Linter.TextBased.UnicodeLinter.0.Mathlib.Linter.TextBased.UnicodeLinter.withVSCodeAbbrev  | unsupported construct: R (record): too large: the impure LCNF body of _private.Mathlib.Tactic.Linter.TextBased.UnicodeLinter.0.Mathlib.Linter.TextBased.UnicodeLinter.withVSCodeAbbrev  | decide | unsupported construct: R (record): too large: the impure LCNF body of _private.Mathlib.Tactic.Linter.TextBased.UnicodeLinter.0.Mathlib.Linter.TextBased.UnicodeLinter.withVSCodeAbbrev  |
| plasma-ai__erdos/lean/scripts/selftest/compiler_record.lean#0.0 | 14 | 0.00 s | 0.01 s | 1.10 s | 1.05 s | proved | - | kernel | kernel | decide |  |
| sergei-shteiner__differential-symmetric-max-tsp/upper-bound/4699111-4718592-parity-graph/rewired.lean#3.0 | 42 | 0.58 s | failed | failed at a limit | failed | failed | failed at a limit | at a limit: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after 88.46 s; with the fix: at a limit, the kernel's recursion depth (deep recursio | at a limit: the kernel's recursion depth (deep recursion), in S (selection): the kernel rejects the readiness check: (kernel) deep recursion detected, use `set_option maxRe | at a limit: the kernel's recursion depth (deep recursion), in S (selection): the kernel rejects the readiness check: (kernel) deep recursion detected, use `set_option maxRe | at a limit: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after 84.11 s (no rerun without limits) |
| sharmaeklavya2__lean-projects/BinPack/Harmonic/Core.lean#0.0 | 69 | 0.03 s | 0.01 s | failed at a limit | failed | proved | failed at a limit | at a limit: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after 79.39 s; with the fix: unsupported construct, S (selection): no fragment accep | unsupported construct: S (selection): no fragment accepts the body of _example.certified_decide_1:… | decide | at a limit: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after 51.25 s (no rerun without limits) |
| sharmaeklavya2__lean-projects/BinTree/Build.lean#0.0 | 29 | 0.01 s | 0.01 s | failed at a limit | 141.03 s | proved | - | at a limit: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after 112.74 s; with the fix: proved in 141.03 s | kernel | decide |  |
| spitters__catcrypt-compiler/CatCrypt/Crypto/SecureCompilation/VIR/DataDependentControlFlow.lean#1.0 | 199 | 0.01 s | 0.01 s | failed at a limit | failed | proved | failed at a limit | at a limit: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after 38.34 s; with the fix: unsupported construct, G (residual): callee: the body v | unsupported construct: G (residual): callee: the body validator leaves 1 hole in the body of CatCrypt.Crypto.SecureCompilation.VIR.DataDependentControlFlow.condStep_kat_clear.certifie | decide | at a limit: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after 37.48 s (no rerun without limits) |
| spitters__catcrypt-compiler/CatCrypt/Crypto/SecureCompilation/VIR/Sha256DwordRoundWords.lean#0.0 | 55 | 0.01 s | 0.01 s | failed at a limit | 308.91 s | proved | - | at a limit: the elaboration's heartbeat limit (maxHeartbeats) under the file's options, after 133.48 s; with the fix: proved in 308.91 s | kernel | decide |  |
| tacogips__raven/tests/adversarial/bridge/fixtures/ShadowNs.lean#0.0 | 8 | 0.01 s | 0.00 s | 2.99 s | 3.54 s | proved | - | run | run | decide |  |
