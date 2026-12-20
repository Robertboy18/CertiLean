# Init and Std coverage

## December 19, 2026 · Lean 4.37.0

We matched 11,321 of the 11,717 names in the December 17 list against a frozen
development build. The [searchable results](https://robertboy18.github.io/CertiLean/progress.html) and
[JSON download](https://robertboy18.github.io/CertiLean/assets/results.json) preserve both verdicts.
The snapshot predates the final static byte and reference counting changes in this release.

| December 17 | Green | Conditional | No certificate | Unmeasured |
| --- | ---: | ---: | ---: | ---: |
| Green | 2,859 | 2 | 1 | 68 |
| Conditional | 1,072 | 1,061 | 4 | 81 |
| No certificate | 137 | 626 | 5,559 | 247 |
| **Total** | **4,068** | **1,689** | **5,564** | **396** |

**564 of the 11,717 entries have a level 3 theorem** connecting the Lean definition
to Clight execution. Of these, 440 take arguments and 124 are closed. The runtime
scope is every interface for 541 entries and `EndToEnd.dispatcher` for 23.
These counts use the `total` and `level3Scope` fields of the module reports.
The other 3,504 green entries have no such theorem in this snapshot.

Run `lake exe certify --json --blockers <Module>` for the listed current module.
Match by name and count each original entry once. We excluded 6,373 extra results.
A certified entry with listed premises or an unclassified claim counts as conditional.
Of the green entries, 1,459 separately list memory premises such as `CountsReady`.
All certified rows passed the three-axiom filter. Labels can change when the reporter
recognizes more premises. A change in color alone does not establish a change in theorem strength.

Seven modules had no usable report (242 names), 114 names were absent from completed
reports and 40 had no matching source module. These remain in the denominator.
The JSON uses `unreported`, `missing` and `noSource` for those cases.
For failures it records the phase and up to 200 characters of the first diagnostic line.

## December 17 baseline

The December 17, 2026 census for [CertiLean 60d4241](https://github.com/Robertboy18/CertiLean/tree/60d4241e5fcdb8ab00574cde8f842466854d98d9)
uses Lean 4.37.0. The [published snapshot](https://github.com/Robertboy18/CertiLean/tree/1502cf2b97924a8ad511988f9486567bc41cc8af)
has 109 group pages, 691 modules and 11,717 distinct function names. These are counts of published
rows. The raw reports and the original selection script are absent from this release.

| Published status | Rows | Detail |
| --- | ---: | --- |
| Green | 2,930 | 2,366 without a level 3 label and 564 with one |
| Amber | 2,218 | 1,600 with one premise label, 596 with several and 22 unclassified |
| Red | 6,569 | 890 with one blocker class, 5,444 with several and 235 with a reason in place of classes |

The 564 level 3 labels include 268 header rows, 57 call route rows and 239 other rows. The red entries
include 154 with the reason ``R: `extern` (implemented in C)``. Use the actual listed entries as the
denominator. The overview's description of extern exclusions does not describe all those rows.
The older Lean 4.35 estimate used a different population. Subtracting the two totals cannot measure
how many functions newly passed.

## Where to start

| Diagnostic | Listed | Sole label | First test or group |
| --- | ---: | ---: | --- |
| `OnceStatics.Warm` | 990 | 874 | `nonneg` in [OnceInitInt](../tests/CertiLeanTest/Certify/OnceInitInt.lean), then 40 conversions in `Std.Time.Time.Unit.Basic` |
| `ArgumentsReady` | 410 | 325 | 15 in `Init.Data.Option.Basic`, including `Option.bind`, `Option.any` and `Option.filter` |
| `CountsReady` | 429 | 176 | 54 in `Init.Prelude`, including `id`, `Function.const` and `BitVec.toNat` |
| `ParametersRepresent` | 128 | 107 | `Std.DTreeMap.Internal.Impl.isEmpty` and `Std.DTreeMap.Internal.Impl.size` |
| `otherModuleCall` | 4,224 | 794 | `callTag` in [LinkCaller](../tests/CertiLeanTest/Certify/LinkCaller.lean) |
| `externCall` | 2,885 | 83 | `ByteArray.fastAppend`, `String.decLE` |
| `rc` | 4,573 | 0 | Combine with object cases and closure calls in tree queries |

The first four rows describe amber premises. The last three are red blocker classes. A single label
can cover several obligations. Counts in the middle column overlap. The [blocker walk](../CertiLeanCertify/Blockers.lean)
looks through local callees and approximates one validator route. It does not decide certification.
Compare the scope of each new theorem with the original before counting a gain.

1. **Initialization.** The [contract route](../CertiLean/Tactic/Certify/WarmModule.lean) now
   reuses the initializer proofs for single functions with once cells. When every initializer
   checks, `refines_initial_closed` proves the call from the initial world with those values stored.
   The original warm-caller claim remains available. This proves neither the startup sequence nor
   a call from an arbitrary cold heap. Heap-valued cells and multi-function contract claims still
   need work. The 874 rows above describe the published snapshot, including 192 in `Std.Time`.
2. **Imported calls.** [LinkImportCall](../tests/CertiLeanTest/Certify/LinkImportCall.lean) checks
   the target and proves how an imported call uses a certificate. `certilean callTag with_imports` now
   checks the file with a recompiled `tagByte`. Plain `certilean callTag` still requires support for
   the external call in the original file, including type and runtime mapping checks.

   On Lean 4.37.0, `certilean f with_imports` produced audited refinement proofs for **34 of
   34** callers in `Std.Time.Timestamp` and `Std.Time.WallTime`. Each namespace has
   `add` and `sub` for days, duration, hours, milliseconds, minutes, nanoseconds, seconds
   and weeks, plus one conversion (`ofMillisecondsSinceUnixEpoch` and `ofMilliseconds`,
   respectively). The eight millisecond and nanosecond additions and subtractions also
   passed the [reached-memory check](../CertiLean/Tactic/Header/IntBuilderReached.lean).
   Their code retains both fields of a returned pair and drops the pair. These proofs
   cover C with `Duration.ofNanoseconds` recompiled into the file. They have runtime
   premises and do not change the full census.
3. **Tree queries.** 532 of the 794 import-only rows are in tree maps and sets. The nine `contains`
   wrappers illustrate the dependency. The [inner operation](https://github.com/leanprover/lean4/blob/v4.37.0/src/Std/Data/DTreeMap/Internal/Queries.lean#L46-L53)
   inspects the tree, calls a comparator and recurses. `Std.DTreeMap.Internal.Impl.contains`,
   `get?`, `getD` and `getKey?` are among 52 entries of that module with exactly
   `cases + closureApplication + rc`. Across Init and Std the same combination occurs 154 times.
   Measure the inner operations and callers separately. The public pages omit precise call edges.

## Targeted recheck on Lean 4.37.0

The December 18 recheck covered every published red row with exactly one of the
three label combinations below. It selected the reported refinement for each function
and collected its axioms. The 417 proofs use only `propext`, `Classical.choice` and
`Quot.sound`. These counts keep the published snapshot above unchanged.

| Published labels | Mode | No listed premises | With premises | Rejected | Timed out | Total |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| `cases + closureApplication + rc` | direct | 17 | 82 | 55 | 0 | 154 |
| `closureApplication + rc` | direct | 3 | 8 | 8 | 0 | 19 |
| `otherModuleCall` | `with_imports` | 20 | 287 | 486 | 1 | 794 |

Direct checks use the recorded file. `with_imports` checks a file with imported
callees recompiled into it. Of the 532 tree-map and tree-set rows in that group,
260 produced conditional proofs. `Std.Http.Trailer.merge` hit the default heartbeat limit.

“No listed premises” uses the [claim reporter](../CertiLeanCertify/Claim.lean).
The theorem still has its stated runtime and input scope. For example, the 20 direct
proofs in that column are about calls with owned roots. A refinement alone establishes
neither termination nor a proof of an arbitrary Lean proposition.

A separate direct check of the 874 rows labeled only `OnceStatics.Warm` looked for
newly generated declarations in the elaboration environment. It found 89
`refines_initial_closed` proofs (84 `ContractOnceClosedCellRuns`, three
`ContractOnceClosedCellRunsAt` and two `OnceObjectInitialRefines`). Seven rows
produced a nested claim and three a static claim. Another 686 produced other
refinements, including 637 `OnceCallRefines`. The checker rejected 56 rows and
33 timed out. These initialization claims keep the runtime and memory conditions
in their statements.

### Targeted initialization checks on Lean 4.37.0

We selected 178 distinct conditional readers whose initializer dependencies matched a
single chain with an array push. Across development builds, `certilean f with_imports`
produced `f.certified.refines_published_chain` for all 178. Each theorem passed the
three-axiom check and the claim reporter listed no remaining warm-cell premise.
These checks start at initial memory and cover publication and the final read.
They exclude lock acquisition. This sample overlaps the census and leaves its totals unchanged.

## Reproduce the count

From the repository root, with Python 3, run the following against a separate checkout of the site.

```sh
git clone --branch gh-pages --single-branch https://github.com/Robertboy18/CertiLean.git ../certilean-site
git -C ../certilean-site checkout --detach 1502cf2b97924a8ad511988f9486567bc41cc8af
python3 audit/corpus/census.py --site ../certilean-site --tsv ../published.tsv
python3 -m unittest discover -s audit/corpus
```

The script checks the release, each module count, group totals, overall totals and duplicate entries.
The TSV lists every row and is created only if the destination is new. The check does not execute Lean.

For fresh evidence on a specific module, use an empty report directory and one file per module.

```sh
lake build certify
mkdir ../reports
lake exe certify --json --blockers Std.Time.Time.Unit.Basic > ../reports/time.json
lake exe certify --json --blockers Std.Data.DTreeMap.Internal.Queries > ../reports/queries.json
python3 audit/corpus/census.py --reports ../reports --tsv ../raw.tsv
```

This mode counts every entry in `functions`, excluding the separate `auxiliaries` list. It preserves
full premise strings and reports level scopes, phases, common reasons and distinct callers per listed
call target. A caller here is a reported function whose reachable bodies include that call. Repeated
nodes count once per function. Compare runs over the same modules, selection and toolchain. Review
`level1Scope`, `level3Scope`, `domains` and `otherMemoryPremises` before treating a result as general.

## Decision procedures

For a fixed comparison, the [original decision suite](https://github.com/Robertboy18/CertiLean/tree/60d4241e5fcdb8ab00574cde8f842466854d98d9/tests/CertiLeanTest/Decide)
contains 52 direct tactic calls. Rechecking the same propositions with Lean 4.37.0 gives the following
results. For a previously rejected goal that now closes, the comparison checks the proof's axioms
in place of the old error message.

| Version | Proved | Rejected |
| --- | ---: | ---: |
| `60d4241` expectations | 38 | 14 |
| With closure, recursion and replay support | 45 | 7 |

Three rejections report a false result, two enforce input requirements and one catches a changed
compiler pass. The seventh calls an unsupported hash operation. Its proposed equation is also false
in the pinned runtime. Evaluating `mixHash 1 1` gives `3904241366544532200`, whereas the goal expects
`3`. That evaluation is a diagnostic only. The [current suite](../tests/CertiLeanTest/Decide)
also checks which theorems the generated proofs use. This comparison contributes no rows to the Init and Std census.

A separate check used 124 single-line examples of the form `example : … := by native_decide`
from seven [Lean 4.37.0 test files](https://github.com/leanprover/lean4/tree/8ace68f13a4e75a6379035dc8cb6366221ca8c1d/tests/elab).
Each proposition ran in isolation with ordinary `certified_decide`, a 500,000 heartbeat budget
and a recursion depth limit of 4,000. A pass required successful elaboration and an axiom check
allowing only `propext`, `Classical.choice` and `Quot.sound`.

| Upstream file | Proved | Total |
| --- | ---: | ---: |
| `rangePolymorphic` | 75 | 75 |
| `sint_conversions` | 20 | 20 |
| `array_isEqvAux` | 11 | 11 |
| `1985` | 0 | 8 |
| `trivial_uint`, `string_slice`, `11773` | 10 | 10 |
| **Total** | **116** | **124** |

[Checked simplification](../CertiLean/Tactic/Decide/Fusion.lean) accounts for four gains.
Three decisions use a range's size in place of the length of its list. A fourth uses
`ReflBEq` to prove that an array compares equal to itself without building a million
elements. Lean checks that both decision procedures return the same Boolean. The
Clight certificates cover the simplified program.

All eight open goals involve JSON. The six parser goals exhausted 500,000
heartbeats. The two printing goals encountered 517 consecutive `let` bindings
in the escape table, above the checker's limit of 300. There is also a separate
source obligation. Reduction reaches the opaque function `Lean.Json.Parser.anyCore`
for parsing and `Std.Format.be` for printing. A replay of compiled code alone
would leave that obligation open.

The sample is weighted toward ranges and gives no estimate of success across
all Lean libraries.

The [tactic](../CertiLean/Tactic/Decide.lean) disables closed-term extraction for the Boolean root.
It can recompile imported bodies from stored mono declarations. It checks signatures. The claim
concerns the recompiled bodies in this file, with no comparison to another module's binary.

- The [closure route](../CertiLean/Tactic/Certify/ClosureRoute.lean) follows branches on a receiver's
  result and can derive a finite tree of self calls on concrete arguments. Its search bounds
  self-recursive nesting at 64 calls. A proof for every input still needs an argument such as induction.
- [Closed replay](../CertiLean/EndToEnd/Replay.lean) starts from the linked
  program's initialized globals. It checks every step on the executed path, including nested calls.
  The proof works for any call continuation. The same checked execution equation supplies both
  total-correctness theorems. An unsupported step or an exhausted budget gives no certificate.
- [Heap operations](../CertiLean/EndToEnd/ReplayHeap.lean) include constructor allocation, field writes,
  and reference-counted deletion. [Literal operations](../CertiLean/EndToEnd/ReplayLiteral.lean) cover
  UTF-8 string creation, reads, comparisons, exclusive append and decimal natural literals. The [number checks](../CertiLean/EndToEnd/ReplayNat.lean)
  also handle arithmetic on signed and unsigned integers beyond a machine word.
- [Array replay](../CertiLean/EndToEnd/ReplayArray.lean) checks allocation, replication, size,
  borrowed and owned reads, conversion from exclusive lists and pushes into spare capacity. See the [runtime assumptions](TRUST.md#closed-decision-procedures).
- [Closure replay](../CertiLean/EndToEnd/ReplayApply.lean) checks saturated calls with up to
  16 arguments including captures. It handles shared and exclusive closures, with up to eight
  nested runtime applications. The callee must be an internal function of the linked program.
- [Object initialization](../CertiLean/EndToEnd/ReplayApply.lean) checks calls nested up
  to eight layers deep. The checker can [mark](../CertiLean/EndToEnd/ReplayMark.lean)
  freshly allocated constructors, including shared fields, before publishing the result.

The default `certified.replayFuel` is 4,096. Each outer replay round checks one
transition together with up to three steps for returning to the caller and entering
the next statement. [The expansion proof](../CertiLean/EndToEnd/Replay.lean)
bounds the underlying run by four transitions per round. Conversely,
`Replay.rounds_complete` proves that every successful run of the single-step
checker succeeds with the same number of rounds and the same result.
Nested runtime applications and worklists keep their original fuel value. Direct users of `Replay.check` count
individual Clight transitions.

For a longer execution, put `set_option certified.replayFuel 8192 in` before the theorem.
For a larger call graph, `set_option certified.linkLimit 128 in` raises the default of 64
import attempts. Increasing either limit still requires a proof of every executed step.
When a body check leaves a hole, the tactic tries replay before certifying callees individually
for the error message.

For performance, measure recording, certification, observation and total elaboration separately.
`proveByCertifiedCodeTimed` counts only part of the kernel work. The replay proof also checks the
root against the proposed result by definitional equality. It does not remove the cost of computing
the Lean specification.
