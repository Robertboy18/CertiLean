# Init and Std coverage

The census starts with a fixed list of 11,717 names. On Lean 4.37.0,
[247 fall outside the count](https://robertboy18.github.io/CertiLean/never.html).
Lean emits no separate body for 103 of them and the other 144 are absent from this toolchain.
That leaves **11,470 eligible names**. Seven generated pattern matchers
now appear in their module reports and count toward that total.

| Result | Functions | What it means |
| --- | ---: | --- |
| Green | 9,859 (85.95%) | 3,124 of these rely on correct runs of closures passed as arguments |
| Initializers | 45 | The proof requires the initializers of the function’s once cells to terminate |
| Assumed | 115 | One or more registered assumptions |
| Conditional | 478 | Other premises remain or the claim is unclassified |
| Red | 973 | No certificate |
| Missing | 0 | The name is missing from its module’s report |

The census produced reports for all 693 modules with source files. Three more modules in the list
have no source file in Lean 4.37.0. The table is this full census with 259 functions measured
again after certify began to list every hypothesis of a claim. Together these have every kind of
claim in the table, and 18 of them moved from conditional to green. Of the green functions, 5,006 list additional memory conditions.
The **Lean source → C** count overlaps the table. In this snapshot, all 842 such proofs
are in the green group. Green alone does not identify the proof’s starting point. For
example, a **compiler IR → C** proof starts after optimization. **Lean source → assembly**
requires separate entry and compilation checks and is outside this count.

## Reading a verdict

[Look up a function](https://robertboy18.github.io/CertiLean/progress.html) or ask for its module.

```sh
lake exe certify --json --blockers Init.Data.Option.Basic
```

The principal theorem determines the verdict. The JSON field `listedClaims` gives
other theorems and their own premises. For instance, a counted function may have
a second claim about a [held heap](TRUST.md#what-a-held-heap-guarantees).
A second theorem adds no row to the census.

- Check `level1Scope` for the runtime and `premises` for what the caller must supply.
  A theorem about a run from a reached heap can have a different scope from one
  about an arbitrary heap.
- `closuresRun` distinguishes closures passed by the caller from closures built
  in the module. A hypothesis about calls of the latter keeps a result conditional.
  When `localWorld` is present, its theorem covers callbacks from the listed
  [certified functions](../CertiLean/EndToEnd/Closing/Closure/World.lean).
  The general claim still has to account for callbacks from outside that set.
- `initializersRun` names once cells whose source initializers must terminate.
  A filled-cell result describes the call after initialization. It says nothing
  about the lock used on first access.
- `assumptions` lists [registered hypotheses](TRUST.md#assumptions). Each has a
  checked example. Its general proof remains open.
- A rejection gives the phase and reason. A function may have several blockers,
  so adding blocker counts can count the same function more than once.

### Recount the published results

Download [census.tsv](https://robertboy18.github.io/CertiLean/census.tsv) and run
this from the repository root. The [column definitions](../scripts/site/README.md)
explain the closure flag and the exclusions.

```sh
python3 - <<'PYTHON'
import sys
sys.path.insert(0, "scripts/site")
from model import Census, read_rows

census = Census(read_rows("census.tsv"))
for key in ("names", "green", "given", "initializers", "assumed", "conditional",
            "red", "unmeasured", "level3", "memory"):
    print(key, census.facts[key])
PYTHON
```

## Decision procedures

The [goal benchmarks](../README.md#how-often-can-certified_decide-replace-native_decide)
count propositions separately from functions. Direct reduction, symbolic evaluation and
rewriting prove a proposition in Lean. Only the compiled routes give evidence about C.

| Eligible Lean controls | Goals | Proved |
| --- | ---: | ---: |
| `rangePolymorphic` | 75 | 75 |
| `sint_conversions` | 20 | 20 |
| `array_isEqvAux` | 11 | 11 |
| `trivial_uint`, `string_slice`, `11773` | 10 | 10 |
| **Total** | **116** | **116** |

The [Lean controls](../audit/decide/README.md) include partial JSON parsing and
formatting definitions with no kernel equations. The [JSON examples](../contrib/lean-4.37-json/README.md)
explain what equations would be needed. The remaining controls include many range
expressions. They give no estimate of success across all Lean libraries.

### How the decision proof works

Use `certified_decide +verbose` to see which proof succeeded, or why a step failed.
The trace option is `set_option trace.CertiLean.decide true`. When you need a
certificate about the emitted C, set `(share := 0)` on the default tactic.

The compiler proof has two routes. Both end at Clight. The
[assembly packages](../README.md#optional-assembly-packages) need separate evidence.

- **Checked execution.** The tactic turns fixed-width literals in the goal
  into arguments of a decision function. It proves that the emitted function
  computes the Lean function on every input. The kernel then checks one run
  on the original literals from the entry memory.
  [`Replay.of_checkRounds`](../CertiLean/Contract/Replay.lean) gives the
  proposition when the result is true.
- **The decision itself.** Without suitable literals, a total correctness
  certificate for that function or a successful replay, the tactic can
  certify `decide p` directly. One certificate relates the result to
  `decide p`, another to the Boolean result. Uniqueness gives the proof.

The two routes can reuse one recording. When both the root and a separate
callee allocate closures, the tactic tries replay first. Before compilation,
[checked simplification](../CertiLean/Tactic/Decide/Fusion.lean) may turn a
list length into a range size. Lean proves that the decisions agree. The C
proof covers the simplified program. The assembly entry keeps the original root.

In `+fast`, the tactic works entirely in Lean and can try rewriting first for
container observations. A zero share in this mode limits it to rewriting and
kernel reduction. The two modes can succeed on different goals.

The [tactic](../CertiLean/Tactic/Decide.lean) disables closed-term extraction for the Boolean root.
It can recompile imported bodies and constants from stored mono declarations. It checks signatures.
A recompiled declaration (a function, a constant, or a closed term of either) is a static value
in this file only when it is one in its own module's C. Lean makes a declaration static only when
the static values it reads were compiled before it in the same module, and no module records which
values are static. So before a linked function the linker compiles only constants of the
function's own module, and it refuses a link when one of its declarations would be static here
while reading a static value of another module. A refused link is a link failure. The converse
is not checked: a declaration that is static in its module can be a once cell here. The claim
concerns the recompiled bodies in this file, with no comparison to another module's binary.

- The [closure route](../CertiLean/Tactic/Certify/Closure/Route.lean) follows branches on a receiver's
  result and can derive a finite tree of self calls on concrete arguments. Its search bounds
  self-recursive nesting at 64 calls. A proof for every input still needs an argument such as induction.
- [Closed replay](../CertiLean/Contract/Replay.lean) starts from the linked
  program's initialized globals. It checks every step on the executed path, including nested calls.
  The proof works for any call continuation. The same checked execution equation supplies both
  total-correctness theorems. An unsupported step or an exhausted budget gives no certificate.
- [Heap operations](../CertiLean/Contract/ReplayHeap.lean) include constructor allocation, field writes,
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

### Search limits

A checked run has 4,096 outer replay rounds by default. Each round checks one
transition together with up to three steps for returning to the caller and entering
the next statement. [The expansion proof](../CertiLean/Contract/Replay.lean)
bounds the underlying run by four transitions per round. Conversely,
`Replay.rounds_complete` proves that every successful run of the single-step
checker succeeds with the same number of rounds and the same result.
Nested runtime applications and worklists have a separate budget, also 4,096 by default.
Direct users of `Replay.check` count individual Clight transitions.

The initial evaluation share is capped at 100 percent. With `maxHeartbeats 0` the
first try still uses Lean’s default heartbeat limit. A failed run and the next
compiler attempt can each use a full budget, with another budget for a retry of
the last passes. If the initial evaluation hit its limit, the tactic can retry
with the full budget. The same heartbeat budget can take different amounts of time and memory.

`certified_decide (share := n)` gives the first kernel decision `n` percent of `maxHeartbeats`
(10 by default), and `(share := 0)` skips it, so that a proof is from certified C code.
`set_option certified.kernelShare n` changes the default. For a longer execution of the C code,
write `certified_decide (rounds := 8192)`, and `(runtime := n)` for the budget of the runtime
handlers. For a larger call graph, `(links := 128)` raises the default of 64 linked functions of other modules. `set_option certified.replayFuel`,
`certified.runtimeFuel` and `certified.linkLimit` change the defaults. Increasing a limit
still requires a proof of every executed step.
When a body check leaves a hole, the tactic tries replay before certifying callees individually
for the error message.

Measure recording, certification, observation and total elaboration separately.
`proveByCertifiedCodeTimed` counts only part of the kernel work. The replay proof also checks the
root against the proposed result by definitional equality. It does not remove the cost of computing
the Lean specification.
