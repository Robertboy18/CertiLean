# What would it take to certify a whole Lean project?

Suppose a patch makes a parser faster. Does it still accept the same inputs
and fail at the right byte? Does the generated C implement *that* parser?
Keep the specification in the client project so both questions survive a
rewrite. The [roadmap](ROADMAP.md) describes the proof work. Here is how
to choose the next rule and check whether it helped.

## Start with the functions a project actually ships

1. Pin the public entry points, input domains, imports, build options, target
   and runtime. Include failures and boundary cases in the specification.
2. Prove the Lean functions meet the specification. Run
   [`#certilean`](../README.md#check-your-own-function) on those same definitions.
   Use [`TotalCorrect.ensures`](../CertiLean/Source/Claim/Transfer.lean) to carry
   their properties to represented C calls.
3. Keep a complete module report. For example, in CertiLean run

   ```sh
   lake build CertiLean CertiLeanCertify certify
   lake exe certify --json --statements --blockers Init.Data.Array.Basic > .lake/array.json
   jq -r '.functions[] | select(.total == null) |
     [.name, (.phase // .fragment), (.totalReason // .reason // "unclassified")] | @tsv' .lake/array.json
   ```

### What a green result should say

Keep one record per theorem, including the statement, input representation,
runtime, assumptions and dependencies. A function can have several records.

| Evidence | What to count |
| --- | --- |
| Level 1, `refines` | Each terminating run of optimized Lean has a matching modeled C run. |
| A returning execution | The specified call can return. Check which arguments and memories the witness covers. |
| Partial correctness | Every completed run meets the specification. Termination remains open. |
| Level 2, `TotalCorrect` | Every represented run terminates with the Lean result. |
| Level 3 | The specified assembly entry has the proved behavior under the compilation conditions. |

The [fixed benchmark](COVERAGE.md) records green names and source proofs.
A count of Level 1 proofs needs a separate refinement inventory. For example,
the [header tests](../tests/CertiLeanTest/Certify/HeaderRoute.lean) give
`Float.add` only a `total` theorem. Count each guarantee once per name.
Freeze the list of emitted bodies before checking it. Keep unsupported bodies
in scope and report external contracts and absent code separately.

### How to handle red functions in another run

Reproduce missing or timed-out reports first. For each failed proof, identify
the first unmet obligation and its owner. Group recursive callees together.
Prioritize a fix by the number of unchanged functions and callers that gain
a proof. A clearer diagnostic alone earns zero. Recheck dependent callers
and compare premises, CPU time and peak memory. Test each new rule on a
package held out from development.

## One rule for opaque, partial and replacement code

Import [`CertiLean.Source.Claim.Contract`](../CertiLean/Source/Claim/Contract.lean).
Open that namespace and fix the domain and representation. For the first two
rules, prove `Respects` for a single-valued contract. Every completed run must decode to a result
satisfying the contract.

| Rule | What to supply |
| --- | --- |
| `partialOn` | A public law showing the Lean result satisfies the contract, even if its body is opaque. |
| `totalOn_iff` | The same law and termination of all represented runs. Under the contract these are necessary and sufficient for total correctness. |
| `terminatesOfDecrease` | An invariant and a well-founded measure. Every reachable nonfinal state must have a successor and every possible successor must preserve the invariant and decrease the measure. |
| `replacement_iff` | Total correctness of the implementation on the same domain. Transferring it to the public function is equivalent to proving equality there. |

The [tests](../tests/CertiLeanTest/Source/SourceBridge.lean) reject a looping
branch, an incorrect replacement and a wider domain. For emitted C, establish
the premises for the implementation the compiler actually calls.

## Level 2 priorities

Run the [signature survey](../audit/SourceShapes.lean) on a matching Lean
toolchain. With the published Pages commit available locally, run

```sh
mkdir -p .lake
git show 56c23d033af2f854a97a5508e3c31779ebe2f9b5:census.tsv > .lake/benchmark.tsv
CENSUS_TSV=.lake/benchmark.tsv CENSUS_CANDIDATES=1 lean audit/SourceShapes.lean
```

Use the result types to choose candidates. Check each actual failure in the
module report. An `Option` result could be blocked by a recursive callee.

1. Prove [`subBelow` and `toPair`](../tests/CertiLeanTest/Certify/TotalLevels.lean).
   Keep the dependent input bound and erased slots. Reuse the product decoder
   from [`pairBytes`](../tests/CertiLeanTest/Certify/TotalWrap.lean). Reject a
   swapped field or omitted live input.
2. Compose two calls sharing a value. Check field layouts, ownership and
   the memory each call leaves for the next. Extend this to nested constructors.
3. Give recursive groups an invariant and decreasing measure. For callbacks,
   track captured values and prove each possible target meets its contract.
4. For mutable state, prove a second call observes the first write. Token
   preservation alone leaves [heap effects](ISSUES.md) open.

## Level 3 priorities

Generate a second [comparison-style proof](../packages/Asm/CertiLeanAsm/Witness/Comparison.lean).
Require a return theorem, entry checks and successful compilation for every
argument. A family may compile different programs for different inputs.
For one executable accepting runtime inputs, fix the program first and prove
how it receives each input. Keep signature candidates out of assembly totals.

## Make the two everyday commands better

- `#certilean` should show the first missing obligation, responsible callee
  and affected inputs. Compare imported modules and plain files.
- Benchmark `certified_decide` against `native_decide` on the same goals.
  Track forced C separately. Minimize failures involving `StaticValues.PlacedAt`
  and `String.splitOnAux` in the [stored runs](../audit/decide/native/results.md).
  Check both true and false cases after changing evaluation order.

## A workflow for AI-written changes

Keep the client contract outside the patch. A change from `<` to `≤` in a
retry loop can compile correctly while allowing an extra retry. Require the
original client theorem, recheck affected callers and review any stronger
premises. Retain the source revision, dependency versions, generated C digest,
proof exports and checker logs.

[Replay the reported theorem](../README.md#check-compilation-with-a-verified-kernel)
or use [Comparator](../audit/comparator/README.md) with an independently
maintained challenge. Check the statement, dependencies and axiom policy.
Confirm that the export belongs to the build being reviewed.

## Fix list for the next published run

| Check | Acceptance test |
| --- | --- |
| [Resume](../scripts/run_census.py) | Interrupt one module after its first shard. Run another module in the same directory. Resume the first without losing or repeating that shard. |
| Strict exit policy | The runner rejects `--strict` even when resuming. Use direct `certify --strict` to check certification policy. Require source proofs separately. |
| [Shard joins](../scripts/join_shards.py) | Allow different auxiliary timings and retain them in `workByShard`. Reject conflicting verdicts, names, dependencies or trust settings. |
| [Site reports](../scripts/site/README.md) | Reproduce each field from pinned raw reports. Preserve theorem kinds, input domains and assumptions. The legacy TSV field `level3` means source → C. Leave unavailable details unclassified. |
| Scope | Compare the fixed list with installed modules. Publish omissions and duplicate names. Keep Lean, Lake and third-party packages separate. |
| Benchmark | Separate replay of saved results from fresh whole-file replacements. Report exactly which goals were sampled. |
| Integration | Run the [release checks](../CONTRIBUTING.md), including layer boundaries. Compare lost claims by name, and verify that changes to definitions preserve the intended specification. |
| Assembly | Pin the backend and regenerate the inventory from theorem logs. Separate single calls, compiled families and fixed programs. |
| Memory scheduling | Coordinate simultaneous allocations in the test or stub the sampler. Keep one integration run and compare reports after retries. |
