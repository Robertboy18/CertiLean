# What would it take to certify a whole Lean project?

Say an AI rewrites a parser. It passes the tests, Lean accepts the proof, and
the code runs twice as fast. Did the statement still cover malformed inputs?
Did the proof refer to the function we ship? What happens if an optimization
drops a branch? These are three different checks. We should be able to run
them on a pull request without becoming experts on Lean's compiler.

**This is a proposal.** The [contract experiment](../tests/CertiLeanTest/Source/SourceBridge.lean)
and [signature survey](../audit/SourceShapes.lean) run today. The milestones
below describe work to do. A checked theorem for one function does not prove
correctness of the compiler pass that produced it.

[Coverage](#what-a-green-result-should-say) · [Red functions](#how-to-handle-red-functions-in-another-run) · [Opaque and partial code](#one-rule-for-opaque-partial-and-replacement-code) · [Level 2](#level-2-priorities) · [Level 3](#level-3-priorities) · [Commands](#make-the-two-everyday-commands-better) · [AI and CI](#a-workflow-for-ai-written-changes) · [Kernels](#optional-independent-checks) · [Fix list](#fix-list-for-the-next-published-run)

## What to do first

| Work that can start together | First result to require | What it would unlock |
| --- | --- | --- |
| Check what we already have | One record per claim, with its type, input domain and runtime. Explain every missing result. | Reliable Level 1 totals and a ranked list of missing Level 2 proofs in any package. |
| Level 2, Lean source → C | Get `subBelow` and `toPair` through their existing rejection tests. Then compose two calls that share a value. | Dependent arguments, structured results and reuse of callee proofs. |
| Level 3, Lean source → assembly | Generate an all-input proof for a second scalar function using the comparison example. | Start from existing source proofs while the heap work proceeds. |
| Proof automation | Minimize the five forced-C replay discrepancies and the six string-related misses below. | Better diagnostics and faster decisions, with the same axiom policy. |

Prioritize a rule by **new proofs on unchanged declarations** and the downstream
callers it unblocks. Count each name once per guarantee. Also report conditions
removed, conditions added, regressions, CPU time and peak memory. A different
error message earns zero. In the [Lean and Lake sample](ISSUES.md), fixing
1,254 argument mismatches alone produced zero total proofs. A different
[alias rule](TOOLCHAIN.md#try-it-on-leans-universe-levels) gained six.

## Start with the functions a project actually ships

1. Choose the public roots, intended behavior and supported inputs before
   generating proofs. Include the normal, boundary and error paths. Record
   the target, word width, runtime, imports and pinned Lake manifest.
2. Check the algorithm against the specification. For example, prove a parser
   consumes exactly the intended bytes, including the error offset. A proof
   about a replacement helper needs a connection back to the public root.
3. Run [`#certilean`](../README.md#check-your-own-function) on the original
   definition. For many roots, collect the module's [JSON report](../CertiLeanCertify/Main.lean).
   Use the module name from the importing project. This example runs in CertiLean.

   ```sh
   lake build CertiLean CertiLeanCertify certify
   lake exe certify --json --statements --blockers Init.Data.Array.Basic > .lake/array.json
   jq -r '.functions[] | select(.total == null) |
     [.name, (.phase // .fragment), (.totalReason // .reason // "unclassified")] | @tsv' .lake/array.json
   ```

   For a slow case put one fully qualified name per line in a file and add
   `--functions FILE --timings`. Preserve a complete unfiltered run for coverage.
   Use `--strict` on the direct checker for its reported certification and trust
   policy. A successful exit alone does **not** demand a source theorem.

4. Group missing results by the first failed obligation and the declaration
   that owns it. Keep later failed attempts too. Collapse mutually recursive
   calls into one group. Prove shared callees first, then rerun their reverse
   dependencies. Recheck callers if a callee's assumptions or layout change.
5. Transfer the source property to the compiled call via
   [`TotalCorrect.ensures`](../CertiLean/Source/Claim/Transfer.lean), then
   check assembly for the same entry if the project needs it. Keep the proof
   of the algorithm and the proof of compilation independently inspectable.

### What a green result should say

| Evidence | Report only what the theorem gives |
| --- | --- |
| Level 1, `refines` | Each terminating execution of the recorded optimized body has a matching modeled C execution, under the premises. |
| `computes` or a return witness | The stated call has a returning execution. Check the quantifiers on memory and runtime. |
| Partial correctness | Every completed execution agrees with the specification. It might never complete. |
| Level 2, `TotalCorrect` | Every represented execution terminates and returns the Lean result. A direct proof can skip Level 1. |
| Level 3 | Identify the entry, translation, successful compilation and modeled target behavior. State how arguments reach the entry. |

**When can we say Level 1 is complete?** Freeze the set of emitted optimized
bodies first. Require a checked refinement for every applicable body, including
ones with a direct Level 2 result if they have an optimized body. Recheck
imported bodies with `certilean f for_refinement` in a separate file when
needed. Put external primitives with no such body in a separate contract
inventory. Track missing definitions, aliases and names with no code of their
own with evidence. A difficult body stays in the denominator.

The [December 27 census](https://github.com/Robertboy18/CertiLean/blob/56c23d033af2f854a97a5508e3c31779ebe2f9b5/census.tsv)
measured [ce8b9dc](https://github.com/Robertboy18/CertiLean/commit/ce8b9dcdd8d95287170bbc5478918010c8941556).
All 11,470 eligible names on its **fixed list** have a green claim. There
are zero red rows in that snapshot and 1,753 source proofs. The table drops
the principal certificate kind. It cannot establish the exact Level 1 count.
[Header tests](../tests/CertiLeanTest/Certify/HeaderRoute.lean) include
`Float.add` with only `total` and `UInt32.add` with `computes` and `total`.

Of the remaining 9,717 green names, 131 are marked opaque and 64 unsafe.
The other 9,522 have no `nolevel3` classification. Even 935 rows with a
source proof have operation tags in `blockers`. Tags say what to inspect.
Use fresh `totalReason` and theorem types to diagnose the gap.

### How to handle red functions in another run

| Where it stops | Action and regression |
| --- | --- |
| No report, timeout or missing dependency | Reproduce with the pinned source, compiled artifacts, package identity and limits. Keep unmeasured names visible. |
| R, recording, or B, bridge | Compare the actual emitted symbol and code with the recording. Check visibility, erased slots, specializations, imported helpers and `@[implemented_by]`. Reject a stale or mismatched body. |
| S, selection, or V, validation | Reduce to the first unsupported operation. Extend the existing validator and prove its soundness for the whole pattern. Test a malformed layout or wrong arity too. |
| C, calls | Isolate the first unresolved callee or recursive group. Check a contract for the exact symbol, argument layout, allowed effects and result. Prove the caller establishes its premises. |
| G, residual | Inspect `residual`, including the first node and statement. Try `certilean f by ...` for the local obligation. Promote repeated solutions to a checked rule with a negative test. |
| K, kernel evaluation, or I, instantiation | Separate reduction cost from a wrong type or equation. Split large proofs, reuse checked lemmas and replay the original statement. |
| A, audit | Trace the dependency introducing the axiom. Keep the original policy and show the dependency or eliminate it. |
| Green but missing Level 2 | Inspect `totalReason`, `warmTotal`, `groundValue` and the claimed domain. A value in initial memory does not say what applying the stored closure does. |

## One rule for opaque, partial and replacement code

Let `D a` be the intended domain and `R a b` specify the allowed result.
Keep the actual transition system, input representation, output decoder
and effects fixed. Suppose every completed execution for `a` in `D` decodes
to some `b` satisfying `R a b`, and that result is unique on the domain.
Then the [checked prototype](../tests/CertiLeanTest/Source/SourceBridge.lean)
proves the following equivalence.

> Total correctness for the public function on D holds exactly when all
> represented executions on D terminate and the public function satisfies R on D.

`partialOn` needs the source law alone in addition to the two premises.
`totalOn_iff` uses input coverage and unique decoding for the converse.
`terminatesOfDecrease` gives a way to supply termination. Give an invariant
and a well-founded order. Every reachable nonfinal state must have a next step
and **every** possible successor must preserve the invariant and decrease.
A rank on recursive calls needs a second argument for the intervening machine
steps. For example, order by remaining input and then by steps to the next
recursive call. Reject a stuck state even when it has no outgoing edges.

- **Opaque API.** Use a proved public specification, a law in the result
  type or an independently proved equivalence. The test gets the equation
  from an opaque subtype's property. An opaque constant with no observable
  law may leave the equation unprovable from the interface. State the
  conditional contract and label the missing law.
- **Replacement or external implementation.** `replacement_iff` specializes
  this to a certified implementation. Prove equality to the public function
  on the same domain and verify this is the body called. Reject equality
  to a different helper. Unsafe or foreign code also needs an operational
  model or an explicit assumption about the runtime.
- **Partial recursion.** First prove the finite-run rule. For a parser,
  use unconsumed bytes as the outer rank and prove progress on every loop
  back edge, including empty matches. On a restricted domain, require a
  concrete inhabitant and tests just outside it. If the source is under our
  control, consider well-founded recursion, `partial_fixpoint` where applicable
  or a fuel-indexed model with a proof that sufficient fuel exists. Prove the
  connection to the original API before counting a replacement. See the
  [JSON experiment](../audit/decide/lean-4.37-json/README.md).
- **Intentional divergence or effects.** For a server loop, preserve finite
  traces and prove progress under explicit environment assumptions. For
  nondeterministic calls, keep a relation on outcomes, errors, traces and
  final heaps. Do not impose a unique pure result where the interface permits
  several. Track these guarantees separately from total-function coverage.

The tests include a loop with a correct returning branch, a wrong replacement
and an attempt to widen the domain. All three stronger claims are refuted.
This experiment proves rules about transition systems. Applying one to an
actual emitted function still requires the operational premises above.

## Level 2 priorities

A good rule handles a whole class of declarations. Keep the recognizer
small. Have it build a witness that a theorem in Lean checks. No list of
special function names should decide correctness.

### Which families should we try?

Reproduce the survey from a checkout with the published Pages commit fetched.

```sh
mkdir -p .lake
git show 56c23d033af2f854a97a5508e3c31779ebe2f9b5:census.tsv > .lake/benchmark.tsv
CENSUS_TSV=.lake/benchmark.tsv CENSUS_CANDIDATES=1 lean audit/SourceShapes.lean
```

On Lean 4.37.0, the result types of the outstanding rows include 569
`Option`, 284 `Prod`, 226 `List`, 184 `Array`, 94 `BaseIO` and 7 `ST`.
31 rows in each of the two groups, with and without a source proof, had
no exact signature match. These are syntactic heads, without unfolding
aliases. A function that returns an option might be blocked by a recursive
callee. **These counts are leads, not predicted gains.**

For another project, build the module you want to check and load it in
the survey. In a project that depends on CertiLean, a module named `Shop`
would use the following commands. The tab-separated file needs a header
with `module`, `name`, `now` and the historical `level3` field. Use the
defining module, the fully qualified name, `green` for a checked claim
and `1` for a source proof (empty otherwise). Keep all rows in the
original report. This survey compares only green rows.

```sh
lake build Shop
{ echo 'import Shop'; cat .lake/packages/certiLean/audit/SourceShapes.lean; } > .lake/ShopSurvey.lean
CENSUS_TSV=shop.tsv CENSUS_CANDIDATES=1 lake env lean .lake/ShopSurvey.lean
```

Use the package's own reports when ranking failures. Test a rule on a small
example, on a real declaration and on a held-out module from a different
project.

### Implementation order

1. **Arguments and type aliases.** Start with
   [`subBelow` and `toPair`](../tests/CertiLeanTest/Certify/TotalLevels.lean).
   Bundle `x`, `y` and `h : y ≤ x` as a pair with its precondition. Keep the slot
   map of the emitted call, including any erased placeholders. For `toPair`,
   quantify the independent proof outside the input and reuse the product
   decoder from [`pairBytes`](../tests/CertiLeanTest/Certify/TotalWrap.lean).
   Pin both new theorem types. A swapped slot, wrong result field or omitted
   live argument must fail. Try `Lean.isIdRestAscii` as a separate join-point
   test. It was the only unflagged small signature in the survey.
2. **Compose calls and decode results.** Generalize the [existing image
   rules](../CertiLean/Tactic/Certify/Total/Values.lean) to a checked
   representation for constructors, discriminants and fields. Start with
   `none`, `some`, a pair, then a nested option of a pair. For a callee,
   establish its argument relation and runtime premises. Use its postcondition
   to recover the returned value, updated heap, live references, ownership
   and unchanged caller memory. Feed these facts into the continuation.
   Require two separate callers to reuse the same lemma. Reject stale aliases,
   swapped fields and a missing decrement. A call-free scalar can use
   [`totalCorrect_of_refines_denote`](../CertiLean/EndToEnd/Certify/Total.lean).
   A call through a header needs the corresponding call proof.
3. **Loops and callbacks.** Prove the invariant for each mutually recursive
   group once. In a traversal, relate the processed prefix, remaining input,
   accumulator and heap. Require termination of each callback on the
   arguments actually supplied. Specialize a known callback using its own
   certificate. Try a fold and `Array.allDiff`. For the latter, preserve the
   supplied equality test and short-circuit behavior. A statement about
   mathematical distinctness additionally needs a lawful equality test.
   Exercise a repeated element, an empty input and a nonstandard comparator.
4. **State and effects, in parallel with the pure rules.** Of the 1,254
   declarations in the separate Lean and Lake sample, 1,017 return state
   results. Start by testing a transparent alias of `ST` and a pure
   `BaseIO UInt8` against [the existing state rule](../CertiLean/Tactic/Certify/Total/State.lean).
   Normalize both signature checks only to the required head. Then compose
   a write through one alias and a read through another using
   [counted references](../tests/CertiLeanTest/Certify/CountedRefs.lean).
   Prove the intermediate heap relation, preservation of an unrelated cell
   and the source law for the primitive. Token preservation alone cannot
   establish a write. Handle `EIO` and `IO` errors, effects, external
   answers and scheduling assumptions explicitly.
5. **Remove domain restrictions.** Prioritize restrictions that exclude real
   client inputs. Check `Nat.toUInt64` at both sides of 2^63. Connect tagged
   and heap numbers to the actual limb layout, allocation and release.
   For `Name.quickCmp`, follow [CL-08](ISSUES.md) through distinct addresses,
   equal names in different objects, and hash ties. Show the stored hash
   agrees with the source comparison. A shared-pointer result alone cannot
   decide all these cases.
6. **Reuse transformations across compilations.** Record a witness for each
   erasure, specialization, inlining, closure conversion and reference-count
   step. Prove preservation under explicit side conditions, compose the
   relations, and check that the resulting optimized body is the recorded
   one. Start with a pure, first-order fragment. Separately test the code of
   the compiler and [Lake](TOOLCHAIN.md). Correct compilation of a pass
   implementation alone leaves its transformation law open.

## Level 3 priorities

**Start now with scalar results.** The survey found 87 source-flagged names
with at least one argument, all arguments and the result literally `Bool`,
`UInt8`, `UInt16` or `UInt32`. Some already have assembly examples. Inspect
the statements of `returnsValue` and `returns` as [the witness builder](../packages/Asm/CertiLeanAsm/Entry.lean)
does. Check the same compiled declaration, argument encoding, runtime and
result. A total theorem at a restricted runtime need not supply the required
`Returns` theorem at every runtime.

| Milestone | What must check |
| --- | --- |
| A single call | Generate the entry, verify initialization, translation, compilation and target behavior. Save the exact program and target configuration. |
| All arguments, conditional | The existing `every` theorem still needs successful compilation for each argument. Show this as an open premise. |
| A compiled family | Generate `Replay.call` from `every` and use `replay_compilation` to prove `Valid` for the family. Derive `Valid.computes`. Each program may embed different arguments. |
| One program for all runtime inputs | Fix the translated program and assembly **before** quantifying over inputs. Specify how arguments enter registers, memory or an input wrapper. Prove the result and observable trace for every admissible input. |

Use the [comparison proof](../packages/Asm/CertiLeanAsm/Witness/Comparison.lean)
as the template. Try [`addPair`](../packages/Asm/CertiLeanAsm/Witness/ComputesCalls.lean),
[`Bool.xor` and `Ordering.isEq`](../packages/Asm/CertiLeanAsm/Witness/CoreBool.lean)
and [`UInt8.toAsciiLower`](../packages/Asm/CertiLeanAsm/Witness/CoreWord.lean).
Generate these proofs from [the corpus](../packages/Asm/scripts/corpus.tsv).
When [replay](../packages/Asm/CertiLeanAsm/Replay.lean) stalls, record the
first mismatched block or allocation and extend only the necessary rule.
An invalid register assignment or block order must still be rejected.

- **Runtime inputs.** The current entry is `int main(void)`. Try a fixed
  wrapper for `outOfOrder` with two specified input reads. Model their traces,
  keep the program unchanged across all input pairs and prove termination.
- **Wide outputs.** [`Wide.Reports.read`](../packages/Asm/CertiLeanAsm/Wide.lean)
  combines two checked entries. Test values around 2^32 and with identical
  low words. To claim a single full-width execution, decode a single final
  register pair or a checked memory result.
- **Allocation and objects.** Extend [Clight agreement](../packages/Asm/CertiLeanAsm/Simulation.lean)
  to external steps that preserve memory agreement. Prove allocation and
  release, then the exact helper contracts. Start from
  [`wrapOfEntry_runs`](../CertiLeanExamples/WrapOf/IncludesFor.lean) and
  `lean_box_uint32`, `lean_alloc_ctor`, `lean_ctor_set`. Read back field
  zero, then both fields of a pair. Next carry a list through the whole sort.
  Check failure paths or state the resource preconditions.
- **The boundary.** Cover initializers, external calls and the entry wrapper
  in the emitted text. The [trust inventory](TRUST.md) describes what remains
  trusted. Printing, assembly, linking and execution of a binary are further
  obligations. Each new backend must prove correspondence for its own entry.

## Make the two everyday commands better

### `#certilean`

Keep the default answer short enough for Infoview. For each claim show
the theorem, quantifier, domain, runtime and first unmet obligation. The
[existing command](../CertiLean/Tactic/Certify/Info.lean) already lists
theorems and axioms and prints candidate operations on a local rejection.
Use a single structured record for Infoview, the CLI, CI and the website.

- Give an explicit reason when a proof stops. For example, `Nat.toUInt64`
  should show “represented inputs n < 2^63” beside the theorem. A user should
  see which branch is missing without inspecting a generated type.
- Offer a read-only query for existing proofs, a detailed trace on request and
  a strict requirement such as “source → C for this entry under these
  premises”. These are proposed features. Today `#certilean` generates
  declarations. Use a separate check file for alternate attempts.
- Surface a minimal failed obligation with the responsible callee, source
  position, attempted routes, failing operation, expected type and a command
  to reproduce it. Distinguish “not run”, “not applicable”, “failed” and
  “proved with assumptions”. For assembly look up an exact matching entry
  witness when available. Keep “not run” otherwise.
- Check imported modules and plain files give the same theorem for
  `Lean.IR.Decl.isExtern` ([CL-07](ISSUES.md)). Add a regression where a
  dependency really is hidden. Cache only after paired whole-report timings
  improve. [CL-05](ISSUES.md) measured a slower full run with one proposed
  cache.

### `certified_decide`

Keep two benchmarks. One measures how often people can replace a tactic.
The other measures how much code we can certify through C. The
[stored run](../audit/decide/native/results.md#routes) measured
`3c2cfc2aab`. The default solved 296 of 312 eligible goals entirely in Lean.
`+fast` skips C. `(share := 0)` requires C and solved 128. Use `+verbose`
to reproduce a failure before changing the search order.

1. **Correctness first.** In the [forced-C log](../audit/decide/native/results-c.json),
   five attempts ended in a kernel application type mismatch involving
   `StaticValues.PlacedAt`. They were rejected. Minimize imported true and
   false constants, log each attempted initial memory, compare raw and
   initialized replay, and require a checked link to the source.
   [`replayRoot?`](../CertiLean/Tactic/Decide.lean) can obtain a Boolean
   before that link is checked. Investigate whether that prevents a later
   valid attempt. A mismatched result must never certify or refute the goal.
2. **Avoid giant reductions.** Six of the 16 eligible default misses mention
   `String.splitOnAux`. Prove a compositional split or parser lemma, including
   separator matches across chunk boundaries, empty separators and UTF-8.
   Split large `all` checks into proved subranges. Test the original FreeCell
   and graph goals. Three other misses involve the same CuspCounting set.
   Prove membership and cardinality invariants once, preserving duplicate
   handling. Do not assume iteration order when a goal mentions `toList`.
3. **Profile successes too.** Four `isAllowedCharacter` examples account for
   about a third of aggregate elapsed time among
   [default successes](../audit/decide/native/results-default.json).
   Try a proved membership table and reuse its theorem. Compare cold and
   warm runs, median, 95th percentile, time to rejection and proof-check cost.
   Budget all routes together. Preserve enough time to check the final term.
4. **Target shared C gaps.** Trace the LNSym `BitVec.ofNat` residuals and
   the reported `lean_nat_pow` replay stops. [Bounded power](../CertiLean/EndToEnd/ReplayNat.lean)
   already exists. Check the handler, argument representations and fuel.
   Save failures from later attempts too. Add closure replay with surplus
   arguments and check the intermediate release. Run these tests with
   `(share := 0)` so a Lean-only proof cannot mask a missing C step.
5. **Separate trust modes.** `+complete` currently needs the optional
   [Meta backend](../packages/MetaAsm/README.md) and a witness for that exact
   decision. Start with a closed Boolean and an `Entry.closed` producer.
   `+native` adds a trusted observation per run. Never silently change modes
   to get a success. False propositions should stay rejected. Partial or
   opaque operations need a source law before they can close these goals.

## A workflow for AI-written changes

Suppose an agent optimizes a library's retry loop. The maintainer owns
the original contract, public names, error behavior, input domain and
allowed assumptions. Give the agent the failing obligation, the dependency
chain and a small reproducer. Let it change the implementation and proof.
Review any specification change separately.

| Check on each proposed change | Reject or flag for review |
| --- | --- |
| Keep an independent statement in the client project. Instantiate the new proof against it. | A new precondition, smaller integer range, extra axiom, missing error case, looser postcondition or different executable root. |
| Record module, full name components, source revision, pinned dependencies, target ABI, runtime, generated C digest, theorem type, proof dependencies and assumptions. | Stale artifacts, changed meanings of constants behind unchanged names, missing declarations or a different build configuration. |
| Recheck changed roots and all affected callers. Include callbacks, generated wrappers, inlining, compiler options and cached initializers. | An unchanged caller whose callee requires a stronger contract. Fall back to a clean check if dependencies are incomplete. |
| Persist input, report, export and checker logs together. Keep a rejected case beside each success. | The agent changed the tests, replaced the public function with a toy version, narrowed the benchmark or raised the trust budget. |
| Keep packages and backends separate. Test a third-party package and hold out a project from rule development. | A rule that recognizes a particular declaration name or relies on a local project path. |

A good CI test changes the retry comparison from `<` to `≤`. Compiling
that new function correctly can still earn Level 2. The independent
client property must catch the extra retry. Test numerical kernels with
rounding assumptions, parsers with invalid data and mutable libraries
with aliasing. A non-Lean caller needs its own boundary proof for marshaling,
ownership and errors. A different source language needs a semantics and
a checked connection to the shared representation.

### Optional independent checks

For code you trust to build, export the **exact** roots reported by Lean.
This script reproduces the prototype check from the repository root with
the Lean 4.37.0 toolchain. Each replay is optional.

```sh
ns=CertiLeanTest.Source.SourceBridge
lake build "$ns"
lake env leanexport "$ns" -- \
  "$ns.partialOn" "$ns.totalOn_iff" "$ns.replacement_iff" "$ns.terminatesOfDecrease" \
  "$ns.opaqueTotal" "$ns.partialExample" "$ns.loopRejected" "$ns.restricted" \
  "$ns.wrongResultRejected" "$ns.wideningRejected" > .lake/source-bridge.ndjson
lake env lean4lean --import .lake/source-bridge.ndjson
lake env con-leche --verified .lake/source-bridge.ndjson
lake env con-ron --verified .lake/source-bridge.ndjson
```

For an application substitute the module and theorem names from
[the README](../README.md#check-compilation-with-a-verified-kernel).
Where Bubblewrap is available, `lake check --from-export .lake/source-bridge.ndjson --paranoid --json`
runs the bundled checkers under Lake's sandbox. Check the exit code,
sandbox status, axiom policy and individual kernel reports. For generated
solutions use [Comparator](../audit/comparator/README.md) with a separately
maintained challenge to check the intended statements too. Keep the
challenge and checker configuration outside the agent's edit permissions.
Build untrusted submissions in isolation. A checker accepting a supplied
export verifies the declarations in that export. The link to the requested
artifact, the intended specification and any trusted runtime operations
still need review.

## Fix list for the next published run

The summaries now separate green claims from Level 1. The remaining fixes
are proposals. Reproduce each failure on the branch being
changed. Keep the regression after the fix.

| Priority | Change | Acceptance check |
| --- | --- | --- |
| First | Make [the runner](../scripts/run_census.py) clean only completed modules. Remove the parts directory only when empty. | Interrupt M after shard 1 of 2. Run only N in the same directory, then resume M. Shard 1 survives and runs just once. |
| First | Separate collection success from `--strict` policy. Enforce the policy on cached and fresh reports or refuse unsupported pass-through. | A valid JSON report with child exit 1 still fails the requested policy, including after resume. Test extra axioms and uncertified functions. |
| First | Fix [joining shards](../scripts/join_shards.py) under `--auxiliaries --timings`. Preserve work measurements separately. | A change to auxiliary timing alone joins. Different verdicts, names, dependencies and trust settings still fail. |
| First | Publish a versioned converter from raw reports to [site data](../scripts/site/README.md), frozen name manifest, run options and digests. | A fixture reproduces every field. Preserve `certificate`, `total`, theorem scopes and `argumentDomains`. Read legacy `level3Scope` and TSV `level3` as source → C. Never infer assembly from them. |
| First | Keep [snapshot](../scripts/site/snapshot.py), [site](../scripts/site/build.py), README and Infoview in sync when richer reports arrive. | `Float.add`, `UInt32.add`, `Nat.toUInt64`, a refinement-only function and a rejection agree on theorem kind and domain. Keep old rows with missing detail visibly unclassified. |
| First | Separate fixed-benchmark progress from coverage of the installed release. | Enumerate installed modules using `toolchain_modules`. Check public omissions such as `Std.Channel.new` and `Std.Http.Body.Stream.drain`. Publish exclusions, unchecked names, duplicate detection and reasons. Keep Lean, Lake and third-party results separate. |
| Next | Correct [the trust notes](TRUST.md). The source array encoder uses [`Float.toBits`](../CertiLean/Source/Claim/ScalarPayload.lean). The [raw-word layer](../packages/Float/CertiLeanFloat/Array.lean) has different guarantees. | Two NaN words ending in 1 and 2 can have equal Lean encodings while their raw bytes differ. Check both signs of zero too. Document [imported axiom traversal](../CertiLean/Tactic/Axioms.lean), including hidden proof bodies and cycles. |
| Next | Repair `python3 -I scripts/layers.py`. Move shared blocker analysis out of the CLI dependency and move the common state rule into a layer both clients can import. | Resolve `CertiLeanCertify.Blockers` and `EndToEnd.Claim.State → Tactic.Certify.Route.Total` without relaxing the layer check. |
| Next | Separate historical [benchmark checks](../audit/decide/native/run.py) from a fresh run. Update the text assertions for README and the guide. | Report “every sampled goal at 290 of 344 locations”. Three of those 290 use only a subset of retained goals. For literal replacement, change only the tactic in the pinned original file and recheck the whole file. |
| Next | Pin the [assembly port](../packages/Asm/PORTING.md) reproducibly, fix the repository path from `packages/Asm` to `../..`, and regenerate the 4.37 inventory from actual theorem logs. | Both `python3 scripts/corpus.py targets` and `python3 scripts/corpus.py --list scripts/random.tsv --prefix Random targets` run in the package. Separate inventory, compiled witnesses and all-input proofs. |
| Next | Make the memory scheduler regression deterministic. | In [`test_room`](../audit/corpus/test_run_census.py), coordinate simultaneous allocations or stub the sampler. Keep one real integration run. Verify identical reports after retries. |

For release checks, follow [CONTRIBUTING.md](../CONTRIBUTING.md) and keep a
before/after list of lost certificates and changes to premises. Compare
the actual definitions behind statement references. A count can improve
while the guarantee a user depends on disappears.
