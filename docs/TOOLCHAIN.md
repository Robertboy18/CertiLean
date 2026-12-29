# Verifying Lean and Lake

A compiler can translate a wrong algorithm perfectly. For each toolchain function we
ask two questions. What does its Lean definition guarantee? Does compilation preserve
that guarantee?

## Run the checks

```sh
lake build CertiLean CertiLeanCertify certify
lake env lean audit/Compiler.lean
lake env lean audit/Compiler/DeadLets.lean
lake env lean audit/Lake/Replay.lean
lake env lean audit/Lake/Module.lean
lake env lean audit/Lake/Compute.lean
lake env lean audit/Lake/Dependencies.lean
lake env lean audit/Toolchain.lean
lake env lean audit/Tactic.lean
lake env lean audit/Export.lean
lake env lean audit/NewEntries.lean
lake exe certify --json --blockers Lean.Compiler.IR.Basic > ir.json
lake exe certify --json --blockers Lake.Build.Trace > trace.json
```

[Compiler.lean](../audit/Compiler.lean) and [Toolchain.lean](../audit/Toolchain.lean) import the definitions shipped with the
pinned Lean toolchain. The proofs quantify over inputs. The JSON reports describe
the separate compilation checks. Look up a function by its full name in
`functions`. Read its theorem names, `premises`, `axioms` and `total` together.

## Lean itself

You can run CertiLean on the compiler, the elaborator, a tactic and Lake from
a project that [depends on CertiLean](../README.md#use-certilean-in-your-project).
The four reports below are independent. Each line selects a single declaration
so you can inspect the theorem and the conditions on its callers.

```bash
check_function() {
  printf '%s\n' "$2" > targets.txt
  lake exe certiLean/certify --json --functions targets.txt "$1" > "$1.json"
}
check_function Lean.Compiler.IR.Basic Lean.IR.Decl.isExtern
check_function Lean.Elab.Arg Lean.Elab.Term.expandApp
check_function Lean.Elab.Tactic.Show Lean.Elab.Tactic.evalShow
check_function Lake.Build.Trace Lake.BuildTrace.checkAgainstHash
```

| Function | What we checked |
| --- | --- |
| `Lean.IR.Decl.isExtern` | Source to C. The compiler classifies external declarations correctly. |
| `Lean.Elab.Term.expandApp` | Optimized Lean to C for the elaborator’s application expansion. |
| `Lean.Elab.Tactic.evalShow` | Optimized Lean to C for the `show` tactic under conditions including initialized constants and the state of the heap. |
| `Lake.BuildTrace.checkAgainstHash` | Optimized Lean to C with a condition on callbacks. The source proofs below explain its decision. |

The last three reports establish how the functions were compiled. Whether a
tactic implements its intended mathematical rule is a separate question.

### Lake compilation coverage

We checked all 166 Lake modules shipped with Lean 4.37.0 at
[ce5ed3d](https://github.com/Robertboy18/CertiLean/tree/ce5ed3dfa53165695e502ed487d80fff2cfd58a6).
Of the 5,556 names in the reports, 1,435 had no separate impure LCNF
declaration to check. That left 4,121 functions with a compiled body.

| Result | Functions |
| --- | ---: |
| Lean source → C | 144 |
| Optimized Lean → C only | 3,565 |
| No certificate yet | 412 |

Of the 3,709 certified functions, 2,128 list additional premises in the
report. Check the theorem for the precise requirements on inputs, memory
and callbacks. The [proof of Lake’s reuse decision](#lakes-decision-to-reuse-an-output)
addresses a different question. It explains when reusing an output is correct.

To repeat the measurement at that revision, build the checker and run
`lake env python3 scripts/run_census.py --library Lake lake-reports`.
Count each name once in its defining module. The first row counts certified
functions with a `total` theorem.

### What must compilation preserve for a tactic?

[A single rule](../audit/Tactic.lean) applies to any Lean tactic. On success
the result includes the tactic, elaborator, metavariable and core states.
On failure it includes the exception. The rule combines a termination and
result proof with a separate proof relating the final world token to the
same call's outcome and memory. Each tactic still needs those proofs.

For a syntax macro, `checkMacro` lets you keep a proof about the return value
when adding a proof about the final macro state. Both successful expansion
and an exception can update the state. The two proofs must describe the same
execution.

A function that returns a closure has another obligation. The
[application rule](../CertiLean/Source/Claim/Observations.lean) requires
a proof that every application terminates and produces the right result.
The argument representation must cover every input, including when the
caller reuses the memory the producer returned. In
[`checkReturnedMacro`](../audit/Tactic.lean), the observations range over
every syntax tree, macro context and state. The proof uses the expansion
result and final state on both success and failure. A certificate for
allocating the closure alone leaves this obligation open.

When many closures share one entry point, prove that entry point once.
`TotalCorrect.byCallee` then asks how the captured values and the remaining
arguments fit its input representation. In [`checkCapturedMacro`](../audit/Tactic.lean)
this lets a single invocation proof cover every captured environment.

### How can a caller use a callee’s certificate?

Suppose a Lake action reads file metadata and then extracts the modification
time. An error skips the extraction. The [composition rules](../CertiLean/Source/Claim/Cut.lean)
split the execution at the first selected state or an earlier return.
The prefix must terminate on every path. For each reachable outcome, prove
the rest of the program correct with the exact memory and continuation
from that outcome.

`Meets.of_call` reuses a callee proof inside a caller. It restores the
caller’s frame and assigns the result to the specified temporary.
[`checkESTBind`](../audit/Tactic.lean) passes the returned world token to
the next action on success and preserves it with the exception on failure.
These rules still require a specification and proof for the metadata read.

### What happens when you export a proof?

[Export.lean](../audit/Export.lean) checks Lean's index allocation. A cache
hit emits nothing. A miss writes the children first, then uses the same
index in the output and the cache. The theorem reader looks up the statement
and proof in the specified slots of a decoded record. Even when the writer
includes expression metadata, the reader restores an empty metadata map.
A round trip therefore cannot preserve every annotation.

The recursive writer and JSON text round trip remain open. To check a
particular export, [replay it with a compatible kernel](../README.md#check-compilation-with-a-verified-kernel)
and compare its statement and axioms against your specification.

## Lean's compiler

### Removing unused bindings

Suppose a program computes a value that nothing reads. Can Lean skip the
computation? A call might still affect the heap. [DeadLets.lean](../audit/Compiler/DeadLets.lean)
checks Lean's own liveness analysis and deletion filter for every impure let
value. It then uses those functions for a backwards sweep over a chain of
bindings. The sweep only removes bindings and running it twice gives the
same result as running it once.

For a chain of state-neutral bindings, `sweep_sound` proves that a terminating
run has a matching run after the sweep. They agree on the heap, allocation
cursor and all locals the continuation needs. Lean's recursive `Code.elimDead`
driver and bindings with other effects need further proofs.

### Recognizing an external declaration

Consider the decision to treat a declaration as external.

* **Behavior.** `isExtern_iff` proves that `Lean.IR.Decl.isExtern` returns true
  exactly for an external declaration. This covers all declarations, irrespective
  of the function name, body and parameter types.
* **Compilation.** Look for `Lean.IR.Decl.isExtern.certified.total` in the IR
  report. Its input representation reads the constructor tag. Its runtime is
  `EndToEnd.dispatcher`. The theorem `compiledClassifier` combines the two proofs.
  Every represented call terminates, and it returns the C integer 1 if and only
  if the declaration is external.

### Try it on Lean’s universe levels

Put this in a file in a project that depends on CertiLean.

```lean
import CertiLean
import Lean.Level

#certilean Lean.Level.Data.depth
```

`Lean.Level.Data` stores metadata in a word. CertiLean reads the transparent
type definition and checks that the compiled argument has the matching
representation. This works for `hash`, `depth`, `hasParam` and `hasMVar`.
The same rule also handles `Lean.instInhabitedData` and its generated helper.
All six gained `certified.total` compared with `ce5ed3dfa5`. The four projections
cover every input and modeled runtime. They do not
establish that the compiler populated the metadata correctly.

For an optimizer pass the obligation is stronger. Relate its input and output
programs on all represented arguments. Show that a successful transformation
preserves the specified return value, effects and termination behavior. Compose
the relations across passes. A compilation certificate for the code implementing
a pass alone cannot establish that the transformation is valid.

## Lake's decision to reuse an output

Suppose the cache contains an output built from inputs A and today's inputs are B.
Can we use the saved output instead of rebuilding?

| Check | What the theorem establishes |
| --- | --- |
| `checkAgainstHash_eq` | On a hash mismatch, `BuildTrace.checkAgainstHash` returns false without an existence check. On a match it executes the exact existence check supplied by the caller. |
| `matchingTrace` | Lake's job-level `checkHashUpToDate'` uses the existence check for a matching saved dependency hash, independently of the modification time. |
| `reuse_iff` | The status built from that check permits reuse exactly when the check succeeds. |
| `reuse_eq_clean` | If `BuildTrace.checkAgainstHash` accepts, the saved output equals a deterministic clean build of B under the conditions below. |

The last theorem requires the trace to contain B's digest, the digest to distinguish
A and B when different, and an existing artifact to still equal the build of A.
For a real build, inputs must include everything that can affect the output.
Lake's existence check cannot detect a file overwritten with unrelated bytes.
The theorem assumes no collision **for this pair**. It makes no global claim
about the hash function.

### What happens during a real Lake job?

[Replay.lean](../audit/Lake/Replay.lean) proves that Lake's
`SavedTrace.replayIfUpToDate'` reports a hash hit exactly when it read valid
metadata, the dependency hash matches and the existence check succeeds. The
theorems also describe the state changes and the order of replayed log entries.
With missing or invalid metadata, ordinary mode requests a rebuild. In
`--old` mode the timestamp fallback requires a strictly newer output. An
unreadable timestamp or an equal timestamp fails that check.

[Module.lean](../audit/Lake/Module.lean) identifies the exact paths Lake probes
for each combination of module mode and delayed IR generation. A module archive
can pass the initial check even if the unpacked files are absent. Without an
archive, Lake checks the required outputs in order, stopping at the first miss.
The proof lets each filesystem call observe the state left by the preceding one.

### From one decision to a dependency graph

[Dependencies.lean](../audit/Lake/Dependencies.lean) proves that Lake combines
hashes in input order even though it stores input traces in reverse order.
Merging job states preserves cancellation and rebuild requests.
[Compute.lean](../audit/Lake/Compute.lean) uses Lean's `vcgen` tactic to show
that stateful lookups preserving an invariant produce the same combined trace
as a pure fold, provided each lookup returns its specified value.

The theorem `incremental_eq_clean` allows shared dependencies and arbitrary
well-founded graphs. It defines a clean build by recursion. Each target can
be rebuilt or reused. For reuse, supply Lake's successful hash check, an intact
artifact from the same recipe and evidence that the digest distinguishes the
two input lists compared. Then the incremental result equals the clean build
at **every target**.

Applying this theorem to an entire Lake execution still requires showing that
the graph and deterministic recipes capture all inputs, including tool versions
and options, and that the scheduler's actual decisions satisfy these premises.
A timestamp hit alone provides no such evidence.

## Which modules can an edit affect?

Suppose `App` imports `Parser`, which imports `Tokens`. A change to `Tokens`
can affect `App` through `Parser`. If you prove that everything `App` consumes
from `Parser` stays equal, you can stop following that path. A second path
from `App` to `Tokens` still matters.

[The import graph proofs](../audit/Lake/Dependencies.lean) work for arbitrary
well-founded graphs, including shared and repeated imports.

- `influence_iff` proves that a dependency path to an edit is necessary and
  sufficient for **possible** impact on a fixed graph. For the reverse
  direction, a build with one bit per module can propagate the edit along
  every path. Actual build recipes can ignore inputs.
- `unaffected` lets you use the old graph even when the new graph differs.
  Mark edits to recipes and ordered import lists. You can cut the incoming
  dependencies of a module if you independently prove equal outputs there.
- `selective_eq_clean` lets you retain the old clean outputs outside the
  affected set. Only affected nodes need fresh evidence of a rebuild or a
  valid cache hit. The result agrees with a clean build at every target.
- `exported_subset` uses Lean’s `ModuleData.imports`. Every path through
  public imports is a path through all imports. Private imports can affect
  compilation too, so visibility alone cannot justify skipping a rebuild.

These proofs concern dependency and output semantics. Counting a public
interface as the entire output requires showing that consumers cannot
observe anything else, including changes to executable metaprograms.

## Source proofs for shared runtime operations

A function returning `ST σ α` has an extra argument in the optimized program.
The C signature omits it. The [state rule](../CertiLean/EndToEnd/Claim/State.lean)
proves the value relation on the arguments C receives and requires a separate
proof of the final token. It never infers the state from the returned number.
The [automatic rule](../CertiLean/Tactic/Certify/Total/State.lean) handles
supported immediate results, including a branch returning a tagged natural
number and a call returning an unboxed byte. It proves preservation of the
Lean token. Proving that a call preserves concrete memory needs a separate
memory argument.

[Shared inputs](../tests/CertiLeanTest/Certify/AddressRun.lean) illustrate a
different issue. Two references to one live name object denote the same Lean
name. On that branch the recorded implementation of `Name.quickCmp` has a
terminating Clight execution returning the equality tag under the stated heap
and LP64 conditions. Distinct addresses can hold equal names. Deciding that case
requires the comparator's remaining logic.

## What counts as progress

* **Level 1.** For `refines`, every execution of the stored optimized body has a
  matching Clight execution under the listed premises. If the body never runs,
  this implication alone gives no termination guarantee.
* **Level 2.** For `TotalCorrect`, every modeled execution on a represented input
  terminates and its result represents the Lean answer. Record the runtime and
  representation. A single successful run cannot establish this.
* **Level 3.** State the entry program, compilation equation and target behavior.
  Distinguish fixed arguments from a theorem covering every argument. The
  [assembly proofs](../packages/Asm/README.md) concern modeled instructions.

Keep Init and Std separate from Lean and Lake. Report missing bodies, incomplete
modules and unmet premises. Compare by function name and theorem scope. Changing
an error message or resolving a preliminary check earns no additional coverage.
The [issue log](ISSUES.md) tracks shared causes. The [trust guide](TRUST.md)
lists the model and runtime boundaries.
