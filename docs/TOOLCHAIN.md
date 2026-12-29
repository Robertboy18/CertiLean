# Verifying Lean and Lake

A compiler can translate a wrong algorithm perfectly. For each toolchain function we
ask two questions. What does its Lean definition guarantee? Does compilation preserve
that guarantee?

## Run the checks

```sh
lake build CertiLean CertiLeanCertify certify
lake env lean audit/Compiler.lean
lake env lean audit/Toolchain.lean
lake exe certify --json --blockers Lean.Compiler.IR.Basic > ir.json
lake exe certify --json --blockers Lake.Build.Trace > trace.json
```

[Compiler.lean](../audit/Compiler.lean) and [Toolchain.lean](../audit/Toolchain.lean) import the definitions shipped with the
pinned Lean toolchain. The proofs quantify over inputs. The JSON reports describe
the separate compilation checks. Look up a function by its full name in
`functions`. Read its theorem names, `premises`, `axioms` and `total` together.

## Lean's compiler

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

The two Lake entry points above are separate. Applying the result to a complete
build still requires proving which inputs are traced, how saved metadata and files
are kept consistent and when the scheduler takes this path. The timestamp fallback
in `--old` mode is outside the hash argument.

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
