# CertiLean issue log

Keep one entry per shared cause. Include the revision, a way to reproduce the
problem, what changed and the check that would close it. Keep suspected upstream
defects private until reproduced and reviewed. The cases here concern CertiLean.

## CL-01 · Argument hidden behind a function type · Fixed

At `ce5ed3dfa5`, a function returning an alias such as `ByteMap := UInt8 → UInt8`
could have one more compiled argument than the signature reader saw. It then
reported a disagreement about erased parameters. Open only the extra binders
needed for the compiled arity and keep checking each slot.

Run `lake build CertiLeanTest.Certify.TotalLevels`. The `shiftTyped` proof
checks the erased type parameter and every pair of bytes. In a separate Lean and
Lake sample, all 1,254 mismatches passed the slot check. Other input requirements
still prevented a total proof for every one of those declarations.

## CL-02 · Missing runtime rows reported in error · Fixed

At the same revision the diagnostic checked only some of the runtime tables.
Run `lake build CertiLeanTest.Certify.Blockers`. A valid `Array.propagateMark`
call should be recognized. A wrong arity, missing live operand or wrong return
type must still fail. Compare `lake exe certify --json --blockers Lean.Compiler.LCNF.Closure`
by name. Across the 19 declarations at the baseline, 40 function and operation pairs
moved from `externCall` to `contractCall`. All other function fields matched.

## CL-03 · Stateful results with heap changes · Open

Of the CL-01 sample, 1,017 return state results. The signature alone cannot
explain how to read back a return value and its final state. Sequence two calls with a
shared reference. Prove that the second receives
the first call's resulting state. Preserve failures and observable effects.
[State.lean](../CertiLean/EndToEnd/Claim/State.lean) handles the case of a
proved final state token. [StateTotal](../tests/CertiLeanTest/Certify/StateTotal.lean)
uses it on the emitted programs for every represented input. General heap mutation remains open.

## CL-04 · Static values have no explanation for missing totality · Fixed

Inspect `fragment`, `total` and `totalReason` for the `groundConstant` rows
from `lake exe certify --json --blockers Lake.Build.Trace`, for example
`Lake.BuildTrace.instCoeHash`. A global can represent a Lean value in initial memory.
That fact alone says nothing about executing a closure stored there. The report now explains the gap. With a checked layout the
route also emits `groundValue`, a theorem about the Lean value in initial memory.
When the decoder reconstructs the source definition, `staticReadback` points to
the `groundDecoded` theorem. Run `lake build CertiLeanTest.Program.GroundHook`
to check both claims.

## CL-05 · Repeated work during linking · Investigating

Six functions from `Lake.Build.Trace` retained the same theorem names and premises
in a trial with cached call dependencies. Lookup improved in isolation. The full
paired run took 276.6 s without caching and 284.7 s with it. Repeat under the same
allocation and compare complete reports, including the cost of proving the claims,
before adopting the optimization.

## CL-06 · Certificate comparison failed to run · Fixed

With Lean 4.37, `scripts/Lost.lean` failed to elaborate the choice of modules in
the loop header. Bind the module list before the loop. Run
`lake env lean --run scripts/Lost.lean OLD NEW` with both object directories.
Check that the command exits with failure when a certificate disappears.

## CL-07 · Hidden definitions blocked case analysis · Fixed

In a `module` file, importing just the certification command could hide
`Alt.getCode`. The search then reported holes even for literal branches.
The broad import also hid the tag reader, so the strongest classifier
theorem was unavailable.

Both command modules now import the same reductions as the library root.
Use `import all CertiLean` or `import all` on the command module.
`lake env lean audit/Compiler.lean` checks the narrow import and uses
the generated source theorem to classify every `Lean.IR.Decl`.

An imported `public def` can also expose only its signature. The
[recorder](../CertiLean/Tactic/Certify/Imported.lean) compares the visible
signature against the public interface and the declaration it recompiles
against the full body from that same build. The IR and C checks still
apply. [ImportVisibility](../tests/CertiLeanTest/Certify/ImportVisibility.lean)
checks that a changed body fails. To let the kernel unfold a source
definition, use `import all` on the module that defines it.

## CL-08 · Name comparison on distinct objects · Open

Check `lake build CertiLeanTest.Certify.AddressRun` for the shared-object case.
Extend the proof to distinct live objects using the stored hash comparison and
the recursive fallback. Include equal names stored in different objects.
Require a full source theorem before counting the whole function.

## CL-09 · Lost diagnostic during state readback · Fixed

The first state fallback could discard an exception when it kept an existing
certificate. It now records the failed totality attempt through `claimFails`.
Run `python3 scripts/dropped.py --sources` to detect unrecorded handlers.

## CL-10 · Stream callback proofs missing from reports · Fixed

The report now lists `over_stream_methods` beside the ordinary graph claim.
The method certificates supply callback runs when code pointers and shared
tables match. The ordinary claim still covers callers that supply the runs
themselves. Run `lake build CertiLeanTest.Certify.StreamProgram` to check
all six callers, with and without static data.

## CL-11 · Local types lost their representation · Fixed

Checking a file on its own restored constructor layouts but omitted the
compiler's representation of single-field wrappers. A projection could
therefore get a source proof on import and lose it during a module check.
The checker now restores the local type information from the same compilation
and includes the generated case eliminator among the checked dependencies.
Compare the `total` field for `Lake.Package.name` with its imported result.

```sh
printf '%s\n' Lake.Package.name > targets.txt
lake exe certify --json --functions targets.txt Lake.Config.Package
```

## CL-12 · A static value proof displaced a graph proof · Fixed

For `blockTagNames` in `Lean.Data.Markdown.Parser.Html`, elaborating the
optional readback could exhaust the recursion budget. Constructing the proof
with explicit program and graph arguments avoids that reduction. If readback
still fails, the checker keeps the original `groundRefines` proof and reports
the failure separately.

## CL-13 · Missing callees discovered after expensive proofs · Fixed

The checked call table could build every entry proof before discovering a
missing target. It now scans the bodies first, allowing every possible table
family. The kernel still checks the chosen family and the exact call indices.
To time a rejection, inspect `Lean.Meta.isNonZeroNatValue` in this report.

```sh
lake exe certify --json --timings --shard 29/32 Lean.Meta.LitValues
```

## Upstream regression checks

A source proof should rule out a wrong result whenever the actual call
satisfies its hypotheses and the model represents the behavior in question.
For each discrepancy, compare the source equation, optimized code and emitted
C separately. Record the affected version and check the fix on a released
toolchain before marking the regression resolved.

- [Persistent map fold #17597](https://github.com/leanprover/lean4/issues/17597).
  Run `lake env lean audit/NewEntries.lean`. On Lean 4.37.0 the source
  equality holds by reflexivity for every map. On a shared map whose key
  comparison is nonreflexive, the replacement returns 0 and the defining
  fold returns 1 in `#eval`. CertiLean refuses the replacement at recording.
  The separate caller check stops at a call to the replacement. Neither
  rejection alone proves the discrepancy.
- [Computed fields #16926](https://github.com/leanprover/lean4/issues/16926).
  The report includes 4.37.0-rc1. Upstream merged
  [#17055](https://github.com/leanprover/lean4/pull/17055). Verify the
  exact release before counting it. An incorrect tag introduced before
  impure LCNF requires a source comparison.
- [Hardware concurrency #17514](https://github.com/leanprover/lean4/issues/17514).
  Closed without a planned change. A result that varies by host needs a
  machine parameter or an explicit runtime contract.
