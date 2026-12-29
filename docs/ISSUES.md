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
Run `lake build CertiLeanTest.Program.GroundBatch` to exercise the distinction.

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

## CL-07 · External classifier in a module file · Open

On Lean 4.37, `certilean Lean.IR.Decl.isExtern` produced a total proof in
[the standalone audit](../audit/Compiler.lean). A file using `module` with
`import all Lean.Compiler.IR.Basic` and `import all CertiLean.Tactic.Certify.Certify`
reported two holes for the integer literals. Earlier attempts had failed because
required definitions were hidden in the module environment. Using
`import all CertiLean` gave a certificate but still no `total`. For this
classifier use a plain file. Close the issue when both import styles recover
the same totality theorem and failed attempts report the hidden dependency.

## CL-08 · Name comparison on distinct objects · Open

Check `lake build CertiLeanTest.Certify.AddressRun` for the shared-object case.
Extend the proof to distinct live objects using the stored hash comparison and
the recursive fallback. Include equal names stored in different objects.
Require a full source theorem before counting the whole function.

## CL-09 · Lost diagnostic during state readback · Fixed

The first state fallback could discard an exception when it kept an existing
certificate. It now records the failed totality attempt through `claimFails`.
Run `python3 scripts/dropped.py --sources` to detect unrecorded handlers.
