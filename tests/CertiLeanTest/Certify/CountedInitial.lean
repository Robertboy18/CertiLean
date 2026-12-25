/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLeanTest.Certify.Counted
import CertiLean.EndToEnd.Closing.Counted.Initial

/-!
# Tests for the counted claims from the initial memory

`EntryCountedRefines.initialRuns` turns the `refines` claim of the counted route, which assumes
`CountsReady` of the caller's memory, into `EntryCountedInitialRuns`, the run from the initial
memory of the program and the empty source heap with no premise about the caller. The world comes
from `Closing.Input.emptyInitialWorld` at the closing input of the certified function. The two
examples apply it to the claims of `runExcept` and `tripleSelf` of
`CertiLeanTest.Certify.Counted`, so neither premise of the corollary is vacuous. The third applies
the module form `ModuleEntryCountedRefinesAt.initialRuns` to the module claim of `callThenInc`.

A parameter of each of these functions is an object, so certify keeps the claim from every caller
whose memory has the counts as `f.certified.refines` and adds the claim from the initial memory and
the empty source heap as the second theorem `f.certified.refines_initial`, by the same corollaries
(compiler IR → C refinement under the premise that the source heap is empty at the entry). The last examples
state `refines_initial` of the three functions and check that none of them has a theorem
`counted`, which certify adds only when every parameter is a scalar
(`CertiLeanTest.Certify.CountedPapScalar`).
-/

namespace CertiLean.Tactic.CountedInitialTests

open CertiLean.Tactic.CountedTests

/-- The `refines` claim of `runExcept` (headroom 0) holds from the initial memory and the empty
source heap. -/
example :
    EndToEnd.EntryCountedInitialRuns runExcept.certified.program runExcept.certified.function
      runExcept.certified.declaration runExcept.certified.code :=
  EndToEnd.EntryCountedRefines.initialRuns
    (EndToEnd.Closing.Input.emptyInitialWorld runExcept.certified.input) runExcept.certified.refines

/-- The `refines` claim of `tripleSelf`, whose body begins with `inc[2] n; inc m`, holds from the
initial memory and the empty source heap. -/
example :
    EndToEnd.EntryCountedInitialRuns tripleSelf.certified.program tripleSelf.certified.function
      tripleSelf.certified.declaration tripleSelf.certified.code :=
  EndToEnd.EntryCountedRefines.initialRuns
    (EndToEnd.Closing.Input.emptyInitialWorld tripleSelf.certified.input) tripleSelf.certified.refines

/-- The module claim `refines` of `callThenInc` (headroom 0, over the declarations of
`callThenInc` and its callee `sideScalar`) holds from the initial memory and the empty source
heap. -/
example :
    EndToEnd.ModuleEntryCountedInitialRunsWith callThenInc.certified.program
      (EndToEnd.dispatcher callThenInc.certified.program) EndToEnd.dispatcherIds
      (GlobalInfo.ofDecls
        ([callThenInc.certified.input,
            callThenInc.certified.callee.CertiLean.Tactic.CountedTests.sideScalar.input].map
          EndToEnd.Closing.Input.declaration))
      ([callThenInc.certified.input,
          callThenInc.certified.callee.CertiLean.Tactic.CountedTests.sideScalar.input].map
        EndToEnd.Closing.Input.declaration)
      callThenInc.certified.function callThenInc.certified.declaration callThenInc.certified.code :=
  EndToEnd.ModuleEntryCountedRefinesAt.initialRuns
    (EndToEnd.Closing.Input.emptyInitialWorld callThenInc.certified.input)
    callThenInc.certified.refines

/-- `refines_initial` of `runExcept` is the claim from the initial memory and the empty source
heap. -/
example :
    EndToEnd.EntryCountedInitialRuns runExcept.certified.program runExcept.certified.function
      runExcept.certified.declaration runExcept.certified.code :=
  runExcept.certified.refines_initial

/-- `refines_initial` of `tripleSelf` is the claim from the initial memory and the empty source
heap. -/
example :
    EndToEnd.EntryCountedInitialRuns tripleSelf.certified.program tripleSelf.certified.function
      tripleSelf.certified.declaration tripleSelf.certified.code :=
  tripleSelf.certified.refines_initial

/-- `refines_initial` of `callThenInc` is the module claim from the initial memory and the empty
source heap. -/
example :
    EndToEnd.ModuleEntryCountedInitialRunsWith callThenInc.certified.program
      (EndToEnd.dispatcher callThenInc.certified.program) EndToEnd.dispatcherIds
      (GlobalInfo.ofDecls
        ([callThenInc.certified.input,
            callThenInc.certified.callee.CertiLean.Tactic.CountedTests.sideScalar.input].map
          EndToEnd.Closing.Input.declaration))
      ([callThenInc.certified.input,
          callThenInc.certified.callee.CertiLean.Tactic.CountedTests.sideScalar.input].map
        EndToEnd.Closing.Input.declaration)
      callThenInc.certified.function callThenInc.certified.declaration callThenInc.certified.code :=
  callThenInc.certified.refines_initial

/-- info: [false, false, false] -/
#guard_msgs in
#eval show Lean.CoreM (List Bool) from do
  let env ← Lean.getEnv
  return [`runExcept, `tripleSelf, `callThenInc].map fun f =>
    env.contains (`CertiLean.Tactic.CountedTests ++ f ++ `certified.counted)

end CertiLean.Tactic.CountedInitialTests
