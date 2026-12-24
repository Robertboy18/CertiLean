/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLeanTest.Certify.Counted
import CertiLean.EndToEnd.Closing.Counted.StaticInitial

/-!
# Tests for the counted claims from the initial memory with its statics

`EntryCountedRefines.staticInitialRuns` turns the `refines` claim of the counted route, which
assumes `CountsReady` of the caller's memory, into `EntryCountedStaticInitialRuns`, the run from
the initial memory of the program and the source heap of the statics of a table, from a world of
that table at the initial memory. The first example applies it to the claim of `runExcept` of
`CertiLeanTest.Certify.Counted` at the world with no statics of its closing input
(`Closing.Input.emptyInitialWorld`), so neither premise is vacuous; the second states that at
the empty table the claim is `EntryCountedInitialRuns`, the claim `refines_initial` that certify
adds. The last two do the same for the module form `ModuleEntryCountedRefinesWith.staticInitialRuns`
at the module claim of `callThenInc`.
-/

namespace CertiLean.Tactic.CountedStaticInitialTests

open CertiLean.Tactic.CountedTests

/-- The `refines` claim of `runExcept` (headroom 0) holds from the initial memory with the
statics of the empty table. -/
example :
    EndToEnd.EntryCountedStaticInitialRuns runExcept.certified.program runExcept.certified.function
      runExcept.certified.declaration runExcept.certified.code [] [] [] :=
  EndToEnd.EntryCountedRefines.staticInitialRuns
    (EndToEnd.Closing.Input.emptyInitialWorld runExcept.certified.input) runExcept.certified.refines

/-- At the empty table the claim from the initial memory with the statics is `refines_initial`
of `runExcept`, the claim from the empty source heap. -/
example :
    EndToEnd.EntryCountedStaticInitialRuns runExcept.certified.program runExcept.certified.function
      runExcept.certified.declaration runExcept.certified.code [] [] [] :=
  EndToEnd.entryCountedStaticInitialRuns_nil.mpr runExcept.certified.refines_initial

/-- The module claim of `callThenInc` (with its callee `sideScalar`) holds from the initial memory
with the statics of the empty table. -/
example :
    EndToEnd.ModuleEntryCountedStaticInitialRunsWith callThenInc.certified.program
      (EndToEnd.dispatcher callThenInc.certified.program) EndToEnd.dispatcherIds
      (GlobalInfo.ofDecls
        ([callThenInc.certified.input,
            callThenInc.certified.callee.CertiLean.Tactic.CountedTests.sideScalar.input].map
          EndToEnd.Closing.Input.declaration))
      ([callThenInc.certified.input,
          callThenInc.certified.callee.CertiLean.Tactic.CountedTests.sideScalar.input].map
        EndToEnd.Closing.Input.declaration)
      callThenInc.certified.function callThenInc.certified.declaration callThenInc.certified.code
      [] [] [] :=
  EndToEnd.ModuleEntryCountedRefinesWith.staticInitialRuns
    (EndToEnd.Closing.Input.emptyInitialWorld callThenInc.certified.input)
    callThenInc.certified.refines

/-- At the empty table the module claim from the initial memory with the statics is
`refines_initial` of `callThenInc`. -/
example :
    EndToEnd.ModuleEntryCountedStaticInitialRunsWith callThenInc.certified.program
      (EndToEnd.dispatcher callThenInc.certified.program) EndToEnd.dispatcherIds
      (GlobalInfo.ofDecls
        ([callThenInc.certified.input,
            callThenInc.certified.callee.CertiLean.Tactic.CountedTests.sideScalar.input].map
          EndToEnd.Closing.Input.declaration))
      ([callThenInc.certified.input,
          callThenInc.certified.callee.CertiLean.Tactic.CountedTests.sideScalar.input].map
        EndToEnd.Closing.Input.declaration)
      callThenInc.certified.function callThenInc.certified.declaration callThenInc.certified.code
      [] [] [] :=
  EndToEnd.moduleEntryCountedStaticInitialRunsWith_nil.mpr callThenInc.certified.refines_initial

end CertiLean.Tactic.CountedStaticInitialTests
