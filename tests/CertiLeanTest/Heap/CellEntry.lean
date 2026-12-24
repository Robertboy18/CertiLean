/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Heap.Cell.Entry
import CertiLeanTest.Heap.CoveredRun
import CertiLeanTest.Heap.ResetCell

/-!
# The compact state beside a reuse cell, at one state

ONE EXAMPLE each of the compact facts and of two premises of
`CertiLean.CompCert.V318.Concrete.Runtime.CoveredCallRuns.runAround`, at the state
`twoCellReleased` of the reset-cell tests (the object `outerCell` at the reuse cell 0 has the
field `.heap 1`, which names a freed address, and the local `p` reads `.heap 0`):

* `twoCellReleased_compactEntry`: the state without the cell and its compact state are at
  `Entry` with no token (`ResetCellFact.eraseCell`, `Entry.compactCell`), although the field of
  the cell names a freed address.
* `twoCellReleased_frameFact`: the fast-arm fact with `p` owned is the fast-arm fact with no
  owned local and `.heap 0` in the frame (`ResetCellFact.toFrame`), the `holds` premise of
  `runAround` for every borrow flags and no argument.
* `emptyModule_closedCallRuns`: the closed calls of the module `[]` over the modeled externs, at
  every arities of the partial applications, are `CoveredCallRuns` at no signatures
  (`CoveredModule.coveredCallRuns`), the `runs` premise of `runAround`.
-/

open Lean
open CertiLean CertiLean.Runtime
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLeanTest.Heap.ResetCell (twoCellReleased twoCellReleased_resetCellFact
  twoCellReleased_read_p)

namespace CertiLeanTest.Heap.CellEntry

/-- The owned local `p` of `twoCellReleased` reads `.heap 0`. -/
theorem twoCellReleased_values :
    [uniqFVarId 1].filterMap twoCellReleased.read ++ [] = [CertiLean.Runtime.Value.heap 0] := by
  rw [List.filterMap_cons, twoCellReleased_read_p]
  rfl

/-- The state `twoCellReleased` without the reuse cell 0, and its compact state, are at `Entry`
with no token: the token `p` names the cell. -/
theorem twoCellReleased_compactEntry :
    Source.Ownership.Invariant.Entry [] ((twoCellReleased.eraseObject 0).compactCell 0)
      ((twoCellReleased.eraseObject 0).compactCell 0) := by
  obtain ⟨erased, children, -⟩ := twoCellReleased_resetCellFact.eraseCell
  have compact := erased.compactCell children (Heap.erase_self _ _) (show 0 < 2 by decide)
  rw [twoCellReleased_values] at compact
  simpa using compact

/-- The fast-arm fact at `twoCellReleased` with `.heap 0` in the frame and no owned local, after
the owned arguments of no argument, for every borrow flags. -/
theorem twoCellReleased_frameFact (flags : List Bool) :
    CompCert.V318.Concrete.Runtime.ResetCellFact
      (ownedArguments flags ([] : List CertiLean.Runtime.Value) ++
        [CertiLean.Runtime.Value.heap 0]) [] 0 [] twoCellReleased := by
  have none : ownedArguments flags ([] : List CertiLean.Runtime.Value) = [] := by
    simp [ownedArguments]
  rw [none, List.nil_append, ← twoCellReleased_values]
  exact twoCellReleased_resetCellFact.toFrame

/-- The closed calls of the module `[]` over the modeled externs are `CoveredCallRuns` at no
signatures, for every runtime interface and every arities of the partial applications. -/
theorem emptyModule_closedCallRuns (runtime : CompCert.V318.Concrete.Runtime.Interface)
    (globals : GlobalInfo) :
    CompCert.V318.Concrete.Runtime.CoveredCallRuns EndToEnd.FirstExport.checked runtime
      Program.GeneratedMainInlineHeader.identifiers.projection
      (Source.Model.prims.closeCallsAt globals [])
      (certified := EndToEnd.FirstExport.programCertificate) (fun _ => none) :=
  CertiLeanTest.Heap.CoveredRun.emptyModule_coveredCallRuns runtime
    (Source.Model.prims.withPartialApply globals)

end CertiLeanTest.Heap.CellEntry

#print axioms CertiLean.Runtime.State.compactCell_heapOwnedCount
#print axioms CertiLean.Source.Ownership.Invariant.Entry.compactCell
#print axioms CertiLean.CompCert.V318.Concrete.Runtime.ResetCellFact.eraseCell
#print axioms CertiLean.CompCert.V318.Concrete.Runtime.ResetCellFact.toFrame
#print axioms CertiLean.CompCert.V318.Concrete.Runtime.CoveredCallRuns.runImages
#print axioms CertiLean.CompCert.V318.Concrete.Runtime.CoveredCallRuns.runAround
#print axioms CertiLeanTest.Heap.CellEntry.twoCellReleased_values
#print axioms CertiLeanTest.Heap.CellEntry.twoCellReleased_compactEntry
#print axioms CertiLeanTest.Heap.CellEntry.twoCellReleased_frameFact
#print axioms CertiLeanTest.Heap.CellEntry.emptyModule_closedCallRuns
