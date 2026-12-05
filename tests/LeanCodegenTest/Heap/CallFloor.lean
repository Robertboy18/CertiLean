/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Heap.CallFloor
import LeanCodegenTest.Heap.Run

/-!
# The counts after a counted call

`firstExport` (`LeanCodegenTest.Heap.Run`) is a counted callee of the module
`[internalDeclaration]` whose parameter floor is at most 2 (`entryFloor`), so its calls lower the
counts of the caller by at most 1 (`CountedCallees.countsAtLeast_of_closedCall` at `bound := 1`).

* `queryState`: `callerState` with a caller local `q` bound to the pair at address 1, whose count
  is 2; `queryState_countsAtLeast`: `q` at floor 2 (`queryFloor`); `queryState_countsFit`: its
  objects have room for 15 more references.
* `pair_after_call`: after every closed call of `firstExport` on the pair from `queryState`, the
  caller is at `CountsAtLeast (fun y => queryFloor y - 1)`, so `q` names a single-threaded object
  of count at least 1.
* `query_call`, `pair_after_query_call`: the closed call of the run `callerExecution` from
  `queryState`, after which the pair has count 1: the bound is reached.
-/

namespace LeanCodegenTest.Heap.CallFloor

open Lean Lean.Compiler.LCNF
open LeanCodegen LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EndToEnd.FirstExport
open LeanCodegenTest.Heap.Run

/-- The caller local `q`. -/
def queryId : FVarId := { name := .mkSimple "q" }

/-- The floor 2 on `q` and 0 elsewhere. -/
def queryFloor (fvarId : FVarId) : Nat :=
  if fvarId.name = queryId.name then 2 else 0

/-- `callerState` with `q` bound to the pair at address 1. -/
def queryState : LeanCodegen.Runtime.State :=
  callerState.write queryId (.heap 1)

/-- `q` names the pair, whose count is 2, so `queryState` is at `CountsAtLeast queryFloor`. -/
theorem queryState_countsAtLeast : CountsAtLeast queryFloor queryState := by
  refine CountsAtLeast.write (fun fvarId address _ read => ?_) fun address _ argument => ?_
  · have unbound : callerState.read fvarId = none := rfl
    rw [unbound] at read
    cases read
  · cases argument
    exact ⟨sharedPair, 2, rfl, rfl, by unfold queryFloor; split <;> omega⟩

/-- The objects of `queryState` have room for 15 more references: `callerState` carries a
`HeapBoundary` at headroom 15 (`caller_boundary`). -/
theorem queryState_countsFit : CountsFit 15 queryState := by
  obtain ⟨_, _, boundary⟩ :=
    caller_boundary
      LeanCodegen.CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers.projection
  exact (CountsFit.of_countsReady boundary.counts).write _ _

/--
**The counts after a counted call.** After every closed call of `firstExport` on the pair from
`queryState`, in the module `[internalDeclaration]` over the primitives without primitive calls,
the caller is at `CountsAtLeast (fun y => queryFloor y - 1)`: `q` names a single-threaded object
of count at least 1.
-/
theorem pair_after_call (primitives : LeanCodegen.Runtime.Primitives)
    {finalState : LeanCodegen.Runtime.State} {result : LeanCodegen.Runtime.Value}
    (call :
      Source.closedCall
        (rt := LeanCodegen.Runtime.model (noCalls primitives).withConcreteReferenceEffects)
        [internalDeclaration] (noCalls primitives).withConcreteReferenceEffects.call
        LeanCodegen.Source.Model.enter LeanCodegen.Source.Model.leave internalDeclaration.name
        [.heap 1] queryState finalState result) :
    CountsAtLeast (fun fvarId => queryFloor fvarId - 1) finalState := by
  refine (firstExport_countedCallees primitives).countsAtLeast_of_closedCall
    (counted := firstExportCounted (noCalls primitives)) (headroom := 0) rfl call
    (fun parameter _ => ?_) queryState_countsAtLeast ?_ ?_
  · show entryFloor parameter.fvarId ≤ 1 + 1
    unfold entryFloor
    split <;> omega
  · show ParametersAtLeast entryFloor queryState.heap
      [EndToEnd.parameter 1 (.num `p 1) EndToEnd.obj] [.heap 1]
    refine ⟨fun address _ argument => ?_, trivial⟩
    cases argument
    exact ⟨sharedPair, 2, rfl, rfl, by unfold entryFloor; split <;> omega⟩
  · show CountsFit (0 + 1) queryState
    exact queryState_countsFit.mono (by decide)

/-- The run `callerExecution` is a closed call of `firstExport` on the pair from `queryState`,
which returns to `queryState`'s locals with the heap of `releasedState`. -/
theorem query_call (primitives : LeanCodegen.Runtime.Primitives) :
    Source.closedCall
      (rt := LeanCodegen.Runtime.model (noCalls primitives).withConcreteReferenceEffects)
      [internalDeclaration] (noCalls primitives).withConcreteReferenceEffects.call
      LeanCodegen.Source.Model.enter LeanCodegen.Source.Model.leave internalDeclaration.name
      [.heap 1] queryState (LeanCodegen.Source.Model.leave queryState releasedState) (.heap 0) :=
  Source.closedCall_body (List.mem_singleton_self _) rfl rfl
    (Source.exec_mono (fun _ _ _ _ _ call => (call : False).elim)
      (callerExecution (noCalls primitives)))

/-- After the call `query_call`, `q` still reads the pair, whose count is 1 = `queryFloor q - 1`:
the bound of `pair_after_call` is reached. -/
theorem pair_after_query_call :
    (LeanCodegen.Source.Model.leave queryState releasedState).read queryId = some (.heap 1) ∧
      (LeanCodegen.Source.Model.leave queryState releasedState).heap 1 =
        some (sharedPair.withReferences (.singleThreaded 1)) ∧
      queryFloor queryId - 1 = 1 := by
  refine ⟨?_, ?_, by simp [queryFloor]⟩
  · simp [LeanCodegen.Source.Model.leave, queryState, LeanCodegen.Runtime.State.write,
      LeanCodegen.Runtime.State.read]
  · simp [LeanCodegen.Source.Model.leave, releasedState, LeanCodegen.Runtime.State.replaceObject,
      LeanCodegen.Runtime.Heap.insert]

end LeanCodegenTest.Heap.CallFloor
