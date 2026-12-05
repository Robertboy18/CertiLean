/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Heap.ModuleRun
import LeanCodegenTest.Heap.CallRun
import LeanCodegenTest.Heap.ModuleCallRec

/-!
# The counted call runs of a counted module

The closed calls of the counted module `[internalDeclaration]` with the signature of
`firstExport` at every name (`firstExport_countedModule`), over the primitives without primitive
calls:

* `firstExport_moduleCallRuns`: they are `CountedCallRuns` of the signature
  (`CountedModule.countedCallRuns`).
* `firstExport_moduleCallRun`: the closed call of `firstExport` on the pair from `callerState`
  (`module_call`) keeps the caller's reads and is the counted call of its generated function from
  headroom 15 to 14 (`callerArguments_typed`, `callerArguments_meets`).
* `firstExport_moduleCallReturn`: the same closed call is the counted top-level call of the
  generated function, from `.calling` to `.returning` at the stop continuation
  (`CountedModule.countedCallReturns`).
-/

namespace LeanCodegenTest.Heap.ModuleRun

open Lean Lean.Compiler.LCNF
open LeanCodegen LeanCodegen.CompCert.V318 LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EndToEnd.FirstExport
open LeanCodegenTest.Heap.Run LeanCodegenTest.Heap.CallRun LeanCodegenTest.Heap.ModuleCallRec

/-- The closed calls of the counted module are counted call runs of the signature of
`firstExport` (claim level 1). -/
theorem firstExport_moduleCallRuns (primitives : LeanCodegen.Runtime.Primitives) :
    CountedCallRuns checked (LeanCodegen.EndToEnd.dispatcher checked)
      Program.GeneratedMainInlineHeader.identifiers.projection (closedPrimitives primitives)
      (fun _ => some firstExportSignature) :=
  (firstExport_countedModule primitives).countedCallRuns

/-- The pair argument has the parameter type of `firstExport` (a helper, no claim level). -/
theorem callerArguments_typed :
    ParametersTyped
      (firstExportCallee (LeanCodegen.EndToEnd.dispatcher checked)).declaration.params.toList
      [.heap 1] :=
  .cons (.heap _ _ obj_emission) .nil

/-- The pair argument in `callerState` meets the entry floor of `firstExport` (a helper, no claim
level). -/
theorem callerArguments_meets :
    ParametersAtLeast entryFloor callerState.heap
      (firstExportCallee (LeanCodegen.EndToEnd.dispatcher checked)).declaration.params.toList
      [.heap 1] := by
  refine And.intro ?_ trivial
  intro address _ argument
  cases argument
  exact ⟨sharedPair, 2, rfl, rfl, show entryFloor (uniqFVarId 1) ≤ 2 by rw [entryFloor_pId]; decide⟩

/-- **A counted call of a counted module (claim level 1).** The closed call of `firstExport` on
the pair from `callerState` keeps the caller's reads and is the counted call of its generated
function to the caller's locals with the heap of `releasedState`, from headroom 15 to 14. -/
theorem firstExport_moduleCallRun (primitives : LeanCodegen.Runtime.Primitives) :
    (∀ fvarId,
        (LeanCodegen.Source.Model.leave callerState releasedState).read fvarId =
          callerState.read fvarId) ∧
      CountedClightCallRun checked (LeanCodegen.EndToEnd.dispatcher checked)
        Program.GeneratedMainInlineHeader.identifiers.projection
        (firstExportCallee (LeanCodegen.EndToEnd.dispatcher checked)).lowered.function
        (GeneratedValueType ·
          (firstExportCallee (LeanCodegen.EndToEnd.dispatcher checked)).declaration.type)
        15 14 [.heap 1] callerState (LeanCodegen.Source.Model.leave callerState releasedState)
        (.heap 0) :=
  let ⟨reads, run⟩ :=
    (firstExport_moduleCallRuns primitives).run (signature := firstExportSignature) rfl
      callerArguments_typed callerArguments_meets (module_call primitives).1
  ⟨reads, run 14⟩

/-- **A counted call of a counted module at the top level (claim level 1).** The closed call of
`firstExport` on the pair from `callerState` keeps the caller's reads and is the counted top-level
call of its generated function, from `.calling` at the stop continuation to `.returning` at the
stop continuation with the heap of `releasedState`, from headroom 15 to 14
(`CountedModule.countedCallReturns`). -/
theorem firstExport_moduleCallReturn (primitives : LeanCodegen.Runtime.Primitives) :
    (∀ fvarId,
        (LeanCodegen.Source.Model.leave callerState releasedState).read fvarId =
          callerState.read fvarId) ∧
      CountedClightCallReturn checked (LeanCodegen.EndToEnd.dispatcher checked)
        Program.GeneratedMainInlineHeader.identifiers.projection
        (firstExportCallee (LeanCodegen.EndToEnd.dispatcher checked)).lowered.function
        (GeneratedValueType ·
          (firstExportCallee (LeanCodegen.EndToEnd.dispatcher checked)).declaration.type)
        15 14 [.heap 1] callerState (LeanCodegen.Source.Model.leave callerState releasedState)
        (.heap 0) :=
  let ⟨reads, returns⟩ :=
    (firstExport_countedModule primitives).countedCallReturns (signature := firstExportSignature)
      rfl callerArguments_typed callerArguments_meets (module_call primitives).1
  ⟨reads, returns 14⟩

end LeanCodegenTest.Heap.ModuleRun
