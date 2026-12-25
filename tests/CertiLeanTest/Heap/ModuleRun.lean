/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Heap.Module.Run
import CertiLeanTest.Heap.CallRun
import CertiLeanTest.Heap.ModuleCallRec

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

namespace CertiLeanTest.Heap.ModuleRun

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EndToEnd.FirstExport
open CertiLeanTest.Heap.Run CertiLeanTest.Heap.CallRun CertiLeanTest.Heap.ModuleCallRec

/-- The closed calls of the counted module are counted call runs of the signature of
`firstExport` (compiler IR → C refinement). -/
theorem firstExport_moduleCallRuns (primitives : CertiLean.Runtime.Primitives) :
    CountedCallRuns checked (CertiLean.EndToEnd.dispatcher checked)
      Program.GeneratedMainInlineHeader.identifiers.projection (closedPrimitives primitives)
      (fun _ => some firstExportSignature) :=
  (firstExport_countedModule primitives).countedCallRuns

/-- The pair argument has the parameter type of `firstExport` (a helper, no compilation claim). -/
theorem callerArguments_typed :
    ParametersTyped
      (firstExportCallee (CertiLean.EndToEnd.dispatcher checked)).declaration.params.toList
      [.heap 1] :=
  .cons (.heap _ _ obj_emission) .nil

/-- The pair argument in `callerState` meets the entry floor of `firstExport` (a helper, no claim
level). -/
theorem callerArguments_meets :
    ParametersAtLeast entryFloor callerState.heap
      (firstExportCallee (CertiLean.EndToEnd.dispatcher checked)).declaration.params.toList
      [.heap 1] := by
  refine And.intro ?_ trivial
  intro address _ argument
  cases argument
  exact ⟨sharedPair, 2, rfl, rfl, show entryFloor (uniqFVarId 1) ≤ 2 by rw [entryFloor_pId]; decide⟩

/-- **A counted call of a counted module (compiler IR → C refinement).** The closed call of `firstExport` on
the pair from `callerState` keeps the caller's reads and is the counted call of its generated
function to the caller's locals with the heap of `releasedState`, from headroom 15 to 14. -/
theorem firstExport_moduleCallRun (primitives : CertiLean.Runtime.Primitives) :
    (∀ fvarId,
        (CertiLean.Source.Model.leave callerState releasedState).read fvarId =
          callerState.read fvarId) ∧
      CountedClightCallRun checked (CertiLean.EndToEnd.dispatcher checked)
        Program.GeneratedMainInlineHeader.identifiers.projection
        (firstExportCallee (CertiLean.EndToEnd.dispatcher checked)).lowered.function
        (GeneratedValueType ·
          (firstExportCallee (CertiLean.EndToEnd.dispatcher checked)).declaration.type)
        15 14 [.heap 1] callerState (CertiLean.Source.Model.leave callerState releasedState)
        (.heap 0) :=
  let ⟨reads, run⟩ :=
    (firstExport_moduleCallRuns primitives).run (signature := firstExportSignature) rfl
      callerArguments_typed callerArguments_meets (module_call primitives).1
  ⟨reads, run 14⟩

/-- **A counted call of a counted module at the top level (compiler IR → C refinement).** The closed call of
`firstExport` on the pair from `callerState` keeps the caller's reads and is the counted top-level
call of its generated function, from `.calling` at the stop continuation to `.returning` at the
stop continuation with the heap of `releasedState`, from headroom 15 to 14
(`CountedModule.countedCallReturns`). -/
theorem firstExport_moduleCallReturn (primitives : CertiLean.Runtime.Primitives) :
    (∀ fvarId,
        (CertiLean.Source.Model.leave callerState releasedState).read fvarId =
          callerState.read fvarId) ∧
      CountedClightCallReturn checked (CertiLean.EndToEnd.dispatcher checked)
        Program.GeneratedMainInlineHeader.identifiers.projection
        (firstExportCallee (CertiLean.EndToEnd.dispatcher checked)).lowered.function
        (GeneratedValueType ·
          (firstExportCallee (CertiLean.EndToEnd.dispatcher checked)).declaration.type)
        15 14 [.heap 1] callerState (CertiLean.Source.Model.leave callerState releasedState)
        (.heap 0) :=
  let ⟨reads, returns⟩ :=
    (firstExport_countedModule primitives).countedCallReturns (signature := firstExportSignature)
      rfl callerArguments_typed callerArguments_meets (module_call primitives).1
  ⟨reads, returns 14⟩

end CertiLeanTest.Heap.ModuleRun
