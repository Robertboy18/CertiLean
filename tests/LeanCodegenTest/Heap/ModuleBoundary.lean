/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Heap.ModuleBoundary
import LeanCodegenTest.Heap.ModuleRun

/-!
# The heap boundary through the closed calls of a counted module

The closed calls of the counted module `[internalDeclaration]` with the signature of
`firstExport` at every name (`firstExport_countedModule`), over the primitives without primitive
calls:

* `firstExport_moduleKeepsShapes`: they keep shapes (`CountedModule.callsKeepShapes`).
* `firstExport_moduleBoundary`: some world and memory carry the `HeapBoundary` of `callerState`
  at headroom 15, from which the closed call of `firstExport` on the pair from `callerState`
  (`module_call`) steps on Clight from every caller frame back to it, in a world extending the
  caller's, where the `HeapBoundary` holds at headroom 14 with the caller's state after the call
  and the result is related (`CountedModule.heapBoundary_of_closedCall`).
-/

namespace LeanCodegenTest.Heap.ModuleBoundary

open Lean Lean.Compiler.LCNF
open LeanCodegen LeanCodegen.CompCert.V318 LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Simulation
open LeanCodegen.Simulation.Concrete.Heap
open LeanCodegen.EndToEnd.FirstExport
open LeanCodegenTest.Heap.Run LeanCodegenTest.Heap.CallRun LeanCodegenTest.Heap.ModuleCallRec

/-- The closed calls of the counted module keep shapes. -/
theorem firstExport_moduleKeepsShapes (primitives : LeanCodegen.Runtime.Primitives) :
    CallsKeepShapes (closedPrimitives primitives) (fun _ => some firstExportSignature) :=
  (firstExport_countedModule primitives).callsKeepShapes

/-- **The heap boundary through a closed call of a counted module (claim level 1).** Some world
and memory carry the `HeapBoundary` of `callerState` at headroom 15, from which the closed call
of `firstExport` on the pair from `callerState` steps on Clight from every caller frame back to
it, in a world extending the caller's, where the `HeapBoundary` holds at headroom 14 with the
caller's locals and the heap of `releasedState`, and the result is related. -/
theorem firstExport_moduleBoundary (primitives : LeanCodegen.Runtime.Primitives) :
    ∃ (allocation : BlockAllocation) (memory : Memory.State),
      HeapBoundary Program.GeneratedMainInlineHeader.identifiers.projection
          (LocalBlock HeapImage.noLocals) (fun _ => none) 15 allocation callerState memory ∧
        ∀ (caller : Clight.Function)
          (callerLocals :
            ClightSemantics.LocalEnvironment
              (clightModel checked (LeanCodegen.EndToEnd.dispatcher checked)))
          (callerTemps :
            ClightSemantics.TempEnvironment
              (clightModel checked (LeanCodegen.EndToEnd.dispatcher checked)))
          (continuation :
            ClightSemantics.Continuation
              (clightModel checked (LeanCodegen.EndToEnd.dispatcher checked)))
          (temporary : Clight.Ident),
          ∃ resultValue finalMemory finalAllocation traces,
            ClightSemantics.Steps
                (clightModel checked (LeanCodegen.EndToEnd.dispatcher checked))
                (Clight1FunctionEntry checked (LeanCodegen.EndToEnd.dispatcher checked))
                (.calling (.internal lowered.function)
                  [.pointer (allocation.embedding 1) Offset.zero]
                  (.call (some temporary) caller callerLocals callerTemps continuation) memory)
                traces
                (.executing caller .skip continuation callerLocals
                  (callerTemps.set temporary resultValue) finalMemory) ∧
              allocation.Extends finalAllocation ∧
              HeapBoundary Program.GeneratedMainInlineHeader.identifiers.projection
                (LocalBlock HeapImage.noLocals) (fun _ => none) 14 finalAllocation
                (LeanCodegen.Source.Model.leave callerState releasedState) finalMemory ∧
              finalAllocation.ValueRelation (.heap 0) resultValue := by
  obtain ⟨allocation, memory, boundary⟩ :=
    caller_boundary Program.GeneratedMainInlineHeader.identifiers.projection
  refine ⟨allocation, memory, boundary,
    fun caller callerLocals callerTemps continuation temporary => ?_⟩
  have below : 1 < allocation.sourceNext := by
    rw [← boundary.relation.sourceNext_eq]
    decide
  have related :
      allocation.ArgumentsRelation [.heap 1] [.pointer (allocation.embedding 1) Offset.zero] :=
    .cons (EmbeddedValueRelation.heap_iff.mpr ⟨below, rfl⟩) .nil
  have casted :
      ArgumentsCasted checked (LeanCodegen.EndToEnd.dispatcher checked) memory
        ((firstExportCallee
            (LeanCodegen.EndToEnd.dispatcher checked)).lowered.function.parameters.map Prod.snd)
        [.pointer (allocation.embedding 1) Offset.zero] := by
    show ArgumentsCasted checked (LeanCodegen.EndToEnd.dispatcher checked) memory
      (lowered.function.parameters.map Prod.snd) _
    rw [lowered_parameters]
    exact
      .cons
        (Scalar.cast_canonical (Memory.scalarContext checked.composites) (memory := memory)
          (show Scalar.CanonicalFor LeanCodegen.EndToEnd.objectType
              (.pointer (allocation.embedding 1) Offset.zero) from trivial))
        .nil
  have typed :
      ParametersTyped
        (firstExportCallee (LeanCodegen.EndToEnd.dispatcher checked)).declaration.params.toList
        [.heap 1] :=
    .cons (.heap _ _ obj_emission) .nil
  have meets :
      ParametersAtLeast entryFloor callerState.heap
        (firstExportCallee (LeanCodegen.EndToEnd.dispatcher checked)).declaration.params.toList
        [.heap 1] := by
    refine And.intro ?_ trivial
    intro address _ argument
    cases argument
    exact ⟨sharedPair, 2, rfl, rfl,
      show entryFloor (uniqFVarId 1) ≤ 2 by rw [entryFloor_pId]; decide⟩
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, -, after, resultRelated,
      -⟩ :=
    (firstExport_countedModule primitives).heapBoundary_of_closedCall
      (signature := firstExportSignature) (headroom := 14)
      (caller := caller) (callerLocals := callerLocals) (callerTemps := callerTemps)
      (continuation := continuation) (temporary := temporary) rfl (module_call primitives).1
      typed meets boundary
      (fun _ held => by
        obtain ⟨_, _, lookup⟩ := held
        first | cases lookup | simp [HeapImage.noLocals] at lookup)
      related casted
  exact ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, after, resultRelated⟩

end LeanCodegenTest.Heap.ModuleBoundary
