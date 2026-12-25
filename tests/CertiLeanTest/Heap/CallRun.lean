/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Heap.CalleesModule
import CertiLean.Simulation.Concrete.Heap.Module.Run
import CertiLeanTest.Heap.Run

/-!
# Counted call runs of a module

The closed calls of the module `[internalDeclaration]`, whose counted callee is `firstExport`
(`CertiLeanTest.Heap.Run`), over the primitives without primitive calls:

* `firstExport_countedCallRuns`: they are `CountedCallRuns` of the signature of `firstExport`
  (`CountedModule.countedCallRuns` via `CountedCallees.countedModule`).
* `firstExport_callRun`: the body of `firstExport`, as a `CountedCallRunReady` body over these
  calls, gives the counted call of its generated function on the pair from `callerState` from
  headroom 15 to 14 (`lower_countedCallClightCallRun`).
-/

namespace CertiLeanTest.Heap.CallRun

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EndToEnd.FirstExport
open CertiLeanTest.Heap.Run

/-- The primitives without primitive calls, with the concrete reference effects, whose calls are
the closed calls of the module `[internalDeclaration]`. -/
abbrev closedPrimitives (primitives : CertiLean.Runtime.Primitives) :
    CertiLean.Runtime.Primitives :=
  { (noCalls primitives).withConcreteReferenceEffects with
    call :=
      Source.closedCall
        (rt := CertiLean.Runtime.model (noCalls primitives).withConcreteReferenceEffects)
        [internalDeclaration] (noCalls primitives).withConcreteReferenceEffects.call
        CertiLean.Source.Model.enter CertiLean.Source.Model.leave }

/-- The signature of `firstExport` at every name. -/
noncomputable def firstExportSignatures (primitives : CertiLean.Runtime.Primitives) :
    Name → Option (CountedSignature programCertificate checked (CertiLean.EndToEnd.dispatcher checked)) :=
  fun _ => (some (firstExportCounted (noCalls primitives))).map CountedCallee.toSignature

/-- The closed calls of the module are counted call runs of the signature of `firstExport`. -/
theorem firstExport_countedCallRuns (primitives : CertiLean.Runtime.Primitives) :
    CountedCallRuns checked (CertiLean.EndToEnd.dispatcher checked)
      Program.GeneratedMainInlineHeader.identifiers.projection (closedPrimitives primitives)
      (firstExportSignatures primitives) :=
  (firstExport_countedCallees primitives).countedModule.countedCallRuns

/--
**A counted call over counted call runs (compiler IR → C refinement).** Over the closed calls of the module,
the body of `firstExport` is a `CountedCallRunReady` body of its generated function, and the run
`callerExecution` from `calleeEntry` gives the counted call of the generated function on the pair
from `callerState` to the caller's locals with the heap of `releasedState`, from headroom 15 to 14.
-/
theorem firstExport_callRun (primitives : CertiLean.Runtime.Primitives) :
    CountedClightCallRun checked (CertiLean.EndToEnd.dispatcher checked)
      Program.GeneratedMainInlineHeader.identifiers.projection
      (firstExportCallee (CertiLean.EndToEnd.dispatcher checked)).lowered.function
      (GeneratedValueType ·
        (firstExportCallee (CertiLean.EndToEnd.dispatcher checked)).declaration.type)
      15 14 [.heap 1] callerState (CertiLean.Source.Model.leave callerState releasedState)
      (.heap 0) := by
  have typed :
      ParametersTyped
        (firstExportCallee (CertiLean.EndToEnd.dispatcher checked)).declaration.params.toList
        [.heap 1] :=
    .cons (.heap _ _ obj_emission) .nil
  have meets :
      ParametersAtLeast entryFloor callerState.heap
        (firstExportCallee (CertiLean.EndToEnd.dispatcher checked)).declaration.params.toList
        [.heap 1] := by
    refine And.intro ?_ trivial
    intro address _ argument
    cases argument
    exact ⟨sharedPair, 2, rfl, rfl,
      show entryFloor (uniqFVarId 1) ≤ 2 by rw [entryFloor_pId]; decide⟩
  exact
    lower_countedCallClightCallRun (entryState := calleeEntry) checked_input
      (firstExportCallee (CertiLean.EndToEnd.dispatcher checked)) rfl
      (firstExport_countedCallRuns primitives)
      ((CountedCallRunReady.ofCountedRunReady
          (firstExport_countedRunReady
            (CertiLean.EndToEnd.dataRuntimeIncludes_dispatcher checked).refCount
            (noCalls primitives) 14)).withCall
        (closedPrimitives primitives).call)
      typed meets rfl
      (Source.exec_mono (fun _ _ _ _ _ call => (call : False).elim)
        (callerExecution (noCalls primitives)))

end CertiLeanTest.Heap.CallRun
