/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Heap.CalleesModule
import LeanCodegen.Simulation.Concrete.Heap.ModuleRun
import LeanCodegenTest.Heap.Run

/-!
# Counted call runs of a module

The closed calls of the module `[internalDeclaration]`, whose counted callee is `firstExport`
(`LeanCodegenTest.Heap.Run`), over the primitives without primitive calls:

* `firstExport_countedCallRuns`: they are `CountedCallRuns` of the signature of `firstExport`
  (`CountedModule.countedCallRuns` via `CountedCallees.countedModule`).
* `firstExport_callRun`: the body of `firstExport`, as a `CountedCallRunReady` body over these
  calls, gives the counted call of its generated function on the pair from `callerState` from
  headroom 15 to 14 (`lower_countedCallClightCallRun`).
-/

namespace LeanCodegenTest.Heap.CallRun

open Lean Lean.Compiler.LCNF
open LeanCodegen LeanCodegen.CompCert.V318 LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EndToEnd.FirstExport
open LeanCodegenTest.Heap.Run

/-- The primitives without primitive calls, with the concrete reference effects, whose calls are
the closed calls of the module `[internalDeclaration]`. -/
abbrev closedPrimitives (primitives : LeanCodegen.Runtime.Primitives) :
    LeanCodegen.Runtime.Primitives :=
  { (noCalls primitives).withConcreteReferenceEffects with
    call :=
      Source.closedCall
        (rt := LeanCodegen.Runtime.model (noCalls primitives).withConcreteReferenceEffects)
        [internalDeclaration] (noCalls primitives).withConcreteReferenceEffects.call
        LeanCodegen.Source.Model.enter LeanCodegen.Source.Model.leave }

/-- The signature of `firstExport` at every name. -/
noncomputable def firstExportSignatures (primitives : LeanCodegen.Runtime.Primitives) :
    Name → Option (CountedSignature programCertificate checked (LeanCodegen.EndToEnd.dispatcher checked)) :=
  fun _ => (some (firstExportCounted (noCalls primitives))).map CountedCallee.toSignature

/-- The closed calls of the module are counted call runs of the signature of `firstExport`. -/
theorem firstExport_countedCallRuns (primitives : LeanCodegen.Runtime.Primitives) :
    CountedCallRuns checked (LeanCodegen.EndToEnd.dispatcher checked)
      Program.GeneratedMainInlineHeader.identifiers.projection (closedPrimitives primitives)
      (firstExportSignatures primitives) :=
  (firstExport_countedCallees primitives).countedModule.countedCallRuns

/--
**A counted call over counted call runs (claim level 1).** Over the closed calls of the module,
the body of `firstExport` is a `CountedCallRunReady` body of its generated function, and the run
`callerExecution` from `calleeEntry` gives the counted call of the generated function on the pair
from `callerState` to the caller's locals with the heap of `releasedState`, from headroom 15 to 14.
-/
theorem firstExport_callRun (primitives : LeanCodegen.Runtime.Primitives) :
    CountedClightCallRun checked (LeanCodegen.EndToEnd.dispatcher checked)
      Program.GeneratedMainInlineHeader.identifiers.projection
      (firstExportCallee (LeanCodegen.EndToEnd.dispatcher checked)).lowered.function
      (GeneratedValueType ·
        (firstExportCallee (LeanCodegen.EndToEnd.dispatcher checked)).declaration.type)
      15 14 [.heap 1] callerState (LeanCodegen.Source.Model.leave callerState releasedState)
      (.heap 0) := by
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
  exact
    lower_countedCallClightCallRun (entryState := calleeEntry) checked_input
      (firstExportCallee (LeanCodegen.EndToEnd.dispatcher checked)) rfl
      (firstExport_countedCallRuns primitives)
      ((CountedCallRunReady.ofCountedRunReady
          (firstExport_countedRunReady
            (LeanCodegen.EndToEnd.dataRuntimeIncludes_dispatcher checked).refCount
            (noCalls primitives) 14)).withCall
        (closedPrimitives primitives).call)
      typed meets rfl
      (Source.exec_mono (fun _ _ _ _ _ call => (call : False).elim)
        (callerExecution (noCalls primitives)))

end LeanCodegenTest.Heap.CallRun
