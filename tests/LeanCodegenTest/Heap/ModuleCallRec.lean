/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Heap.ModuleCallRec
import LeanCodegenTest.Heap.Run

/-!
# A counted module

`firstExportSignature` is the signature of `firstExport` (cost 1, floor `entryFloor`), and
`firstExport_countedModule` the module `[internalDeclaration]` with it at every name, over the
primitives without primitive calls: its body is call-free, so its `CountedCallRunReady` is the
embedding of `firstExport_countedRunReady`.
-/

namespace LeanCodegenTest.Heap.ModuleCallRec

open Lean Lean.Compiler.LCNF
open LeanCodegen LeanCodegen.CompCert.V318 LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EndToEnd.FirstExport
open LeanCodegenTest.Heap.Run

/-- The signature of `firstExport`: cost 1 at the floor `entryFloor`. -/
noncomputable def firstExportSignature :
    CountedSignature programCertificate checked (LeanCodegen.EndToEnd.dispatcher checked) where
  callee := firstExportCallee (LeanCodegen.EndToEnd.dispatcher checked)
  baseContext_eq := rfl
  cost := 1
  floor := entryFloor

/-- The release bound of `firstExport` is 1: its floor is 2 at `p` and 0 elsewhere. -/
theorem firstExportSignature_releases : firstExportSignature.releases = 1 := by
  change List.foldr max 0 [entryFloor (uniqFVarId 1)] - 1 = 1
  rw [entryFloor_pId]
  rfl

/-- The module `[internalDeclaration]` over the primitives without primitive calls has the
signature of `firstExport` at every name. -/
theorem firstExport_countedModule (primitives : LeanCodegen.Runtime.Primitives) :
    CountedModule Program.GeneratedMainInlineHeader.identifiers.projection
      (noCalls primitives).withConcreteReferenceEffects [internalDeclaration]
      (fun _ => some firstExportSignature) where
  input_eq := checked_input
  declaration_eq := by
    intro _ _ signature_eq d member _
    cases signature_eq
    exact List.mem_singleton.mp member
  primitive := fun _ _ _ _ _ call => (call : False).elim
  ready := by
    intro _ _ signature_eq headroom
    cases signature_eq
    exact .ofCountedRunReady
      (firstExport_countedRunReady
        (LeanCodegen.EndToEnd.dataRuntimeIncludes_dispatcher checked).refCount
        (noCalls primitives) headroom)

end LeanCodegenTest.Heap.ModuleCallRec
