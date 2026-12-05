/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Heap.CalleesModule
import LeanCodegenTest.Heap.Run

/-!
# A call-free counted callee as a counted module

`CountedCallees.countedModule` at the counted callees of `LeanCodegenTest.Heap.Run`: the module
`[internalDeclaration]` over the primitives without primitive calls, with `firstExport` (cost 1,
floor `entryFloor`) as its counted callee at every name, is a `CountedModule` at the signature of
`firstExport` at every name.
-/

namespace LeanCodegenTest.Heap.CalleesModule

open Lean Lean.Compiler.LCNF
open LeanCodegen LeanCodegen.CompCert.V318 LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EndToEnd.FirstExport
open LeanCodegenTest.Heap.Run

/-- The module `[internalDeclaration]` over the primitives without primitive calls is a counted
module at the signature of `firstExport` at every name. -/
theorem firstExport_countedModule (primitives : LeanCodegen.Runtime.Primitives) :
    CountedModule (certified := programCertificate) (program := checked)
      (runtime := LeanCodegen.EndToEnd.dispatcher checked)
      Program.GeneratedMainInlineHeader.identifiers.projection
      (noCalls primitives).withConcreteReferenceEffects [internalDeclaration]
      (fun _ => some (firstExportCounted (noCalls primitives)).toSignature) :=
  (firstExport_countedCallees primitives).countedModule

#print axioms firstExport_countedModule

end LeanCodegenTest.Heap.CalleesModule
