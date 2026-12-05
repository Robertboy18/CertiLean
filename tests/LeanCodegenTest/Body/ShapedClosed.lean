/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.Closing.Shaped
import LeanCodegen.EndToEnd.IsSome
import LeanCodegen.Tactic.Body.Callee
import LeanCodegen.Tactic.Body.Search

/-!
# The closing theorem of call-free bodies with object `cases`, on the recorded `isSome'`

`isSome'` (`EndToEnd.IsSome.Source`) cases on a borrowed `Option UInt32` and returns a `UInt32`
literal in each arm, the shape of `Option.decidableEqNone` (which returns a `Bool` literal);
`certify_codegen isSome'` records it with the inline-closure header. With the shape context
`isSomeShapes`, which claims the `Option` constructor shape for the parameter, and the witness
`isSomeWitness`, one kernel evaluation of `BodyModule.validateShaped` on the recorded body gives,
by `Closing.Input.shapedCallRefines_of_validateShaped`, the claim `ShapedCallRefines` of the
recorded Clight function (`recordedCallRefines`, claim level 1): every run of the recorded body
from typed arguments with the `Option` shape, in a heap below its allocation frontier, in the
model of the closed calls of the recorded declaration, is refined by the call of the function.
Without the shape claim the validator rejects the same witness on the same body.
-/

open Lean Lean.Compiler.LCNF
open LeanCodegen LeanCodegen.CompCert.V318 LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.Simulation.Concrete.Heap (ShapeContext ObjectShape ConstructorLayout)
open LeanCodegen.EndToEnd.IsSome

namespace LeanCodegenTest.Body.ShapedClosed

/-- The shape context of `isSome'`: its parameter is a `none` or a `some` constructor value. -/
def isSomeShapes : ShapeContext := fun localId =>
  if localId == parameter.fvarId then
    some (.constructor [.ofInfo noneInfo, .ofInfo someInfo])
  else none

/-- The witness of the body of `isSome'`: an object `cases` whose arms are a literal `let` each,
followed by its `return`. -/
def isSomeWitness : ShapedWitness :=
  .objectTag [.body (.value .leaf), .body (.value .leaf)]

/-- The emitter context of `isSome'` types its parameter at its LCNF type. -/
theorem parameterType :
    isSome'.codegen.input.directContext.localType isSome'.codegen.input.parameter.fvarId =
      some isSome'.codegen.input.parameter.type := by
  kernel_rfl

/-- The program of the C file of `isSome'`, checked against the inline-closure header. -/
noncomputable abbrev program : CheckedProgram :=
  isSome'.codegen.input.headerProgram isSome'.codegen.ready.inlineClosure

/-- The data runtime layers over `EndToEnd.dispatcherBase` over `program`. -/
noncomputable abbrev runtime : Concrete.Runtime.Interface :=
  isSome'.codegen.input.headerRuntime isSome'.codegen.ready.inlineClosure

/-- **The recorded `isSome'` refines in the model of its closed calls (claim level 1).**
`Closing.Input.shapedCallRefines_of_validateShaped` at the recorded input, its inline-closure
header, the recorded callee of `Closing.Input.ObjectReady.generatedCallee`, the shape context
`isSomeShapes` and the witness `isSomeWitness`, whose check on the recorded body the kernel
evaluates. -/
theorem recordedCallRefines :
    ShapedCallRefines program runtime Program.GeneratedMainInlineHeader.identifiers.projection
      Source.Model.prims isSomeShapes isSome'.codegen.function isSome'.codegen.input.declaration
      isSome'.codegen.input.code := by
  obtain ⟨callee, base_eq, declaration_eq, body_eq, context_eq, lowered_eq⟩ :=
    isSome'.codegen.ready.generatedCallee parameterType program runtime
  refine isSome'.codegen.input.shapedCallRefines_of_validateShaped
    isSome'.codegen.ready.inlineClosure callee base_eq declaration_eq body_eq lowered_eq
    (witness := isSomeWitness) ?_
  have recorded : isSome'.codegen.input.code = code := code_eq
  rw [recorded]
  cases callee
  dsimp only at context_eq
  subst context_eq
  show _ = true
  validate_rfl

/-- Without the shape claim for the parameter, the validator rejects the witness on the recorded
body. -/
example
    {callee : GeneratedCallee program runtime}
    (context_eq : callee.directContext = isSome'.codegen.input.directContext) :
    BodyModule.validateShaped
        (BodyProfile.header isSome'.codegen.input.programCertificate []
          (EndToEnd.inlineHeader_eq isSome'.codegen.ready.inlineClosure)
          (GlobalInfo.ofDecls [isSome'.codegen.input.declaration]))
        ({} : BodyModule program (fun _ => none))
        (some (ObjectTagLayer.header isSome'.codegen.input.programCertificate []
          (EndToEnd.inlineHeader_eq isSome'.codegen.ready.inlineClosure)
          (DataRuntimeIncludes.dataRuntime _ _ _).isScalar))
        (fun _ => none) [isSome'.codegen.input.declaration] none callee isSomeWitness code =
      false := by
  cases callee
  dsimp only at context_eq
  subst context_eq
  show _ = false
  validate_rfl

end LeanCodegenTest.Body.ShapedClosed
