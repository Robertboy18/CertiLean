/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Closing.Shaped
import CertiLeanExamples.IsSome
import CertiLean.Tactic.Body.Callee
import CertiLean.EndToEnd.Body.Search

/-!
# The closing theorem of call-free bodies with object `cases`, on the recorded `isSome'`

`isSome'` (`CertiLeanExamples.IsSome.Source`) cases on a borrowed `Option UInt32` and returns a `UInt32`
literal in each arm, the shape of `Option.decidableEqNone` (which returns a `Bool` literal);
`certilean isSome'` records it with the inline-closure header. With the shape context
`isSomeShapes`, which claims the `Option` constructor shape for the parameter, and the witness
`isSomeWitness`, one kernel evaluation of `BodyModule.validateShaped` on the recorded body gives,
by `Closing.Input.shapedCallRefines_of_validateShaped`, the claim `ShapedCallRefines` of the
recorded Clight function (`recordedCallRefines`, compiler IR → C refinement): every run of the recorded body
from typed arguments with the `Option` shape, in the
model of the closed calls of the recorded declaration, is refined by the call of the function.
Without the shape claim the validator rejects the same witness on the same body.
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Simulation.Concrete.Heap (ShapeContext ObjectShape ConstructorLayout)
open CertiLean.EndToEnd.IsSome

namespace CertiLeanTest.Body.ShapedClosed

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
    isSome'.certified.input.directContext.localType isSome'.certified.input.parameter.fvarId =
      some isSome'.certified.input.parameter.type := by
  kernel_rfl

/-- The program of the C file of `isSome'`, checked against the inline-closure header. -/
noncomputable abbrev program : CheckedProgram :=
  isSome'.certified.input.headerProgram isSome'.certified.ready.inlineClosure

/-- The data runtime layers over `EndToEnd.dispatcherBase` over `program`. -/
noncomputable abbrev runtime : Concrete.Runtime.Interface :=
  isSome'.certified.input.headerRuntime isSome'.certified.ready.inlineClosure

/-- **The recorded `isSome'` refines in the model of its closed calls (compiler IR → C refinement).**
`Closing.Input.shapedCallRefines_of_validateShaped` at the recorded input, its inline-closure
header, the recorded callee of `Closing.Input.ObjectReady.generatedCallee`, the shape context
`isSomeShapes` and the witness `isSomeWitness`, whose check on the recorded body the kernel
evaluates. -/
theorem recordedCallRefines :
    ShapedCallRefines program runtime Program.GeneratedMainInlineHeader.identifiers.projection
      Source.Model.prims isSomeShapes isSome'.certified.function isSome'.certified.input.declaration
      isSome'.certified.input.code := by
  obtain ⟨callee, base_eq, declaration_eq, body_eq, context_eq, lowered_eq⟩ :=
    isSome'.certified.ready.generatedCallee parameterType program runtime
  refine isSome'.certified.input.shapedCallRefines_of_validateShaped
    isSome'.certified.ready.inlineClosure callee base_eq declaration_eq body_eq lowered_eq
    (witness := isSomeWitness) ?_
  have recorded : isSome'.certified.input.code = code := code_eq
  rw [recorded]
  obtain ⟨callee, _⟩ := callee
  cases callee
  dsimp only at context_eq
  subst context_eq
  show _ = true
  validate_rfl

/-- Without the shape claim for the parameter, the validator rejects the witness on the recorded
body. -/
example
    {callee : GeneratedCallee program runtime}
    (context_eq : callee.directContext = isSome'.certified.input.directContext) :
    BodyModule.validateShaped
        (BodyProfile.header isSome'.certified.input.programCertificate []
          (EndToEnd.inlineHeader_eq isSome'.certified.ready.inlineClosure)
          (GlobalInfo.ofDecls [isSome'.certified.input.declaration]))
        ({} : BodyModule program (fun _ => none))
        (some (ObjectTagLayer.header isSome'.certified.input.programCertificate []
          (EndToEnd.inlineHeader_eq isSome'.certified.ready.inlineClosure)
          (DataRuntimeIncludes.dataRuntime _ _ _).isScalar))
        (fun _ => none) [isSome'.certified.input.declaration] none callee isSomeWitness code =
      false := by
  obtain ⟨callee, _⟩ := callee
  cases callee
  dsimp only at context_eq
  subst context_eq
  show _ = false
  validate_rfl

end CertiLeanTest.Body.ShapedClosed
