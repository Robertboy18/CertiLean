/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Counted.Shaped
public import CertiLean.EndToEnd.Closing.Scalar.Shaped
public import CertiLean.Simulation.Concrete.Body.Counted.ScalarShapedCall

/-!
# The closing theorem for a call-free counted body with object `cases` and scalar field reads

For an input evaluated with the inline-closure header (`input.inlineClosure = true`), over the
checked program `input.headerProgram inline` and the runtime `input.headerRuntime inline` of the
shaped route (`Closing/Shaped.lean`), the profile `BodyProfile.header`, the object-tag layer
`ObjectTagLayer.header` and the scalar getters of the header (`GetterMembers.ofProgram`) are
concrete, so one kernel evaluation of `BodyModule.validateCountedScalarShaped` with the empty call
table certifies the body (`BodyModule.validateCountedScalarShaped_sound`): object `cases` whose
arms read scalar or `size_t` fields (`sproj`, `uproj`) before a counted body with increments.
`CountedScalarShapedReady.countedScalarShapedCallRefines` closes it in the model of the closed
calls of the declaration:

* `Input.countedScalarShapedChecked`: that check for the input's body.
* `Input.countedScalarShapedCallRefines_of_validateCountedScalarShaped`: for every generated
  callee with the base context, declaration, body and lowering of the input.

The claim is `CountedScalarShapedCallRefines` (compiler IR → C refinement) of the input's Clight function, from
typed arguments with the parameter shapes of the shape context, from every caller memory with
`CountsReady 0` that relates the scalar and `size_t` areas of the constructor objects of the source
heap (`ScalarHeapReady`).
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap (ShapeContext)

namespace Closing

namespace Input

/--
`input.countedScalarShapedChecked inline shapes callee witness`: the witness `witness` passes
`BodyModule.validateCountedScalarShaped` for the body of the input at the generated callee
`callee`, the profile `BodyProfile.header` at the arities of `[input.declaration]`, the empty call
table, the object-tag layer `ObjectTagLayer.header`, the scalar getters of the header
(`GetterMembers.ofProgram`), the shape context `shapes` and the module `[input.declaration]`.
-/
noncomputable def countedScalarShapedChecked (input : Input) (inline : input.inlineClosure = true)
    (shapes : ShapeContext)
    (callee : GeneratedCallee (input.headerProgram inline) (input.headerRuntime inline))
    (witness : ShapedWitness) : Bool :=
  BodyModule.validateCountedScalarShaped
    (BodyProfile.header input.programCertificate [] (input.inlineHeader_build_eq inline)
      (GlobalInfo.ofDecls [input.declaration]))
    ({} : BodyModule (input.headerProgram inline) (fun _ => none))
    (some (ObjectTagLayer.header input.programCertificate [] (input.inlineHeader_build_eq inline)
      (DataRuntimeIncludes.dataRuntime _ _ _).isScalar))
    (some ⟨GetterMembers.ofProgram input.programCertificate []
      (input.inlineHeader_build_eq inline)⟩)
    shapes [input.declaration] callee witness input.code

/--
**The closing theorem of a call-free counted body with object `cases` and scalar field reads
(compiler IR → C refinement).** For an input evaluated with the inline-closure header (`inline`), every
generated callee over `input.headerProgram inline` and `input.headerRuntime inline` with the base
context, declaration, body and lowering of the input, every shape context `shapes` and every
witness `witness` that passes `input.countedScalarShapedChecked` (`checked`), the Clight function of
the input refines its body in the model of the closed calls of the declaration over the top-half
primitives, from every caller memory with `CountsReady 0` and `ScalarHeapReady`
(`CountedScalarShapedCallRefines`).
-/
theorem countedScalarShapedCallRefines_of_validateCountedScalarShaped (input : Input)
    (inline : input.inlineClosure = true) {shapes : ShapeContext}
    (callee : GeneratedCallee (input.headerProgram inline) (input.headerRuntime inline))
    (baseContext_eq : callee.baseContext = input.resolved.context input.runtime)
    (declaration_eq : callee.declaration = input.declaration)
    (code_eq : callee.code = input.code)
    (lowered_eq : callee.lowered = input.lowered) {witness : ShapedWitness}
    (checked : input.countedScalarShapedChecked inline shapes callee witness = true) :
    CountedScalarShapedCallRefines (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection Source.Model.prims shapes
      input.function input.declaration input.code := by
  unfold countedScalarShapedChecked at checked
  rw [← declaration_eq, ← code_eq] at checked ⊢
  rw [show input.function = callee.lowered.function by rw [lowered_eq]; rfl]
  exact CountedScalarShapedReady.countedScalarShapedCallRefines callee rfl baseContext_eq
    (BodyModule.validateCountedScalarShaped_sound (certified := input.programCertificate) witness
      callee.code checked)
    (Source.Model.prims_keepsCounted.withPartialApply _)

end Input

end Closing

end CertiLean.EndToEnd
