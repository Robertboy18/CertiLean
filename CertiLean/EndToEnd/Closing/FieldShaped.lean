/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Shaped
public import CertiLean.Simulation.Concrete.Body.FieldShaped

/-!
# The closing theorem for object `cases` on fields of the parameters, from its validator

Over the checked program `input.headerProgram inline` and the runtime `input.headerRuntime inline`
of an input evaluated with the inline-closure header, one kernel evaluation of
`BodyModule.validateFieldShaped` at the profile `BodyProfile.header`, the empty call table and the
object-tag layer `ObjectTagLayer.header` certifies the body (`BodyModule.validateFieldShaped_sound`),
and `FieldShapedBodyReady.fieldShapedCallRefines` closes it in the model of the closed calls of
the declaration:

* `Input.fieldShapedCallRefines_of_validateFieldShaped`: for every generated callee with the base
  context, declaration, body and lowering of the input, every shape context and every claim
  context. `certilean` applies it at the generated callee of an input of the callee route
  or of the line route, whose four equations hold by `rfl`.

The claim is `FieldShapedCallRefines` (compiler IR → C refinement) of the input's Clight function, from typed
arguments with the parameter shapes of the shape context, whose fields meet the parameter claims
of the claim context.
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
open CertiLean.Simulation.Concrete.Heap (ShapeContext ClaimContext)

namespace Closing

namespace Input

/--
**The closing theorem of a call-free body with object `cases` on fields of the parameters (claim
compiler IR → C refinement).** For an input evaluated with the inline-closure header (`inline`), every generated
callee over `input.headerProgram inline` and `input.headerRuntime inline` with the base context,
declaration, body and lowering of the input, every shape context `shapes`, claim context `claims`
and witness `witness` that passes `BodyModule.validateFieldShaped` for the profile
`BodyProfile.header` at the arities of `[input.declaration]`, the empty call table, the object-tag
layer `ObjectTagLayer.header`, the module `[input.declaration]` and no shaped calls (`validated`),
the Clight function of the input refines its body in the model of the closed calls of the
declaration over the top-half primitives (`FieldShapedCallRefines`).
-/
theorem fieldShapedCallRefines_of_validateFieldShaped (input : Input)
    (inline : input.inlineClosure = true) {shapes : ShapeContext} {claims : ClaimContext}
    (callee : GeneratedCallee (input.headerProgram inline) (input.headerRuntime inline))
    (baseContext_eq : callee.baseContext = input.resolved.context input.runtime)
    (declaration_eq : callee.declaration = input.declaration) (code_eq : callee.code = input.code)
    (lowered_eq : callee.lowered = input.lowered) {witness : ShapedWitness}
    (validated :
      BodyModule.validateFieldShaped
          (BodyProfile.header input.programCertificate [] (input.inlineHeader_build_eq inline)
            (GlobalInfo.ofDecls [input.declaration]))
          ({} : BodyModule (input.headerProgram inline) (fun _ => none))
          (some (ObjectTagLayer.header input.programCertificate []
            (input.inlineHeader_build_eq inline) (DataRuntimeIncludes.dataRuntime _ _ _).isScalar))
          shapes claims [input.declaration] none callee witness input.code = true) :
    FieldShapedCallRefines (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection Source.Model.prims shapes claims
      input.function input.declaration input.code := by
  rw [← declaration_eq, ← code_eq] at validated ⊢
  rw [show input.function = callee.lowered.function by rw [lowered_eq]; rfl]
  exact FieldShapedBodyReady.fieldShapedCallRefines callee rfl baseContext_eq
    (BodyModule.validateFieldShaped_sound (certified := input.programCertificate) witness
      callee.code validated)

end Input

end Closing

end CertiLean.EndToEnd
