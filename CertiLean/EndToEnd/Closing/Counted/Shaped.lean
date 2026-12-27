/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Shaped
public import CertiLean.Simulation.Concrete.SelfTail.Counted

/-!
# The closing theorem for a call-free body with object `cases` and increments

For an input evaluated with the inline-closure header (`input.inlineClosure = true`), over the
checked program `input.headerProgram inline` and the runtime `input.headerRuntime inline` of the
shaped route (`Closing/Shaped.lean`), the profile `BodyProfile.header`, which has the counts, and
the object-tag layer `ObjectTagLayer.header` are concrete, so one kernel evaluation of
`BodyModule.validateCountedShaped` with the empty call table certifies the body
(`BodyModule.validateCountedShaped_sound`), whose arms may have nonpersistent increments, and
`CountedShapedReady.countedShapedCallRefines` closes it in the model of the closed calls of the
declaration:

* `Input.countedShapedCallRefines_of_validateCountedShaped`: for every generated callee with the
  base context, declaration, body and lowering of the input. `certilean` applies it at the
  generated callee of an input of the callee route or of the line route, whose four equations
  hold by `rfl`.

The claim is `CountedShapedCallRefines` (compiler IR → C refinement) of the input's Clight function, from typed
arguments with the parameter shapes of the shape context, from every caller memory with
`CountsReady 0`.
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
open CertiLean.Simulation.Concrete.Heap (ShapeContext ShapeSignature checkModule checkModule_sound)

namespace Closing

namespace Input

/--
**The closing theorem of a call-free body with object `cases` and increments (compiler IR → C refinement).**
For an input evaluated with the inline-closure header (`inline`), every generated callee over
`input.headerProgram inline` and `input.headerRuntime inline` with the base context, declaration,
body and lowering of the input, every shape context `shapes` and every witness `witness` that
passes `BodyModule.validateCountedShaped` for the profile `BodyProfile.header` at the arities of
`[input.declaration]`, the empty call table, the object-tag layer `ObjectTagLayer.header` and the
module `[input.declaration]` (`checked`), the Clight function of the input refines its body in the
model of the closed calls of the declaration over the top-half primitives from every caller
memory with `CountsReady 0` (`CountedShapedCallRefines`).
-/
theorem countedShapedCallRefines_of_validateCountedShaped (input : Input)
    (inline : input.inlineClosure = true) {shapes : ShapeContext}
    (callee : GeneratedCallee (input.headerProgram inline) (input.headerRuntime inline))
    (baseContext_eq : callee.baseContext = input.resolved.context input.runtime)
    (declaration_eq : callee.declaration = input.declaration)
    (code_eq : callee.code = input.code)
    (lowered_eq : callee.lowered = input.lowered) {witness : ShapedWitness}
    (checked :
      BodyModule.validateCountedShaped
          (BodyProfile.header input.programCertificate [] (input.inlineHeader_build_eq inline)
            (GlobalInfo.ofDecls [input.declaration]))
          ({} : BodyModule (input.headerProgram inline) (fun _ => none))
          (some (ObjectTagLayer.header input.programCertificate []
            (input.inlineHeader_build_eq inline) (DataRuntimeIncludes.dataRuntime _ _ _).isScalar))
          shapes [input.declaration] callee witness input.code = true) :
    CountedShapedCallRefines (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection Source.Model.prims shapes
      input.function input.declaration input.code := by
  rw [← declaration_eq, ← code_eq] at checked ⊢
  rw [show input.function = callee.lowered.function by rw [lowered_eq]; rfl]
  exact CountedShapedReady.countedShapedCallRefines callee rfl baseContext_eq
    (BodyModule.validateCountedShaped_sound (certified := input.programCertificate) witness
      callee.code checked)
    (Source.Model.prims_keepsCounted.withPartialApply _)

/--
**The closing theorem of a counted body with object `cases`, increments and self tail calls
(compiler IR → C refinement).** As `countedShapedCallRefines_of_validateCountedShaped`, for a self tail
recursive callee `f` whose witness passes `BodyModule.validateCountedShapedWith true` with the leaf
check `setsGuarded true [] []` at the parameter shapes of the declaration under `signature`, in a
module that passes `checkModule` and claims no result shape for the modeled externs
(`primResults`): `SelfTailCallee.countedShapedCallRefines`.
-/
theorem countedShapedCallRefines_of_validateCountedShapedTails (input : Input)
    (inline : input.inlineClosure = true) {signature : ShapeSignature}
    (f : SelfTailCallee (input.headerProgram inline) (input.headerRuntime inline))
    (baseContext_eq : f.callee.baseContext = input.resolved.context input.runtime)
    (declaration_eq : f.callee.declaration = input.declaration)
    (code_eq : f.callee.code = input.code)
    (lowered_eq : f.callee.lowered = input.lowered)
    (moduleChecked : checkModule [input.declaration] signature = true)
    (primResults : ∀ name ∈ Source.primNames, signature.result name = none)
    {witness : ShapedWitness}
    (checked :
      BodyModule.validateCountedShapedWith true
          (fun c => CertiLean.Runtime.setsGuarded true [] [] c)
          (BodyProfile.header input.programCertificate [] (input.inlineHeader_build_eq inline)
            (GlobalInfo.ofDecls [input.declaration]))
          ({} : BodyModule (input.headerProgram inline) (fun _ => none))
          (some (ObjectTagLayer.header input.programCertificate []
            (input.inlineHeader_build_eq inline) (DataRuntimeIncludes.dataRuntime _ _ _).isScalar))
          (signature.locals input.declaration.name) [input.declaration] f.callee witness
          input.code = true) :
    CountedShapedCallRefines (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection Source.Model.prims
      (signature.locals input.declaration.name) input.function input.declaration input.code := by
  rw [← declaration_eq] at moduleChecked
  rw [← declaration_eq, ← code_eq] at checked ⊢
  rw [show input.function = f.callee.lowered.function by rw [lowered_eq]; rfl]
  exact SelfTailCallee.countedShapedCallRefines f rfl baseContext_eq
    (fun _ _ _ _ evaluation => evaluation)
    ⟨fun _ _ _ _ _ evaluation => evaluation, fun _ _ _ _ _ evaluation => evaluation⟩
    (CertiLean.Simulation.Concrete.Heap.CallsShaped.prim primResults)
    (fun _ _ _ _ primitive => f.notPrimitive (Source.Model.Prim.mem_primNames primitive))
    (checkModule_sound moduleChecked)
    (BodyModule.validateCountedShapedWith_sound (certified := input.programCertificate) witness
      f.callee.code checked)
    (Source.Model.prims_keepsCounted.withPartialApply _) fun _ guarded => guarded

end Input

end Closing

end CertiLean.EndToEnd
