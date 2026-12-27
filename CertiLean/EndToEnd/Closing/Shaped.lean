/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Line
public import CertiLean.Simulation.Concrete.Body.ShapedClosed
public import CertiLean.Simulation.Concrete.Body.ShapedValidate

/-!
# The closing theorem for a call-free body with object `cases`, from the shaped validator

An input evaluated with the inline-closure header (`input.inlineClosure = true`) has the
`lean_obj_tag` slice of that header in its program. Over the checked program
`input.headerProgram inline` (its C file checked against that header, which is `input.program`,
`program_eq_headerProgram`) and the data runtime layers over `EndToEnd.dispatcherBase` at the
generated-main projection identifiers (`input.headerRuntime inline`), the profile
`BodyProfile.header` and the object-tag layer `ObjectTagLayer.header` are concrete, so one kernel
evaluation of `BodyModule.validateShaped` with the empty call table certifies the body
(`BodyModule.validateShaped_sound`), and `ShapedBodyReady.shapedCallRefines` closes it in the
model of the closed calls of the declaration:

* `Input.shapedCallRefines_of_validateShaped`: for every generated callee with the base context,
  declaration, body and lowering of the input. `certilean` applies it at the generated
  callee of an input of the callee route (`CalleeReady.callee`) or of the line route
  (`LineCalleeReady.callee`), whose four equations hold by `rfl`.

The claim is `ShapedCallRefines` (compiler IR → C refinement) of the input's Clight function, from typed
arguments with the parameter shapes of the shape context.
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

/-- The checked program of the C file of an input evaluated with the inline-closure header
(`inline`), checked against that header (`Program.Certificate.lp64_headerCheckedProgram`). -/
noncomputable abbrev headerProgram (input : Input) (inline : input.inlineClosure = true) :
    CheckedProgram :=
  input.programCertificate.lp64_headerCheckedProgram [] (input.inlineHeader_build_eq inline)

/-- The data runtime layers over `EndToEnd.dispatcherBase` at the generated-main projection
identifiers, over `input.headerProgram inline`: the runtime of `BodyProfile.header`. -/
noncomputable abbrev headerRuntime (input : Input) (inline : input.inlineClosure = true) :
    Concrete.Runtime.Interface :=
  DataRuntime EndToEnd.dispatcherBase (input.headerProgram inline)
    Program.GeneratedMainInlineHeader.identifiers.projection

/-- The checked program of an input evaluated with the inline-closure header is its C file
checked against that header: both check the program of the input's certificate. -/
theorem program_eq_headerProgram (input : Input) (inline : input.inlineClosure = true) :
    input.program = input.headerProgram inline :=
  CheckedProgram.eq_of_input rfl

/--
**The closing theorem of a call-free body with object `cases` (compiler IR → C refinement).** For an input
evaluated with the inline-closure header (`inline`), every generated callee over
`input.headerProgram inline` and `input.headerRuntime inline` with the base context, declaration,
body and lowering of the input, every shape context `shapes` and every witness `witness` that
passes `BodyModule.validateShaped` for the profile `BodyProfile.header` at the arities of
`[input.declaration]`, the empty call table, the object-tag layer `ObjectTagLayer.header`, the
module `[input.declaration]` and no shaped calls (`checked`), the Clight function of the input
refines its body in the model of the closed calls of the declaration over the top-half
primitives (`ShapedCallRefines`).
-/
theorem shapedCallRefines_of_validateShaped (input : Input) (inline : input.inlineClosure = true)
    {shapes : ShapeContext}
    (callee : GeneratedCallee (input.headerProgram inline) (input.headerRuntime inline))
    (baseContext_eq : callee.baseContext = input.resolved.context input.runtime)
    (declaration_eq : callee.declaration = input.declaration)
    (code_eq : callee.code = input.code)
    (lowered_eq : callee.lowered = input.lowered) {witness : ShapedWitness}
    (checked :
      BodyModule.validateShaped
          (BodyProfile.header input.programCertificate [] (input.inlineHeader_build_eq inline)
            (GlobalInfo.ofDecls [input.declaration]))
          ({} : BodyModule (input.headerProgram inline) (fun _ => none))
          (some (ObjectTagLayer.header input.programCertificate []
            (input.inlineHeader_build_eq inline) (DataRuntimeIncludes.dataRuntime _ _ _).isScalar))
          shapes [input.declaration] none callee witness input.code = true) :
    ShapedCallRefines (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection Source.Model.prims shapes
      input.function input.declaration input.code := by
  have ready := BodyModule.validateShaped_sound (certified := input.programCertificate)
    witness input.code checked
  rw [← declaration_eq, ← code_eq] at ready
  have claim := ShapedBodyReady.shapedCallRefines callee rfl baseContext_eq ready
  rw [declaration_eq, code_eq, lowered_eq] at claim
  exact claim

end Input

end Closing

end CertiLean.EndToEnd
