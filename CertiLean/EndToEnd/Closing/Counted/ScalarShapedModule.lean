/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Counted.ModuleMembers
public import CertiLean.EndToEnd.Closing.Counted.ScalarShaped
public import CertiLean.Simulation.Concrete.Body.Counted.ScalarShapedModule

/-!
# The module route for a counted body with object `cases` and scalar field reads

A body with object `cases`, object projections and scalar or `size_t` field reads before a counted
body (`BodyModule.validateCountedScalarShaped`) may call the members of its module, for example a
body whose arm reads a field and calls `bump` on it. When every member is a counted body with
object `cases` (`CountedShapedReady`), the members refine on shaped arguments as counted runs
(`countedBodiesRefineShaped_of_members`), the modeled externs do over a module linked with
header-table functions (`Input.countedPrimsBoth_moduleLinked`), and the call knot on shaped
arguments (`callsRefineShapedWith_closeCalls`) gives the counted calls that
`CountedScalarShapedReady.moduleCallRefines_of_calls` takes:

* `Input.countedScalarShapedModuleChecked`: the check of the input's body at a call table of the
  module, the profile `BodyProfile.header` at the arities of the module, the object-tag layer
  `ObjectTagLayer.header` and the scalar getters of the header.
* `Input.countedScalarShapedModuleCallRefines_of_members_linked`: the closing theorem: the Clight
  function of the input refines its body in the model of the closed calls of the members, from
  every caller memory with `CountsReady 0` and `ScalarHeapReady`
  (`CountedScalarShapedModuleCallRefines`, compiler IR → C refinement).

It holds for every program, module, signature and body of this form; the declaration of the input
need not be one of the members.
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
open CertiLean.Simulation.Concrete.Heap
  (ShapeContext ShapeSignature ObjectShape releaseShapeOk checkModule checkModule_sound)

namespace Closing

namespace Input

/--
`input.countedScalarShapedModuleChecked inline members module shapes callee witness`: the witness
`witness` passes `BodyModule.validateCountedScalarShaped` for the body of the input at the
generated callee `callee`, the profile `BodyProfile.header` at the arities of the module
`members.map Input.declaration`, the call table `module`, the object-tag layer
`ObjectTagLayer.header`, the scalar getters of the header (`GetterMembers.ofProgram`), the shape
context `shapes` and that module.
-/
noncomputable def countedScalarShapedModuleChecked (input : Input)
    (inline : input.inlineClosure = true) (members : List Input)
    {functions : Name → Option Clight.Function}
    (module : BodyModule (input.headerProgram inline) functions) (shapes : ShapeContext)
    (callee : GeneratedCallee (input.headerProgram inline) (input.headerRuntime inline))
    (witness : ShapedWitness) : Bool :=
  module.validateCountedScalarShaped
    (BodyProfile.header input.programCertificate [] (input.inlineHeader_build_eq inline)
      (GlobalInfo.ofDecls (members.map Input.declaration)))
    (some (ObjectTagLayer.header input.programCertificate [] (input.inlineHeader_build_eq inline)
      (DataRuntimeIncludes.dataRuntime _ _ _).isScalar))
    (some ⟨GetterMembers.ofProgram input.programCertificate []
      (input.inlineHeader_build_eq inline)⟩)
    shapes (members.map Input.declaration) callee witness input.code

/--
**The module route for a counted body with object `cases` and scalar field reads over members
that are counted bodies with object `cases`, linked with header-table functions (claim level
1).** With the members, links and signature of `countedShapedModuleCallRefines_of_members_linked`
(`links`, `linked`, `callees`, `notExtern`, `primResults`, `moduleChecked`): for every generated
callee with the base context, declaration, body and lowering of the input, whose body passes
the shape checker through releases (`releaseShapeOk`) at the shape context `shapes`
(`shapeChecked`) and
`input.countedScalarShapedModuleChecked` at a call table `module` of the members and the links
(`checked`), the Clight function of the input refines its body in the model of the closed calls
of the members from every caller memory with `CountsReady 0` and `ScalarHeapReady`
(`CountedScalarShapedModuleCallRefines`), by `CountedScalarShapedReady.moduleCallRefines_of_calls`
at the calls of the call knot on shaped arguments over the counted bodies of the members and the
counted modeled externs.
-/
theorem countedScalarShapedModuleCallRefines_of_members_linked (input : Input)
    (inline : input.inlineClosure = true) {members : List Input} {signature : ShapeSignature}
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (callees :
      ∀ member ∈ members,
        ∃ callee : GeneratedCallee (input.headerProgram inline) (input.headerRuntime inline),
          callee.declaration = member.declaration ∧
          callee.baseContext = input.resolved.context input.runtime ∧
          moduleLinkedFunctions members links member.declaration.name =
            some callee.lowered.function ∧
          CountedShapedReady input.programCertificate (input.headerProgram inline)
            (input.headerRuntime inline) Program.GeneratedMainInlineHeader.identifiers.projection
            (members.map Input.declaration)
            (Source.Model.prims.withPartialApply
              (GlobalInfo.ofDecls (members.map Input.declaration)))
            (moduleLinkedFunctions members links) callee
            (signature.locals member.declaration.name) callee.code)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (primResults : ∀ name ∈ Source.primNames, signature.result name = none)
    (moduleChecked : checkModule (members.map Input.declaration) signature = true)
    {shapes : ShapeContext}
    (module : BodyModule (input.headerProgram inline) (moduleLinkedFunctions members links))
    (callee : GeneratedCallee (input.headerProgram inline) (input.headerRuntime inline))
    (baseContext_eq : callee.baseContext = input.resolved.context input.runtime)
    (declaration_eq : callee.declaration = input.declaration)
    (code_eq : callee.code = input.code)
    (lowered_eq : callee.lowered = input.lowered)
    {resultShape : Option ObjectShape}
    (shapeChecked :
      releaseShapeOk (members.map Input.declaration) signature shapes resultShape input.code = true)
    {witness : ShapedWitness}
    (checked : input.countedScalarShapedModuleChecked inline members module shapes callee witness =
      true) :
    CountedScalarShapedModuleCallRefines (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection Source.Model.prims shapes
      (members.map Input.declaration) input.function input.declaration input.code := by
  unfold countedScalarShapedModuleChecked at checked
  rw [← code_eq] at checked shapeChecked
  have both :=
    callsRefineShapedWith_closeCalls (primitives := Source.Model.prims)
      (P := members.map Input.declaration) (signature := signature)
      (fun _ _ _ _ _ _ _ _ weaken ran =>
        ⟨CountedClightCallRun.mono weaken (Nat.le_refl 0) (Nat.le_refl 0) ran.1,
          ran.2.imp fun _ entry =>
            CountedClightCallRun.mono weaken (Nat.le_refl 0) (Nat.le_refl 0) entry⟩)
      (CallsRefineWith.shaped
        (countedPrimsBoth_moduleLinked input inline links linked notExtern _ _))
      (countedBodiesRefineShaped_of_members rfl (fun _ _ _ _ evaluation => evaluation)
        ⟨fun _ _ _ _ _ evaluation => evaluation, fun _ _ _ _ _ evaluation => evaluation⟩
        (CertiLean.Simulation.Concrete.Heap.CallsShaped.prim primResults)
        (checkModule_sound moduleChecked) (fun _ declarationMem => by
          obtain ⟨member, memberMem, rfl⟩ := List.mem_map.mp declarationMem
          exact callees member memberMem)
        (Source.Model.prims_keepsCounted.withPartialApply _))
  have claim := CountedScalarShapedReady.moduleCallRefines_of_calls callee rfl
    baseContext_eq (primitives := Source.Model.prims) (P := members.map Input.declaration)
    (keeps := Source.Model.prims_keepsCounted)
    (fun _ _ _ _ evaluation => evaluation)
    ⟨fun _ _ _ _ _ evaluation => evaluation, fun _ _ _ _ _ evaluation => evaluation⟩
    CertiLean.Source.Model.prims_decrementRefinement
    (CertiLean.Simulation.Concrete.Heap.CallsShaped.prim primResults)
    (checkModule_sound moduleChecked)
    (CallsRefineWith.imp
      (run' := fun _ function resultTyped arguments state finalState result =>
        CountedClightCallRun (input.headerProgram inline) (input.headerRuntime inline)
          Program.GeneratedMainInlineHeader.identifiers.projection function resultTyped 0 0
          arguments state finalState result)
      both fun _ _ _ _ _ _ _ ran => ran.1)
    (CallsRefineWith.imp
      (run' := fun name =>
        EntriesRun
          (fun function resultTyped arguments state finalState result =>
            CountedClightCallRun (input.headerProgram inline) (input.headerRuntime inline)
              Program.GeneratedMainInlineHeader.identifiers.projection function resultTyped 0 0
              arguments state finalState result)
          (members.map Input.declaration) name)
      both fun _ _ _ _ _ _ _ ran => ran.2)
    shapeChecked
    (BodyModule.validateCountedScalarShaped_sound (certified := input.programCertificate) witness
      callee.code checked)
  rw [declaration_eq, code_eq, lowered_eq] at claim
  exact claim

end Input

end Closing

end CertiLean.EndToEnd
