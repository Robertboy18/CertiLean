/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Counted.ShapedMembers
public import CertiLean.Simulation.Concrete.Heap.Header.Calls

/-!
# Modules whose members are counted bodies with object `cases`

A module `P` every member of which is compiled to a generated callee whose body the counted shaped
validator certifies (`CountedShapedReady`: object `cases`, field projections and the counted bodies
of `CalleeBodyReadyWith`, among them the calls of the declarations of `P`) refines with the counts
as a whole: the calls of one member to another, and to itself, are the calls of the call knot on
shaped arguments.

* `countedBodiesRefineShaped_of_members`: when the bodies of `P` pass `codeShapeOk` under
  `signature`, with the concrete literal and boxing relations and shaped primitive calls, the bodies
  of `P` refine on shaped arguments as counted runs at headroom `0`, from all the arguments and from
  the arguments that the C functions take (`BodiesRefineShapedWith` at `BothRun` of
  `CountedClightCallRun`);
* `Closing.Input.countedPrimsBoth_moduleLinked`: the modeled externs refine as such counted runs
  over the members of a module linked with header-table functions;
* `Closing.Input.LineCalleeReady.exists_countedShapedCallee`: an input on the line route whose
  body `CountedShapedReady` certifies is such a member;
* `Closing.Input.countedShapedModuleCallRefines_of_members_linked`: the closing theorem of the
  module route for a counted body with object `cases` over such members: the Clight function of the
  input refines its body in the model of the closed calls of the members, from every caller memory
  with the counts (`CountedShapedModuleCallRefines`, compiler IR → C refinement). A member may call itself
  outside tail position: that call is a call of a member of the module, as its calls of the other
  members are.

It holds for every program, module and signature of this form.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified :
    Program.Certificate moduleName declarationNames output resolved runtimeBoundary
      LP64ClightContext.context runtimeHeader main}
  {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
  {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
  {signature : ShapeSignature}

/--
**The bodies of a module of counted bodies with object `cases` refine with the counts.** Let the
bodies of the module `P` pass `codeShapeOk` under `signature` (`module`), with the concrete literal
and boxing relations of `primitives` and shaped primitive calls (`primitiveCalls`), in the checked
program `program` assembled from `certified` (`checkedProgramInput`). When every declaration `d` of
`P` is the declaration of a generated callee emitted in the context of the function section
`resolved`, whose lowered function `functions` maps the name of `d` to, and whose body
`CountedShapedReady` certifies at the parameter shapes `signature.locals d.name` (`members`), the
bodies of `P` refine on shaped arguments as counted runs at headroom `0` both from all the
arguments and from the arguments that the C functions take (`BodiesRefineShapedWith` at `BothRun`
of `CountedClightCallRun`): for every call relation `R` contained in the closed calls of `P` whose
calls on shaped arguments are such runs, the run of a body under `R` is a run under the shaped
calls of `R` (`HeapInvariant.exec_shapedCalls`), whose counted simulation
(`CountedShapedReady.countedRecursive`, where the primitives keep counted objects counted:
`keeps`) gives the call from the arguments that the C function
takes (`CountedClightCallReturn.of_countedReturnRecursive`) and from all the arguments
(`CountedClightCallReturn.allArguments`).
-/
theorem countedBodiesRefineShaped_of_members
    (checkedProgramInput : program.input = certified.program)
    (literal : Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (boxing : Runtime.BoxingRefinement primitives)
    (primitiveCalls : CallsShaped P signature primitives.call)
    (module : ModuleShaped P signature)
    (members :
      ∀ d ∈ P, ∃ callee : GeneratedCallee program runtime, callee.declaration = d ∧
        callee.baseContext = resolved.context runtimeBoundary ∧
        functions d.name = some callee.lowered.function ∧
        CountedShapedReady certified program runtime projectionIds P primitives functions callee
          (signature.locals d.name) callee.code)
    (keeps : primitives.KeepsCounted) :
    BodiesRefineShapedWith
      (BothRun
        (fun function resultTyped arguments state finalState result =>
          CountedClightCallRun program runtime projectionIds function resultTyped 0 0 arguments
            state finalState result) P)
      P signature primitives functions := by
  intro R closedR both d member body value function mapped arguments state entryState result
    bodyState typed shaped below bound execution
  have refined :
      CountedCallsRefine program runtime projectionIds P functions 0
        (shapedCalls P signature R) :=
    CallsRefineWith.imp
      (run' := fun _ function resultTyped arguments state finalState result =>
        CountedClightCallRun program runtime projectionIds function resultTyped 0 0 arguments
          state finalState result)
      both fun _ _ _ _ _ _ _ ran => ran.1
  have entries :
      CountedCallsRefineEntries program runtime projectionIds P functions 0
        (shapedCalls P signature R) :=
    CallsRefineWith.imp
      (run' := fun name =>
        EntriesRun
          (fun function resultTyped arguments state finalState result =>
            CountedClightCallRun program runtime projectionIds function resultTyped 0 0
              arguments state finalState result) P name)
      both fun _ _ _ _ _ _ _ ran => ran.2
  have callsShaped : CallsShaped P signature R :=
    CallsShaped.mono closedR (closedCall_callsShaped literal boxing primitiveCalls module)
  have restricted :=
    HeapInvariant.exec_shapedCalls (primitives := { primitives with call := R })
      (result := signature.result d.name) literal ⟨boxing.box, boxing.unbox⟩ callsShaped execution
      (module d member body value) (HeapInvariant.bindParams_enter shaped below bound)
  obtain ⟨callee, rfl, baseContext_eq, functionLookup, ready⟩ := members d member
  cases Option.some.inj (functionLookup.symm.trans mapped)
  cases value.symm.trans callee.value
  have returned :=
    CountedClightCallReturn.of_countedReturnRecursive callee
      (primitives := { primitives with call := shapedCalls P signature R })
      (fact := HeapInvariant (signature.locals callee.declaration.name))
      (fun _ allocated _ _ _ => by
        intro valid avoids frontier unreserved _ _ _ _ _ located counts holds typed extension
          preserved run
        exact
          ready.countedRecursive checkedProgramInput baseContext_eq
            (R := shapedCalls P signature R) refined entries
            (fun _ _ _ _ _ call => closedR _ _ _ _ _ call.1)
            (keeps.closedCall fun _ _ _ _ _ call => closedR _ _ _ _ _ call.1)
            callee.returnTypesReady allocated valid avoids frontier unreserved located counts
            typed holds extension preserved run)
      ((Source.bindParams_withCall (rt := Runtime.model primitives)
        (shapedCalls P signature R) _ _ _).trans bound)
      (SourceStateTyped.of_bindParams callee.parameterTypes typed
        (SourceStateTyped.enter _ _) bound)
      (HeapInvariant.bindParams_enter shaped below bound) restricted
  exact ⟨(returned.allArguments (bindParams_length_eq_of_some bound)
      callee.parameters_length).callRun, .inl ⟨_, member, rfl, returned.callRun⟩⟩

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap
  (ShapeContext ShapeSignature ObjectShape codeShapeOk checkModule checkModule_sound)

namespace Closing

namespace Input

/-- The modeled externs refine as counted runs at headroom `0` over the members of a module
linked with header-table functions, in both forms (`BothRun` of `CountedClightCallRun` at the
function map `moduleLinkedFunctions members links`), at the program of the inline-closure header
of `input` and every runtime interface `runtime` and projection identifiers `projectionIds`, when
no member is named by a modeled extern (`notExtern`) and every link is a `Header.ExternLink`
(`linked`): the members' functions are not modeled externs, the links are counted runs by
`Header.countedCallsRefine_externLinks`, and no member has the name of a modeled extern
(`primsCall_outside`). -/
theorem countedPrimsBoth_moduleLinked (input : Input) (inline : input.inlineClosure = true)
    {members : List Input} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (runtime : Concrete.Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers) :
    CallsRefineWith
      (BothRun
        (fun function resultTyped arguments state finalState result =>
          CountedClightCallRun (input.headerProgram inline) runtime projectionIds function
            resultTyped 0 0 arguments state finalState result)
        (members.map Input.declaration))
      (members.map Input.declaration) (moduleLinkedFunctions members links)
      Source.Model.prims.call := by
  have undeclared : ∀ d ∈ members.map Input.declaration, d.name ∉ Source.primNames := by
    intro d declarationMem
    obtain ⟨other, otherMem, rfl⟩ := List.mem_map.mp declarationMem
    exact notExtern other otherMem
  obtain ⟨header⟩ := input.headerCertificates.2
  refine CallsRefineWith.both (primsCall_outside undeclared) ?_
  rw [moduleLinkedFunctions_eq_or]
  exact Header.countedCallsRefine_externLinks input.programCertificate (input.headerProgram inline)
    rfl header runtime projectionIds linked undeclared (fun _ _ _ _ _ call => call)
    (fun _ _ _ _ _ primitive =>
      moduleFunctions_eq_none_of_mem_primNames notExtern
        (Source.Model.Prim.mem_primNames primitive))

/-- The callee of a member of `countedShapedModuleCallRefines_of_members_linked`: for an input on
the line route (`LineCalleeReady`), every checked program `program` and runtime interface
`runtime`, a function map `functions` that maps its name to its Clight function (`lookup`) and a
body `CountedShapedReady` over the generated callee `ready.callee program runtime` at the shape
context `shapes` (`bodyReady`, which `BodyModule.validateCountedShaped_sound` gives), that callee
is a generated callee of its declaration, emitted in the context of the function section, whose
lowered function `functions` maps its name to and whose body is certified at `shapes`. -/
theorem LineCalleeReady.exists_countedShapedCallee {input : Input} (ready : input.LineCalleeReady)
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
    {shapes : ShapeContext} (lookup : functions input.declaration.name = some input.function)
    (bodyReady :
      CountedShapedReady input.programCertificate program runtime projectionIds P primitives
        functions (ready.callee program runtime) shapes input.code) :
    ∃ callee : GeneratedCallee program runtime,
      callee.declaration = input.declaration ∧
        callee.baseContext = input.resolved.context input.runtime ∧
        functions input.declaration.name = some callee.lowered.function ∧
        CountedShapedReady input.programCertificate program runtime projectionIds P primitives
          functions callee shapes callee.code :=
  ⟨ready.callee program runtime, rfl, rfl, lookup, bodyReady⟩

/--
**The module route for a counted body with object `cases` over members that are counted bodies
with object `cases`, linked with header-table functions (compiler IR → C refinement).** Let `input` be an input
evaluated with the inline-closure header (`inline`), `links` a list of extern names with Clight
functions, each a `Header.ExternLink` (`linked`), and `members` inputs none named by a modeled
extern (`notExtern`), the declaration of each of which is that of a generated callee over
`input.headerProgram inline` and `input.headerRuntime inline` with the base context of the input,
mapped by `moduleLinkedFunctions members links`, whose body `CountedShapedReady` certifies over the
module `members.map Input.declaration`, the top-half primitives with the partial applications at
its arities and that function map, at the parameter shapes `signature.locals` of its name
(`callees`).
Let `signature` claim no result shape for the modeled externs (`primResults`) and the bodies of
the members pass `checkModule` under it (`moduleChecked`). For every generated callee with the
base context, declaration, body and lowering of the input, whose body passes `codeShapeOk` at the
shape context `shapes` (`shapeChecked`) and `BodyModule.validateCountedShapedWith false` with the
leaf check `setsGuarded true [] []` for the profile `BodyProfile.header` at the arities of the
module and the object-tag layer `ObjectTagLayer.header` (`checked`), the Clight function of the
input refines its body in the
model of the closed calls of the members from every caller memory with `CountsReady 0`
(`CountedShapedModuleCallRefines`), by `CountedShapedReady.countedShapedModuleCallRefines_of_bodies`
over the counted bodies of the members (`countedBodiesRefineShaped_of_members`) and the counted
modeled externs (`countedPrimsBoth_moduleLinked`). The input may be a member that calls itself
outside tail position, and the declaration of `input` need not be one of the members.
-/
theorem countedShapedModuleCallRefines_of_members_linked (input : Input)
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
      codeShapeOk (members.map Input.declaration) signature shapes resultShape input.code = true)
    {witness : ShapedWitness}
    (checked :
      module.validateCountedShapedWith false (fun c => CertiLean.Runtime.setsGuarded true [] [] c)
          (BodyProfile.header input.programCertificate [] (input.inlineHeader_build_eq inline)
            (GlobalInfo.ofDecls (members.map Input.declaration)))
          (some (ObjectTagLayer.header input.programCertificate []
            (input.inlineHeader_build_eq inline) (DataRuntimeIncludes.dataRuntime _ _ _).isScalar))
          shapes (members.map Input.declaration) callee witness input.code = true) :
    CountedShapedModuleCallRefines (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection Source.Model.prims shapes
      (members.map Input.declaration) input.function input.declaration input.code := by
  rw [← code_eq] at checked shapeChecked
  have claim := CountedShapedReady.countedShapedModuleCallRefines_of_bodies callee rfl
    baseContext_eq (primitives := Source.Model.prims) (P := members.map Input.declaration)
    (fun _ _ _ _ evaluation => evaluation)
    ⟨fun _ _ _ _ _ evaluation => evaluation, fun _ _ _ _ _ evaluation => evaluation⟩
    (CertiLean.Simulation.Concrete.Heap.CallsShaped.prim primResults)
    (checkModule_sound moduleChecked)
    (countedBodiesRefineShaped_of_members rfl (fun _ _ _ _ evaluation => evaluation)
      ⟨fun _ _ _ _ _ evaluation => evaluation, fun _ _ _ _ _ evaluation => evaluation⟩
      (CertiLean.Simulation.Concrete.Heap.CallsShaped.prim primResults)
      (checkModule_sound moduleChecked) (fun _ declarationMem => by
        obtain ⟨member, memberMem, rfl⟩ := List.mem_map.mp declarationMem
        exact callees member memberMem)
      (Source.Model.prims_keepsCounted.withPartialApply _))
    (CallsRefineWith.shaped
      (countedPrimsBoth_moduleLinked input inline links linked notExtern _ _))
    shapeChecked
    (BodyModule.validateCountedShapedWith_sound (certified := input.programCertificate) witness
      callee.code checked)
    (Source.Model.prims_keepsCounted.withPartialApply _)
  rw [declaration_eq, code_eq, lowered_eq] at claim
  exact claim

end Input

end Closing

end CertiLean.EndToEnd
