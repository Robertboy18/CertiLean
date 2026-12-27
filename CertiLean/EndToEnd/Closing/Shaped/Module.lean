/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Module
public import CertiLean.EndToEnd.Closing.Shaped

/-!
# The module route for a body with object `cases`, from the shaped validator

A body certified by the shaped validator (`ShapedBodyReady`) may call the functions of a module
`P` whose declarations are ready callees (`ReadyCallee`). Its calls then refine by the call knot
of the module (`lower_refines_of_callsRefine`), so the body refines in the model of the closed
calls of `P`, from arguments with the parameter shapes of its shape context:

* `ShapedModuleCallRefines program runtime projectionIds primitives shapes P function declaration
  code` is that claim (compiler IR → C refinement); `ShapedCallRefines` is, by definition, its case
  `P = [declaration]`;
* `ShapedBodyReady.shapedModuleCallRefines`: for every program, runtime interface, projection
  identifiers, primitives, shape context and generated callee, a shaped body over a module of
  ready callees whose primitive calls refine has the claim; the declaration of the callee need
  not be a declaration of `P`;
* `Closing.Input.shapedModuleCallRefines_of_validateShaped`: for an input evaluated with the
  inline-closure header whose body passes `BodyModule.validateShaped` on a generated callee of the
  input, for the profile `BodyProfile.header` over the module of the inputs `members` (its
  callees, each a `ReadyCallee` of that module at `Closing.moduleFunctions members`, which
  `Closing.Input.LineCalleeReady.readyCallee` gives over the program of the inline-closure
  header), with any call table over that function map, the Clight function of the input refines
  its body in the model of the closed calls of the members.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap

/--
`ShapedModuleCallRefines program runtime projectionIds primitives shapes P function declaration
code`: for every list of arguments `arguments` with the generated types of the parameters of
`declaration` and the parameter shapes `shapes` claims, in the heap of a source state `state`,
every binding `entryState` of the parameters to `arguments` in the
frame `Source.Model.enter state` and every run of `code` from `entryState` to `result` in
`bodyState`, both in the model of the closed calls of the module `P` over `primitives`, give a
`ClightCallRun` of `function` from `state` to `Source.Model.leave state bodyState` with `result`,
which has the generated type of `declaration.type`.
-/
def ShapedModuleCallRefines
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (primitives : Runtime.Primitives)
    (shapes : ShapeContext)
    (P : List (Decl .impure))
    (function : Clight.Function)
    (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  ∀ (arguments : List Runtime.Value) (state entryState bodyState : Runtime.State)
    (result : Runtime.Value),
    ParametersTyped declaration.params.toList arguments →
    ParametersShaped shapes state.heap declaration.params.toList arguments →
    bindParams (Runtime.model (primitives.closeCalls P)) declaration.params.toList
        arguments (Source.Model.enter state) = some entryState →
    Exec (Runtime.model (primitives.closeCalls P)) JoinEnv.empty entryState code
        (.returned result bodyState) →
    ClightCallRun program runtime projectionIds function (GeneratedValueType · declaration.type)
      arguments state (Source.Model.leave state bodyState) result

namespace ShapedBodyReady

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified :
    Program.Certificate moduleName declarationNames output resolved runtimeBoundary
      LP64ClightContext.context runtimeHeader main}
  {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
  {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
  {shapes : ShapeContext}

/--
**A shaped body over a module of ready callees refines under the closed calls of the module
(compiler IR → C refinement).** Let every declaration of the module `P` be a `ReadyCallee` of `functions` over
`primitives` with the partial applications at the arities of `P` (`callees`), and the calls of
`primitives` refine (`primitiveRuns`). When the body of the generated function `callee` is
certified over the same module (`ready`, `ShapedBodyReady`), `callee.lowered.function` refines the
body in the model of the closed calls of `P` (`ShapedModuleCallRefines`): its calls refine by the
call knot of the module (`lower_refines_of_callsRefine`), and its run is
`ShapedBodyReady.clightCallRun` under the closed calls. The declaration of `callee` need not be
one of `P`.
-/
theorem shapedModuleCallRefines
    (callee : GeneratedCallee program runtime)
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    (callees :
      ∀ d ∈ P,
        ReadyCallee certified program runtime projectionIds P
          (primitives.withPartialApply (GlobalInfo.ofDecls P)) functions d)
    (outside :
      ∀ name arguments state finalState result,
        primitives.call name arguments state finalState result → ∀ d ∈ P, d.name ≠ name)
    (primitiveRuns : CallsRefine program runtime projectionIds P functions primitives.call)
    (ready :
      ShapedBodyReady certified program runtime projectionIds P
        (primitives.withPartialApply (GlobalInfo.ofDecls P)) functions callee shapes
        callee.code) :
    ShapedModuleCallRefines program runtime projectionIds primitives shapes P
      callee.lowered.function callee.declaration callee.code :=
  fun _ _ _ _ _ typedArguments shaped bound execution =>
    ClightCallRun.of_heapBelowNext fun below =>
    ready.clightCallRun callee checkedProgramInput baseContext_eq
      (R := (primitives.closeCalls P).call) (fun _ _ _ _ _ call => call)
      (lower_refines_of_callsRefine checkedProgramInput callees outside primitiveRuns).1
      (callsRefineEntries_of_entriesCallees outside primitiveRuns fun d member =>
        (callees d member).entriesCallee checkedProgramInput)
      shaped below bound
      (SourceStateTyped.of_bindParams callee.parameterTypes typedArguments
        (SourceStateTyped.enter _ _) bound)
      execution

end ShapedBodyReady

end CertiLean.CompCert.V318.Concrete.Runtime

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
**The module route for a body with object `cases` (compiler IR → C refinement).** Let `input` be an input
evaluated with the inline-closure header (`inline`), and `members` inputs of C definitions whose
certificates are that of `input` (as for inputs of one evaluation), each a `ReadyCallee` of the
module `members.map Input.declaration` at the function map `moduleFunctions members`, over
`input.headerProgram inline` and `input.headerRuntime inline` at the generated-main projection
identifiers, with the top-half primitives with the partial applications at the arities of the
module (`callees`, which `LineCalleeReady.readyCallee` gives), and none named by a modeled
extern (`notExtern`). Let `callee` be a generated callee of the declaration, body and lowering of
`input` over that program and runtime interface, in the base context of `input`, such as
`CalleeReady.callee` or `LineCalleeReady.callee`. When the body of `input` passes
`BodyModule.validateShaped` (`checked`) for the profile `BodyProfile.header` at the arities of the
module, a call table `module` over `moduleFunctions members`, the object-tag layer
`ObjectTagLayer.header`, the shape context `shapes`, the module and no shaped calls, on `callee`,
the Clight function of `input` refines its body in the model of the closed calls of the members
(`ShapedModuleCallRefines`), from typed arguments with the parameter shapes of `shapes`.
The declaration of `input` need not be one of the members.
-/
theorem shapedModuleCallRefines_of_validateShaped (input : Input)
    (inline : input.inlineClosure = true) {members : List Input}
    (callees :
      ∀ member ∈ members,
        Nonempty
          (ReadyCallee input.programCertificate (input.headerProgram inline)
            (input.headerRuntime inline) Program.GeneratedMainInlineHeader.identifiers.projection
            (members.map Input.declaration)
            (Source.Model.prims.withPartialApply
              (GlobalInfo.ofDecls (members.map Input.declaration)))
            (moduleFunctions members) member.declaration))
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    {shapes : ShapeContext}
    (module : BodyModule (input.headerProgram inline) (moduleFunctions members))
    (callee : GeneratedCallee (input.headerProgram inline) (input.headerRuntime inline))
    (baseContext_eq : callee.baseContext = input.resolved.context input.runtime)
    (declaration_eq : callee.declaration = input.declaration)
    (code_eq : callee.code = input.code)
    (lowered_eq : callee.lowered = input.lowered)
    {witness : ShapedWitness}
    (checked :
      BodyModule.validateShaped
          (BodyProfile.header input.programCertificate [] (input.inlineHeader_build_eq inline)
            (GlobalInfo.ofDecls (members.map Input.declaration)))
          module
          (some (ObjectTagLayer.header input.programCertificate []
            (input.inlineHeader_build_eq inline) (DataRuntimeIncludes.dataRuntime _ _ _).isScalar))
          shapes (members.map Input.declaration) none callee witness input.code = true) :
    ShapedModuleCallRefines (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection Source.Model.prims shapes
      (members.map Input.declaration) input.function input.declaration input.code := by
  have ready := BodyModule.validateShaped_sound (certified := input.programCertificate)
    witness input.code checked
  rw [← code_eq] at ready
  have claim := ShapedBodyReady.shapedModuleCallRefines callee rfl baseContext_eq
    (fun declaration declarationMem => Classical.choice (by
      obtain ⟨other, otherMem, rfl⟩ := List.mem_map.mp declarationMem
      exact callees other otherMem))
    (primsCall_outside fun d declarationMem => by
      obtain ⟨other, otherMem, rfl⟩ := List.mem_map.mp declarationMem
      exact notExtern other otherMem)
    (CallsRefine.of_eq_none fun _ _ _ _ _ primitive =>
      moduleFunctions_eq_none_of_mem_primNames notExtern
        (Source.Model.Prim.mem_primNames primitive))
    ready
  rw [declaration_eq, code_eq, lowered_eq] at claim
  exact claim

end Input

end Closing

end CertiLean.EndToEnd
