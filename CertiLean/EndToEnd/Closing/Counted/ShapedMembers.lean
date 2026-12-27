/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Counted.Shaped
public import CertiLean.EndToEnd.Closing.Counted.Wrapper
public import CertiLean.Simulation.Concrete.Heap.ShapedCalls

/-!
# A counted body with object `cases` over a module whose bodies refine with the counts

A body certified by the counted shaped validator (`CountedShapedReady`: object `cases`, field
projections and the counted bodies of `CalleeBodyReadyWith`, among them the calls of the other
declarations of its module) may call the declarations of its module `P`, for example `g` whose arm
calls `h` and allocates a constructor of the result. When the bodies of `P` pass `codeShapeOk`, a
run of the body under the closed calls of `P` is a run under their calls on shaped arguments
(`HeapInvariant.exec_shapedCalls`), and the call knot on shaped arguments
(`callsRefineShapedWith_closeCalls`) at the counted runs of headroom `0` gives the counted calls
that the counted simulation of the body (`CountedShapedReady.countedRecursive`) takes:

* `CountedShapedReady.countedShapedModuleCallRefines_of_calls`: the lowered function of such a
  body refines it in the model of the closed calls of `P`, from every caller memory with the counts
  (`CountedShapedModuleCallRefines`, compiler IR → C refinement), when the closed calls of `P` on shaped
  arguments are counted runs, for example from the claim of `h` alone;
* `CountedShapedReady.countedShapedModuleCallRefines_of_bodies`: the same when the bodies of `P`
  refine on shaped arguments with the counts, by the call knot;
* `CountedShapedCallRefines.moduleCallRefines_of_nonvoid`: a counted claim at a declaration with
  no void parameter, such as that of a counted self tail call, is a claim at its module;
* `CountedShapedModuleCallRefines.countedCallsRefine_shapedCalls`: the closed calls of a module
  `[inner]` on shaped arguments are counted runs when the body of `inner` has a counted claim;
* `CountedShapedReady.countedShapedModuleCallRefines_of_member`: the claim of a body that calls
  such an `inner`, for example a body with object `cases` whose arm calls a counted self tail call
  and allocates a constructor of the result;
* `Closing.Input.countedShapedModuleCallRefines_of_validateCountedShapedMember`: the same for the
  generated callee of an input evaluated with the inline-closure header, from one kernel
  evaluation of `BodyModule.validateCountedShapedWith false`, `codeShapeOk` and `checkModule`.

It holds for every program, module, signature and body of this form; the declaration of the body
need not be one of `P`.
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

/-- A counted claim of a body at its own declaration (`CountedShapedCallRefines`, from all the
arguments) is a counted claim at the module of that declaration (`CountedShapedModuleCallRefines`,
from the arguments that the C function takes) when no parameter of the declaration is void: the
arguments that the C function takes are then all the arguments (`nonvoidEntries_of_nonvoid`). -/
theorem CountedShapedCallRefines.moduleCallRefines_of_nonvoid {shapes : ShapeContext}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    (claim :
      CountedShapedCallRefines program runtime projectionIds primitives shapes function
        declaration code)
    (nonvoid : ∀ parameter ∈ declaration.params.toList, parameter.type.isVoid = false) :
    CountedShapedModuleCallRefines program runtime projectionIds primitives shapes [declaration]
      function declaration code := by
  intro arguments state entryState bodyState result typed shaped below bound execution
  rw [nonvoidEntries_of_nonvoid nonvoid]
  exact claim arguments state entryState bodyState result typed shaped below bound execution

/-- The typed calls of the closed calls of the module `[inner]` on arguments with the parameter
shapes of `signature` (`shapedCalls`) are counted runs at headroom `0` (`CountedCallsRefine`) over
a call table `functions` that maps the name of `inner` to `function`, when `function` refines the
body `code` of `inner` with the counts at the module `[inner]` from the parameter shapes
`signature.locals inner.name` (`CountedShapedModuleCallRefines`), no parameter of `inner` is void
(so that the arguments of the C function are all the arguments, `nonvoidEntries_of_nonvoid`), and
no primitive call answers a name that `functions` maps. -/
theorem CountedShapedModuleCallRefines.countedCallsRefine_shapedCalls
    {function : Clight.Function} {inner : Decl .impure} {code : Code .impure}
    (claim :
      CountedShapedModuleCallRefines program runtime projectionIds primitives
        (signature.locals inner.name) [inner] function inner code)
    (value : inner.value = .code code)
    (nonvoid : ∀ parameter ∈ inner.params.toList, parameter.type.isVoid = false)
    (lookup : functions inner.name = some function)
    (primitiveCalls : ∀ name arguments state finalState result,
      primitives.call name arguments state finalState result → functions name = none) :
    CountedCallsRefine program runtime projectionIds [inner] functions 0
      (shapedCalls [inner] signature (primitives.closeCalls [inner]).call) := by
  intro name arguments state finalState result typedCall found mapped
  obtain ⟨typed, call, shaped, below⟩ := typedCall
  rcases Source.closedCall_cases call with
    primitive | ⟨d, member, rfl, body, bodyValue, entryState, bodyState, bound, execution, rfl⟩
  · rw [primitiveCalls _ _ _ _ _ primitive] at mapped
    cases mapped
  · rw [List.mem_singleton] at member
    subst member
    cases Option.some.inj (lookup.symm.trans mapped)
    cases value.symm.trans bodyValue
    refine ⟨fun _ => rfl, ?_⟩
    have run := claim arguments state entryState bodyState result
      (typed d (List.mem_singleton_self _) rfl) (shaped d (List.mem_singleton_self _) rfl)
      ((Source.bindParams_withCall
        (rt := Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls [d])))
        (primitives.closeCalls [d]).call _ _ _).trans bound)
      execution
    rw [nonvoidEntries_of_nonvoid nonvoid] at run
    exact CountedClightCallRun.mono
      (fun resultTyped _ => ⟨d, List.mem_singleton_self _, rfl, resultTyped⟩)
      (Nat.le_refl 0) (Nat.le_refl 0) run

namespace CountedShapedReady

variable {shapes : ShapeContext}

/--
**A counted body with object `cases` whose calls on shaped arguments are counted runs refines
under the closed calls of its module (compiler IR → C refinement).** Let the bodies of the module `P` pass
`codeShapeOk` under `signature` (`module`), with the concrete literal and boxing relations of
`primitives` with the partial applications at the arities of `P` and shaped primitive calls
(`primitiveCalls`), and let the closed calls of `P` on shaped arguments
(`shapedCalls P signature`) be counted runs at headroom `0` over `functions`, from all the
arguments (`refined`) and from the arguments that the C functions take (`entries`). When the body
of the generated function `callee` is certified by `CountedShapedReady` over the same module
(`ready`) and passes `codeShapeOk` at its shape context (`checked`), and the primitives with the
partial applications keep counted objects counted (`keeps`), `callee.lowered.function`
refines the body in the model of the closed calls of `P` from every caller memory with
`CountsReady 0` (`CountedShapedModuleCallRefines`): its run under the closed calls is a run under
their calls on shaped arguments (`HeapInvariant.exec_shapedCalls`), and the counted simulation of
the body (`CountedShapedReady.countedRecursive`) at those calls gives the call
(`CountedClightCallReturn.of_countedReturnRecursive`).
-/
theorem countedShapedModuleCallRefines_of_calls
    (callee : GeneratedCallee program runtime)
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    (literal :
      Runtime.LiteralRefinement (primitives.withPartialApply (GlobalInfo.ofDecls P))
        RuntimeLimits.lean64)
    (boxing : Runtime.BoxingRefinement (primitives.withPartialApply (GlobalInfo.ofDecls P)))
    (primitiveCalls : CallsShaped P signature primitives.call)
    (module : ModuleShaped P signature)
    (refined :
      CountedCallsRefine program runtime projectionIds P functions 0
        (shapedCalls P signature (primitives.closeCalls P).call))
    (entries :
      CountedCallsRefineEntries program runtime projectionIds P functions 0
        (shapedCalls P signature (primitives.closeCalls P).call))
    {resultShape : Option ObjectShape}
    (checked : codeShapeOk P signature shapes resultShape callee.code = true)
    (ready :
      CountedShapedReady certified program runtime projectionIds P
        (primitives.withPartialApply (GlobalInfo.ofDecls P)) functions callee shapes
        callee.code)
    (keeps : (primitives.withPartialApply (GlobalInfo.ofDecls P)).KeepsCounted) :
    CountedShapedModuleCallRefines program runtime projectionIds primitives shapes P
      callee.lowered.function callee.declaration callee.code := by
  intro arguments state entryState bodyState result typedArguments shaped bound execution
  refine CountedClightCallRun.of_heapBelowNext fun below => ?_
  have restricted :=
    HeapInvariant.exec_shapedCalls (primitives := primitives.closeCalls P) literal
      ⟨boxing.box, boxing.unbox⟩ (closedCall_callsShaped literal boxing primitiveCalls module)
      execution checked (HeapInvariant.bindParams_enter shaped below bound)
  refine (CountedClightCallReturn.of_countedReturnRecursive callee
    (primitives :=
      { primitives.withPartialApply (GlobalInfo.ofDecls P) with
        call := shapedCalls P signature (primitives.closeCalls P).call })
    (fact := HeapInvariant shapes) (fun _ allocated _ _ _ => ?_)
    ((Source.bindParams_withCall
        (rt := Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P)))
        (shapedCalls P signature (primitives.closeCalls P).call) _ _ _).trans
      ((Source.bindParams_withCall
        (rt := Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P)))
        (primitives.closeCalls P).call _ _ _).symm.trans bound))
    (SourceStateTyped.of_bindParams callee.parameterTypes typedArguments
      (SourceStateTyped.enter _ _) bound)
    (HeapInvariant.bindParams_enter shaped below bound) restricted).callRun
  intro valid avoids frontier unreserved _ _ _ _ _ located counts holds typed extension preserved
    run
  exact
    ready.countedRecursive checkedProgramInput baseContext_eq
      (R := shapedCalls P signature (primitives.closeCalls P).call) refined entries
      (fun _ _ _ _ _ call => call.1) (keeps.closedCall fun _ _ _ _ _ call => call.1)
      callee.returnTypesReady allocated valid avoids frontier
      unreserved located counts typed holds extension preserved run

/--
**A counted body with object `cases` over a module whose bodies refine with the counts refines
under the closed calls of the module (compiler IR → C refinement).** As
`countedShapedModuleCallRefines_of_calls`, when the bodies of `P` and the calls of `primitives` on
shaped arguments refine as counted runs at headroom `0`, from all the arguments and from the
arguments that the C functions take (`bodies`, `primitiveRuns`, at `BothRun`): the closed calls
of `P` on shaped arguments are such runs by the call knot on shaped arguments
(`callsRefineShapedWith_closeCalls`).
-/
theorem countedShapedModuleCallRefines_of_bodies
    (callee : GeneratedCallee program runtime)
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    (literal :
      Runtime.LiteralRefinement (primitives.withPartialApply (GlobalInfo.ofDecls P))
        RuntimeLimits.lean64)
    (boxing : Runtime.BoxingRefinement (primitives.withPartialApply (GlobalInfo.ofDecls P)))
    (primitiveCalls : CallsShaped P signature primitives.call)
    (module : ModuleShaped P signature)
    (bodies :
      BodiesRefineShapedWith
        (BothRun
          (fun function resultTyped arguments state finalState result =>
            CountedClightCallRun program runtime projectionIds function resultTyped 0 0 arguments
              state finalState result) P)
        P signature (primitives.withPartialApply (GlobalInfo.ofDecls P)) functions)
    (primitiveRuns :
      CallsRefineShapedWith
        (BothRun
          (fun function resultTyped arguments state finalState result =>
            CountedClightCallRun program runtime projectionIds function resultTyped 0 0 arguments
              state finalState result) P)
        P signature functions primitives.call)
    {resultShape : Option ObjectShape}
    (checked : codeShapeOk P signature shapes resultShape callee.code = true)
    (ready :
      CountedShapedReady certified program runtime projectionIds P
        (primitives.withPartialApply (GlobalInfo.ofDecls P)) functions callee shapes
        callee.code)
    (keeps : (primitives.withPartialApply (GlobalInfo.ofDecls P)).KeepsCounted) :
    CountedShapedModuleCallRefines program runtime projectionIds primitives shapes P
      callee.lowered.function callee.declaration callee.code :=
  have refined :=
    callsRefineShapedWith_closeCalls
      (fun _ _ _ _ _ _ _ _ weaken ran =>
        ⟨CountedClightCallRun.mono weaken (Nat.le_refl 0) (Nat.le_refl 0) ran.1,
          ran.2.imp fun _ entry =>
            CountedClightCallRun.mono weaken (Nat.le_refl 0) (Nat.le_refl 0) entry⟩)
      primitiveRuns bodies
  countedShapedModuleCallRefines_of_calls callee checkedProgramInput baseContext_eq literal boxing
    primitiveCalls module
    (CallsRefineWith.imp
      (run' := fun _ function resultTyped arguments state finalState result =>
        CountedClightCallRun program runtime projectionIds function resultTyped 0 0 arguments
          state finalState result)
      refined fun _ _ _ _ _ _ _ ran => ran.1)
    (CallsRefineWith.imp
      (run' := fun name =>
        EntriesRun
          (fun function resultTyped arguments state finalState result =>
            CountedClightCallRun program runtime projectionIds function resultTyped 0 0
              arguments state finalState result) P name)
      refined fun _ _ _ _ _ _ _ ran => ran.2)
    checked ready keeps

/--
**A counted body with object `cases` that calls one declaration with a counted claim refines under
the closed calls of that declaration (compiler IR → C refinement).** As `countedShapedModuleCallRefines_of_calls`
at the module `[inner]`, when `function` refines the body `code` of `inner` with the counts at
`[inner]` from the parameter shapes `signature.locals inner.name`, no parameter of `inner` is void,
`functions` maps the name of `inner` to `function` and no primitive call answers a name that
`functions` maps: the closed calls of `[inner]` on shaped arguments are then counted runs
(`CountedShapedModuleCallRefines.countedCallsRefine_shapedCalls`), from all the arguments and,
since no parameter is void, from the arguments that the C function takes. For example the body
`g` of `cases xs with | nil => none | cons => let y := h xs; some y` over a counted self tail
call `h`.
-/
theorem countedShapedModuleCallRefines_of_member
    (callee : GeneratedCallee program runtime)
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {function : Clight.Function} {inner : Decl .impure} {code : Code .impure}
    (literal :
      Runtime.LiteralRefinement (primitives.withPartialApply (GlobalInfo.ofDecls [inner]))
        RuntimeLimits.lean64)
    (boxing : Runtime.BoxingRefinement (primitives.withPartialApply (GlobalInfo.ofDecls [inner])))
    (primitiveCalls : CallsShaped [inner] signature primitives.call)
    (module : ModuleShaped [inner] signature)
    (claim :
      CountedShapedModuleCallRefines program runtime projectionIds primitives
        (signature.locals inner.name) [inner] function inner code)
    (value : inner.value = .code code)
    (nonvoid : ∀ parameter ∈ inner.params.toList, parameter.type.isVoid = false)
    (lookup : functions inner.name = some function)
    (primitiveFunctions : ∀ name arguments state finalState result,
      primitives.call name arguments state finalState result → functions name = none)
    {resultShape : Option ObjectShape}
    (checked : codeShapeOk [inner] signature shapes resultShape callee.code = true)
    (ready :
      CountedShapedReady certified program runtime projectionIds [inner]
        (primitives.withPartialApply (GlobalInfo.ofDecls [inner])) functions callee shapes
        callee.code)
    (keeps : (primitives.withPartialApply (GlobalInfo.ofDecls [inner])).KeepsCounted) :
    CountedShapedModuleCallRefines program runtime projectionIds primitives shapes [inner]
      callee.lowered.function callee.declaration callee.code :=
  have refined := claim.countedCallsRefine_shapedCalls value nonvoid lookup primitiveFunctions
  countedShapedModuleCallRefines_of_calls callee checkedProgramInput baseContext_eq literal boxing
    primitiveCalls module refined
    (CallsRefineWith.imp
      (run := fun _ function resultTyped arguments state finalState result =>
        CountedClightCallRun program runtime projectionIds function resultTyped 0 0 arguments
          state finalState result)
      (run' := fun name =>
        EntriesRun
          (fun function resultTyped arguments state finalState result =>
            CountedClightCallRun program runtime projectionIds function resultTyped 0 0
              arguments state finalState result) [inner] name)
      refined fun _ _ _ _ _ _ _ ran =>
        EntriesRun.of_declaredNonvoid
          (fun d member _ => by
            rw [List.mem_singleton] at member
            subst member
            exact nonvoid)
          ran)
    checked ready keeps

end CountedShapedReady

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.EndToEnd.Closing.Input

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap
  (ObjectShape ShapeContext ShapeSignature checkModule checkModule_sound codeShapeOk)

/--
**The closing theorem of a counted body with object `cases` that calls one declaration with a
counted claim (compiler IR → C refinement).** For an input evaluated with the inline-closure header (`inline`),
every generated callee over `input.headerProgram inline` and `input.headerRuntime inline` with the
base context, declaration, body and lowering of the input, a declaration `inner` whose body
`innerCode` has a counted claim at the module `[inner]` from the parameter shapes
`signature.locals inner.name` (`claim`), with no void parameter, mapped to the Clight function of
the claim by `functions`, which maps no modeled extern, a signature that passes `checkModule` at
`[inner]` and claims no result shape for the modeled externs, a body that passes `codeShapeOk` at
`[inner]` under the shape context `shapes`, and a witness that passes
`BodyModule.validateCountedShapedWith false` with the leaf check `setsGuarded true [] []` for the
profile `BodyProfile.header` at the arities of `[inner]`, a call table `module` over
`functions`, the object-tag layer `ObjectTagLayer.header` and the module `[inner]` (`checked`):
the Clight function of the input refines its body in the
model of the closed calls of `[inner]` over the top-half primitives from every caller memory with
`CountsReady 0` (`CountedShapedModuleCallRefines`, by
`CountedShapedReady.countedShapedModuleCallRefines_of_member`).
-/
theorem countedShapedModuleCallRefines_of_validateCountedShapedMember (input : Input)
    (inline : input.inlineClosure = true) {signature : ShapeSignature} {shapes : ShapeContext}
    (callee : GeneratedCallee (input.headerProgram inline) (input.headerRuntime inline))
    (baseContext_eq : callee.baseContext = input.resolved.context input.runtime)
    (declaration_eq : callee.declaration = input.declaration)
    (code_eq : callee.code = input.code)
    (lowered_eq : callee.lowered = input.lowered)
    {inner : Decl .impure} {innerCode : Code .impure} {innerFunction : Clight.Function}
    {functions : Name → Option Clight.Function}
    (claim :
      CountedShapedModuleCallRefines (input.headerProgram inline) (input.headerRuntime inline)
        Program.GeneratedMainInlineHeader.identifiers.projection Source.Model.prims
        (signature.locals inner.name) [inner] innerFunction inner innerCode)
    (value : inner.value = .code innerCode)
    (nonvoid : ∀ parameter ∈ inner.params.toList, parameter.type.isVoid = false)
    (lookup : functions inner.name = some innerFunction)
    (primitiveFunctions : ∀ name ∈ Source.primNames, functions name = none)
    (moduleChecked : checkModule [inner] signature = true)
    (primResults : ∀ name ∈ Source.primNames, signature.result name = none)
    {resultShape : Option ObjectShape}
    (shapeChecked : codeShapeOk [inner] signature shapes resultShape input.code = true)
    {module : BodyModule (input.headerProgram inline) functions} {witness : ShapedWitness}
    (checked :
      module.validateCountedShapedWith false (fun c => CertiLean.Runtime.setsGuarded true [] [] c)
          (BodyProfile.header input.programCertificate [] (input.inlineHeader_build_eq inline)
            (GlobalInfo.ofDecls [inner]))
          (some (ObjectTagLayer.header input.programCertificate []
            (input.inlineHeader_build_eq inline) (DataRuntimeIncludes.dataRuntime _ _ _).isScalar))
          shapes [inner] callee witness input.code = true) :
    CountedShapedModuleCallRefines (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection Source.Model.prims shapes [inner]
      input.function input.declaration input.code := by
  rw [← code_eq] at checked shapeChecked
  rw [← declaration_eq, ← code_eq]
  rw [show input.function = callee.lowered.function by rw [lowered_eq]; rfl]
  exact CountedShapedReady.countedShapedModuleCallRefines_of_member callee rfl baseContext_eq
    (fun _ _ _ _ evaluation => evaluation)
    ⟨fun _ _ _ _ _ evaluation => evaluation, fun _ _ _ _ _ evaluation => evaluation⟩
    (CertiLean.Simulation.Concrete.Heap.CallsShaped.prim primResults)
    (checkModule_sound moduleChecked) claim value nonvoid lookup
    (fun _ _ _ _ _ primitive => primitiveFunctions _ (Source.Model.Prim.mem_primNames primitive))
    shapeChecked
    (BodyModule.validateCountedShapedWith_sound (certified := input.programCertificate) witness
      callee.code checked)
    (Source.Model.prims_keepsCounted.withPartialApply _)

end CertiLean.EndToEnd.Closing.Input
