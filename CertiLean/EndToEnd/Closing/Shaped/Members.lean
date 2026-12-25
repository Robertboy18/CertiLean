/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Closing.Scalar.Shaped
import CertiLean.EndToEnd.Closing.Shaped.Module
import CertiLean.Simulation.Concrete.Body.FieldShapedCalls
import CertiLean.Simulation.Concrete.SelfTail.Shaped

/-!
# Modules whose members need shaped arguments

A declaration of a module `P` whose body does object `cases` on its parameters, certified by the
shaped validator (`ShapedBodyReady`), runs only from arguments with its parameter shapes. The
calls of a module with such members refine only on shaped arguments
(`CallsRefineShapedWith`), which suffices for every body that passes `codeShapeOk`: all its calls
are made on shaped arguments (`HeapInvariant.exec_shapedCalls`).

* `ShapedCallee certified program runtime projectionIds P primitives functions signature d`: the
  declaration `d` of `P` compiled to a generated callee whose body `ShapedBodyReady` certifies at
  the parameter shapes `signature.locals d.name`;
* `bodiesRefineShaped_of_members`: for every module `P` whose bodies pass `codeShapeOk` under
  `signature`, with the concrete literal and boxing relations and shaped primitive calls, when
  every declaration of `P` is an `EntriesCallee` or a `ShapedCallee`, the bodies of `P` refine on
  shaped arguments (`BodiesRefineShapedWith`); `bodiesRefineShaped_except_of_members`: the same
  for the declarations of `P` with a property, when each of those is an `EntriesCallee` or a
  `ShapedCallee`;
* `ShapedBodyReady.shapedModuleCallRefines_of_bodies`: a shaped body that passes `codeShapeOk`,
  over a module whose bodies refine on shaped arguments, refines under the closed calls of the
  module (`ShapedModuleCallRefines`);
* `ShapedBodyReady.shapedModuleCallRefines_of_members`: its instance over a module with shaped
  members whose primitive calls refine on shaped arguments. With every member an `EntriesCallee`,
  this is the claim of `ShapedBodyReady.shapedModuleCallRefines` for a body that passes
  `codeShapeOk`;
* `ReadyCallee.entriesCallee`: a member whose body the body validator certifies
  (`ReadyCallee`) is an `EntriesCallee`; `Closing.Input.LineCalleeReady.shapedCallee`: a member on
  the line route whose body the shaped validator certifies is a `ShapedCallee`;
* `ScalarShapedReady.moduleCallRefines_of_bodies` and
  `ScalarShapedReady.moduleCallRefines_of_members`: the same for a body with scalar and `size_t`
  field reads (`ScalarShapedReady`, claim `ScalarShapedCallRefines`) that passes the checker under
  claims (`codeClaimShapeOk`), so that it may pass fields of claimed parameters to the members;
* `Closing.Input.shapedModuleCallRefines_of_members` and
  `Closing.Input.scalarShapedModuleCallRefines_of_members`: the closing theorems of the module
  route over the top-half primitives, from the validators (`BodyModule.validateShaped`,
  `BodyModule.validateScalarShaped`), the shape checker of the module (`checkModule`) and of the
  body (`codeShapeOk`, `codeClaimShapeOk` for the scalar route), when every member is an
  `EntriesCallee` or a `ShapedCallee` and the signature claims no result shape for the modeled
  externs;
* `Closing.Input.primsRefine_moduleLinked`: the primitive calls refine at the functions of the
  module linked with header targets (`moduleLinkedFunctions`);
  `Closing.Input.shapedModuleCallRefines_of_members_linked` and
  `Closing.Input.scalarShapedModuleCallRefines_of_members_linked`: the two closing theorems at the
  functions of the module linked with header targets whose links are extern links, so that the
  bodies may call the functions of `lean.h` with a header row. The two theorems without links are
  their instances at no links;
* `Closing.Input.bodiesRefineShaped_of_tails_linked`: the bodies of the members of a module
  linked with header targets refine on shaped arguments (`BodiesRefineShapedWith`) when some
  members `f` call themselves in tail position, a call that the emitter lowers to a jump to the
  start of the function: the located body of each such `f` holds on shaped entries
  (`SelfTailCallee.ShapedModuleBody`) and every other member is an `EntriesCallee` or a
  `ShapedCallee` (`SelfTailCallee.bodiesRefineShaped_of_tails`);
  `Closing.Input.declaration_unique`: with distinct member names, the declaration of a member is
  the only declaration of the module with its name;
* `Closing.Input.shapedModuleCallRefines_of_tails_linked` and
  `Closing.Input.scalarShapedModuleCallRefines_of_bodies_linked`: the two closing theorems over a
  linked module whose bodies refine on shaped arguments, the first from the premises of
  `Closing.Input.bodiesRefineShaped_of_tails_linked`; the two `_of_members_linked` theorems are
  their instances with no self tail recursive member.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap

/--
A declaration `declaration` of the module `P`, compiled to a generated callee whose body is
certified by the shaped validator at the parameter shapes of `signature`: the generated callee
`callee` of `declaration`, emitted in the context of the function section `resolved`
(`baseContext_eq`), whose lowered Clight function `functions` maps the name of `declaration` to
(`functionLookup`), and the certificate of its body (`ShapedBodyReady`) at the shape context
`signature.locals declaration.name`.
-/
structure ShapedCallee
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    (certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main)
    (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (P : List (Decl .impure))
    (primitives : Runtime.Primitives) (functions : Name → Option Clight.Function)
    (signature : ShapeSignature) (declaration : Decl .impure) : Type where
  /-- The generated callee of `declaration`. -/
  callee : GeneratedCallee program runtime
  /-- The callee is the one of `declaration`. -/
  declaration_eq : callee.declaration = declaration
  /-- The callee is emitted in the context of the function section `resolved`. -/
  baseContext_eq : callee.baseContext = resolved.context runtimeBoundary
  /-- `functions` maps the name of `declaration` to the lowered function of the callee. -/
  functionLookup : functions declaration.name = some callee.lowered.function
  /-- The body of the callee is certified at the parameter shapes of `declaration`. -/
  ready :
    ShapedBodyReady certified program runtime projectionIds P primitives functions callee
      (signature.locals declaration.name) callee.code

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
**The bodies of the declarations of a module with a property refine on shaped arguments.** Let
the bodies of the module `P` pass `codeShapeOk` under `signature` (`module`), with the concrete
literal and boxing relations of `primitives` and shaped primitive calls (`primitiveCalls`), in the
checked program `program` assembled from `certified` (`checkedProgramInput`). When every
declaration of `P` with the property `others` is an `EntriesCallee` of `functions` or a
`ShapedCallee` (`members`), for every call relation `R` contained in the closed calls of `P` whose
calls refine on shaped arguments both from all the arguments and from the arguments that the C
functions take (`BothRun`), the run of the body of a declaration of `P` with `others` from typed
arguments with its parameter shapes, in a heap below its allocation frontier, satisfies `BothRun`
of `ClightCallRun`: the run is one under the shaped calls of `R`
(`HeapInvariant.exec_shapedCalls`), and an entries callee runs from the non-void entries of any
typed arguments (`EntriesCallee.bodyRefines`), a shaped callee from those of typed arguments with
its parameter shapes (`ShapedBodyReady.entriesCallRun`); both forms follow
(`ClightCallRun.allArguments`).
-/
theorem bodiesRefineShaped_except_of_members
    (checkedProgramInput : program.input = certified.program)
    (literal : Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (boxing : Runtime.BoxingRefinement primitives)
    (primitiveCalls : CallsShaped P signature primitives.call)
    (module : ModuleShaped P signature)
    (others : Decl .impure → Prop)
    (members :
      ∀ d ∈ P, others d →
        EntriesCallee program runtime projectionIds P primitives functions d ⊕
          ShapedCallee certified program runtime projectionIds P primitives functions signature
            d) :
    ∀ R : Source.CallRel (Runtime.model primitives),
      (∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name arguments state finalState result) →
      CallsRefineShapedWith (BothRun (ClightCallRun program runtime projectionIds) P) P signature
        functions R →
      ∀ d ∈ P, others d → ∀ body, d.value = .code body → ∀ function,
        functions d.name = some function →
        ∀ arguments state entryState result bodyState,
          ParametersTyped d.params.toList arguments →
          ParametersShaped (signature.locals d.name) state.heap d.params.toList arguments →
          state.HeapBelowNext →
          bindParams (Runtime.model primitives) d.params.toList arguments
              (Source.Model.enter state) = some entryState →
          Exec (Source.withCall (Runtime.model primitives) R) .empty entryState body
              (.returned result bodyState) →
          BothRun (ClightCallRun program runtime projectionIds) P d.name function
            (GeneratedValueType · d.type) arguments state (Source.Model.leave state bodyState)
            result := by
  intro R closedR both d member other body value function mapped arguments state entryState
    result bodyState typed shaped below bound execution
  have refined :
      CallsRefine program runtime projectionIds P functions (shapedCalls P signature R) :=
    both.imp fun _ _ _ _ _ _ _ ran => ran.1
  have entries :
      CallsRefineEntries program runtime projectionIds P functions (shapedCalls P signature R) :=
    both.imp fun _ _ _ _ _ _ _ ran => ran.2
  have callsShaped : CallsShaped P signature R :=
    CallsShaped.mono closedR (closedCall_callsShaped literal boxing primitiveCalls module)
  have restricted :=
    HeapInvariant.exec_shapedCalls (primitives := { primitives with call := R })
      (result := signature.result d.name) literal ⟨boxing.box, boxing.unbox⟩ callsShaped execution
      (module d member body value) (HeapInvariant.bindParams_enter shaped below bound)
  have closed :
      ∀ name arguments state finalState result,
        shapedCalls P signature R name arguments state finalState result →
          Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
            Source.Model.leave name arguments state finalState result :=
    fun _ _ _ _ _ call => closedR _ _ _ _ _ call.1
  rcases members d member other with entriesCallee | shapedCallee
  · have ran :=
      entriesCallee.bodyRefines closed refined entries body value function mapped arguments
        state entryState result bodyState typed bound restricted
    exact ⟨ClightCallRun.allArguments (bindParams_length_eq_of_some bound)
      (entriesCallee.parameters_length mapped) ran, .inl ⟨_, member, rfl, ran⟩⟩
  · obtain ⟨callee, rfl, baseContext_eq, functionLookup, ready⟩ := shapedCallee
    cases Option.some.inj (functionLookup.symm.trans mapped)
    cases value.symm.trans callee.value
    have ran :=
      ready.entriesCallRun callee checkedProgramInput baseContext_eq closed refined entries shaped
        below
        ((Source.bindParams_withCall (rt := Runtime.model primitives)
          (shapedCalls P signature R) _ _ _).trans bound)
        (SourceStateTyped.of_bindParams callee.parameterTypes typed
          (SourceStateTyped.enter callee.directContext state) bound)
        restricted
    exact ⟨ClightCallRun.allArguments (bindParams_length_eq_of_some bound)
      callee.parameters_length ran, .inl ⟨_, member, rfl, ran⟩⟩

/--
**The bodies of a module with shaped members refine on shaped arguments.** Let the bodies of the
module `P` pass `codeShapeOk` under `signature` (`module`), with the concrete literal and boxing
relations of `primitives` and shaped primitive calls (`primitiveCalls`), in the checked program
`program` assembled from `certified` (`checkedProgramInput`). When every declaration of `P` is an
`EntriesCallee` of `functions` or a `ShapedCallee` (`members`), the bodies of `P` refine on shaped
arguments both from all the arguments and from the arguments that the C functions take
(`BodiesRefineShapedWith` at `BothRun` of `ClightCallRun`), by
`bodiesRefineShaped_except_of_members` at the property that always holds.
-/
theorem bodiesRefineShaped_of_members
    (checkedProgramInput : program.input = certified.program)
    (literal : Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (boxing : Runtime.BoxingRefinement primitives)
    (primitiveCalls : CallsShaped P signature primitives.call)
    (module : ModuleShaped P signature)
    (members :
      ∀ d ∈ P,
        EntriesCallee program runtime projectionIds P primitives functions d ⊕
          ShapedCallee certified program runtime projectionIds P primitives functions signature
            d) :
    BodiesRefineShapedWith (BothRun (ClightCallRun program runtime projectionIds) P) P
      signature primitives functions :=
  fun R closedR refined d member =>
    bodiesRefineShaped_except_of_members checkedProgramInput literal boxing primitiveCalls module
      (fun _ => True) (fun d member _ => members d member) R closedR refined d member trivial

namespace ShapedBodyReady

variable {shapes : ShapeContext}

/--
**A shaped body over a module whose bodies refine on shaped arguments refines under the closed
calls of the module (compiler IR → C refinement).** Let the bodies of the module `P` pass `codeShapeOk` under
`signature` (`module`), with the concrete literal and boxing relations of `primitives` with the
partial applications at the arities of `P` and shaped primitive calls (`primitiveCalls`), let its
bodies refine on shaped arguments over those primitives (`bodies`, `BodiesRefineShapedWith`), and
let the calls of `primitives` on shaped arguments refine (`primitiveRuns`). When the body of the
generated function `callee` is certified over the same module (`ready`, `ShapedBodyReady`) and
passes `codeShapeOk` at its shape context (`checked`), `callee.lowered.function` refines the body
in the model of the closed calls of `P` (`ShapedModuleCallRefines`): its run under the closed
calls is a run under their calls on shaped arguments (`HeapInvariant.exec_shapedCalls`), which
refine by the call knot on shaped arguments (`callsRefineShapedWith_closeCalls`). The declaration
of `callee` need not be one of `P`.
-/
theorem shapedModuleCallRefines_of_bodies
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
      BodiesRefineShapedWith (BothRun (ClightCallRun program runtime projectionIds) P) P
      signature
        (primitives.withPartialApply (GlobalInfo.ofDecls P)) functions)
    (primitiveRuns :
      CallsRefineShapedWith (BothRun (ClightCallRun program runtime projectionIds) P) P
        signature functions primitives.call)
    {resultShape : Option ObjectShape}
    (checked : codeShapeOk P signature shapes resultShape callee.code = true)
    (ready :
      ShapedBodyReady certified program runtime projectionIds P
        (primitives.withPartialApply (GlobalInfo.ofDecls P)) functions callee shapes
        callee.code) :
    ShapedModuleCallRefines program runtime projectionIds primitives shapes P
      callee.lowered.function callee.declaration callee.code := by
  intro arguments state entryState bodyState result typedArguments shaped bound execution
  refine ClightCallRun.of_heapBelowNext fun below => ?_
  have refined :=
    callsRefineShapedWith_closeCalls (fun _ _ _ _ _ _ _ _ weaken run => run.mono weaken)
      primitiveRuns bodies
  have restricted :=
    HeapInvariant.exec_shapedCalls (primitives := primitives.closeCalls P) literal
      ⟨boxing.box, boxing.unbox⟩ (closedCall_callsShaped literal boxing primitiveCalls module)
      execution checked (HeapInvariant.bindParams_enter shaped below bound)
  exact ready.clightCallRun callee checkedProgramInput baseContext_eq
    (R := shapedCalls P signature (primitives.closeCalls P).call)
    (fun _ _ _ _ _ call => call.1) (refined.imp fun _ _ _ _ _ _ _ ran => ran.1)
    (refined.imp fun _ _ _ _ _ _ _ ran => ran.2) shaped below
    ((Source.bindParams_withCall
        (rt := Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P)))
        (shapedCalls P signature (primitives.closeCalls P).call) _ _ _).trans
      ((Source.bindParams_withCall
        (rt := Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P)))
        (primitives.closeCalls P).call _ _ _).symm.trans bound))
    (SourceStateTyped.of_bindParams callee.parameterTypes typedArguments
      (SourceStateTyped.enter _ _) bound)
    restricted

/--
**A shaped body over a module with shaped members refines under the closed calls of the module
(compiler IR → C refinement).** Let the bodies of the module `P` pass `codeShapeOk` under `signature`
(`module`), with the concrete literal and boxing relations of `primitives` with the partial
applications at the arities of `P` and shaped primitive calls (`primitiveCalls`), let every
declaration of `P` be an `EntriesCallee` or a `ShapedCallee` of `functions` over those primitives
(`members`), and let the calls of `primitives` on shaped arguments refine (`primitiveRuns`). When
the body of the generated function `callee` is certified over the same module (`ready`,
`ShapedBodyReady`) and passes `codeShapeOk` at its shape context (`checked`),
`callee.lowered.function` refines the body in the model of the closed calls of `P`
(`ShapedModuleCallRefines`): its run under the closed calls is a run under their calls on shaped
arguments (`HeapInvariant.exec_shapedCalls`), which refine by the call knot on shaped arguments
(`callsRefineShapedWith_closeCalls`). The declaration of `callee` need not be one of `P`.
-/
theorem shapedModuleCallRefines_of_members
    (callee : GeneratedCallee program runtime)
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    (literal :
      Runtime.LiteralRefinement (primitives.withPartialApply (GlobalInfo.ofDecls P))
        RuntimeLimits.lean64)
    (boxing : Runtime.BoxingRefinement (primitives.withPartialApply (GlobalInfo.ofDecls P)))
    (primitiveCalls : CallsShaped P signature primitives.call)
    (module : ModuleShaped P signature)
    (members :
      ∀ d ∈ P,
        EntriesCallee program runtime projectionIds P
            (primitives.withPartialApply (GlobalInfo.ofDecls P)) functions d ⊕
          ShapedCallee certified program runtime projectionIds P
            (primitives.withPartialApply (GlobalInfo.ofDecls P)) functions signature d)
    (primitiveRuns :
      CallsRefineShapedWith (BothRun (ClightCallRun program runtime projectionIds) P) P
        signature functions primitives.call)
    {resultShape : Option ObjectShape}
    (checked : codeShapeOk P signature shapes resultShape callee.code = true)
    (ready :
      ShapedBodyReady certified program runtime projectionIds P
        (primitives.withPartialApply (GlobalInfo.ofDecls P)) functions callee shapes
        callee.code) :
    ShapedModuleCallRefines program runtime projectionIds primitives shapes P
      callee.lowered.function callee.declaration callee.code :=
  shapedModuleCallRefines_of_bodies callee checkedProgramInput baseContext_eq literal boxing
    primitiveCalls module
    (bodiesRefineShaped_of_members checkedProgramInput literal boxing primitiveCalls module
      members)
    primitiveRuns checked ready

end ShapedBodyReady

namespace ScalarShapedReady

variable {shapes : ShapeContext} {claims : ClaimContext}

/--
**A body with scalar and `size_t` field reads over a module whose bodies refine on shaped
arguments refines under the closed calls of the module (compiler IR → C refinement).** Under the module
premises of `ShapedBodyReady.shapedModuleCallRefines_of_bodies` (`module`, `literal`, `boxing`,
`primitiveCalls`, `bodies`, `primitiveRuns`), when the body of the generated function `callee` is
certified by `ScalarShapedReady` over the same module at the shapes `shapes` and the claims
`claims` (`ready`) and passes `codeClaimShapeOk` at `shapes` and `claims` (`checked`),
`callee.lowered.function` refines the body in the model of the closed calls of `P`
(`ScalarShapedCallRefines`): its run under the closed calls is a run under their calls on shaped
arguments (`FieldInvariant.exec_shapedCalls`), which refine by `callsRefineShapedWith_closeCalls`.
A body that passes `codeShapeOk` passes `codeClaimShapeOk` at the claim context without claims
(`codeClaimShapeOk_of_codeShapeOk`). The declaration of `callee` need not be one of `P`.
-/
theorem moduleCallRefines_of_bodies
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
      BodiesRefineShapedWith (BothRun (ClightCallRun program runtime projectionIds) P) P
      signature
        (primitives.withPartialApply (GlobalInfo.ofDecls P)) functions)
    (primitiveRuns :
      CallsRefineShapedWith (BothRun (ClightCallRun program runtime projectionIds) P) P
        signature functions primitives.call)
    {resultShape : Option ObjectShape}
    (checked : codeClaimShapeOk P signature shapes claims resultShape callee.code = true)
    (ready :
      ScalarShapedReady certified program runtime projectionIds P
        (primitives.withPartialApply (GlobalInfo.ofDecls P)) functions callee shapes claims
        callee.code) :
    ScalarShapedCallRefines program runtime projectionIds primitives shapes claims P
      callee.lowered.function callee.declaration callee.code := by
  intro arguments state entryState bodyState result typedArguments shaped claimed bound
    execution
  refine ReadyCallRun.of_heapBelowNext fun below => ?_
  have refined :=
    callsRefineShapedWith_closeCalls (fun _ _ _ _ _ _ _ _ weaken run => run.mono weaken)
      primitiveRuns bodies
  have restricted :=
    FieldInvariant.exec_shapedCalls (primitives := primitives.closeCalls P) literal
      ⟨boxing.box, boxing.unbox⟩ (closedCall_callsShaped literal boxing primitiveCalls module)
      execution checked (FieldInvariant.bindParams_enter shaped claimed below bound)
  have shapedBound :
      bindParams
          (Runtime.model
            { primitives.withPartialApply (GlobalInfo.ofDecls P) with
              call := shapedCalls P signature (primitives.closeCalls P).call })
          callee.declaration.params.toList arguments (Source.Model.enter state) =
        some entryState :=
    (Source.bindParams_withCall
        (rt := Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P)))
        (shapedCalls P signature (primitives.closeCalls P).call) _ _ _).trans
      ((Source.bindParams_withCall
        (rt := Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P)))
        (primitives.closeCalls P).call _ _ _).symm.trans bound)
  exact ReadyCallRun.of_scalarHeapRecursive callee
    (primitives :=
      { primitives.withPartialApply (GlobalInfo.ofDecls P) with
        call := shapedCalls P signature (primitives.closeCalls P).call })
    (fun _ allocated _ _ _ =>
      ready.scalarHeapRecursive checkedProgramInput baseContext_eq
        (R := shapedCalls P signature (primitives.closeCalls P).call)
        (fun _ _ _ _ _ call => call.1) (refined.imp fun _ _ _ _ _ _ _ ran => ran.1)
        (refined.imp fun _ _ _ _ _ _ _ ran => ran.2) callee.returnTypesReady allocated)
    shapedBound
    (SourceStateTyped.of_bindParams callee.parameterTypes typedArguments
      (SourceStateTyped.enter _ _) bound)
    (FieldInvariant.bindParams_enter shaped claimed below bound) restricted

/-- **A body with scalar and `size_t` field reads over a module with shaped members refines under
the closed calls of the module (compiler IR → C refinement).** `moduleCallRefines_of_bodies` over a module every
declaration of which is an `EntriesCallee` or a `ShapedCallee` (`members`), whose bodies refine on
shaped arguments by `bodiesRefineShaped_of_members`. -/
theorem moduleCallRefines_of_members
    (callee : GeneratedCallee program runtime)
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    (literal :
      Runtime.LiteralRefinement (primitives.withPartialApply (GlobalInfo.ofDecls P))
        RuntimeLimits.lean64)
    (boxing : Runtime.BoxingRefinement (primitives.withPartialApply (GlobalInfo.ofDecls P)))
    (primitiveCalls : CallsShaped P signature primitives.call)
    (module : ModuleShaped P signature)
    (members :
      ∀ d ∈ P,
        EntriesCallee program runtime projectionIds P
            (primitives.withPartialApply (GlobalInfo.ofDecls P)) functions d ⊕
          ShapedCallee certified program runtime projectionIds P
            (primitives.withPartialApply (GlobalInfo.ofDecls P)) functions signature d)
    (primitiveRuns :
      CallsRefineShapedWith (BothRun (ClightCallRun program runtime projectionIds) P) P
        signature functions primitives.call)
    {resultShape : Option ObjectShape}
    (checked : codeClaimShapeOk P signature shapes claims resultShape callee.code = true)
    (ready :
      ScalarShapedReady certified program runtime projectionIds P
        (primitives.withPartialApply (GlobalInfo.ofDecls P)) functions callee shapes claims
        callee.code) :
    ScalarShapedCallRefines program runtime projectionIds primitives shapes claims P
      callee.lowered.function callee.declaration callee.code :=
  moduleCallRefines_of_bodies callee checkedProgramInput baseContext_eq literal boxing
    primitiveCalls module
    (bodiesRefineShaped_of_members checkedProgramInput literal boxing primitiveCalls module members)
    primitiveRuns checked ready

end ScalarShapedReady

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
  (ShapeContext ClaimContext ShapeSignature ObjectShape codeShapeOk codeClaimShapeOk checkModule
    checkModule_sound)

namespace Closing

namespace Input

/-- The `ShapedCallee` of the declaration of an input on the line route (`LineCalleeReady`), in a
module `P` with the function map `functions`, over every checked program `program` and runtime
interface `runtime`: its generated callee is `ready.callee program runtime`, `functions` maps its
name to its Clight function (`lookup`), and its body is certified over that callee at the
parameter shapes `signature.locals` of its name (`bodyReady`, which
`BodyModule.validateShaped_sound` gives). -/
noncomputable def LineCalleeReady.shapedCallee {input : Input} (ready : input.LineCalleeReady)
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
    {signature : ShapeSignature}
    (lookup : functions input.declaration.name = some input.function)
    (bodyReady :
      ShapedBodyReady input.programCertificate program runtime projectionIds P primitives
        functions (ready.callee program runtime) (signature.locals input.declaration.name)
        input.code) :
    ShapedCallee input.programCertificate program runtime projectionIds P primitives functions
      signature input.declaration where
  callee := ready.callee program runtime
  declaration_eq := rfl
  baseContext_eq := rfl
  functionLookup := lookup
  ready := bodyReady

/-- The modeled externs refine over the members of a module linked with header-table functions
(`CallsRefine` at the function map `moduleLinkedFunctions members links`), at the program of the
inline-closure header of `input` and every runtime interface `runtime` and projection identifiers
`projectionIds`, when no member is named by a modeled extern (`notExtern`) and every link is a
`Header.ExternLink` (`linked`): the members' functions are not modeled externs, and the links
refine by `Header.callsRefine_externLinks`. -/
theorem primsRefine_moduleLinked (input : Input) (inline : input.inlineClosure = true)
    {members : List Input} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (runtime : Concrete.Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers) :
    CallsRefine (input.headerProgram inline) runtime projectionIds (members.map Input.declaration)
      (moduleLinkedFunctions members links) Source.Model.prims.call := by
  have undeclared : ∀ d ∈ members.map Input.declaration, d.name ∉ Source.primNames := by
    intro d declarationMem
    obtain ⟨other, otherMem, rfl⟩ := List.mem_map.mp declarationMem
    exact notExtern other otherMem
  obtain ⟨header⟩ := input.headerCertificates.2
  rw [moduleLinkedFunctions_eq_or]
  exact CallsRefine.or
    (CallsRefine.of_eq_none fun _ _ _ _ _ primitive =>
      moduleFunctions_eq_none_of_mem_primNames notExtern
        (Source.Model.Prim.mem_primNames primitive))
    ((Header.callsRefine_externLinks input.programCertificate (input.headerProgram inline) rfl
      header runtime projectionIds linked undeclared).mono fun _ _ _ _ _ call => call)

/-- The modeled externs refine over the members of a module linked with header-table functions
in both forms (`BothRun`): `primsRefine_moduleLinked`, where no member has the name of a modeled
extern (`primsCall_outside`). -/
theorem primsBoth_moduleLinked (input : Input) (inline : input.inlineClosure = true)
    {members : List Input} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (runtime : Concrete.Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers) :
    CallsRefineWith
      (BothRun (ClightCallRun (input.headerProgram inline) runtime projectionIds)
        (members.map Input.declaration))
      (members.map Input.declaration) (moduleLinkedFunctions members links)
      Source.Model.prims.call :=
  CallsRefineWith.both
    (primsCall_outside fun _ declarationMem => by
      obtain ⟨other, otherMem, rfl⟩ := List.mem_map.mp declarationMem
      exact notExtern other otherMem)
    (primsRefine_moduleLinked input inline links linked notExtern runtime projectionIds)

/-- **The declaration of a member is the only one of the module with its name.** When the
members `members` have distinct names (`namesNodup`), every declaration of
`members.map Input.declaration` with the name of the declaration of the member `member` is that
declaration (`eq_of_mem_of_map_nodup`). -/
theorem declaration_unique {members : List Input}
    (namesNodup : (members.map fun member => member.declaration.name).Nodup) {member : Input}
    (mem : member ∈ members) :
    ∀ d ∈ members.map Input.declaration, d.name = member.declaration.name →
      d = member.declaration := by
  intro d declarationMem named
  obtain ⟨other, otherMem, rfl⟩ := List.mem_map.mp declarationMem
  exact congrArg Input.declaration (eq_of_mem_of_map_nodup namesNodup otherMem mem named)

/--
**The bodies of a module linked with header-table functions, some of whose members are self tail
recursive, refine on shaped arguments.** Let `input` be an input evaluated with the inline-closure
header (`inline`), `links` a list of extern names with Clight functions, each a
`Header.ExternLink` (`linked`), and `members` inputs of C definitions, none named by a modeled
extern (`notExtern`), whose bodies pass `checkModule` under the shape signature `signature`
(`moduleChecked`), which claims no result shape for the modeled externs (`primResults`). Let the
declaration of each self tail recursive callee `f` of `tails` be the only declaration of the
members with its name (`unique`, which `declaration_unique` gives for distinct member names), let
the function map `moduleLinkedFunctions members links` send its name to its lowered function
(`mapped`), let its located body hold on shaped entries (`tailsReady`,
`SelfTailCallee.ShapedModuleBody`, which `SelfTailCallee.shapedModuleBody_of_ready` gives from the
shaped validator with self tail calls), and let every other member be an `EntriesCallee` or a
`ShapedCallee` (`callees`), over `input.headerProgram inline` and `input.headerRuntime inline` at
the generated-main projection identifiers. Then the bodies of the members refine on shaped
arguments over the top-half primitives with the partial applications at the arities of the module
(`BodiesRefineShapedWith`), by `SelfTailCallee.bodiesRefineShaped_of_tails` over
`bodiesRefineShaped_except_of_members`: the primitive calls refine over the links
(`primsRefine_moduleLinked`) and answer no call of a name of `tails`
(`SelfTailCallee.notPrimitive`).
-/
theorem bodiesRefineShaped_of_tails_linked (input : Input)
    (inline : input.inlineClosure = true) {members : List Input} {signature : ShapeSignature}
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (tails : List (SelfTailCallee (input.headerProgram inline) (input.headerRuntime inline)))
    (tailsReady :
      ∀ f ∈ tails,
        f.ShapedModuleBody Program.GeneratedMainInlineHeader.identifiers.projection
          (members.map Input.declaration) signature
          (Source.Model.prims.withPartialApply
            (GlobalInfo.ofDecls (members.map Input.declaration)))
          (moduleLinkedFunctions members links))
    (unique :
      ∀ f ∈ tails, ∀ d ∈ members.map Input.declaration, d.name = f.callee.declaration.name →
        d = f.callee.declaration)
    (mapped :
      ∀ f ∈ tails,
        moduleLinkedFunctions members links f.callee.declaration.name =
          some f.callee.lowered.function)
    (callees :
      ∀ member ∈ members, (∀ f ∈ tails, member.declaration.name ≠ f.callee.declaration.name) →
        Nonempty
          (EntriesCallee (input.headerProgram inline) (input.headerRuntime inline)
              Program.GeneratedMainInlineHeader.identifiers.projection
              (members.map Input.declaration)
              (Source.Model.prims.withPartialApply
                (GlobalInfo.ofDecls (members.map Input.declaration)))
              (moduleLinkedFunctions members links) member.declaration ⊕
            ShapedCallee input.programCertificate (input.headerProgram inline)
              (input.headerRuntime inline) Program.GeneratedMainInlineHeader.identifiers.projection
              (members.map Input.declaration)
              (Source.Model.prims.withPartialApply
                (GlobalInfo.ofDecls (members.map Input.declaration)))
              (moduleLinkedFunctions members links) signature member.declaration))
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (primResults : ∀ name ∈ Source.primNames, signature.result name = none)
    (moduleChecked : checkModule (members.map Input.declaration) signature = true)
    :
    BodiesRefineShapedWith
      (BothRun
        (ClightCallRun (input.headerProgram inline) (input.headerRuntime inline)
          Program.GeneratedMainInlineHeader.identifiers.projection)
        (members.map Input.declaration))
      (members.map Input.declaration) signature
      (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls (members.map Input.declaration)))
      (moduleLinkedFunctions members links) :=
  SelfTailCallee.bodiesRefineShaped_of_tails tails (fun _ _ _ _ evaluation => evaluation)
    ⟨fun _ _ _ _ _ evaluation => evaluation, fun _ _ _ _ _ evaluation => evaluation⟩
    (CertiLean.Simulation.Concrete.Heap.CallsShaped.prim primResults)
    (checkModule_sound moduleChecked) tailsReady
    (bodiesRefineShaped_except_of_members (certified := input.programCertificate) rfl
      (fun _ _ _ _ evaluation => evaluation)
      ⟨fun _ _ _ _ _ evaluation => evaluation, fun _ _ _ _ _ evaluation => evaluation⟩
      (CertiLean.Simulation.Concrete.Heap.CallsShaped.prim primResults)
      (checkModule_sound moduleChecked) (fun d => ∀ f ∈ tails, d.name ≠ f.callee.declaration.name)
      (fun declaration declarationMem others => Classical.choice (by
        obtain ⟨other, otherMem, rfl⟩ := List.mem_map.mp declarationMem
        exact callees other otherMem others)))
    (CallsRefineWith.shaped (primsBoth_moduleLinked input inline links linked notExtern _ _))
    (fun f _ _ _ _ _ primitive => f.notPrimitive (Source.Model.Prim.mem_primNames primitive))
    unique mapped

/--
**The module route for a body with object `cases` over members that need shaped arguments, some
of them self tail recursive, linked with header-table functions (compiler IR → C refinement).** Under the
premises of `shapedModuleCallRefines_of_members_linked`, where only the members not named by the
self tail recursive callees `tails` need be `EntriesCallee`s or `ShapedCallee`s (`callees`): the
declaration of each `f` of `tails` is the only declaration of the members with its name (`unique`,
which `declaration_unique` gives for distinct member names), the function map sends its name to
its lowered function (`mapped`), and its located body holds on shaped entries (`tailsReady`,
`SelfTailCallee.ShapedModuleBody`, which `SelfTailCallee.shapedModuleBody_of_ready` gives from the
shaped validator with self tail calls). The Clight function of the input refines its body in the
model of the closed calls of the members (`ShapedModuleCallRefines`), by
`ShapedBodyReady.shapedModuleCallRefines_of_bodies`: the bodies of the members refine on shaped
arguments (`bodiesRefineShaped_of_tails_linked`) and the primitive calls refine over the links
(`primsRefine_moduleLinked`). The declaration of `input` need not be one of the members.
-/
theorem shapedModuleCallRefines_of_tails_linked (input : Input)
    (inline : input.inlineClosure = true) {members : List Input} {signature : ShapeSignature}
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (tails : List (SelfTailCallee (input.headerProgram inline) (input.headerRuntime inline)))
    (tailsReady :
      ∀ f ∈ tails,
        f.ShapedModuleBody Program.GeneratedMainInlineHeader.identifiers.projection
          (members.map Input.declaration) signature
          (Source.Model.prims.withPartialApply
            (GlobalInfo.ofDecls (members.map Input.declaration)))
          (moduleLinkedFunctions members links))
    (unique :
      ∀ f ∈ tails, ∀ d ∈ members.map Input.declaration, d.name = f.callee.declaration.name →
        d = f.callee.declaration)
    (mapped :
      ∀ f ∈ tails,
        moduleLinkedFunctions members links f.callee.declaration.name =
          some f.callee.lowered.function)
    (callees :
      ∀ member ∈ members, (∀ f ∈ tails, member.declaration.name ≠ f.callee.declaration.name) →
        Nonempty
          (EntriesCallee (input.headerProgram inline) (input.headerRuntime inline)
              Program.GeneratedMainInlineHeader.identifiers.projection
              (members.map Input.declaration)
              (Source.Model.prims.withPartialApply
                (GlobalInfo.ofDecls (members.map Input.declaration)))
              (moduleLinkedFunctions members links) member.declaration ⊕
            ShapedCallee input.programCertificate (input.headerProgram inline)
              (input.headerRuntime inline) Program.GeneratedMainInlineHeader.identifiers.projection
              (members.map Input.declaration)
              (Source.Model.prims.withPartialApply
                (GlobalInfo.ofDecls (members.map Input.declaration)))
              (moduleLinkedFunctions members links) signature member.declaration))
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
  rw [← code_eq] at ready shapeChecked
  have claim := ShapedBodyReady.shapedModuleCallRefines_of_bodies callee rfl baseContext_eq
    (primitives := Source.Model.prims) (P := members.map Input.declaration)
    (fun _ _ _ _ evaluation => evaluation)
    ⟨fun _ _ _ _ _ evaluation => evaluation, fun _ _ _ _ _ evaluation => evaluation⟩
    (CertiLean.Simulation.Concrete.Heap.CallsShaped.prim primResults)
    (checkModule_sound moduleChecked)
    (bodiesRefineShaped_of_tails_linked input inline links linked tails tailsReady unique mapped
      callees notExtern primResults moduleChecked)
    (CallsRefineWith.shaped (primsBoth_moduleLinked input inline links linked notExtern _ _))
    shapeChecked ready
  rw [declaration_eq, code_eq, lowered_eq] at claim
  exact claim

/--
**The module route for a body with object `cases` over members that need shaped arguments,
linked with header-table functions (compiler IR → C refinement).** Let `input` be an input evaluated with the
inline-closure header (`inline`), `links` a list of extern names with Clight functions, each a
`Header.ExternLink` (`linked`), and `members` inputs of C definitions whose certificates are that
of `input`, each an `EntriesCallee` or a `ShapedCallee` under the shape signature `signature` of the
module `members.map Input.declaration` at the function map `moduleLinkedFunctions members links`, over `input.headerProgram
inline` and `input.headerRuntime inline` at the generated-main projection identifiers, with the
top-half primitives with the partial applications at the arities of the module (`callees`), none
named by a modeled extern (`notExtern`). Let `signature` claim no result shape for the modeled
externs (`primResults`) and the bodies of the members pass `checkModule` under it
(`moduleChecked`). For every generated callee with the base context, declaration, body and
lowering of the input, whose body passes `codeShapeOk` at the shape context `shapes`
(`shapeChecked`) and `BodyModule.validateShaped` (`checked`) as in
`shapedModuleCallRefines_of_validateShaped`, the Clight function of the input refines its body in
the model of the closed calls of the members (`ShapedModuleCallRefines`):
`shapedModuleCallRefines_of_tails_linked` with no self tail recursive member. The declaration of
`input` need not be one of the members.
-/
theorem shapedModuleCallRefines_of_members_linked (input : Input)
    (inline : input.inlineClosure = true) {members : List Input} {signature : ShapeSignature}
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (callees :
      ∀ member ∈ members,
        Nonempty
          (EntriesCallee (input.headerProgram inline) (input.headerRuntime inline)
              Program.GeneratedMainInlineHeader.identifiers.projection
              (members.map Input.declaration)
              (Source.Model.prims.withPartialApply
                (GlobalInfo.ofDecls (members.map Input.declaration)))
              (moduleLinkedFunctions members links) member.declaration ⊕
            ShapedCallee input.programCertificate (input.headerProgram inline)
              (input.headerRuntime inline) Program.GeneratedMainInlineHeader.identifiers.projection
              (members.map Input.declaration)
              (Source.Model.prims.withPartialApply
                (GlobalInfo.ofDecls (members.map Input.declaration)))
              (moduleLinkedFunctions members links) signature member.declaration))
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
      BodyModule.validateShaped
          (BodyProfile.header input.programCertificate [] (input.inlineHeader_build_eq inline)
            (GlobalInfo.ofDecls (members.map Input.declaration)))
          module
          (some (ObjectTagLayer.header input.programCertificate []
            (input.inlineHeader_build_eq inline) (DataRuntimeIncludes.dataRuntime _ _ _).isScalar))
          shapes (members.map Input.declaration) none callee witness input.code = true) :
    ShapedModuleCallRefines (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection Source.Model.prims shapes
      (members.map Input.declaration) input.function input.declaration input.code :=
  shapedModuleCallRefines_of_tails_linked input inline links linked [] (List.forall_mem_nil _)
    (List.forall_mem_nil _) (List.forall_mem_nil _) (fun member mem _ => callees member mem)
    notExtern primResults moduleChecked module callee baseContext_eq declaration_eq code_eq
    lowered_eq shapeChecked checked

/-- `shapedModuleCallRefines_of_members_linked` with no link, at the function map
`moduleFunctions members` (`moduleLinkedFunctions_nil`): the module route for a body with object
`cases` over members that need shaped arguments (compiler IR → C refinement). -/
theorem shapedModuleCallRefines_of_members (input : Input)
    (inline : input.inlineClosure = true) {members : List Input} {signature : ShapeSignature}
    (callees :
      ∀ member ∈ members,
        Nonempty
          (EntriesCallee (input.headerProgram inline) (input.headerRuntime inline)
              Program.GeneratedMainInlineHeader.identifiers.projection
              (members.map Input.declaration)
              (Source.Model.prims.withPartialApply
                (GlobalInfo.ofDecls (members.map Input.declaration)))
              (moduleFunctions members) member.declaration ⊕
            ShapedCallee input.programCertificate (input.headerProgram inline)
              (input.headerRuntime inline) Program.GeneratedMainInlineHeader.identifiers.projection
              (members.map Input.declaration)
              (Source.Model.prims.withPartialApply
                (GlobalInfo.ofDecls (members.map Input.declaration)))
              (moduleFunctions members) signature member.declaration))
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (primResults : ∀ name ∈ Source.primNames, signature.result name = none)
    (moduleChecked : checkModule (members.map Input.declaration) signature = true)
    {shapes : ShapeContext}
    (module : BodyModule (input.headerProgram inline) (moduleFunctions members))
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
  have claim := shapedModuleCallRefines_of_members_linked input inline (members := members) (signature := signature) []
    (Header.externLinks_of_headerLinks Header.headerLinks_nil)
  rw [moduleLinkedFunctions_nil] at claim
  exact claim callees notExtern primResults moduleChecked module callee baseContext_eq
    declaration_eq code_eq lowered_eq shapeChecked checked

/--
**The module route for a body with scalar and `size_t` field reads over a module linked with
header-table functions whose bodies refine on shaped arguments (compiler IR → C refinement).** Let `input` be
an input evaluated with the inline-closure header (`inline`), `links` a list of extern names with
Clight functions, each a `Header.ExternLink` (`linked`), and `members` inputs of C definitions,
none named by a modeled extern (`notExtern`), whose bodies pass `checkModule` under the shape
signature `signature` (`moduleChecked`), which claims no result shape for the modeled externs
(`primResults`), and refine on shaped arguments over the top-half primitives with the partial
applications at the arities of the module at the function map `moduleLinkedFunctions members
links` (`bodies`, which `bodiesRefineShaped_of_tails_linked` gives). For every generated callee
with the base context, declaration, body and lowering of the input, whose body passes
`codeClaimShapeOk` at the shape context `shapes` and the claim context `claims` (`shapeChecked`)
and `BodyModule.validateScalarShaped` at `shapes` and `claims` (`checked`) as in
`scalarShapedModuleCallRefines_of_validateScalarShaped`, the Clight function of the input refines
its body in the model of the closed calls of the members over the top-half primitives, from every
caller memory with `ScalarHeapReady` (`ScalarShapedCallRefines`), by
`ScalarShapedReady.moduleCallRefines_of_bodies`, whose primitive calls refine over the links
(`primsRefine_moduleLinked`). The declaration of `input` need not be one of the members.
-/
theorem scalarShapedModuleCallRefines_of_bodies_linked (input : Input)
    (inline : input.inlineClosure = true) {members : List Input} {signature : ShapeSignature}
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (bodies :
      BodiesRefineShapedWith
        (BothRun
          (ClightCallRun (input.headerProgram inline) (input.headerRuntime inline)
            Program.GeneratedMainInlineHeader.identifiers.projection)
          (members.map Input.declaration))
        (members.map Input.declaration) signature
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls (members.map Input.declaration)))
        (moduleLinkedFunctions members links))
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (primResults : ∀ name ∈ Source.primNames, signature.result name = none)
    (moduleChecked : checkModule (members.map Input.declaration) signature = true)
    {shapes : ShapeContext} {claims : ClaimContext}
    (module : BodyModule (input.headerProgram inline) (moduleLinkedFunctions members links))
    (callee : GeneratedCallee (input.headerProgram inline) (input.headerRuntime inline))
    (baseContext_eq : callee.baseContext = input.resolved.context input.runtime)
    (declaration_eq : callee.declaration = input.declaration)
    (code_eq : callee.code = input.code)
    (lowered_eq : callee.lowered = input.lowered)
    {resultShape : Option ObjectShape}
    (shapeChecked :
      codeClaimShapeOk (members.map Input.declaration) signature shapes claims resultShape
        input.code = true)
    {witness : ScalarShapedWitness}
    (checked :
      BodyModule.validateScalarShaped false
          (BodyProfile.header input.programCertificate [] (input.inlineHeader_build_eq inline)
            (GlobalInfo.ofDecls (members.map Input.declaration)))
          module
          (some (ObjectTagLayer.header input.programCertificate []
            (input.inlineHeader_build_eq inline) (DataRuntimeIncludes.dataRuntime _ _ _).isScalar))
          (some ⟨GetterMembers.ofProgram input.programCertificate []
            (input.inlineHeader_build_eq inline)⟩)
          shapes claims (members.map Input.declaration) none none none callee
            witness input.code = true) :
    ScalarShapedCallRefines (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection Source.Model.prims shapes claims
      (members.map Input.declaration) input.function input.declaration input.code := by
  have ready := BodyModule.validateScalarShaped_sound (certified := input.programCertificate)
    witness input.code checked
  rw [← code_eq] at ready shapeChecked
  have claim := ScalarShapedReady.moduleCallRefines_of_bodies callee rfl baseContext_eq
    (primitives := Source.Model.prims) (P := members.map Input.declaration)
    (fun _ _ _ _ evaluation => evaluation)
    ⟨fun _ _ _ _ _ evaluation => evaluation, fun _ _ _ _ _ evaluation => evaluation⟩
    (CertiLean.Simulation.Concrete.Heap.CallsShaped.prim primResults)
    (checkModule_sound moduleChecked) bodies
    (CallsRefineWith.shaped (primsBoth_moduleLinked input inline links linked notExtern _ _))
    shapeChecked ready
  rw [declaration_eq, code_eq, lowered_eq] at claim
  exact claim

/--
**The closing theorem of a body with scalar and `size_t` field reads over members that need
shaped arguments, linked with header-table functions (compiler IR → C refinement).** Under the module premises
of `shapedModuleCallRefines_of_members_linked` (`links`, `linked`, `callees`, `notExtern`,
`primResults`, `moduleChecked`), for every generated callee with the base context, declaration,
body and lowering of the input, whose body passes `codeClaimShapeOk` at the shape context `shapes`
and the claim context `claims` (`shapeChecked`) and `BodyModule.validateScalarShaped` at `shapes`
and `claims` (`checked`) as in `scalarShapedModuleCallRefines_of_validateScalarShaped`, the Clight
function of the input refines its body in the model of the closed calls of the members over the
top-half primitives, from every caller memory with `ScalarHeapReady` (`ScalarShapedCallRefines`):
`scalarShapedModuleCallRefines_of_bodies_linked` over the bodies of
`bodiesRefineShaped_of_tails_linked` with no self tail recursive member. The declaration of
`input` need not be one of the members.
-/
theorem scalarShapedModuleCallRefines_of_members_linked (input : Input)
    (inline : input.inlineClosure = true) {members : List Input} {signature : ShapeSignature}
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (callees :
      ∀ member ∈ members,
        Nonempty
          (EntriesCallee (input.headerProgram inline) (input.headerRuntime inline)
              Program.GeneratedMainInlineHeader.identifiers.projection
              (members.map Input.declaration)
              (Source.Model.prims.withPartialApply
                (GlobalInfo.ofDecls (members.map Input.declaration)))
              (moduleLinkedFunctions members links) member.declaration ⊕
            ShapedCallee input.programCertificate (input.headerProgram inline)
              (input.headerRuntime inline) Program.GeneratedMainInlineHeader.identifiers.projection
              (members.map Input.declaration)
              (Source.Model.prims.withPartialApply
                (GlobalInfo.ofDecls (members.map Input.declaration)))
              (moduleLinkedFunctions members links) signature member.declaration))
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (primResults : ∀ name ∈ Source.primNames, signature.result name = none)
    (moduleChecked : checkModule (members.map Input.declaration) signature = true)
    {shapes : ShapeContext} {claims : ClaimContext}
    (module : BodyModule (input.headerProgram inline) (moduleLinkedFunctions members links))
    (callee : GeneratedCallee (input.headerProgram inline) (input.headerRuntime inline))
    (baseContext_eq : callee.baseContext = input.resolved.context input.runtime)
    (declaration_eq : callee.declaration = input.declaration)
    (code_eq : callee.code = input.code)
    (lowered_eq : callee.lowered = input.lowered)
    {resultShape : Option ObjectShape}
    (shapeChecked :
      codeClaimShapeOk (members.map Input.declaration) signature shapes claims resultShape
        input.code = true)
    {witness : ScalarShapedWitness}
    (checked :
      BodyModule.validateScalarShaped false
          (BodyProfile.header input.programCertificate [] (input.inlineHeader_build_eq inline)
            (GlobalInfo.ofDecls (members.map Input.declaration)))
          module
          (some (ObjectTagLayer.header input.programCertificate []
            (input.inlineHeader_build_eq inline) (DataRuntimeIncludes.dataRuntime _ _ _).isScalar))
          (some ⟨GetterMembers.ofProgram input.programCertificate []
            (input.inlineHeader_build_eq inline)⟩)
          shapes claims (members.map Input.declaration) none none none callee
            witness input.code = true) :
    ScalarShapedCallRefines (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection Source.Model.prims shapes claims
      (members.map Input.declaration) input.function input.declaration input.code :=
  scalarShapedModuleCallRefines_of_bodies_linked input inline links linked
    (bodiesRefineShaped_of_tails_linked input inline links linked [] (List.forall_mem_nil _)
      (List.forall_mem_nil _) (List.forall_mem_nil _) (fun member mem _ => callees member mem)
      notExtern primResults moduleChecked)
    notExtern primResults moduleChecked module callee baseContext_eq declaration_eq code_eq
    lowered_eq shapeChecked checked

/-- `scalarShapedModuleCallRefines_of_members_linked` with no link, at the function map
`moduleFunctions members` (`moduleLinkedFunctions_nil`): the closing theorem of a body with scalar
and `size_t` field reads over members that need shaped arguments (compiler IR → C refinement). -/
theorem scalarShapedModuleCallRefines_of_members (input : Input)
    (inline : input.inlineClosure = true) {members : List Input} {signature : ShapeSignature}
    (callees :
      ∀ member ∈ members,
        Nonempty
          (EntriesCallee (input.headerProgram inline) (input.headerRuntime inline)
              Program.GeneratedMainInlineHeader.identifiers.projection
              (members.map Input.declaration)
              (Source.Model.prims.withPartialApply
                (GlobalInfo.ofDecls (members.map Input.declaration)))
              (moduleFunctions members) member.declaration ⊕
            ShapedCallee input.programCertificate (input.headerProgram inline)
              (input.headerRuntime inline) Program.GeneratedMainInlineHeader.identifiers.projection
              (members.map Input.declaration)
              (Source.Model.prims.withPartialApply
                (GlobalInfo.ofDecls (members.map Input.declaration)))
              (moduleFunctions members) signature member.declaration))
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (primResults : ∀ name ∈ Source.primNames, signature.result name = none)
    (moduleChecked : checkModule (members.map Input.declaration) signature = true)
    {shapes : ShapeContext} {claims : ClaimContext}
    (module : BodyModule (input.headerProgram inline) (moduleFunctions members))
    (callee : GeneratedCallee (input.headerProgram inline) (input.headerRuntime inline))
    (baseContext_eq : callee.baseContext = input.resolved.context input.runtime)
    (declaration_eq : callee.declaration = input.declaration)
    (code_eq : callee.code = input.code)
    (lowered_eq : callee.lowered = input.lowered)
    {resultShape : Option ObjectShape}
    (shapeChecked :
      codeClaimShapeOk (members.map Input.declaration) signature shapes claims resultShape
        input.code = true)
    {witness : ScalarShapedWitness}
    (checked :
      BodyModule.validateScalarShaped false
          (BodyProfile.header input.programCertificate [] (input.inlineHeader_build_eq inline)
            (GlobalInfo.ofDecls (members.map Input.declaration)))
          module
          (some (ObjectTagLayer.header input.programCertificate []
            (input.inlineHeader_build_eq inline) (DataRuntimeIncludes.dataRuntime _ _ _).isScalar))
          (some ⟨GetterMembers.ofProgram input.programCertificate []
            (input.inlineHeader_build_eq inline)⟩)
          shapes claims (members.map Input.declaration) none none none callee
            witness input.code = true) :
    ScalarShapedCallRefines (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection Source.Model.prims shapes claims
      (members.map Input.declaration) input.function input.declaration input.code := by
  have claim := scalarShapedModuleCallRefines_of_members_linked input inline (members := members) (signature := signature) []
    (Header.externLinks_of_headerLinks Header.headerLinks_nil)
  rw [moduleLinkedFunctions_nil] at claim
  exact claim callees notExtern primResults moduleChecked module callee baseContext_eq
    declaration_eq code_eq lowered_eq shapeChecked checked

end Input

end Closing

end CertiLean.EndToEnd
