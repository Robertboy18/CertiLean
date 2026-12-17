/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Closure.OwnedPapCases
import CertiLean.Simulation.Concrete.Closure.OwnedCallCheckAt

/-!
# Owned calls of tag-reading callees, to the closure blocks of the pointed code maps

`ClosureOwnedBodyReady.papCallNodeCases` certifies the call of a callee whose body is one `cases`
block on parameters of object type at the default last index, so the caller's body says nothing
about the closure blocks after the call. This module certifies the same call node at the last
index `PointedClosureRelation` of the caller's context, the index of
`ClosureOwnedBodyReady.ofCheckCallAt`:

* `CountedClightCallRunAboveTo.of_wellFormed`: a call run that holds whenever the source state is
  well formed holds; the world relation of every caller memory gives that.
* `ClosureOwnedBodyReady.papCallNodeTaggedAt`: the owned call node at `PointedClosureRelation` of
  a callee whose arguments at its tagged parameters carry their tags in every well-formed state
  where the callee runs (`tags`), from `ClosureOwnedCallsRefineAt` at the code maps that point at
  the emitted C function of every function of the caller and the callee's body certified at the
  last index `after target`; the run is `ClosureOwnedCallsRefineAt.ownedPapCallRunTagged`.
* `ClosureOwnedBodyReady.papCallNodeCasesAt`: its instance at a callee that is one `cases` block,
  with the tags from `ObjectTagDiscriminant.keptTags_of_closedCall_cases`.

All results hold for every program, runtime, module, callee, state and body.
Claim level (1).
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

open CertiLean.Runtime in
/-- A call run from `state` that holds whenever `state` is well formed holds: the world relation of
every caller memory (`AllocationStateRelation.sourceWellFormed`) gives it. -/
theorem CountedClightCallRunAboveTo.of_wellFormed
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {good after : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {function : Clight.Function}
    {resultTyped : CertiLean.Runtime.Value → Prop} {headroom finalHeadroom : Nat}
    {arguments : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (run : state.WellFormed RuntimeLimits.lean64 →
      CountedClightCallRunAboveTo above good after program runtime projectionIds function
        resultTyped headroom finalHeadroom arguments state finalState result) :
    CountedClightCallRunAboveTo above good after program runtime projectionIds function
      resultTyped headroom finalHeadroom arguments state finalState result := by
  intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary aboveHolds relation
  exact run relation.sourceWellFormed reserved allocation memory argumentValues caller
    callerLocals callerTemps continuation temporary aboveHolds relation

namespace ClosureOwnedBodyReady

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified :
    Program.Certificate moduleName declarationNames output resolved runtimeBoundary
      LP64ClightContext.context runtimeHeader main}
  {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
  {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
  {callee : GeneratedCallee program runtime} {paps : List Name}

/-- The owned call node with pointers (`papCallNode`) at the last index `PointedClosureRelation`
of the caller's context, for a callee `target` whose arguments at the parameters that `tagged`
selects carry their tags in every well-formed state from which `target` runs (`tags`): when the
closed calls of `P` are `ClosureOwnedCallsRefine` at every code map whose closure applications
refine (`refines`), also `ClosureOwnedCallsRefineAt` at a last index `after` at those code maps
that point at the emitted C function of every function of the caller `callee` (`refinesAt`), and
the body of `target` is certified at `after target` at the tagged locals (`ready`), the node is
certified, with the run of `ClosureOwnedCallsRefineAt.ownedPapCallRunTagged` in every well-formed
state (`CountedClightCallRunAboveTo.of_wellFormed`). For every program, runtime, module, callee,
body and last index `after`. -/
theorem papCallNodeTaggedAt {targets : Name → Option Clight.Function}
    {declaration : LetDecl .impure} {next : Code .impure} {counted : Bool}
    {owned borrowed : List FVarId} {room : Nat}
    {after :
      GeneratedCallee program runtime → (Name → Value) → BlockAllocation → Runtime.State →
        Memory.State → Prop}
    (refines :
      ∀ {code : Name → Value},
        CountedApplicationsRefine runtime projectionIds code primitives.applyClosure 0 →
        (∀ {closureValue : Runtime.Value} {values : List Runtime.Value}
          {state finalState : Runtime.State} {result : Runtime.Value},
          primitives.applyClosure closureValue values state finalState result →
            result.IsObject) →
        ClosureOwnedCallsRefine certified program runtime projectionIds P primitives functions
          code paps
          (Source.closedCall (rt := Runtime.model primitives) P primitives.call
            Source.Model.enter Source.Model.leave))
    (refinesAt :
      ∀ {code : Name → Value},
        CountedApplicationsRefine runtime projectionIds code primitives.applyClosure 0 →
        (∀ {closureValue : Runtime.Value} {values : List Runtime.Value}
          {state finalState : Runtime.State} {result : Runtime.Value},
          primitives.applyClosure closureValue values state finalState result →
            result.IsObject) →
        (∀ {f : Name} {info : Direct.FunctionInfo}
          (source :
            PartialApplicationSourceFunction callee.directContext LP64ClightContext.context f
              info)
          block, (clightModel program runtime).findSymbol source.identifier = some block →
            code f = .pointer block Offset.zero) →
        ClosureOwnedCallsRefineAt certified program runtime projectionIds P primitives functions
          code paps
          (Source.closedCall (rt := Runtime.model primitives) P primitives.call
            Source.Model.enter Source.Model.leave)
          after)
    (calleeBase : callee.baseContext = resolved.context runtimeBoundary)
    (target : GeneratedCallee program runtime) (keep tagged : Param .impure → Bool)
    {targetRoom : Nat}
    (member : target.declaration ∈ P)
    (paramsNodup : (target.declaration.params.toList.map fun param => param.fvarId.name).Nodup)
    (baseContext_eq : target.baseContext = resolved.context runtimeBoundary)
    (ready :
      ClosureCasesReady certified program runtime projectionIds P primitives functions target paps
        ((target.declaration.params.toList.filter keep).map Param.fvarId) [] targetRoom
        ((target.declaration.params.toList.filter tagged).map Param.fvarId) [] target.code
        (after target))
    (roomFit : targetRoom ≤ room)
    (nextReady :
      CalleeBodyReadyAt certified program runtime projectionIds P primitives functions callee
        counted [] next)
    (leaf : ClosureLeafReady primitives next)
    (notPrimitive : ∀ {values : List Runtime.Value} {state finalState : Runtime.State}
      {result : Runtime.Value},
      ¬ primitives.call target.declaration.name values state finalState result)
    (tags :
      ∀ {values : List Runtime.Value} {state finalState : Runtime.State} {result : Runtime.Value},
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave target.declaration.name values state finalState result →
        ParametersTyped target.declaration.params.toList values →
        state.WellFormed RuntimeLimits.lean64 →
        ∀ value ∈ keptArguments tagged target.declaration.params.toList values,
          ObjectTagDiscriminant state value)
    (call : CallLet program callee.directContext callee.lowered.function targets declaration)
    (notTail : Direct.isTailCall callee.directContext (.let declaration next) = false)
    (variables : ∀ argument ∈ call.arguments.toList, argument ≠ .erased)
    (name_eq : target.declaration.name = call.name)
    (function_eq : target.lowered.function = call.function)
    (parameterTypes :
      CallParameterTypes callee.directContext call.arguments.toList
        target.declaration.params.toList)
    (fewer :
      ∀ {sourceState : Runtime.State} {values : List Runtime.Value},
        EvalArgs (Runtime.model primitives) sourceState call.arguments.toList values →
        ParametersTyped target.declaration.params.toList values →
        ∀ value, (keptArguments keep target.declaration.params.toList values).count value ≤
          (owned.filterMap sourceState.read).count value)
    (resultType :
      ∀ value, GeneratedValueType value target.declaration.type →
        GeneratedValueType value declaration.type) :
    ClosureOwnedBodyReady certified program runtime projectionIds P primitives functions callee
      paps owned borrowed room (.let declaration next)
      (PointedClosureRelation program runtime callee.directContext) := by
  refine .ownedPapCall call notTail variables ?_ nextReady leaf
  intro code applications resultsObjects codePointers sourceState evaluatedState values result
    holds fits sourceTyped evaluation closed
  have typed := parameterTypes.parametersTyped sourceTyped evaluation
  have closedTarget :
      Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
        Source.Model.leave target.declaration.name values sourceState evaluatedState result := by
    rw [name_eq]
    exact closed
  refine ⟨closedCall_reads notPrimitive closedTarget,
    CountedClightCallRunAboveTo.of_wellFormed fun wellFormed => ?_⟩
  exact (ClosureOwnedCallsRefineAt.ownedPapCallRunTagged refines refinesAt target keep tagged
    member paramsNodup baseContext_eq ready calleeBase name_eq function_eq parameterTypes fewer
    roomFit resultType applications resultsObjects codePointers holds fits sourceTyped evaluation
    (tags closedTarget typed wellFormed) closed).2

/-- `papCallNodeCases` at the last index `PointedClosureRelation` of the caller's context
(`papCallNodeTaggedAt`): under its premises, when the closed calls of `P` are also
`ClosureOwnedCallsRefineAt` at a last index `after` at every code map whose closure applications
refine and which points at the emitted C function of every function of the caller `callee`
(`refinesAt`) and the body of `target` is certified at `after target` (`ready`), the owned call
node is certified at `PointedClosureRelation program runtime callee.directContext`, with the tags
of the arguments from the callee's own run
(`ObjectTagDiscriminant.keptTags_of_closedCall_cases`). For every program, runtime, module,
callee, body and last index `after`. -/
theorem papCallNodeCasesAt {cases : Cases .impure} {targets : Name → Option Clight.Function}
    {declaration : LetDecl .impure} {next : Code .impure} {counted : Bool}
    {owned borrowed : List FVarId} {room : Nat}
    {after :
      GeneratedCallee program runtime → (Name → Value) → BlockAllocation → Runtime.State →
        Memory.State → Prop}
    (refines :
      ∀ {code : Name → Value},
        CountedApplicationsRefine runtime projectionIds code primitives.applyClosure 0 →
        (∀ {closureValue : Runtime.Value} {values : List Runtime.Value}
          {state finalState : Runtime.State} {result : Runtime.Value},
          primitives.applyClosure closureValue values state finalState result →
            result.IsObject) →
        ClosureOwnedCallsRefine certified program runtime projectionIds P primitives functions
          code paps
          (Source.closedCall (rt := Runtime.model primitives) P primitives.call
            Source.Model.enter Source.Model.leave))
    (refinesAt :
      ∀ {code : Name → Value},
        CountedApplicationsRefine runtime projectionIds code primitives.applyClosure 0 →
        (∀ {closureValue : Runtime.Value} {values : List Runtime.Value}
          {state finalState : Runtime.State} {result : Runtime.Value},
          primitives.applyClosure closureValue values state finalState result →
            result.IsObject) →
        (∀ {f : Name} {info : Direct.FunctionInfo}
          (source :
            PartialApplicationSourceFunction callee.directContext LP64ClightContext.context f
              info)
          block, (clightModel program runtime).findSymbol source.identifier = some block →
            code f = .pointer block Offset.zero) →
        ClosureOwnedCallsRefineAt certified program runtime projectionIds P primitives functions
          code paps
          (Source.closedCall (rt := Runtime.model primitives) P primitives.call
            Source.Model.enter Source.Model.leave)
          after)
    (calleeBase : callee.baseContext = resolved.context runtimeBoundary)
    (target : GeneratedCallee program runtime) (keep : Param .impure → Bool) {targetRoom : Nat}
    (member : target.declaration ∈ P)
    (paramsNodup : (target.declaration.params.toList.map fun param => param.fvarId.name).Nodup)
    (baseContext_eq : target.baseContext = resolved.context runtimeBoundary)
    (ready :
      ClosureCasesReady certified program runtime projectionIds P primitives functions target paps
        ((target.declaration.params.toList.filter keep).map Param.fvarId) [] targetRoom
        ((target.declaration.params.toList.filter (discriminantTagged cases.discr)).map
          Param.fvarId) [] target.code (after target))
    (roomFit : targetRoom ≤ room)
    (nextReady :
      CalleeBodyReadyAt certified program runtime projectionIds P primitives functions callee
        counted [] next)
    (leaf : ClosureLeafReady primitives next)
    (nodup : (P.map (·.name)).Nodup) (body_eq : target.code = .cases cases)
    (checked : ctorAltsCheck cases.alts.toList = true)
    (notPrimitive : ∀ {values : List Runtime.Value} {state finalState : Runtime.State}
      {result : Runtime.Value},
      ¬ primitives.call target.declaration.name values state finalState result)
    (call : CallLet program callee.directContext callee.lowered.function targets declaration)
    (notTail : Direct.isTailCall callee.directContext (.let declaration next) = false)
    (variables : ∀ argument ∈ call.arguments.toList, argument ≠ .erased)
    (name_eq : target.declaration.name = call.name)
    (function_eq : target.lowered.function = call.function)
    (parameterTypes :
      CallParameterTypes callee.directContext call.arguments.toList
        target.declaration.params.toList)
    (fewer :
      ∀ {sourceState : Runtime.State} {values : List Runtime.Value},
        EvalArgs (Runtime.model primitives) sourceState call.arguments.toList values →
        ParametersTyped target.declaration.params.toList values →
        ∀ value, (keptArguments keep target.declaration.params.toList values).count value ≤
          (owned.filterMap sourceState.read).count value)
    (resultType :
      ∀ value, GeneratedValueType value target.declaration.type →
        GeneratedValueType value declaration.type) :
    ClosureOwnedBodyReady certified program runtime projectionIds P primitives functions callee
      paps owned borrowed room (.let declaration next)
      (PointedClosureRelation program runtime callee.directContext) :=
  papCallNodeTaggedAt refines refinesAt calleeBase target keep (discriminantTagged cases.discr)
    member paramsNodup baseContext_eq ready roomFit nextReady leaf notPrimitive
    (fun closedTarget typed wellFormed =>
      ObjectTagDiscriminant.keptTags_of_closedCall_cases member nodup paramsNodup
        (target.value.trans (congrArg DeclValue.code body_eq))
        (constructors_of_ctorAltsCheck checked) notPrimitive (discriminantTagged cases.discr)
        (taggedDiscriminant_of_discriminantTagged cases.discr _) closedTarget typed wellFormed)
    call notTail variables name_eq function_eq parameterTypes fewer resultType

end ClosureOwnedBodyReady

end CertiLean.CompCert.V318.Concrete.Runtime
