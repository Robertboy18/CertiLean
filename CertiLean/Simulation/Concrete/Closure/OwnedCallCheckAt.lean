/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Closure.OwnedCallCheck
import CertiLean.Simulation.Concrete.Closure.OwnedCallsAt
import CertiLean.Simulation.Concrete.Closure.ObjTagAfter
import CertiLean.Simulation.Concrete.Closure.OwnedPapCall

/-!
# Owned calls that give the closure blocks back to the caller

`ClosureOwnedBodyReady.ownedCall` takes the runs of the call at every code map whose closure
applications refine, and they end at the last index `after` of the certificate at that code map.
At the closure heap relation of the code map they need the calls at that relation, which
`ClosureOwnedCallsRefineAt` gives only at code maps that point at the emitted C function of every
function. This module certifies owned calls at the last index that asks for the closure heap
relation at exactly those code maps:

* `PointedClosureRelation program runtime directContext code`: the closure heap relation of `code`,
  when `code` maps every function of `directContext` to the block of its emitted C function.
* `PointedClosureRelation.eq_of_pointers`: at such a code map it is the closure heap relation.
* `codePointers_of_baseContext`: the code pointers at the functions of one generated callee are
  those at the functions of every generated callee of the same base context.
* `ClosureOwnedCallsRefineAt.ownedPapCallRunTagged`: the run of a call whose callee's body has
  partial applications and reads the tags of its parameters ends at `PointedClosureRelation` of
  the caller's context.
* `ClosureOwnedCallsRefineAt.ownedCallRun`: the run of a call that passes owned locals to owned
  parameters ends at `PointedClosureRelation` of the caller's context, from
  `ClosureOwnedCallsRefine` at every code map and `ClosureOwnedCallsRefineAt` at the pointed ones.
* `ClosureOwnedBodyReady.ofCheckCallAt`: a checked ordinary call that passes owned locals is
  certified by `ClosureOwnedBodyReady` at the last index `PointedClosureRelation`.
* `ClosureOwnedBodyReady.closureCountedRecursivePointed`: a body certified at that last index of
  its own context is simulated to the closure heap relation of every code map that points at the
  emitted C function of every function of that context.
* `ClosureOwnedCallsRefineAt.mono_after`: the closed calls at a last index are closed calls at
  every stronger one.
* `ClosureOwnedBodiesReturn.pointed`: the owned bodies certified at the pointed last index are
  `ClosureOwnedBodiesReturn`, the owned bodies of `ClosureOwnedCallsRefineAt.of_closedCallWith`.

All results hold for every program, runtime, module, code map and callee. Claim level (1).
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/--
`PointedClosureRelation program runtime directContext code allocation state memory`: when `code`
maps every function of `directContext` to the block of its emitted C function in the symbols of
`program` and `runtime`, the closure objects of the heap of `state` are related to their blocks in
`memory` by `code` under the embedding of `allocation` (`EmbeddedClosureHeapRelation`).

A definition of the interface, no claim level.
-/
def PointedClosureRelation (program : CheckedProgram) (runtime : Runtime.Interface)
    (directContext : Direct.Context) (code : Name → Value) (allocation : BlockAllocation)
    (state : Runtime.State) (memory : Memory.State) : Prop :=
  (∀ {f : Name} {info : Direct.FunctionInfo}
    (source : PartialApplicationSourceFunction directContext LP64ClightContext.context f info)
    block, (clightModel program runtime).findSymbol source.identifier = some block →
      code f = .pointer block Offset.zero) →
    EmbeddedClosureHeapRelation allocation.embedding code state.heap memory

/-- At a code map that points at the emitted C function of every function of `directContext`,
`PointedClosureRelation` is the closure heap relation of the code map. -/
theorem PointedClosureRelation.eq_of_pointers {program : CheckedProgram}
    {runtime : Runtime.Interface} {directContext : Direct.Context} {code : Name → Value}
    (pointers :
      ∀ {f : Name} {info : Direct.FunctionInfo}
        (source : PartialApplicationSourceFunction directContext LP64ClightContext.context f info)
        block, (clightModel program runtime).findSymbol source.identifier = some block →
          code f = .pointer block Offset.zero) :
    PointedClosureRelation program runtime directContext code =
      fun allocation state memory =>
        EmbeddedClosureHeapRelation allocation.embedding code state.heap memory :=
  funext fun _ => funext fun _ => funext fun _ =>
    propext ⟨fun related => related pointers, fun related _ => related⟩

/-- A code map that points at the emitted C function of every function of the context of a
generated callee points at that of every function of the context of every generated callee of the
same base context: both contexts require the same functions. -/
theorem codePointers_of_baseContext {program : CheckedProgram} {runtime : Runtime.Interface}
    {callee target : GeneratedCallee program runtime} {code : Name → Value}
    (same : target.baseContext = callee.baseContext)
    (pointers :
      ∀ {f : Name} {info : Direct.FunctionInfo}
        (source :
          PartialApplicationSourceFunction callee.directContext LP64ClightContext.context f info)
        block, (clightModel program runtime).findSymbol source.identifier = some block →
          code f = .pointer block Offset.zero) :
    ∀ {f : Name} {info : Direct.FunctionInfo}
      (source :
        PartialApplicationSourceFunction target.directContext LP64ClightContext.context f info)
      block, (clightModel program runtime).findSymbol source.identifier = some block →
        code f = .pointer block Offset.zero := by
  intro f info source block found
  have requires :
      Direct.requireFunction callee.directContext f =
        Direct.requireFunction target.directContext f := by
    rw [target.context_eq, callee.context_eq, same]
    rfl
  exact pointers
    { source with requireFunctionEmission := requires.trans source.requireFunctionEmission }
    block found

/--
**The run of a call whose callee's body has partial applications and reads the tags of its
parameters, to the closure blocks of the pointed code maps (claim level 1).**

Under the premises of `ClosureOwnedCallsRefine.ownedPapCallRunTagged` (`refines` at every code map
whose closure applications refine, at the partially applied functions `paps`, `target`, `keep`,
the tagged parameters `tagged`, the parameter types, `fewer`, `roomFit` and `resultType`), when the
calls are also `ClosureOwnedCallsRefineAt` at a last index `after` at those code maps that point
at the emitted C function of every function of a generated callee `caller` (`refinesAt`), the
body of `target` is certified at `after target` (`ready`) and `caller` is of the base context of
the function section (`callerBase`), the run of the call from argument values whose kept values at
`tagged` are constructor values ends at `PointedClosureRelation` of the caller's context: at a
code map that points at the emitted C function of every function of the caller, the run of
`refinesAt` ends at the closure heap relation (its pointers are those of the caller,
`codePointers_of_baseContext`); at every other code map the run of
`ClosureOwnedCallsRefine.ownedPapCallRunTagged`, at the certificate of `target` at the default
index (`ClosureCasesReadyOn.mono_after`), ends there with nothing to show.
-/
theorem ClosureOwnedCallsRefineAt.ownedPapCallRunTagged
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
    {calls : Source.CallRel (Runtime.model primitives)} {paps : List Name}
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
          code paps calls)
    {caller : GeneratedCallee program runtime}
    (refinesAt :
      ∀ {code : Name → Value},
        CountedApplicationsRefine runtime projectionIds code primitives.applyClosure 0 →
        (∀ {closureValue : Runtime.Value} {values : List Runtime.Value}
          {state finalState : Runtime.State} {result : Runtime.Value},
          primitives.applyClosure closureValue values state finalState result →
            result.IsObject) →
        (∀ {f : Name} {info : Direct.FunctionInfo}
          (source :
            PartialApplicationSourceFunction caller.directContext LP64ClightContext.context f
              info)
          block, (clightModel program runtime).findSymbol source.identifier = some block →
            code f = .pointer block Offset.zero) →
        ClosureOwnedCallsRefineAt certified program runtime projectionIds P primitives functions
          code paps calls after)
    (target : GeneratedCallee program runtime) (keep tagged : Param .impure → Bool) {room : Nat}
    (member : target.declaration ∈ P)
    (paramsNodup : (target.declaration.params.toList.map fun param => param.fvarId.name).Nodup)
    (baseContext_eq : target.baseContext = resolved.context runtimeBoundary)
    (ready :
      ClosureCasesReady certified program runtime projectionIds P primitives functions target paps
        ((target.declaration.params.toList.filter keep).map Param.fvarId) [] room
        ((target.declaration.params.toList.filter tagged).map Param.fvarId) [] target.code
        (after target))
    (callerBase : caller.baseContext = resolved.context runtimeBoundary)
    {owned borrowed : List FVarId} {callerRoom : Nat}
    {name : Name} {arguments : List (Arg .impure)} {function : Clight.Function} {type : Expr}
    (name_eq : target.declaration.name = name)
    (function_eq : target.lowered.function = function)
    (parameterTypes :
      CallParameterTypes caller.directContext arguments target.declaration.params.toList)
    (fewer :
      ∀ {sourceState : Runtime.State} {values : List Runtime.Value},
        EvalArgs (Runtime.model primitives) sourceState arguments values →
        ParametersTyped target.declaration.params.toList values →
        ∀ value, (keptArguments keep target.declaration.params.toList values).count value ≤
          (owned.filterMap sourceState.read).count value)
    (roomFit : room ≤ callerRoom)
    (resultType :
      ∀ value, GeneratedValueType value target.declaration.type → GeneratedValueType value type) :
    ∀ {code : Name → Value},
      CountedApplicationsRefine runtime projectionIds code primitives.applyClosure 0 →
      (∀ {closureValue : Runtime.Value} {values : List Runtime.Value}
        {state finalState : Runtime.State} {result : Runtime.Value},
        primitives.applyClosure closureValue values state finalState result →
          result.IsObject) →
      (∀ {f : Name}, f ∈ paps → ∀ {info : Direct.FunctionInfo}
        (source :
          PartialApplicationSourceFunction caller.directContext LP64ClightContext.context f info)
        block, (clightModel program runtime).findSymbol source.identifier = some block →
          code f = .pointer block Offset.zero) →
      ∀ {sourceState evaluatedState : Runtime.State} {values : List Runtime.Value}
        {result : Runtime.Value},
        CertiLean.Runtime.OwnedLocalsReady owned borrowed sourceState true →
        CountsFit callerRoom sourceState →
        SourceStateTyped caller.directContext sourceState →
        EvalArgs (Runtime.model primitives) sourceState arguments values →
        (∀ value ∈ keptArguments tagged target.declaration.params.toList values,
          ObjectTagDiscriminant sourceState value) →
        calls name values sourceState evaluatedState result →
        (∀ fvarId, evaluatedState.read fvarId = sourceState.read fvarId) ∧
          CountedClightCallRunAboveTo (fun _ _ _ => True)
            (fun allocation sourceState memory =>
              EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
            (PointedClosureRelation program runtime caller.directContext code) program runtime
            projectionIds function (fun value => GeneratedValueType value type) 0 0 values
            sourceState evaluatedState result := by
  intro code applications resultsObjects papPointers sourceState evaluatedState values result holds
    fits sourceTyped evaluation taggedValues call
  by_cases pointers :
      ∀ {f : Name} {info : Direct.FunctionInfo}
        (source :
          PartialApplicationSourceFunction caller.directContext LP64ClightContext.context f info)
        block, (clightModel program runtime).findSymbol source.identifier = some block →
          code f = .pointer block Offset.zero
  · subst name_eq function_eq
    have typed := parameterTypes.parametersTyped sourceTyped evaluation
    have none : (target.declaration.params.toList.filter fun _ => false).map Param.fvarId = [] := by
      simp
    have readyAt :
        ClosureCasesReady certified program runtime projectionIds P primitives functions target paps
          ((target.declaration.params.toList.filter keep).map Param.fvarId) [] room
          ((target.declaration.params.toList.filter tagged).map Param.fvarId)
          ((target.declaration.params.toList.filter fun _ => false).map Param.fvarId)
          target.code (after target) := by
      rw [none]
      exact ready
    obtain ⟨reads, run⟩ :=
      refinesAt applications resultsObjects pointers target keep tagged (fun _ => false)
        member paramsNodup baseContext_eq
        (codePointers_of_baseContext (baseContext_eq.trans callerBase.symm) pointers) readyAt call
        typed (holds.argumentsReady (fewer evaluation typed)) (fits.mono roomFit) taggedValues
        (by rw [keptArguments_false typed]; intro _ member; exact nomatch member)
        (fun _ _ => rfl)
    exact ⟨reads,
      CountedClightCallRunAboveTo.mono_after (fun _ _ related _ => related)
        (CountedClightCallRunAboveTo.mono (resultType _) (Nat.le_refl 0) (Nat.le_refl 0) run)⟩
  · obtain ⟨reads, run⟩ :=
      ClosureOwnedCallsRefine.ownedPapCallRunTagged refines caller callerBase target keep tagged
        member paramsNodup baseContext_eq
        (ClosureCasesReadyOn.mono_after (fun _ _ _ _ _ => trivial) ready) name_eq function_eq
        parameterTypes fewer roomFit resultType applications resultsObjects papPointers holds fits
        sourceTyped evaluation taggedValues call
    exact ⟨reads,
      CountedClightCallRunAboveTo.mono_after (fun _ _ _ given => absurd @given pointers) run⟩

/--
**The run of a call that passes owned locals to owned parameters, to the closure blocks of the
pointed code maps (claim level 1).**

Under the premises of `ClosureOwnedCallsRefine.ownedCallRun` (`refines` at every code map whose
closure applications refine, `target`, `keep`, the parameter types, `fewer`, `roomFit` and
`resultType`), when the calls are also `ClosureOwnedCallsRefineAt` at a last index `after` at
those code maps that point at the emitted C function of every function of a generated callee
`caller` (`refinesAt`), the body of `target` is certified at `after target` (`ready`) and
`caller` is of the base context of the function section (`callerBase`), the run of the call
ends at `PointedClosureRelation` of the caller's context: at a code map that points at the
emitted C function of every function of the caller, the run of `refinesAt` ends at the closure
heap relation (its pointers are those of the caller, `codePointers_of_baseContext`); at every
other code map the run of `refines`, at the certificate of `target` at the default index
(`ClosureCasesReadyOn.mono_after`), ends there with nothing to show. These are the runs of
`ClosureOwnedBodyReady.ownedCall` at that last index. It is
`ClosureOwnedCallsRefineAt.ownedPapCallRunTagged` at no partially applied function and no tagged
parameter.
-/
theorem ClosureOwnedCallsRefineAt.ownedCallRun
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
    {calls : Source.CallRel (Runtime.model primitives)}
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
          code [] calls)
    {caller : GeneratedCallee program runtime}
    (refinesAt :
      ∀ {code : Name → Value},
        CountedApplicationsRefine runtime projectionIds code primitives.applyClosure 0 →
        (∀ {closureValue : Runtime.Value} {values : List Runtime.Value}
          {state finalState : Runtime.State} {result : Runtime.Value},
          primitives.applyClosure closureValue values state finalState result →
            result.IsObject) →
        (∀ {f : Name} {info : Direct.FunctionInfo}
          (source :
            PartialApplicationSourceFunction caller.directContext LP64ClightContext.context f
              info)
          block, (clightModel program runtime).findSymbol source.identifier = some block →
            code f = .pointer block Offset.zero) →
        ClosureOwnedCallsRefineAt certified program runtime projectionIds P primitives functions
          code [] calls after)
    (target : GeneratedCallee program runtime) (keep : Param .impure → Bool) {room : Nat}
    (member : target.declaration ∈ P)
    (paramsNodup : (target.declaration.params.toList.map fun param => param.fvarId.name).Nodup)
    (baseContext_eq : target.baseContext = resolved.context runtimeBoundary)
    (ready :
      ClosureCasesReady certified program runtime projectionIds P primitives functions target []
        ((target.declaration.params.toList.filter keep).map Param.fvarId) [] room [] []
        target.code (after target))
    (callerBase : caller.baseContext = resolved.context runtimeBoundary)
    {owned borrowed : List FVarId} {callerRoom : Nat}
    {name : Name} {arguments : List (Arg .impure)} {function : Clight.Function} {type : Expr}
    (name_eq : target.declaration.name = name)
    (function_eq : target.lowered.function = function)
    (parameterTypes :
      CallParameterTypes caller.directContext arguments target.declaration.params.toList)
    (fewer :
      ∀ {sourceState : Runtime.State} {values : List Runtime.Value},
        EvalArgs (Runtime.model primitives) sourceState arguments values →
        ParametersTyped target.declaration.params.toList values →
        ∀ value, (keptArguments keep target.declaration.params.toList values).count value ≤
          (owned.filterMap sourceState.read).count value)
    (roomFit : room ≤ callerRoom)
    (resultType :
      ∀ value, GeneratedValueType value target.declaration.type → GeneratedValueType value type) :
    ∀ {code : Name → Value},
      CountedApplicationsRefine runtime projectionIds code primitives.applyClosure 0 →
      (∀ {closureValue : Runtime.Value} {values : List Runtime.Value}
        {state finalState : Runtime.State} {result : Runtime.Value},
        primitives.applyClosure closureValue values state finalState result →
          result.IsObject) →
      ∀ {sourceState evaluatedState : Runtime.State} {values : List Runtime.Value}
        {result : Runtime.Value},
        CertiLean.Runtime.OwnedLocalsReady owned borrowed sourceState true →
        CountsFit callerRoom sourceState →
        SourceStateTyped caller.directContext sourceState →
        EvalArgs (Runtime.model primitives) sourceState arguments values →
        calls name values sourceState evaluatedState result →
        (∀ fvarId, evaluatedState.read fvarId = sourceState.read fvarId) ∧
          CountedClightCallRunAboveTo (fun _ _ _ => True)
            (fun allocation sourceState memory =>
              EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
            (PointedClosureRelation program runtime caller.directContext code) program runtime
            projectionIds function (fun value => GeneratedValueType value type) 0 0 values
            sourceState evaluatedState result := by
  intro code applications resultsObjects sourceState evaluatedState values result holds fits
    sourceTyped evaluation call
  have typed := parameterTypes.parametersTyped sourceTyped evaluation
  have none : (target.declaration.params.toList.filter fun _ => false).map Param.fvarId = [] := by
    simp
  exact ClosureOwnedCallsRefineAt.ownedPapCallRunTagged refines refinesAt target keep
    (fun _ => false) member paramsNodup baseContext_eq (by rw [none]; exact ready) callerBase
    name_eq function_eq parameterTypes fewer roomFit resultType applications resultsObjects
    (fun member => nomatch member) holds fits sourceTyped evaluation
    (by rw [keptArguments_false typed]; exact fun _ member => nomatch member) call

/--
**A checked ordinary call that passes owned locals, to the closure blocks of the pointed code maps
(claim level 1).**

`ClosureOwnedBodyReady.ofCheckCall` at the last index `PointedClosureRelation` of the caller's
context: under its premises, when the closed calls of `P` are also `ClosureOwnedCallsRefineAt` at
a last index `after` at every code map whose closure applications refine and which points at the
emitted C function of every function of the caller `callee` (`refinesAt`), the body
of `target` is certified at `after target` (`ready`) and the caller `callee` is emitted in the base
context of the function section (`callerBase`), `.let declaration next` is certified by
`ClosureOwnedBodyReady … paps owned borrowed room` at `PointedClosureRelation`, with the runs of
`ClosureOwnedCallsRefineAt.ownedCallRun`.
For every program, runtime, module, callee, body and last index `after`.
-/
theorem ClosureOwnedBodyReady.ofCheckCallAt
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved runtimeBoundary
        LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
    {callee : GeneratedCallee program runtime} {paps : List Name}
    {header : Program.HeaderBoundary}
    {profile : BodyProfile program runtime projectionIds header primitives}
    {targets : Name → Option Clight.Function} {module : BodyModule program targets}
    {index : Nat} {declaration : LetDecl .impure} {next : Code .impure} {counted : Bool}
    {owned borrowed : List FVarId} {room : Nat}
    {after :
      GeneratedCallee program runtime → (Name → Value) → BlockAllocation → Runtime.State →
        Memory.State → Prop}
    (checked : module.checkCall profile P callee index declaration next = true)
    (ordinary : ordinaryCall callee.directContext declaration.value = true)
    (refines :
      ∀ {code : Name → Value},
        CountedApplicationsRefine runtime projectionIds code primitives.applyClosure 0 →
        (∀ {closureValue : Runtime.Value} {values : List Runtime.Value}
          {state finalState : Runtime.State} {result : Runtime.Value},
          primitives.applyClosure closureValue values state finalState result →
            result.IsObject) →
        ClosureOwnedCallsRefine certified program runtime projectionIds P primitives functions
          code []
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
          code []
          (Source.closedCall (rt := Runtime.model primitives) P primitives.call
            Source.Model.enter Source.Model.leave)
          after)
    (target : GeneratedCallee program runtime) (keep : Param .impure → Bool) {targetRoom : Nat}
    (member : target.declaration ∈ P)
    (paramsNodup : (target.declaration.params.toList.map fun param => param.fvarId.name).Nodup)
    (baseContext_eq : target.baseContext = resolved.context runtimeBoundary)
    (callerBase : callee.baseContext = resolved.context runtimeBoundary)
    (ready :
      ClosureCasesReady certified program runtime projectionIds P primitives functions target []
        ((target.declaration.params.toList.filter keep).map Param.fvarId) [] targetRoom [] []
        target.code (after target))
    {arguments : Array (Arg .impure)} {passed : List FVarId}
    (value : declaration.value = .fap target.declaration.name arguments)
    (lookup : targets target.declaration.name = some target.lowered.function)
    (kept :
      keptArguments keep target.declaration.params.toList arguments.toList =
        passed.map Arg.fvar)
    (nodup : (passed.map FVarId.name).Nodup) (sub : ∀ fvarId ∈ passed, fvarId ∈ owned)
    (roomFit : targetRoom ≤ room)
    (nextReady :
      CalleeBodyReadyAt certified program runtime projectionIds P primitives functions callee
        counted [] next)
    (leaf : ClosureLeafReady primitives next) :
    ClosureOwnedBodyReady certified program runtime projectionIds P primitives functions callee
      paps owned borrowed room (.let declaration next)
      (PointedClosureRelation program runtime callee.directContext) :=
  ofCheckCallWith checked ordinary target keep member value lookup kept nodup sub
    fun call notTail variables name_eq function_eq parameterTypes fewer resultType =>
      .ownedCall call notTail variables
        (ClosureOwnedCallsRefineAt.ownedCallRun refines refinesAt target keep member paramsNodup
          baseContext_eq ready callerBase name_eq function_eq parameterTypes fewer roomFit
          resultType)
        nextReady leaf

/--
**The simulation of a body whose owned calls give the closure blocks back at the pointed code maps
(claim level 1).**

`ClosureOwnedBodyReady.closureCountedRecursiveAt` for a body certified at the last index
`PointedClosureRelation` of its own context, as `ofCheckCallAt` certifies it: at a code map `code`
that points at the emitted C function of every function of that context (`codePointers`), that
index is the closure heap relation of `code` (`PointedClosureRelation.eq_of_pointers`), so
`closureCountedRecursiveOn` applies with the laws `EmbeddedClosureHeapRelation.tieKeeps`, the leaves
`ClosureBodyReady.closureCountedRecursiveTo` and the bodies after an owned call
`CalleeBodyReadyWith.closureReturnAt`.
For every program, runtime, module, callee, code map and body.
-/
theorem ClosureOwnedBodyReady.closureCountedRecursivePointed
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved runtimeBoundary
        LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
    {code : Name → Value}
    (checkedProgramInput : program.input = certified.program)
    {R : Source.CallRel (Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name arguments state finalState result)
    (applications : CountedApplicationsRefine runtime projectionIds code primitives.applyClosure 0)
    (resultsObjects :
      ∀ {closureValue : Runtime.Value} {values : List Runtime.Value}
        {state finalState : Runtime.State} {result : Runtime.Value},
        primitives.applyClosure closureValue values state finalState result → result.IsObject)
    {callee : GeneratedCallee program runtime}
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    (refined :
      CallsRefineAt
        (WithCounts 0 fun allocation sourceState memory =>
          EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
        program runtime projectionIds P functions R)
    (entries :
      (∃ d ∈ P, d.name = callee.declaration.name) → (∃ d ∈ P, d.name ≠ callee.declaration.name) →
        CallsRefineWith
          (fun name =>
            EntriesRun
              (ClightCallRunAt
                (WithCounts 0 fun allocation sourceState memory =>
                  EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
                program runtime projectionIds)
              P name)
          P functions R)
    (codePointers :
      ∀ {f : Name} {info : Direct.FunctionInfo}
        (source :
          PartialApplicationSourceFunction callee.directContext LP64ClightContext.context f info)
        block, (clightModel program runtime).findSymbol source.identifier = some block →
          code f = .pointer block Offset.zero)
    {paps : List Name}
    {owned borrowed : List FVarId}
    {room : Nat}
    {body : Code .impure}
    (ready :
      ClosureOwnedBodyReady certified program runtime projectionIds P primitives functions callee
        paps owned borrowed room body (PointedClosureRelation program runtime callee.directContext))
    {returnType : Expr}
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType body)
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {result : Runtime.Value}
    {bodyState : Runtime.State} :
    ClosureCountedRecursive program runtime { primitives with call := R } projectionIds
      callee.directContext callee.lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory sourceJoins (.returned result bodyState)
      (FramedResultRelation reserved rootMemory returnType
        (ResultRelationAt
          (WithCounts 0 fun allocation sourceState memory =>
            EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
          program runtime { primitives with call := R } projectionIds
          executionContinuation.callContinuation targetLocals rootAllocation))
      code 0
      (fun source =>
        CertiLean.Runtime.OwnedLocalsReady owned borrowed source true ∧ CountsFit room source)
      body := by
  have pointed := PointedClosureRelation.eq_of_pointers codePointers
  exact ClosureOwnedBodyReady.closureCountedRecursiveOn checkedProgramInput closed applications
    resultsObjects baseContext_eq (fun _ => codePointers)
    (after := PointedClosureRelation program runtime callee.directContext)
    (by rw [pointed]; exact EmbeddedClosureHeapRelation.tieKeeps projectionIds code)
    (relation := fun continuation =>
      ResultRelationAt
        (WithCounts 0 fun allocation sourceState memory =>
          EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
        program runtime { primitives with call := R } projectionIds continuation targetLocals
        rootAllocation)
    (fun ready returnsReady =>
      ready.closureCountedRecursiveTo (closures := fun _ => none) checkedProgramInput
        baseContext_eq closed refined entries (fun _ _ _ _ _ _ _ mapped => nomatch mapped)
        applications resultsObjects codePointers returnsReady)
    (fun leaf nextReady nextReturns => by
      rw [pointed]
      exact CalleeBodyReadyWith.closureReturnAt checkedProgramInput baseContext_eq closed refined
        entries codePointers nextReady (calls := false)
        (fun _ => leaf.2.withCalls R primitives.applyClosure) (fun _ => leaf.1) nextReturns)
    ready returnsReady

/--
**The closed calls at a last index are closed calls at every stronger last index (claim level 1).**

When `ClosureOwnedCallsRefineAt … code paps calls after` holds and `stronger callee` implies
`after callee` at every callee (`weaken`), the calls are `ClosureOwnedCallsRefineAt` at
`stronger`: a callee certified at `stronger callee` is certified at `after callee`
(`ClosureCasesReadyOn.mono_after`).
For every program, runtime, module, code map, calls and last indices.
-/
theorem ClosureOwnedCallsRefineAt.mono_after
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved runtimeBoundary
        LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
    {code : Name → Value} {paps : List Name} {calls : Source.CallRel (Runtime.model primitives)}
    {after stronger :
      GeneratedCallee program runtime → (Name → Value) → BlockAllocation → Runtime.State →
        Memory.State → Prop}
    (weaken :
      ∀ callee code allocation sourceState memory,
        stronger callee code allocation sourceState memory →
          after callee code allocation sourceState memory)
    (refines :
      ClosureOwnedCallsRefineAt certified program runtime projectionIds P primitives functions
        code paps calls after) :
    ClosureOwnedCallsRefineAt certified program runtime projectionIds P primitives functions code
      paps calls stronger := by
  intro callee keep tagged shared room closures member paramsNodup baseContext_eq codePointers
    ready
  exact refines callee keep tagged shared member paramsNodup baseContext_eq codePointers
    (ClosureCasesReadyOn.mono_after (weaken callee) ready)

/--
**The owned bodies certified at the pointed closure relation of their own context return to the
closure blocks (claim level 1).**

Under closed calls `R` that are counted runs at the counts and the closure heap relation of `code`
(`refined`, `entries`) and closure applications that refine at `code` (`applications`,
`resultsObjects`), the owned bodies certified at `PointedClosureRelation` of the context of their
callee are `ClosureOwnedBodiesReturn` at that last index: for each callee whose code pointers
`code` has, `ClosureOwnedBodyReady.closureCountedRecursivePointed`.
For every program, runtime, module, code map and calls.
-/
theorem ClosureOwnedBodiesReturn.pointed
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved runtimeBoundary
        LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
    {code : Name → Value} {paps : List Name} {R : Source.CallRel (Runtime.model primitives)}
    (checkedProgramInput : program.input = certified.program)
    (refined :
      CallsRefineAt
        (WithCounts 0 fun allocation sourceState memory =>
          EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
        program runtime projectionIds P functions R)
    (entries :
      CallsRefineWith
        (fun name =>
          EntriesRun
            (ClightCallRunAt
              (WithCounts 0 fun allocation sourceState memory =>
                EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
              program runtime projectionIds)
            P name)
        P functions R)
    (applications : CountedApplicationsRefine runtime projectionIds code primitives.applyClosure 0)
    (resultsObjects :
      ∀ {closureValue : Runtime.Value} {values : List Runtime.Value}
        {state finalState : Runtime.State} {result : Runtime.Value},
        primitives.applyClosure closureValue values state finalState result → result.IsObject)
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name arguments state finalState result) :
    ClosureOwnedBodiesReturn certified program runtime projectionIds P primitives functions code
      paps R fun callee => PointedClosureRelation program runtime callee.directContext :=
  fun _ baseContext_eq codePointers => fun ready returnsReady =>
    ready.closureCountedRecursivePointed checkedProgramInput closed applications resultsObjects
      baseContext_eq refined (fun _ _ => entries) codePointers returnsReady

end CertiLean.CompCert.V318.Concrete.Runtime
