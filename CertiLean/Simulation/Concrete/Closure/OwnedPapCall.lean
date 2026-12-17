/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Closure.OwnedCallCheck

/-!
# Checked owned calls of callees with partial applications

`ClosureOwnedBodyReady.ofCheckCall` certifies an ordinary call of a generated callee whose body is
certified at no partially applied function. This module lifts it to the partially applied
functions `paps` of the module:

* `PartialApplicationSourceFunction.transport`: a source function of a partial application in one
  direct context is one in every direct context with the same `requireFunction` answer, with the
  same identifier.
* `GeneratedCallee.papPointers_of_baseContext`: the pointers of the emitted C functions of `paps`
  at a generated caller are the pointers at every generated callee of the same base context.
* `ClosureOwnedCallsRefine.ownedPapCallRunTagged`: `ownedCallRun` at `paps` for a callee whose
  body is certified by `ClosureCasesReady` at the locals of the parameters that `tagged` selects,
  from caller states whose arguments of those parameters are constructor values
  (`ObjectTagDiscriminant`); `ownedPapCallRun` is its instance at no tagged parameter.
* `ClosureOwnedCallsRefine.ownedPapCallRun` and `ClosureOwnedBodyReady.papCallNode`:
  `ownedCallRun` and the node of `ofCheckCall` at `paps`, by the owned call node with pointers
  (`ClosureOwnedBodyReady.ownedPapCall`); `ofCheckCallWith` at `papCallNode` certifies a checked
  ordinary call of a callee whose body has partial applications.

All results hold for every program, runtime, module, callee and body.
Claim level (1).
-/

namespace CertiLean.EmitC.Simulation

open Lean
open Lean.Compiler.LCNF

/-- A source function of a partial application in one direct context is one in every direct context
whose `requireFunction` answers the same for its name, with the same identifier. -/
def PartialApplicationSourceFunction.transport {c c' : Direct.Context}
    {clightContext : ToClight.Context} {f : Name} {info : Direct.FunctionInfo}
    (same : Direct.requireFunction c' f = Direct.requireFunction c f)
    (source : PartialApplicationSourceFunction c clightContext f info) :
    PartialApplicationSourceFunction c' clightContext f info :=
  { source with requireFunctionEmission := same.trans source.requireFunctionEmission }

end CertiLean.EmitC.Simulation

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- Two generated callees of the same base context answer `requireFunction` alike: the direct
context of a callee changes only the current function and its parameters
(`GeneratedCallee.context_eq`). -/
theorem GeneratedCallee.requireFunction_directContext_eq {program : CheckedProgram}
    {runtime : Runtime.Interface} {callee target : GeneratedCallee program runtime}
    (same : target.baseContext = callee.baseContext) (f : Name) :
    Direct.requireFunction target.directContext f =
      Direct.requireFunction callee.directContext f := by
  rw [target.context_eq, callee.context_eq, same]
  rfl

/-- The pointers of the emitted C functions of `paps` at the direct context of a caller are the
pointers at the direct context of every callee of the same base context. -/
theorem GeneratedCallee.papPointers_of_baseContext {program : CheckedProgram}
    {runtime : Runtime.Interface} {callee target : GeneratedCallee program runtime}
    (same : target.baseContext = callee.baseContext) {paps : List Name} {code : Name → Value}
    (codePointers :
      ∀ {f : Name}, f ∈ paps → ∀ {info : Direct.FunctionInfo}
        (source :
          PartialApplicationSourceFunction callee.directContext LP64ClightContext.context f info)
        block, (clightModel program runtime).findSymbol source.identifier = some block →
          code f = .pointer block Offset.zero) :
    ∀ {f : Name}, f ∈ paps → ∀ {info : Direct.FunctionInfo}
      (source :
        PartialApplicationSourceFunction target.directContext LP64ClightContext.context f info)
      block, (clightModel program runtime).findSymbol source.identifier = some block →
        code f = .pointer block Offset.zero := by
  intro f member info source block found
  exact codePointers member
    (source.transport
      (GeneratedCallee.requireFunction_directContext_eq (callee := target) (target := callee)
        same.symm f))
    block found

namespace ClosureOwnedCallsRefine

/--
**The runs of a checked call whose callee's body has partial applications and reads the tags of
its parameters (claim level 1).**
`ownedPapCallRun` with the callee's body certified by `ClosureCasesReady … paps` at the locals of
the parameters that `tagged` selects, for argument values whose kept values at `tagged` are
constructor values in the caller's state.
-/
theorem ownedPapCallRunTagged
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
    (refines :
      ∀ {code : Name → Value},
        CountedApplicationsRefine runtime projectionIds code primitives.applyClosure 0 →
        (∀ {closureValue : Runtime.Value} {values : List Runtime.Value}
          {state finalState : Runtime.State} {result : Runtime.Value},
          primitives.applyClosure closureValue values state finalState result →
            result.IsObject) →
        ClosureOwnedCallsRefine certified program runtime projectionIds P primitives functions
          code paps calls)
    (caller : GeneratedCallee program runtime)
    (callerBase : caller.baseContext = resolved.context runtimeBoundary)
    (target : GeneratedCallee program runtime) (keep tagged : Param .impure → Bool) {room : Nat}
    (member : target.declaration ∈ P)
    (paramsNodup : (target.declaration.params.toList.map fun param => param.fvarId.name).Nodup)
    (baseContext_eq : target.baseContext = resolved.context runtimeBoundary)
    (ready :
      ClosureCasesReady certified program runtime projectionIds P primitives functions target paps
        ((target.declaration.params.toList.filter keep).map Param.fvarId) [] room
        ((target.declaration.params.toList.filter tagged).map Param.fvarId) [] target.code)
    {directContext : Direct.Context} {owned borrowed : List FVarId} {callerRoom : Nat}
    {name : Name} {arguments : List (Arg .impure)} {function : Clight.Function} {type : Expr}
    (name_eq : target.declaration.name = name)
    (function_eq : target.lowered.function = function)
    (parameterTypes :
      CallParameterTypes directContext arguments target.declaration.params.toList)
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
        SourceStateTyped directContext sourceState →
        EvalArgs (Runtime.model primitives) sourceState arguments values →
        (∀ value ∈ keptArguments tagged target.declaration.params.toList values,
          ObjectTagDiscriminant sourceState value) →
        calls name values sourceState evaluatedState result →
        (∀ fvarId, evaluatedState.read fvarId = sourceState.read fvarId) ∧
          CountedClightCallRunAboveTo (fun _ _ _ => True)
            (fun allocation sourceState memory =>
              EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
            (fun _ _ _ => True) program runtime projectionIds function
            (fun value => GeneratedValueType value type) 0 0 values sourceState evaluatedState
            result := by
  intro code applications resultsObjects codePointers sourceState evaluatedState values result
    holds fits sourceTyped evaluation taggedValues call
  subst name_eq function_eq
  have typed := parameterTypes.parametersTyped sourceTyped evaluation
  have none : (target.declaration.params.toList.filter fun _ => false).map Param.fvarId = [] := by
    simp
  have readyAt :
      ClosureCasesReady certified program runtime projectionIds P primitives functions target paps
        ((target.declaration.params.toList.filter keep).map Param.fvarId) [] room
        ((target.declaration.params.toList.filter tagged).map Param.fvarId)
        ((target.declaration.params.toList.filter fun _ => false).map Param.fvarId)
        target.code := by
    rw [none]
    exact ready
  obtain ⟨reads, run⟩ :=
    refines applications resultsObjects target keep tagged (fun _ => false) member
      paramsNodup baseContext_eq
      (GeneratedCallee.papPointers_of_baseContext (baseContext_eq.trans callerBase.symm)
        codePointers)
      readyAt call typed
      (holds.argumentsReady (fewer evaluation typed)) (fits.mono roomFit)
      taggedValues
      (by rw [keptArguments_false typed]; intro _ member; exact nomatch member)
      (fun _ _ => rfl)
  exact ⟨reads, run.mono (resultType _) (Nat.le_refl 0) (Nat.le_refl 0)⟩

/--
**The runs of a checked call whose callee's body has partial applications (claim level 1).**
`ownedCallRun` at the partially applied functions `paps`: the closed calls are
`ClosureOwnedCallsRefine … code paps` (`refines`), the body of `target` is certified by
`ClosureCasesReady … target paps`, and the run takes the pointers of the emitted C functions of
`paps` at the direct context of the generated caller `caller` of the same base context, which are
the pointers at the direct context of `target` (`GeneratedCallee.papPointers_of_baseContext`).
It is `ownedPapCallRunTagged` at no tagged parameter.
-/
theorem ownedPapCallRun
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
    (refines :
      ∀ {code : Name → Value},
        CountedApplicationsRefine runtime projectionIds code primitives.applyClosure 0 →
        (∀ {closureValue : Runtime.Value} {values : List Runtime.Value}
          {state finalState : Runtime.State} {result : Runtime.Value},
          primitives.applyClosure closureValue values state finalState result →
            result.IsObject) →
        ClosureOwnedCallsRefine certified program runtime projectionIds P primitives functions
          code paps calls)
    (caller : GeneratedCallee program runtime)
    (callerBase : caller.baseContext = resolved.context runtimeBoundary)
    (target : GeneratedCallee program runtime) (keep : Param .impure → Bool) {room : Nat}
    (member : target.declaration ∈ P)
    (paramsNodup : (target.declaration.params.toList.map fun param => param.fvarId.name).Nodup)
    (baseContext_eq : target.baseContext = resolved.context runtimeBoundary)
    (ready :
      ClosureCasesReady certified program runtime projectionIds P primitives functions target paps
        ((target.declaration.params.toList.filter keep).map Param.fvarId) [] room [] []
        target.code)
    {directContext : Direct.Context} {owned borrowed : List FVarId} {callerRoom : Nat}
    {name : Name} {arguments : List (Arg .impure)} {function : Clight.Function} {type : Expr}
    (name_eq : target.declaration.name = name)
    (function_eq : target.lowered.function = function)
    (parameterTypes :
      CallParameterTypes directContext arguments target.declaration.params.toList)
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
        SourceStateTyped directContext sourceState →
        EvalArgs (Runtime.model primitives) sourceState arguments values →
        calls name values sourceState evaluatedState result →
        (∀ fvarId, evaluatedState.read fvarId = sourceState.read fvarId) ∧
          CountedClightCallRunAboveTo (fun _ _ _ => True)
            (fun allocation sourceState memory =>
              EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
            (fun _ _ _ => True) program runtime projectionIds function
            (fun value => GeneratedValueType value type) 0 0 values sourceState evaluatedState
            result := by
  intro code applications resultsObjects codePointers sourceState evaluatedState values result
    holds fits sourceTyped evaluation call
  have none : (target.declaration.params.toList.filter fun _ => false).map Param.fvarId = [] := by
    simp
  exact ownedPapCallRunTagged refines caller callerBase target keep (fun _ => false) member
    paramsNodup baseContext_eq (by rw [none]; exact ready) name_eq function_eq parameterTypes fewer
    roomFit resultType applications resultsObjects codePointers holds fits sourceTyped evaluation
    (by
      rw [keptArguments_false (parameterTypes.parametersTyped sourceTyped evaluation)]
      intro _ member
      exact nomatch member)
    call

end ClosureOwnedCallsRefine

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

/--
**The owned call node with pointers (claim level 1).**
The node of `ofCheckCallWith` for a callee with partial applications: let the body of `target` be
certified by `ClosureCasesReady … target paps` (`ready`), the closed calls of `P` be
`ClosureOwnedCallsRefine … code paps` at every code map whose closure applications refine
(`refines`), and the caller `callee` have the base context of the function section
(`calleeBase`). Then a call `call` of `target` that is not a tail call, of erased-free arguments,
with the types of the parameters of `target`, the counts of the kept arguments bounded by those of
the owned locals and the type of the result of `target`, followed by a body certified by
`CalleeBodyReadyAt … counted []` (`nextReady`) that passes the setter check of closure bodies
(`ClosureLeafReady`, `leaf`), certifies `.let declaration next` by
`ClosureOwnedBodyReady … paps owned borrowed room`: the owned call node with pointers
(`ClosureOwnedBodyReady.ownedPapCall`) with the runs of `ClosureOwnedCallsRefine.ownedPapCallRun`.
For every program, runtime, module, callee and body.
-/
theorem papCallNode {targets : Name → Option Clight.Function} {declaration : LetDecl .impure}
    {next : Code .impure} {counted : Bool} {owned borrowed : List FVarId} {room : Nat}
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
    (calleeBase : callee.baseContext = resolved.context runtimeBoundary)
    (target : GeneratedCallee program runtime) (keep : Param .impure → Bool) {targetRoom : Nat}
    (member : target.declaration ∈ P)
    (paramsNodup : (target.declaration.params.toList.map fun param => param.fvarId.name).Nodup)
    (baseContext_eq : target.baseContext = resolved.context runtimeBoundary)
    (ready :
      ClosureCasesReady certified program runtime projectionIds P primitives functions target paps
        ((target.declaration.params.toList.filter keep).map Param.fvarId) [] targetRoom [] []
        target.code)
    (roomFit : targetRoom ≤ room)
    (nextReady :
      CalleeBodyReadyAt certified program runtime projectionIds P primitives functions callee
        counted [] next)
    (leaf : ClosureLeafReady primitives next)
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
      paps owned borrowed room (.let declaration next) :=
  .ownedPapCall call notTail variables
    (ClosureOwnedCallsRefine.ownedPapCallRun refines callee calleeBase target keep member
      paramsNodup baseContext_eq ready name_eq function_eq parameterTypes fewer roomFit resultType)
    nextReady leaf

end ClosureOwnedBodyReady

end CertiLean.CompCert.V318.Concrete.Runtime
