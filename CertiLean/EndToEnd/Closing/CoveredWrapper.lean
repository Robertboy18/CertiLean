/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Heap.CoveredKeeping
import CertiLean.Simulation.Concrete.Body.CoveredCases
import CertiLean.EndToEnd.Closing.CoveredCases

/-!
# The covered route for a wrapper of a body that begins with object `cases`

A wrapper `let y := m params; return y` whose callee `m` begins with object `cases` is claimed with
`CoveredCasesEntryRefines`, the claim of a body that begins with object `cases`. The cases member
needs its arguments tagged below `2 ^ 32` (`ConstructorsTagged`), which the signatures of a
covered module (`CoveredCallRunsAboveWith`) do not carry. So the calls of the module are run from
tagged caller states (`TaggedCallRunsAbove`): the cases member by its `CoveredCasesReady` body
from the caller's tags (`ConstructorsTagged.callEntry`), the other members as covered calls that
ignore the tags. The wrapper's call `let` reads its arguments from locals, which are tagged at the
covered fact with `ConstructorsTagged`, and the entry fact comes from the placed arguments
(`ConstructorsTagged.of_imageArguments`).

The main results:
* `CoveredModule.taggedCallRuns_cons`: a covered module with a cases member in front has tagged
  runs;
* `CoveredRunReady.countedCallReturnTagged`: a let-call-return body that `CoveredRunReady` takes
  runs at the tagged covered fact;
* `Closing.Input.coveredCasesWrapperRefines`: at the inline-closure header, from the kernel checks
  of the members (`checkCoveredBody`), of the cases member (`checkCoveredCases`) and of the
  wrapper (`checkCoveredBody` over the call table with the cases member), the wrapper's
  `CoveredCasesEntryRefines`, for every program;
* `CoveredCasesEntryRefines.swap`: the claim does not depend on the order of the module, since a
  closed call reads its module only by membership (`Source.closedCall_of_subset`).
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean

/-- A fresh frame of a `ConstructorsTagged` state is `ConstructorsTagged`: it has no locals and
the same heap. -/
theorem ConstructorsTagged.enter {state : CertiLean.Runtime.State}
    (tagged : ConstructorsTagged state) : ConstructorsTagged (Source.Model.enter state) where
  locals _ _ read := by
    simp [Source.Model.enter, CertiLean.Runtime.State.read] at read
  fields _ _ _ _ _ lookup constructor value member :=
    (tagged.fields lookup constructor value member).of_heap_eq (by rfl)

/-- The entry state of a call from a `ConstructorsTagged` caller state on constructor values is
`ConstructorsTagged`: `ConstructorsTagged.bindParams` from `ConstructorsTagged.enter`. -/
theorem ConstructorsTagged.callEntry {primitives : CertiLean.Runtime.Primitives}
    {params : List (Param .impure)} {arguments : List CertiLean.Runtime.Value}
    {state : CertiLean.Runtime.State} (tagged : ConstructorsTagged state)
    (argumentsTagged : ∀ argument ∈ arguments, ObjectTagDiscriminant state argument) :
    ∀ entryState,
      CertiLean.bindParams (Runtime.model primitives) params arguments
          (Source.Model.enter state) = some entryState →
        ConstructorsTagged entryState :=
  fun _ bound => ConstructorsTagged.bindParams bound
    (fun argument member => (argumentsTagged argument member).of_heap_eq (by rfl)) tagged.enter

section TaggedCall

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}

/-- A closed call of a body that begins with object `cases`, ready at the fact
`ConstructorsTagged`, from a `ConstructorsTagged` caller state on constructor values:
`CoveredModule.casesCallReturn` with the entry fact from `ConstructorsTagged.callEntry`. -/
theorem CoveredModule.casesCallReturn_of_tagged
    {P : List (Decl .impure)}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (module : CoveredModule projectionIds primitives P signatures)
    (top : GeneratedCallee program runtime)
    (baseContext_eq : top.baseContext = resolved.context runtimeBoundary)
    (layer : ObjectTagLayer program runtime)
    (unique : ∀ d ∈ P, d.name = top.declaration.name → d = top.declaration)
    (notPrimitive :
      ∀ arguments state finalState result,
        ¬ primitives.call top.declaration.name arguments state finalState result)
    (distinct : (top.declaration.params.toList.map (·.fvarId.name)).Nodup)
    {cost : Nat}
    (ready :
      ∀ (frame : List CertiLean.Runtime.Value) (headroom : Nat),
        CoveredCasesReady certified program runtime projectionIds primitives top.directContext
          top.declaration.type top.lowered.function signatures frame headroom (headroom + cost)
          (CertiLean.Runtime.ownedArguments (top.declaration.params.toList.map (·.borrow))
            (top.declaration.params.toList.map (·.fvarId)))
          ConstructorsTagged top.code)
    {arguments frame : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (call :
      Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
        Source.Model.leave top.declaration.name arguments state finalState result)
    (typed : ParametersTyped top.declaration.params.toList arguments)
    (entry :
      CertiLean.Source.Ownership.Invariant.Entry
        (CertiLean.Runtime.ownedArguments (top.declaration.params.toList.map (·.borrow))
          arguments ++ frame) state state)
    (scope :
      CertiLean.Source.Ownership.Invariant.ChildrenPresent state ∧ state.CascadeHeap)
    (tagged : ConstructorsTagged state)
    (argumentsTagged : ∀ argument ∈ arguments, ObjectTagDiscriminant state argument)
    (headroom : Nat) (bounded : 1 + (headroom + cost) < 2 ^ 31) :
    CountedClightCallReturn program runtime projectionIds top.lowered.function
      (GeneratedValueType · top.declaration.type) (headroom + cost) headroom arguments state
      finalState result :=
  module.casesCallReturn top baseContext_eq layer unique notPrimitive distinct ready call typed
    entry scope (ConstructorsTagged.callEntry tagged argumentsTagged) headroom bounded

/-- The source half of a closed call of a body that begins with object `cases` over a covered
module, as the second half of `CoveredModule.coveredCalls`: from `Entry` for the owned arguments
and a frame, in the heap scope, with room for `headroom + cost` and no unboxed scalar argument at
an object parameter, the call returns at `Entry` for the result and the frame, in the heap scope,
with room for `headroom`, and the result is no unboxed scalar at an object result type. It needs no
fact `extra` at the entry: `CoveredCasesReady.returns` reads only the covered fact. -/
theorem CoveredModule.casesCallReturns
    {P : List (Decl .impure)}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (module : CoveredModule projectionIds primitives P signatures)
    (top : GeneratedCallee program runtime)
    (unique : ∀ d ∈ P, d.name = top.declaration.name → d = top.declaration)
    (notPrimitive :
      ∀ arguments state finalState result,
        ¬ primitives.call top.declaration.name arguments state finalState result)
    (distinct : (top.declaration.params.toList.map (·.fvarId.name)).Nodup)
    {cost : Nat} {extra : CertiLean.Runtime.State → Prop}
    (ready :
      ∀ (frame : List CertiLean.Runtime.Value) (headroom : Nat),
        CoveredCasesReady certified program runtime projectionIds primitives top.directContext
          top.declaration.type top.lowered.function signatures frame headroom (headroom + cost)
          (CertiLean.Runtime.ownedArguments (top.declaration.params.toList.map (·.borrow))
            (top.declaration.params.toList.map (·.fvarId)))
          extra top.code)
    {arguments frame : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (call :
      Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
        Source.Model.leave top.declaration.name arguments state finalState result)
    (entry :
      CertiLean.Source.Ownership.Invariant.Entry
        (CertiLean.Runtime.ownedArguments (top.declaration.params.toList.map (·.borrow))
          arguments ++ frame) state state)
    (scope :
      CertiLean.Source.Ownership.Invariant.ChildrenPresent state ∧ state.CascadeHeap)
    {headroom : Nat} (fits : CountsFit (headroom + cost) state)
    (boxedArguments :
      CertiLean.Runtime.ObjectArgumentsBoxed
        (top.declaration.params.toList.map fun parameter => Direct.isObjectType parameter.type)
        arguments)
    (bounded : 1 + (headroom + cost) < 2 ^ 31) :
    CertiLean.Source.Ownership.Invariant.Entry (result :: frame) finalState finalState ∧
      CertiLean.Source.Ownership.Invariant.ChildrenPresent finalState ∧
      finalState.CascadeHeap ∧ CountsFit headroom finalState ∧
      (Direct.isObjectType top.declaration.type = true → ∀ scalar, result ≠ .scalar scalar) := by
  rcases Source.closedCall_cases call with primitive | ⟨d, inP, name_eq, body, value, entryState,
    bodyState, binding, execution, rfl⟩
  · exact absurd primitive (notPrimitive _ _ _ _)
  obtain rfl := unique d inP name_eq
  have code_eq : DeclValue.code body = .code top.code := value.symm.trans top.value
  injection code_eq with body_eq
  subst body_eq
  have bindingWithCall :
      bindParams
          (Runtime.model
            { primitives with
              call :=
                Source.closedCall (rt := Runtime.model primitives) P primitives.call
                  Source.Model.enter Source.Model.leave })
          top.declaration.params.toList arguments (Source.Model.enter state) =
        some entryState :=
    (Source.bindParams_withCall (rt := Runtime.model primitives)
      (Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
        Source.Model.leave) _ _ _).trans binding
  have heap_eq : entryState.heap = state.heap :=
    (CertiLean.Runtime.State.heap_next_of_bindParams binding).1
  obtain ⟨returned, children, cascade, fits', boxedResult⟩ :=
    ((ready frame headroom).withCall _).returns module.coveredCallRuns.contract
      (CoveredFact.bindParams distinct bindingWithCall entry scope)
      (ObjectLocalsBoxed.bindParams distinct top.parameterTypes
        (fun _ member => (CertiLean.Runtime.ownedArguments_sublist _ _).subset member)
        boxedArguments bindingWithCall)
      (fits.of_heap_eq heap_eq) bounded execution
  exact ⟨⟨CertiLean.Source.Ownership.Invariant.Rel.refl _, returned.below, returned.covers,
    returned.live⟩, children, cascade, fits', boxedResult⟩

end TaggedCall

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {sourceJoins : JoinEnv} {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}

/-- `CoveredCallRunsAboveWith ConstructorsTagged` whose calls also take the arguments to be
constructor values in the caller state, as the entry of a body that begins with object `cases`
needs (`ConstructorsTagged.callEntry`). -/
structure TaggedCallRunsAbove (above : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (primitives : Runtime.Primitives)
    (signatures : Name → Option (CountedSignature certified program runtime)) : Prop where
  /-- A call from a tagged state on constructor values is a counted run of the generated function
  from the caller worlds of `above`. -/
  run :
    ∀ {name : Name} {signature : CountedSignature certified program runtime}
      {values : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
      {result : CertiLean.Runtime.Value} {frame : List CertiLean.Runtime.Value},
      signatures name = some signature →
      ParametersTyped signature.callee.declaration.params.toList values →
      CertiLean.Source.Ownership.Invariant.Entry
          (CertiLean.Runtime.ownedArguments
            (signature.callee.declaration.params.toList.map (·.borrow)) values ++ frame)
          state state →
      CertiLean.Source.Ownership.Invariant.ChildrenPresent state ∧ state.CascadeHeap →
      ConstructorsTagged state →
      (∀ value ∈ values, ObjectTagDiscriminant state value) →
      (∀ address, CertiLean.Runtime.Value.heap address ∈ values →
        (state.heap address).isSome) →
      primitives.call name values state finalState result →
      (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
        ∀ headroom, 1 + (headroom + signature.cost) < 2 ^ 31 →
          CountedClightCallRunAbove above (fun _ _ _ => True) program runtime projectionIds
            signature.callee.lowered.function
            (GeneratedValueType · signature.callee.declaration.type) (headroom + signature.cost)
            headroom values state finalState result
  /-- A call keeps the caller's reads, the covered fact for the result and the frame, the heap
  scope, and the room of the counts less the cost. -/
  contract :
    CertiLean.Runtime.CallContract (signatureFlagsCosts signatures) (signatureObjects signatures)
      primitives.call

/-- `coveredCallLetRecursiveOfRun` at the fact `ConstructorsTagged` before the call and no fact
after it, for callees that run from tagged caller states on constructor values
(`TaggedCallRunsAbove`): the arguments of the call are locals, so they are constructor values
(`read_of_mem_evalArgs`, `ConstructorsTagged.locals`). -/
theorem LocatedEntryRelation.coveredCallLetRecursiveAboveTagged
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (runs : TaggedCallRunsAbove above program runtime projectionIds primitives signatures)
    (aboveAt :
      ∀ {allocation : BlockAllocation} {memory : Memory.State},
        rootAllocation.Extends allocation → rootMemory.PreservesReservedBlocks reserved memory →
          above (fun block => LocalBlock targetLocals block ∨ reserved block) allocation memory)
    {headroom : Nat} {frame : List CertiLean.Runtime.Value} {owned consumed kept : List FVarId}
    {declaration : LetDecl .impure} {next : Code .impure}
    {signature : CountedSignature certified program runtime} {ids : List FVarId}
    (callLet :
      CallLet program directContext lowered.function (CountedSignature.functions signatures)
        declaration)
    (notTail : Direct.isTailCall directContext (.let declaration next) = false)
    (signature_eq : signatures callLet.name = some signature)
    (arguments_eq : callLet.arguments.toList = ids.map fun id => (.fvar id : Arg .impure))
    (parameterTypes :
      CallParameterTypes directContext callLet.arguments.toList
        signature.callee.declaration.params.toList)
    (resultTyped :
      ∀ result, GeneratedValueType result signature.callee.declaration.type →
        GeneratedValueType result declaration.type)
    (consumed_eq :
      CertiLean.Runtime.ownedArguments
          (signature.callee.declaration.params.toList.map (·.borrow)) ids = consumed)
    (ownedIds : ∀ id ∈ ids, id ∈ owned)
    (reorder : owned.Perm (consumed ++ kept))
    (fresh : ∀ other ∈ kept, other.name ≠ declaration.fvarId.name)
    (bounded : 1 + (headroom + signature.cost) < 2 ^ 31)
    {root : Option LexicalRoot} {clightTail : List Clight.Statement}
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        sourceJoins sourceResult resultRelation headroom
        (CoveredFact frame (declaration.fvarId :: kept)) next root clightTail) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation (headroom + signature.cost)
      (fun state => CoveredFact frame owned state ∧ ConstructorsTagged state)
      (.let declaration next) root
      clightTail :=
  LocatedEntryRelation.coveredCallLetRecursiveOfRun (after := fun _ => True) runs.contract aboveAt
    callLet notTail signature_eq arguments_eq parameterTypes resultTyped consumed_eq ownedIds
    reorder fresh bounded
    (fun holds tagged evaluation typed entry allocated called =>
      have valuesTagged : ∀ value ∈ _, ObjectTagDiscriminant _ value := fun value member => by
        rw [arguments_eq] at evaluation
        obtain ⟨_, _, read⟩ := read_of_mem_evalArgs evaluation value member
        exact tagged.locals read
      have ⟨reads, run⟩ :=
        runs.run signature_eq typed entry holds.2 tagged valuesTagged allocated called
      ⟨reads, run _ bounded⟩)
    (fun _ _ _ _ _ => trivial)
    (by
      intro valid avoids below unreserved _ _ _ _ _ located counts holds
      exact nextRecursive valid avoids below unreserved located counts holds.1)

/-- **The run of a wrapper `let y := f ids; return y`** at the fact `ConstructorsTagged`, for
callees that run from tagged caller states (`TaggedCallRunsAbove`): the tagged call step
`coveredCallLetRecursiveAboveTagged` before the return of `y`
(`LocatedEntryRelation.countedReturnRecursive`). -/
theorem LocatedEntryRelation.coveredCallReturnTagged
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (runs : TaggedCallRunsAbove above program runtime projectionIds primitives signatures)
    (aboveAt :
      ∀ {allocation : BlockAllocation} {memory : Memory.State},
        rootAllocation.Extends allocation → rootMemory.PreservesReservedBlocks reserved memory →
          above (fun block => LocalBlock targetLocals block ∨ reserved block) allocation memory)
    {returnType : Expr} {headroom finalHeadroom : Nat} {frame : List CertiLean.Runtime.Value}
    {owned consumed kept : List FVarId} {declaration : LetDecl .impure} {result : FVarId}
    {signature : CountedSignature certified program runtime} {ids : List FVarId}
    (callLet :
      CallLet program directContext lowered.function (CountedSignature.functions signatures)
        declaration)
    (notTail : Direct.isTailCall directContext (.let declaration (.return result)) = false)
    (signature_eq : signatures callLet.name = some signature)
    (arguments_eq : callLet.arguments.toList = ids.map fun id => (.fvar id : Arg .impure))
    (parameterTypes :
      CallParameterTypes directContext callLet.arguments.toList
        signature.callee.declaration.params.toList)
    (resultTyped :
      ∀ value, GeneratedValueType value signature.callee.declaration.type →
        GeneratedValueType value declaration.type)
    (consumed_eq :
      CertiLean.Runtime.ownedArguments
          (signature.callee.declaration.params.toList.map (·.borrow)) ids = consumed)
    (ownedIds : ∀ id ∈ ids, id ∈ owned)
    (reorder : owned.Perm (consumed ++ kept))
    (fresh : ∀ other ∈ kept, other.name ≠ declaration.fvarId.name)
    (returnReady : ReturnTypeReadiness.ReturnReady directContext returnType result)
    (le : finalHeadroom ≤ headroom)
    (bounded : 1 + (headroom + signature.cost) < 2 ^ 31) {root : Option LexicalRoot} :
    CountedReturnRecursive program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      returnType sourceJoins sourceResult (headroom + signature.cost) finalHeadroom
      (fun state => CoveredFact frame owned state ∧ ConstructorsTagged state)
      (.let declaration (.return result)) root :=
  LocatedEntryRelation.coveredCallLetRecursiveAboveTagged runs aboveAt callLet notTail
    signature_eq arguments_eq parameterTypes resultTyped consumed_eq ownedIds reorder fresh bounded
    (LocatedEntryRelation.countedReturnRecursive result returnReady le)

/-- **A covered wrapper `let y := f ids; return y` runs at the fact `ConstructorsTagged`** when
its value is a full application (`isCall`) and the callees run from tagged caller states
(`TaggedCallRunsAbove`): of the constructors of `CoveredRunReady`, only `call` makes a `let` of a
full application, and its body `return y` is the constructor `return`; then
`coveredCallReturnTagged`. -/
theorem CoveredRunReady.countedCallReturnTagged
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (runs : TaggedCallRunsAbove above program runtime projectionIds primitives signatures)
    (aboveAt :
      ∀ {allocation : BlockAllocation} {memory : Memory.State},
        rootAllocation.Extends allocation → rootMemory.PreservesReservedBlocks reserved memory →
          above (fun block => LocalBlock targetLocals block ∨ reserved block) allocation memory)
    {returnType : Expr} {headroom finalHeadroom : Nat} {frame : List CertiLean.Runtime.Value}
    {owned : List FVarId} {declaration : LetDecl .impure} {result : FVarId}
    {name : Name} {arguments : Array (Arg .impure)}
    (isCall : declaration.value = .fap name arguments)
    (ready :
      CoveredRunReady certified program runtime projectionIds primitives directContext returnType
        lowered.function signatures frame finalHeadroom headroom owned
        (.let declaration (.return result)))
    (bounded : 1 + headroom < 2 ^ 31) {root : Option LexicalRoot} :
    CountedReturnRecursive program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      returnType sourceJoins sourceResult headroom finalHeadroom
      (fun state => CoveredFact frame owned state ∧ ConstructorsTagged state)
      (.let declaration (.return result)) root := by
  cases ready with
  | call callLet notTail signature_eq arguments_eq parameterTypes resultTyped consumed_eq ownedIds
      reorder fresh _ nextReady =>
      cases nextReady with
      | «return» _ returnReady le _ =>
          exact LocatedEntryRelation.coveredCallReturnTagged runs aboveAt callLet notTail
            signature_eq arguments_eq parameterTypes resultTyped consumed_eq ownedIds reorder fresh
            returnReady le bounded
  | boxedScalar =>
      rename_i valueShape _ _ _
      rw [isCall] at valueShape
      cases valueShape
  | _ => simp_all
/-- **The call of a wrapper `let y := f args; return y`**, entered at the covered fact and
`ConstructorsTagged`, from a `CoveredRunReady` body whose value is a full application, is a
`CountedClightCallReturn`: `CountedClightCallReturn.of_countedReturnRecursive` of
`CoveredRunReady.countedCallReturnTagged`, at the runs `TaggedCallRunsAbove` that hold at every
world. -/
theorem lower_wrapperClightCallReturn
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (callee : GeneratedCallee program runtime)
    (runs :
      TaggedCallRunsAbove (fun _ _ _ => True) program runtime projectionIds primitives signatures)
    {headroom finalHeadroom : Nat} {frame : List CertiLean.Runtime.Value} {owned : List FVarId}
    {declaration : LetDecl .impure} {resultId : FVarId} {name : Name}
    {callArguments : Array (Arg .impure)}
    (code_eq : callee.code = .let declaration (.return resultId))
    (isCall : declaration.value = .fap name callArguments)
    (ready :
      CoveredRunReady certified program runtime projectionIds primitives callee.directContext
        callee.declaration.type callee.lowered.function signatures frame finalHeadroom headroom
        owned callee.code)
    (bounded : 1 + headroom < 2 ^ 31)
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
    (typed : ParametersTyped callee.declaration.params.toList arguments)
    (bound :
      bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (entryFact : CoveredFact frame owned entryState) (entryTagged : ConstructorsTagged entryState)
    (execution :
      Exec (Runtime.model primitives) .empty entryState callee.code
        (.returned value bodyState)) :
    CountedClightCallReturn program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type) headroom finalHeadroom arguments state
      (Source.Model.leave state bodyState) value :=
  (CountedClightCallReturn.of_countedReturnRecursive callee
    (fact := fun state => CoveredFact frame owned state ∧ ConstructorsTagged state)
    (fun _ _ _ _ _ => by
      rw [code_eq] at ready ⊢
      exact CoveredRunReady.countedCallReturnTagged runs (fun _ _ => trivial) isCall ready bounded)
    bound
    (SourceStateTyped.of_bindParams callee.parameterTypes typed
      (SourceStateTyped.enter callee.directContext state) bound)
    ⟨entryFact, entryTagged⟩ execution).allArguments (bindParams_length_eq_of_some bound)
      callee.parameters_length

/-- **A closed call of a wrapper `let y := f args; return y`** whose callees run from tagged
caller states (`TaggedCallRunsAbove` at the closed calls of `P`): for a generated callee `top`
whose declaration is every declaration of `P` with its name (`unique`), which no primitive call
answers (`notPrimitive`), with distinct parameter names (`distinct`), and whose body is a
`CoveredRunReady` let of a full application at every frame and headroom, every closed call of `P`
of the name of `top` from a state at `Entry` for the owned arguments and a frame, in the heap
scope, where binding the arguments gives a `ConstructorsTagged` state (`entryTagged`), is a
`CountedClightCallReturn`: as `CoveredModule.casesCallReturn`, with
`lower_wrapperClightCallReturn`. -/
theorem TaggedCallRunsAbove.wrapperCallReturn
    {P : List (Decl .impure)}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (runs :
      TaggedCallRunsAbove (fun _ _ _ => True) program runtime projectionIds
        { primitives with
          call := Source.closedCall (rt := Runtime.model primitives) P primitives.call
            Source.Model.enter Source.Model.leave }
        signatures)
    (top : GeneratedCallee program runtime)
    (unique : ∀ d ∈ P, d.name = top.declaration.name → d = top.declaration)
    (notPrimitive :
      ∀ arguments state finalState result,
        ¬ primitives.call top.declaration.name arguments state finalState result)
    (distinct : (top.declaration.params.toList.map (·.fvarId.name)).Nodup)
    {declaration : LetDecl .impure} {resultId : FVarId} {name : Name}
    {callArguments : Array (Arg .impure)} {cost : Nat}
    (code_eq : top.code = .let declaration (.return resultId))
    (isCall : declaration.value = .fap name callArguments)
    (ready :
      ∀ (frame : List CertiLean.Runtime.Value) (headroom : Nat),
        CoveredRunReady certified program runtime projectionIds primitives top.directContext
          top.declaration.type top.lowered.function signatures frame headroom (headroom + cost)
          (CertiLean.Runtime.ownedArguments (top.declaration.params.toList.map (·.borrow))
            (top.declaration.params.toList.map (·.fvarId)))
          top.code)
    {arguments frame : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (call :
      Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
        Source.Model.leave top.declaration.name arguments state finalState result)
    (typed : ParametersTyped top.declaration.params.toList arguments)
    (entry :
      CertiLean.Source.Ownership.Invariant.Entry
        (CertiLean.Runtime.ownedArguments (top.declaration.params.toList.map (·.borrow))
          arguments ++ frame) state state)
    (scope :
      CertiLean.Source.Ownership.Invariant.ChildrenPresent state ∧ state.CascadeHeap)
    (entryTagged :
      ∀ entryState,
        bindParams (Runtime.model primitives) top.declaration.params.toList arguments
            (Source.Model.enter state) = some entryState →
          ConstructorsTagged entryState)
    (headroom : Nat) (bounded : 1 + (headroom + cost) < 2 ^ 31) :
    CountedClightCallReturn program runtime projectionIds top.lowered.function
      (GeneratedValueType · top.declaration.type) (headroom + cost) headroom arguments
      state finalState result := by
  rcases Source.closedCall_cases call with primitive | ⟨d, inP, name_eq, body, value, entryState,
    bodyState, binding, execution, rfl⟩
  · exact absurd primitive (notPrimitive _ _ _ _)
  obtain rfl := unique d inP name_eq
  have body_code : DeclValue.code body = .code top.code := value.symm.trans top.value
  injection body_code with body_eq
  subst body_eq
  have bindingWithCall :
      bindParams
          (Runtime.model
            { primitives with
              call :=
                Source.closedCall (rt := Runtime.model primitives) P primitives.call
                  Source.Model.enter Source.Model.leave })
          top.declaration.params.toList arguments (Source.Model.enter state) =
        some entryState :=
    (Source.bindParams_withCall (rt := Runtime.model primitives)
      (Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
        Source.Model.leave) _ _ _).trans binding
  exact lower_wrapperClightCallReturn top runs code_eq isCall
    ((ready frame headroom).withCall _) bounded typed bindingWithCall
    (CoveredFact.bindParams distinct bindingWithCall entry scope) (entryTagged entryState binding)
    execution

open CertiLean.Source.Ownership.Invariant (ImageUnshared) in
/-- **A wrapper `let y := f args; return y` returns at the top level on placed arguments (claim
level 1).** At the premises of `TaggedCallRunsAbove.wrapperCallReturn`, for arguments placed by a
heap image (`ImageArguments`) as in `CoveredModule.casesReturning_of_imageArguments`: the call of
the generated function of `top` returns a value related to the source result of every closed call
of `P`, from the entry fact `ConstructorsTagged.of_imageArguments`. -/
theorem TaggedCallRunsAbove.wrapperReturning_of_imageArguments
    {P : List (Decl .impure)}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (top : GeneratedCallee program runtime)
    (runs :
      TaggedCallRunsAbove (fun _ _ _ => True) program runtime projectionIds
        { primitives with
          call := Source.closedCall (rt := Runtime.model primitives) P primitives.call
            Source.Model.enter Source.Model.leave }
        signatures)
    (unique : ∀ d ∈ P, d.name = top.declaration.name → d = top.declaration)
    (notPrimitive :
      ∀ arguments state finalState result,
        ¬ primitives.call top.declaration.name arguments state finalState result)
    (distinct : (top.declaration.params.toList.map (·.fvarId.name)).Nodup)
    {declaration : LetDecl .impure} {resultId : FVarId} {name : Name}
    {callArguments : Array (Arg .impure)} {cost : Nat}
    (code_eq : top.code = .let declaration (.return resultId))
    (isCall : declaration.value = .fap name callArguments)
    (ready :
      ∀ (frame : List CertiLean.Runtime.Value) (headroom : Nat),
        CoveredRunReady certified program runtime projectionIds primitives top.directContext
          top.declaration.type top.lowered.function signatures frame headroom (headroom + cost)
          (CertiLean.Runtime.ownedArguments (top.declaration.params.toList.map (·.borrow))
            (top.declaration.params.toList.map (·.fvarId)))
          top.code)
    (inputs : ImageArguments) (initialMemory : Memory.State) {headroom : Nat}
    (room : 1 + (headroom + cost) < 2 ^ 31)
    (typed : ParametersTyped top.declaration.params.toList inputs.sources)
    (fits : ∀ payload, ImageValue.tagged payload ∈ inputs.values → payload < UInt32.size)
    (fieldsFit :
      ∀ object ∈ inputs.image, ∀ payload,
        ImageValue.tagged payload ∈ object.objectFields → payload < UInt32.size)
    (unshared :
      ImageUnshared inputs.image
        (CertiLean.Runtime.ownedArguments
          (top.declaration.params.toList.map (·.borrow)) inputs.values))
    (casted :
      ArgumentsCasted program runtime (inputs.image.target initialMemory).1
        (top.lowered.function.parameters.map Prod.snd) (inputs.targets initialMemory)) :
    ∃ allocation,
      HeapBoundary projectionIds (LocalBlock HeapImage.noLocals) (fun _ => none)
          (headroom + cost) allocation inputs.image.source
          (inputs.image.target initialMemory).1 ∧
        ∀ {finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
          Source.closedCall (rt := Runtime.model primitives) P primitives.call
              Source.Model.enter Source.Model.leave top.declaration.name inputs.sources
              inputs.image.source finalState result →
          ∀ {continuation : ClightSemantics.Continuation (clightModel program runtime)},
            continuation.IsCall →
            ∃ resultValue finalMemory finalAllocation traces,
              ClightSemantics.Steps (clightModel program runtime)
                  (Clight1FunctionEntry program runtime)
                  (.calling (.internal top.lowered.function)
                    (inputs.targets initialMemory) continuation
                    (inputs.image.target initialMemory).1)
                  traces
                  (.returning resultValue continuation.callContinuation finalMemory) ∧
                allocation.Extends finalAllocation ∧
                finalAllocation.ValueRelation result resultValue :=
  CountedClightCallReturn.returning_of_imageArguments inputs initialMemory room
    (fun call => runs.wrapperCallReturn (frame := []) top unique notPrimitive distinct code_eq
        isCall ready call typed (by rw [List.append_nil]; exact inputs.entry unshared)
        ⟨HeapImage.source_childrenPresent inputs.wellFormed, HeapImage.source_cascadeHeap _⟩
        (fun _ binding => ConstructorsTagged.of_imageArguments inputs fits fieldsFit binding)
        headroom room) casted

/-- `TaggedCoveredCall projectionIds signature values state finalState result`: `CoveredCall`
whose Clight run is claimed only from a `ConstructorsTagged` state on constructor values. -/
def TaggedCoveredCall (projectionIds : ProjectionHeaderClight.Identifiers)
    (signature : CountedSignature certified program runtime)
    (values : List CertiLean.Runtime.Value) (state finalState : CertiLean.Runtime.State)
    (result : CertiLean.Runtime.Value) : Prop :=
  (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
    ∀ frame : List CertiLean.Runtime.Value,
      CertiLean.Source.Ownership.Invariant.Entry
          (CertiLean.Runtime.ownedArguments
            (signature.callee.declaration.params.toList.map (·.borrow)) values ++ frame)
          state state →
      CertiLean.Source.Ownership.Invariant.ChildrenPresent state ∧ state.CascadeHeap →
      (∀ address, CertiLean.Runtime.Value.heap address ∈ values →
        (state.heap address).isSome) →
      (ConstructorsTagged state → (∀ value ∈ values, ObjectTagDiscriminant state value) →
        ParametersTyped signature.callee.declaration.params.toList values →
        ∀ headroom, 1 + (headroom + signature.cost) < 2 ^ 31 →
          CountedClightCallReturn program runtime projectionIds signature.callee.lowered.function
            (GeneratedValueType · signature.callee.declaration.type) (headroom + signature.cost)
            headroom values state finalState result) ∧
      ∀ headroom, CountsFit (headroom + signature.cost) state →
        CertiLean.Runtime.ObjectArgumentsBoxed
          (signature.callee.declaration.params.toList.map fun parameter =>
            Direct.isObjectType parameter.type) values →
        1 + (headroom + signature.cost) < 2 ^ 31 →
        CertiLean.Source.Ownership.Invariant.Entry (result :: frame) finalState finalState ∧
          CertiLean.Source.Ownership.Invariant.ChildrenPresent finalState ∧
          finalState.CascadeHeap ∧ CountsFit headroom finalState ∧
          (Direct.isObjectType signature.callee.declaration.type = true →
            ∀ scalar, result ≠ .scalar scalar)

/-- A `CoveredCall` is a `TaggedCoveredCall`: its run needs no tag. -/
theorem CoveredCall.tagged {signature : CountedSignature certified program runtime}
    {values : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (covered : CoveredCall projectionIds signature values state finalState result) :
    TaggedCoveredCall projectionIds signature values state finalState result :=
  ⟨covered.1, fun frame entry scope allocated =>
    ⟨fun _ _ => (covered.2 frame entry scope allocated).1,
      (covered.2 frame entry scope allocated).2⟩⟩

/-- The calls by `primitives.call` of the names of `signatures` are `TaggedCallRunsAbove above`
when every call of a name that `signatures` maps to `signature` has the outcome
`TaggedCoveredCall` of `signature`, as `CoveredCallRuns.of_calls` and `CoveredCallRuns.above`. -/
theorem TaggedCallRunsAbove.of_calls
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    (calls :
      ∀ {name : Name} {signature : CountedSignature certified program runtime}
        {values : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
        {result : CertiLean.Runtime.Value},
        signatures name = some signature →
        primitives.call name values state finalState result →
        TaggedCoveredCall projectionIds signature values state finalState result) :
    TaggedCallRunsAbove above program runtime projectionIds primitives signatures where
  run := fun signature_eq typed entry scope tagged valuesTagged allocated call =>
    let ⟨reads, covered⟩ := calls signature_eq call
    ⟨reads, fun headroom bounded =>
      (CountedClightCallRunAt.true_iff.2
        (((covered _ entry scope allocated).1 tagged valuesTagged typed headroom
          bounded).callRun)).above⟩
  contract := by
    intro callee flags cost arguments state state' result frame headroom flags_eq call entry
      scope fits allocated boxedArguments bounded
    simp only [signatureFlagsCosts, Option.map_eq_some_iff, Prod.mk.injEq] at flags_eq
    obtain ⟨signature, signature_eq, flags_eq, cost_eq⟩ := flags_eq
    subst flags_eq cost_eq
    rw [signatureObjects_of_eq signature_eq] at boxedArguments ⊢
    obtain ⟨reads, covered⟩ := calls signature_eq call
    exact ⟨reads, (covered frame entry scope allocated).2 headroom fits boxedArguments bounded⟩

/-- **The tagged calls of a covered module with a cases member in front.** For a covered module
`P` with signatures `signatures` and a signature `ms` whose callee's body is `CoveredCasesReady` at
the fact `ConstructorsTagged` with the calls of `signatures`, whose name no signature and no other
declaration of `P` has and no primitive call answers: the closed calls of `ms.callee.declaration
:: P` are `TaggedCallRunsAbove` at the signatures with `ms` added. The other names have their
`CoveredCall` (`CoveredModule.coveredCalls` of `CoveredModule.cons`, `CoveredCall.tagged`); the
name of `ms` has its source half from `casesCallReturns` and its run from a tagged caller from
`casesCallReturn_of_tagged`. -/
theorem CoveredModule.taggedCallRuns_cons
    {P : List (Decl .impure)}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    (module : CoveredModule projectionIds primitives P signatures)
    (ms : CountedSignature certified program runtime)
    (layer : ObjectTagLayer program runtime)
    (fresh : ∀ name signature, signatures name = some signature →
      ms.callee.declaration.name ≠ name)
    (unique : ∀ d ∈ P, d.name ≠ ms.callee.declaration.name)
    (notPrimitive :
      ∀ arguments state finalState result,
        ¬ primitives.call ms.callee.declaration.name arguments state finalState result)
    (distinct : (ms.callee.declaration.params.toList.map (·.fvarId.name)).Nodup)
    (ready :
      ∀ (frame : List CertiLean.Runtime.Value) (headroom : Nat),
        CoveredCasesReady certified program runtime projectionIds primitives
          ms.callee.directContext ms.callee.declaration.type ms.callee.lowered.function
          signatures frame headroom (headroom + ms.cost)
          (CertiLean.Runtime.ownedArguments (ms.callee.declaration.params.toList.map (·.borrow))
            (ms.callee.declaration.params.toList.map (·.fvarId)))
          ConstructorsTagged ms.callee.code) :
    TaggedCallRunsAbove above program runtime projectionIds
      { primitives with
        call := Source.closedCall (rt := Runtime.model primitives) (ms.callee.declaration :: P)
          primitives.call Source.Model.enter Source.Model.leave }
      (fun name => if name = ms.callee.declaration.name then some ms else signatures name) := by
  have consModule := module.cons ms.callee.declaration fresh
  have consUnique : ∀ d ∈ ms.callee.declaration :: P,
      d.name = ms.callee.declaration.name → d = ms.callee.declaration := by
    intro d member named
    rcases List.mem_cons.mp member with rfl | member
    · rfl
    · exact absurd named (unique d member)
  refine TaggedCallRunsAbove.of_calls ?_
  intro name signature values state finalState result signature_eq call
  by_cases named : name = ms.callee.declaration.name
  · subst named
    simp only [↓reduceIte, Option.some.injEq] at signature_eq
    subst signature_eq
    refine ⟨?_, fun frame entry scope _ => ⟨fun tagged valuesTagged typed headroom bounded => ?_,
      fun headroom fits boxedArguments bounded => ?_⟩⟩
    · rcases Source.closedCall_cases call with primitive | ⟨_, _, _, _, _, _, _, _, _, rfl⟩
      · exact absurd primitive (notPrimitive _ _ _ _)
      · intro _
        rfl
    · exact consModule.casesCallReturn_of_tagged ms.callee ms.baseContext_eq layer consUnique
        notPrimitive distinct ready call typed entry scope tagged valuesTagged headroom bounded
    · exact consModule.casesCallReturns ms.callee consUnique notPrimitive distinct ready call entry
        scope fits boxedArguments bounded
  · simp only [named, ↓reduceIte] at signature_eq
    exact (consModule.coveredCalls signature_eq call).tagged

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

namespace Closing.Input

/-- At the inline-closure header, a covered module and a generated callee in the function section
of the input whose body passes `checkCoveredCases` with a call check over the module's signatures
give the tagged calls of the module with the callee's declaration in front: the callee's signature
is the callee at cost `budget`, its body is `CoveredCasesReady` at `ConstructorsTagged`
(`checkCoveredCases_sound`) and `CoveredModule.taggedCallRuns_cons` gives the runs. -/
theorem taggedCallRuns_casesMember (input : Input) (inline : input.inlineClosure = true)
    {info : GlobalInfo} {P : List (Decl .impure)}
    {signatures : Name → Option (CountedSignature input.programCertificate
      (input.headerProgram inline) (input.headerRuntime inline))}
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    (module :
      CoveredModule Program.GeneratedMainInlineHeader.identifiers.projection
        (Source.Model.prims.withPartialApply info) P signatures)
    (callee : GeneratedCallee (input.headerProgram inline) (input.headerRuntime inline))
    (baseContext_eq : callee.baseContext = input.resolved.context input.runtime)
    {call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)}
    (calls : CoveredCallsChecked callee.directContext callee.lowered.function signatures call)
    {fuel budget : Nat}
    (checked :
      checkCoveredCases callee.directContext call budget
        (CertiLean.Runtime.ownedArguments (callee.declaration.params.toList.map (·.borrow))
          (callee.declaration.params.toList.map (·.fvarId)))
        (callee.declaration.params.toList.map (·.fvarId)) fuel callee.code = true)
    (fresh : ∀ name signature, signatures name = some signature →
      callee.declaration.name ≠ name)
    (unique : ∀ d ∈ P, d.name ≠ callee.declaration.name)
    (notExtern : callee.declaration.name ∉ Source.primNames)
    (distinct : (callee.declaration.params.toList.map (·.fvarId.name)).Nodup) :
    ∃ ms : CountedSignature input.programCertificate (input.headerProgram inline)
        (input.headerRuntime inline),
      ms.callee = callee ∧ ms.cost = budget ∧
        TaggedCallRunsAbove above (input.headerProgram inline) (input.headerRuntime inline)
          Program.GeneratedMainInlineHeader.identifiers.projection
          { Source.Model.prims.withPartialApply info with
            call := Source.closedCall
              (rt := Runtime.model (Source.Model.prims.withPartialApply info))
              (callee.declaration :: P) (Source.Model.prims.withPartialApply info).call
              Source.Model.enter Source.Model.leave }
          (fun name => if name = callee.declaration.name then some ms else signatures name) := by
  obtain ⟨includes, decrementRefinement, ⟨incrementHeader⟩, ⟨decrementHeader⟩, lets, literals,
      constructors⟩ :=
    BodyProfile.facts_of_covered
      (BodyProfile.header_covered input.programCertificate [] (input.inlineHeader_build_eq inline)
        info)
  have directContext_eq :
      callee.directContext = {
        input.resolved.context input.runtime with
        currentFunction := callee.declaration.name
        currentParameters := callee.declaration.params } := by
    rw [callee.context_eq, baseContext_eq]
  let ms : CountedSignature input.programCertificate (input.headerProgram inline)
      (input.headerRuntime inline) :=
    { callee, baseContext_eq, cost := budget, floor := fun _ => 0 }
  exact ⟨ms, rfl, rfl, module.taggedCallRuns_cons ms
    (ObjectTagLayer.header input.programCertificate [] (input.inlineHeader_build_eq inline)
      (DataRuntimeIncludes.dataRuntime _ _ _).isScalar)
    fresh unique (fun _ _ _ _ call => notExtern (Source.Model.Prim.mem_primNames call)) distinct
    (fun frame headroom =>
      checkCoveredCases_sound (frame := frame) includes decrementRefinement incrementHeader
        decrementHeader lets ⟨⟨_, directContext_eq⟩, literals⟩ constructors calls headroom
        callee.returnTypesReady checked)⟩

/-- **The covered claim of a wrapper of a member that begins with object `cases`**, at the
inline-closure header, for every covered module `P`: for a member callee `member` whose body
passes `checkCoveredCases` with a call check over the signatures of `P`, and a wrapper callee
`top`, not named by those signatures, whose body `let y := f ids; return y` (`code_eq`, `isCall`)
is `CoveredRunReady` at every signature of `member` at cost `budget` (`ready`) within `cost`,
the wrapper has the claim `CoveredCasesEntryRefines` at cost `cost` in the module
`member :: top :: P`: `CoveredModule.cons` for the wrapper, `taggedCallRuns_casesMember` for the
member and `TaggedCallRunsAbove.wrapperReturning_of_imageArguments`. -/
theorem coveredCasesWrapperModuleRefines (input : Input) (inline : input.inlineClosure = true)
    {info : GlobalInfo} {P : List (Decl .impure)}
    {signatures : Name → Option (CountedSignature input.programCertificate
      (input.headerProgram inline) (input.headerRuntime inline))}
    (module :
      CoveredModule Program.GeneratedMainInlineHeader.identifiers.projection
        (Source.Model.prims.withPartialApply info) P signatures)
    (member : GeneratedCallee (input.headerProgram inline) (input.headerRuntime inline))
    (memberBase : member.baseContext = input.resolved.context input.runtime)
    {memberCall : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)}
    (memberCalls :
      CoveredCallsChecked member.directContext member.lowered.function signatures memberCall)
    {memberFuel budget : Nat}
    (memberChecked :
      checkCoveredCases member.directContext memberCall budget
        (CertiLean.Runtime.ownedArguments (member.declaration.params.toList.map (·.borrow))
          (member.declaration.params.toList.map (·.fvarId)))
        (member.declaration.params.toList.map (·.fvarId)) memberFuel member.code = true)
    (memberFresh : ∀ name signature, signatures name = some signature →
      member.declaration.name ≠ name)
    (memberUnique : ∀ d ∈ P, d.name ≠ member.declaration.name)
    (memberNotExtern : member.declaration.name ∉ Source.primNames)
    (memberDistinct : (member.declaration.params.toList.map (·.fvarId.name)).Nodup)
    (top : GeneratedCallee (input.headerProgram inline) (input.headerRuntime inline))
    (topFresh : ∀ name signature, signatures name = some signature →
      top.declaration.name ≠ name)
    (topUnique : ∀ d ∈ P, d.name ≠ top.declaration.name)
    (names_ne : member.declaration.name ≠ top.declaration.name)
    (topNotExtern : top.declaration.name ∉ Source.primNames)
    (topDistinct : (top.declaration.params.toList.map (·.fvarId.name)).Nodup)
    {declaration : LetDecl .impure} {resultId : FVarId} {name : Name}
    {callArguments : Array (Arg .impure)} {cost : Nat}
    (code_eq : top.code = .let declaration (.return resultId))
    (isCall : declaration.value = .fap name callArguments)
    (ready :
      ∀ ms : CountedSignature input.programCertificate (input.headerProgram inline)
          (input.headerRuntime inline),
        ms.callee = member → ms.cost = budget →
        ∀ (frame : List CertiLean.Runtime.Value) (headroom : Nat),
          CoveredRunReady input.programCertificate (input.headerProgram inline)
            (input.headerRuntime inline) Program.GeneratedMainInlineHeader.identifiers.projection
            (Source.Model.prims.withPartialApply info) top.directContext top.declaration.type
            top.lowered.function
            (fun name => if name = member.declaration.name then some ms else signatures name)
            frame headroom (headroom + cost)
            (CertiLean.Runtime.ownedArguments (top.declaration.params.toList.map (·.borrow))
              (top.declaration.params.toList.map (·.fvarId)))
            top.code) :
    CoveredCasesEntryRefines (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection
      (Source.Model.prims.withPartialApply info) (member.declaration :: top.declaration :: P)
      top.declaration top.lowered.function cost := by
  obtain ⟨ms, callee_eq, cost_eq, runs⟩ :=
    input.taggedCallRuns_casesMember inline (above := fun _ _ _ => True)
      (module.cons top.declaration topFresh) member memberBase memberCalls memberChecked
      (fun name signature some_eq => memberFresh name signature some_eq)
      (fun d mem => by
        rcases List.mem_cons.mp mem with rfl | mem
        · exact names_ne.symm
        · exact memberUnique d mem)
      memberNotExtern memberDistinct
  have unique : ∀ d ∈ member.declaration :: top.declaration :: P,
      d.name = top.declaration.name → d = top.declaration := by
    intro d mem named
    rcases List.mem_cons.mp mem with rfl | mem
    · exact absurd named names_ne
    rcases List.mem_cons.mp mem with rfl | mem
    · rfl
    · exact absurd named (topUnique d mem)
  intro inputs initialMemory headroom room typed fits fieldsFit unshared casted
  exact runs.wrapperReturning_of_imageArguments top unique
    (fun _ _ _ _ call => topNotExtern (Source.Model.Prim.mem_primNames call)) topDistinct code_eq
    isCall (ready ms callee_eq cost_eq) inputs initialMemory room typed fits fieldsFit unshared
    casted

/-- The premise `ready` of `coveredCasesWrapperModuleRefines` from the covered check: at the
inline-closure header, a wrapper callee in the function section of the input whose body passes
`checkCoveredBody` within `cost`, with a call check that is `CoveredCallsChecked` at the
signatures of the module with the member's signature `ms` added, is `CoveredRunReady` there
(`checkCoveredBody_sound`). -/
theorem wrapperReady_of_check (input : Input) (inline : input.inlineClosure = true)
    {info : GlobalInfo}
    {signatures : Name → Option (CountedSignature input.programCertificate
      (input.headerProgram inline) (input.headerRuntime inline))}
    (ms : CountedSignature input.programCertificate (input.headerProgram inline)
      (input.headerRuntime inline))
    (top : GeneratedCallee (input.headerProgram inline) (input.headerRuntime inline))
    (baseContext_eq : top.baseContext = input.resolved.context input.runtime)
    {call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)}
    (calls :
      CoveredCallsChecked top.directContext top.lowered.function
        (fun name => if name = ms.callee.declaration.name then some ms else signatures name) call)
    {fuel cost : Nat}
    (checked :
      checkCoveredBody top.directContext call fuel cost
        (CertiLean.Runtime.ownedArguments (top.declaration.params.toList.map (·.borrow))
          (top.declaration.params.toList.map (·.fvarId))) top.code = true)
    (frame : List CertiLean.Runtime.Value) (headroom : Nat) :
    CoveredRunReady input.programCertificate (input.headerProgram inline)
      (input.headerRuntime inline) Program.GeneratedMainInlineHeader.identifiers.projection
      (Source.Model.prims.withPartialApply info) top.directContext top.declaration.type
      top.lowered.function
      (fun name => if name = ms.callee.declaration.name then some ms else signatures name)
      frame headroom (headroom + cost)
      (CertiLean.Runtime.ownedArguments (top.declaration.params.toList.map (·.borrow))
        (top.declaration.params.toList.map (·.fvarId)))
      top.code := by
  obtain ⟨includes, decrementRefinement, ⟨incrementHeader⟩, ⟨decrementHeader⟩, lets, literals,
      constructors⟩ :=
    BodyProfile.facts_of_covered
      (BodyProfile.header_covered input.programCertificate [] (input.inlineHeader_build_eq inline)
        info)
  have directContext_eq :
      top.directContext = {
        input.resolved.context input.runtime with
        currentFunction := top.declaration.name
        currentParameters := top.declaration.params } := by
    rw [top.context_eq, baseContext_eq]
  exact checkCoveredBody_sound (frame := frame) includes decrementRefinement incrementHeader
    decrementHeader lets ⟨⟨_, directContext_eq⟩, literals⟩ constructors calls headroom
    top.returnTypesReady checked

/-- A lookup of `moduleFunctions` in a module with `head` in front is the function of `head` at
its name, or a lookup in the rest. -/
theorem moduleFunctions_cons_cases {head : Input} {members : List Input} {name : Name}
    {function : Clight.Function}
    (lookup : moduleFunctions (head :: members) name = some function) :
    (head.declaration.name = name ∧ function = head.function) ∨
      moduleFunctions members name = some function := by
  unfold moduleFunctions at lookup
  rw [List.find?_cons] at lookup
  by_cases same : head.declaration.name = name
  · left
    rw [EmitC.Utf8.Name.bytesBEq_eq] at lookup
    simp only [same, beq_self_eq_true, Option.map_some, Option.some.injEq] at lookup
    exact ⟨same, lookup.symm⟩
  · right
    rw [EmitC.Utf8.Name.bytesBEq_eq] at lookup
    split at lookup
    · rename_i matched
      exact absurd (beq_iff_eq.mp matched) same
    · unfold moduleFunctions
      rw [EmitC.Utf8.Name.bytesBEq_eq]
      exact lookup

/-- **The covered claim of a wrapper of a member that begins with object `cases`, at the
inline-closure header.** The input `input` is a wrapper whose body `let y := f ids; return y` is a
full application (`code_eq`, `isCall`) that passes `checkCoveredBody` within `cost` with the call
check of the call table `wrapperModule` over `casesMember` and the members; `casesMember` has a
generated callee `member` whose body passes `checkCoveredCases` with the call check of `module`
over the members, within `budget`, the cost of its name; the members are checked as in
`coveredCasesMembersRefines`. Then the input has the claim `CoveredCasesEntryRefines` at `cost` in
the module of `casesMember`, the input and the members: `coveredCasesWrapperModuleRefines` with
`wrapperReady_of_check`. -/
theorem coveredCasesWrapperRefines (input : Input) (inline : input.inlineClosure = true)
    {members : List Input} (casesMember : Input)
    (callProfile : BodyProfile (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection input.header
      (Source.Model.prims.withPartialApply
        (GlobalInfo.ofDecls
          (input.declaration :: casesMember.declaration :: members.map Input.declaration))))
    (module : BodyModule (input.headerProgram inline) (moduleFunctions members))
    (wrapperModule :
      BodyModule (input.headerProgram inline) (moduleFunctions (casesMember :: members)))
    (costs : Name → Nat)
    (callees : ∀ member ∈ members, ∃ callee : GeneratedCallee (input.headerProgram inline)
        (input.headerRuntime inline),
      callee.declaration = member.declaration ∧
        callee.baseContext = input.resolved.context input.runtime ∧
        moduleFunctions members member.declaration.name = some callee.lowered.function ∧
        ∃ fuel budget, budget ≤ costs member.declaration.name ∧
          checkCoveredBody callee.directContext
            (module.coveredCall callProfile (members.map Input.declaration) callee costs)
            fuel budget (CertiLean.Runtime.ownedArguments
              (member.declaration.params.toList.map (·.borrow))
              (member.declaration.params.toList.map (·.fvarId))) callee.code = true)
    (member : GeneratedCallee (input.headerProgram inline) (input.headerRuntime inline))
    (memberDeclaration : member.declaration = casesMember.declaration)
    (memberBase : member.baseContext = input.resolved.context input.runtime)
    (memberFunction : member.lowered.function = casesMember.function)
    {memberFuel budget : Nat} (memberCost : costs casesMember.declaration.name = budget)
    (memberChecked :
      checkCoveredCases member.directContext
        (module.coveredCall callProfile (members.map Input.declaration) member costs) budget
        (CertiLean.Runtime.ownedArguments (member.declaration.params.toList.map (·.borrow))
          (member.declaration.params.toList.map (·.fvarId)))
        (member.declaration.params.toList.map (·.fvarId)) memberFuel member.code = true)
    (callee : GeneratedCallee (input.headerProgram inline) (input.headerRuntime inline))
    (declaration_eq : callee.declaration = input.declaration)
    (baseContext_eq : callee.baseContext = input.resolved.context input.runtime)
    (function_eq : callee.lowered.function = input.function)
    {declaration : LetDecl .impure} {resultId : FVarId} {name : Name}
    {callArguments : Array (Arg .impure)}
    (code_eq : callee.code = .let declaration (.return resultId))
    (isCall : declaration.value = .fap name callArguments)
    {fuel cost : Nat}
    (checked :
      checkCoveredBody callee.directContext
        (wrapperModule.coveredCall callProfile
          (casesMember.declaration :: members.map Input.declaration) callee costs) fuel cost
        (CertiLean.Runtime.ownedArguments (callee.declaration.params.toList.map (·.borrow))
          (callee.declaration.params.toList.map (·.fvarId))) callee.code = true)
    (notExtern : ∀ x ∈ input :: casesMember :: members, x.declaration.name ∉ Source.primNames)
    (nodup : ((input :: casesMember :: members).map (·.declaration.name)).Nodup)
    (distinct : ∀ x ∈ input :: casesMember :: members,
      (x.declaration.params.toList.map (·.fvarId.name)).Nodup) :
    CoveredCasesEntryRefines (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection
      (Source.Model.prims.withPartialApply
        (GlobalInfo.ofDecls
          (input.declaration :: casesMember.declaration :: members.map Input.declaration)))
      (casesMember.declaration :: input.declaration :: members.map Input.declaration)
      input.declaration input.function cost := by
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at nodup
  obtain ⟨⟨inputMember, inputMembers⟩, memberMembers, membersNodup⟩ := nodup
  have membersNodup' : ((members.map Input.declaration).map (·.name)).Nodup := by
    rw [List.map_map]; exact membersNodup
  obtain ⟨signatures, covered, named, onlyMembers⟩ := CoveredModule.exists_of_header
    (P := members.map Input.declaration) input.programCertificate []
    (input.inlineHeader_build_eq inline)
    (GlobalInfo.ofDecls
      (input.declaration :: casesMember.declaration :: members.map Input.declaration))
    callProfile module costs
    (fun d mem => by
      obtain ⟨x, inMembers, rfl⟩ := List.mem_map.mp mem
      exact callees x inMembers)
    membersNodup'
    (fun _ _ lookup => moduleFunctions_mapped lookup)
    (fun _ _ _ _ _ call d mem same => by
      obtain ⟨x, inMembers, rfl⟩ := List.mem_map.mp mem
      exact notExtern x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ inMembers))
        (same ▸ Source.Model.Prim.mem_primNames call))
    (fun d mem => by
      obtain ⟨x, inMembers, rfl⟩ := List.mem_map.mp mem
      exact distinct x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ inMembers)))
  have notMember : ∀ n : Name, n ∉ members.map (·.declaration.name) →
      ∀ name signature, signatures name = some signature → n ≠ name := by
    intro n absent name signature some_eq same
    obtain ⟨⟨d, mem, d_named⟩, -⟩ := onlyMembers name signature some_eq
    obtain ⟨x, inMembers, rfl⟩ := List.mem_map.mp mem
    exact absent (List.mem_map.mpr ⟨x, inMembers, d_named.trans same.symm⟩)
  have notIn : ∀ n : Name, n ∉ members.map (·.declaration.name) →
      ∀ d ∈ members.map Input.declaration, d.name ≠ n := by
    intro n absent d mem same
    obtain ⟨x, inMembers, rfl⟩ := List.mem_map.mp mem
    exact absent (List.mem_map.mpr ⟨x, inMembers, same⟩)
  have covers : ∀ name function, moduleFunctions members name = some function →
      CountedSignature.functions signatures name = some function := by
    intro name function lookup
    obtain ⟨d, mem, rfl⟩ := moduleFunctions_mapped lookup
    obtain ⟨signature, signature_eq, -, -, functions_eq⟩ := named d mem
    unfold CountedSignature.functions
    rw [signature_eq]
    exact congrArg some (Option.some.inj (functions_eq.symm.trans lookup))
  have memberCalls : CoveredCallsChecked member.directContext member.lowered.function signatures
      (module.coveredCall callProfile (members.map Input.declaration) member costs) :=
    BodyModule.coveredCallsChecked covers covered.declaration_eq
      (fun name signature some_eq => (onlyMembers name signature some_eq).2)
  have names_ne : member.declaration.name ≠ callee.declaration.name := by
    rw [memberDeclaration, declaration_eq]; exact fun same => inputMember same.symm
  have claim := input.coveredCasesWrapperModuleRefines inline covered member memberBase
    memberCalls memberChecked
    (by rw [memberDeclaration]; exact notMember _ memberMembers)
    (by rw [memberDeclaration]; exact notIn _ memberMembers)
    (by rw [memberDeclaration]
        exact notExtern casesMember (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    (by rw [memberDeclaration]
        exact distinct casesMember (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    callee
    (by rw [declaration_eq]; exact notMember _ inputMembers)
    (by rw [declaration_eq]; exact notIn _ inputMembers)
    names_ne
    (by rw [declaration_eq]; exact notExtern input (List.mem_cons_self ..))
    (by rw [declaration_eq]; exact distinct input (List.mem_cons_self ..))
    code_eq isCall
    (fun ms callee_eq cost_eq => by
      subst callee_eq
      refine input.wrapperReady_of_check inline ms callee baseContext_eq ?_ checked
      refine BodyModule.coveredCallsChecked ?_ ?_ ?_
      · intro n function lookup
        unfold CountedSignature.functions
        rcases moduleFunctions_cons_cases lookup with ⟨named_eq, rfl⟩ | lookup
        · rw [← named_eq, ← memberDeclaration]
          simp only [↓reduceIte, Option.map_some, memberFunction]
        · have other : n ≠ ms.callee.declaration.name := by
            obtain ⟨d, mem, rfl⟩ := moduleFunctions_mapped lookup
            rw [memberDeclaration]
            exact notIn _ memberMembers d mem
          simp only [other, ↓reduceIte]
          exact covers n function lookup
      · intro n signature some_eq d mem d_named
        by_cases same : n = ms.callee.declaration.name
        · simp only [same, ↓reduceIte, Option.some.injEq] at some_eq
          subst some_eq
          rcases List.mem_cons.mp mem with rfl | mem
          · exact memberDeclaration.symm
          · exact absurd (d_named.trans same)
              (by rw [memberDeclaration]; exact notIn _ memberMembers d mem)
        · simp only [same, ↓reduceIte] at some_eq
          rcases List.mem_cons.mp mem with rfl | mem
          · exact absurd (d_named.symm.trans (congrArg (·.name) memberDeclaration.symm)) same
          · exact covered.declaration_eq n signature some_eq d mem d_named
      · intro n signature some_eq
        by_cases same : n = ms.callee.declaration.name
        · simp only [same, ↓reduceIte, Option.some.injEq] at some_eq
          subst some_eq
          rw [same, memberDeclaration, memberCost, cost_eq]
        · simp only [same, ↓reduceIte] at some_eq
          exact (onlyMembers n signature some_eq).2)
  rw [memberDeclaration, declaration_eq, function_eq] at claim
  exact claim

end Closing.Input

end CertiLean.EndToEnd

namespace CertiLean.Source

variable {rt : RuntimeModel}

/-- A closed call of `P` is a closed call of every `Q` that has every member of `P`. -/
theorem closedCall_of_subset {P Q : List (Lean.Compiler.LCNF.Decl .impure)} {prim : CallRel rt}
    {enter : rt.State → rt.State} {leave : rt.State → rt.State → rt.State}
    (sub : ∀ d ∈ P, d ∈ Q) {f : Lean.Name} {vs : List rt.Value} {s s' : rt.State}
    {r : rt.Value} (call : closedCall P prim enter leave f vs s s' r) :
    closedCall Q prim enter leave f vs s s' r :=
  fun R hprim hclosed => call R hprim fun d hd => hclosed d (sub d hd)

end CertiLean.Source

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap

/-- The claim of a body that begins with object `cases` on the module `P` holds on every module
`Q` whose members are members of `P`. -/
theorem CoveredCasesEntryRefines.of_subset {program : CheckedProgram}
    {runtime : Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : Runtime.Primitives} {P Q : List (Decl .impure)} {declaration : Decl .impure}
    {function : Clight.Function} {cost : Nat} (sub : ∀ d ∈ Q, d ∈ P)
    (claim : CoveredCasesEntryRefines program runtime projectionIds primitives P declaration
      function cost) :
    CoveredCasesEntryRefines program runtime projectionIds primitives Q declaration function
      cost := by
  intro inputs initialMemory headroom bound typed tagged fields unshared casted
  obtain ⟨allocation, boundary, run⟩ :=
    claim inputs initialMemory bound typed tagged fields unshared casted
  exact ⟨allocation, boundary, fun call => run (Source.closedCall_of_subset sub call)⟩

/-- The claim on `a :: b :: P` holds on `b :: a :: P`. -/
theorem CoveredCasesEntryRefines.swap {program : CheckedProgram}
    {runtime : Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : Runtime.Primitives} {a b : Decl .impure} {P : List (Decl .impure)}
    {declaration : Decl .impure} {function : Clight.Function} {cost : Nat}
    (claim : CoveredCasesEntryRefines program runtime projectionIds primitives (a :: b :: P)
      declaration function cost) :
    CoveredCasesEntryRefines program runtime projectionIds primitives (b :: a :: P) declaration
      function cost :=
  claim.of_subset fun _ mem => ((List.Perm.swap a b P).mem_iff).mp mem

end CertiLean.CompCert.V318.Concrete.Runtime
