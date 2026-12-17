/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Runtime.RefCount.RunKeeps
import CertiLean.Simulation.Concrete.Heap.CoveredRun

/-!
# Covered bodies that keep a fact of the source state

`CoveredRunReady.countedReturnRecursiveAbove` (`Heap/CoveredRun.lean`) simulates a covered body at
the covered fact. A fact `keeps` of the source state that every step of a covered body keeps
(`CoveredKeeps`: writes of locals, nonpersistent increments and decrements, and calls) holds all
along the body, so the counted simulation holds at the covered fact together with `keeps`, and the
calls of the body may use `keeps` at their source states (`CoveredCallRunsAboveWith`).

* `CoveredKeeps primitives keeps`: every write, nonpersistent increment, reference decrement and
  call of `primitives` from a state below its heap frontier keeps `keeps`.
* `CertiLean.Runtime.ScalarSet.keepsBelow` and `CertiLean.Runtime.USizeSet.keepsBelow`: a
  scalar store and a machine-word store keep the heap below its frontier and every uncounted
  object uncounted.
* `CoveredCallRunsAboveWith keeps above …`: `CoveredCallRunsAbove above …` with each call run from
  a source state where `keeps` holds.
* `LocatedEntryRelation.coveredCallLetRecursiveOfRunAt`: the covered call `let` under a third
  entry premise on the world, the source state and the memory before the call and one after it;
* `LocatedEntryRelation.coveredCallLetRecursiveOfRunTo`: the covered call `let` at the covered fact
  together with a fact before the call, to any fact after it that the evaluation of the `let`
  reaches, from the runs of the callee;
  `LocatedEntryRelation.coveredCallLetRecursiveOfRun`: to the covered fact together with a fact
  after the call;
  `coveredCallLetRecursiveAboveWith`, at a fact `keeps` that the calls keep.
* `LocatedEntryRelation.coveredDecCallRecursiveWithStep`,
  `LocatedEntryRelation.coveredDecKnownCallRecursiveWithStep`: the covered `dec x` at the covered
  fact together with a fact before it and a fact after it that every decrement of the value of `x`
  reaches, so the fact may change at the step (as the heap-shape invariant does at the `dec` of an
  owned local); `coveredDecCallRecursiveWith` and `coveredDecKnownCallRecursiveWith`, at a fact that
  every step keeps, are their corollaries.
* `CoveredRunReady.countedReturnRecursiveAboveWith`: the counted simulation of every covered body
  at the covered fact together with `keeps`.

These hold for every program, function, body and fact.
-/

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

/-- A scalar store keeps the heap below its frontier and every uncounted object uncounted
(`State.KeepsBelow`): it replaces one cell by one with the same header
(`State.replaceObject_keepsBelow`). -/
theorem _root_.CertiLean.Runtime.ScalarSet.keepsBelow {byteOrder : CertiLean.Runtime.ByteOrder}
    {object value : CertiLean.Runtime.Value} {wordIndex offset : Nat} {type : Expr}
    {state later : CertiLean.Runtime.State}
    (step :
      CertiLean.Runtime.ScalarSet byteOrder object wordIndex offset value type state later) :
    state.KeepsBelow later := by
  cases step with
  | constructor lookup _ _ _ _ _ =>
      exact CertiLean.Runtime.State.replaceObject_keepsBelow lookup
        (by unfold CertiLean.Runtime.HeapObject.withScalarBytes; split <;> rfl)

/-- A machine-word store keeps the heap below its frontier and every uncounted object uncounted
(`State.KeepsBelow`): it replaces one cell by one with the same header
(`State.replaceObject_keepsBelow`). -/
theorem _root_.CertiLean.Runtime.USizeSet.keepsBelow {object value : CertiLean.Runtime.Value}
    {index : Nat} {state later : CertiLean.Runtime.State}
    (step : CertiLean.Runtime.USizeSet object index value state later) :
    state.KeepsBelow later := by
  cases step with
  | constructor lookup _ _ _ =>
      exact CertiLean.Runtime.State.replaceObject_keepsBelow lookup
        (by unfold CertiLean.Runtime.HeapObject.withUSizeField; split <;> rfl)

/-- `CoveredKeeps primitives keeps`: every step of a covered body keeps the fact `keeps` of the
source state: a write of a local, a nonpersistent increment, a nonpersistent reference decrement
of one reference, and, from a state below its heap frontier, a call of `primitives`, a
constructor allocation, a scalar store and a machine-word store. -/
structure CoveredKeeps (primitives : Runtime.Primitives)
    (keeps : CertiLean.Runtime.State → Prop) : Prop where
  /-- Writes of locals keep the fact. -/
  write : ∀ {state : CertiLean.Runtime.State} (fvarId : FVarId)
    (value : CertiLean.Runtime.Value), keeps state → keeps (state.write fvarId value)
  /-- Nonpersistent increments keep the fact. -/
  increment : ∀ {value : CertiLean.Runtime.Value} {count : Nat} {check : Bool}
    {state later : CertiLean.Runtime.State},
    CertiLean.Runtime.Increment value count check false state later → keeps state → keeps later
  /-- Nonpersistent reference decrements of one reference keep the fact. -/
  decrement : ∀ {value : CertiLean.Runtime.Value} {check : Bool} {objects : Option Nat}
    {state later : CertiLean.Runtime.State},
    CertiLean.Runtime.ReferenceDecrement value 1 check false objects state later →
      keeps state → keeps later
  /-- Calls from a state below its heap frontier keep the fact. -/
  call : ∀ {name : Name} {values : List CertiLean.Runtime.Value}
    {state later : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
    state.HeapBelowNext → primitives.call name values state later result → keeps state →
      keeps later
  /-- Constructor allocations from a state below its heap frontier keep the fact. -/
  allocate : ∀ {state : CertiLean.Runtime.State} (info : CtorInfo)
    (fields : List CertiLean.Runtime.Value), state.HeapBelowNext → keeps state →
      keeps (state.allocateConstructor info fields).1
  /-- Scalar stores from a state below its heap frontier keep the fact. -/
  scalarSet : ∀ {byteOrder : CertiLean.Runtime.ByteOrder}
    {object value : CertiLean.Runtime.Value} {wordIndex offset : Nat} {type : Expr}
    {state later : CertiLean.Runtime.State}, state.HeapBelowNext →
    CertiLean.Runtime.ScalarSet byteOrder object wordIndex offset value type state later →
      keeps state → keeps later
  /-- Machine-word stores from a state below its heap frontier keep the fact. -/
  usizeSet : ∀ {object value : CertiLean.Runtime.Value} {index : Nat}
    {state later : CertiLean.Runtime.State}, state.HeapBelowNext →
    CertiLean.Runtime.USizeSet object index value state later → keeps state → keeps later

/-- **Covered bodies keep persistent values.** The values `value entry` of the entries of
`pointers` stay persistent along every covered body whose calls keep uncounted objects (`calls`,
the `call` field of `CertiLean.Runtime.Primitives.KeepsUncounted`): writes keep the heap, and
increments, reference decrements, scalar stores and machine-word stores keep every uncounted object
uncounted (`Increment.keepsUncounted`, `ReferenceDecrement.keepsUncounted`, `ScalarSet.keepsBelow`,
`USizeSet.keepsBelow`). -/
theorem CoveredKeeps.persistent {ι : Type _} (pointers : List ι)
    (value : ι → CertiLean.Runtime.Value)
    (calls : ∀ {name : Name} {arguments : List CertiLean.Runtime.Value}
      {state state' : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
      primitives.call name arguments state state' result → state.KeepsBelow state') :
    CoveredKeeps primitives fun state => ∀ entry ∈ pointers, state.Persistent (value entry) where
  write _ _ persistent entry member := persistent entry member
  increment step persistent entry member :=
    (persistent entry member).of_keeps (CertiLean.Runtime.Increment.keepsUncounted step)
  decrement step persistent entry member :=
    (persistent entry member).of_keeps
      (CertiLean.Runtime.ReferenceDecrement.keepsUncounted step)
  call bounded called persistent entry member :=
    (persistent entry member).of_keeps (calls called bounded).2
  allocate _ _ bounded persistent entry member :=
    (persistent entry member).of_keeps
      (CertiLean.Runtime.State.allocateConstructor_keepsUncounted bounded)
  scalarSet bounded step persistent entry member :=
    (persistent entry member).of_keeps (step.keepsBelow bounded).2
  usizeSet bounded step persistent entry member :=
    (persistent entry member).of_keeps (step.keepsBelow bounded).2

/-- **Closed calls keep uncounted objects.** When the primitives keep uncounted objects and no
body of a module `P` has a `del` (`DelFree`), the primitives whose calls are the closed calls of
`P` over them keep uncounted objects: a call of a declaration of `P` binds its parameters on the
caller's heap and runs the body, whose calls keep uncounted objects by induction
(`Source.closedCall_induction`, `Exec.keepsUncounted`). -/
theorem _root_.CertiLean.Runtime.Primitives.KeepsUncounted.closedCall
    {primitives : CertiLean.Runtime.Primitives} (primitivesKeep : primitives.KeepsUncounted)
    {P : List (Decl .impure)}
    (free : ∀ d ∈ P, ∀ body, d.value = .code body → CertiLean.DelFree body) :
    CertiLean.Runtime.Primitives.KeepsUncounted
      { primitives with
        call :=
          Source.closedCall (rt := Runtime.model primitives) P primitives.call
            Source.Model.enter Source.Model.leave } :=
  { primitivesKeep with
    call := fun called => by
      refine Source.closedCall_induction (rt := Runtime.model primitives)
        (T := fun _ _ state state' _ => CertiLean.Runtime.State.KeepsBelow state state') ?_ ?_
        called
      · intro _ _ _ _ _ primitive
        exact primitivesKeep.call primitive
      · intro R _ inner d member body valueEq _ state entryState _ bodyState binding execution
          bounded
        have entry :=
          (CertiLean.bindParams_keeps (holds := fun _ => True)
            (keeps := fun (first second : CertiLean.Runtime.State) =>
              second.heap = first.heap ∧ second.next = first.next)
            (fun _ => ⟨rfl, rfl⟩)
            (fun first second => ⟨second.1.trans first.1, second.2.trans first.2⟩)
            (fun _ _ _ => ⟨trivial, rfl, rfl⟩) binding trivial).2
        have entryBounded : CertiLean.Runtime.State.HeapBelowNext entryState :=
          fun address object lookup => by
            rw [entry.1] at lookup
            rw [entry.2]
            exact bounded address object lookup
        have bodyKeeps :
            CertiLean.Runtime.Primitives.KeepsUncounted { primitives with call := R } :=
          { primitivesKeep with call := fun call => inner _ _ _ _ _ call }
        obtain ⟨⟨below, keeps⟩, -⟩ :=
          CertiLean.Exec.keepsUncounted bodyKeeps execution (free d member body valueEq)
            CertiLean.JoinEnv.empty_delFree entryBounded
        refine ⟨below, fun address object lookup uncounted => ?_⟩
        have entryLookup : entryState.heap address = some object := by
          rw [entry.1]
          exact lookup
        exact keeps address object entryLookup uncounted }

/-- `CoveredCallRunsAboveWith keeps above program runtime projectionIds primitives signatures`:
`CoveredCallRunsAbove` whose calls are counted runs from the source states where `keeps`
holds. -/
structure CoveredCallRunsAboveWith (keeps : CertiLean.Runtime.State → Prop)
    (above : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (primitives : Runtime.Primitives)
    (signatures : Name → Option (CountedSignature certified program runtime)) : Prop where
  /-- A call from a state where `keeps` holds is a counted run of the generated function from the
  caller worlds of `above`. -/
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
      keeps state →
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

/-- **The covered call `let` with a premise on the world, the source state and the memory.**
`LocatedEntryRelation.coveredCallLetRecursiveOfRunTo` with a third entry premise `extra` before the
call and `nextExtra` after it: the runs of the callee start from the caller states of `extra` and
end in states of `nextExtra` (`CountedClightCallRunAboveTo above extra nextExtra`), `extra` crosses
the argument setup (`extraPreserve`) and `nextExtra` the store of the result (`extraStore`), and the
continuation runs under `nextExtra`. It is `countedCallLetRecursiveWith_of_lowering` with the
lowering of the call `let`, at every lexical root and before every Clight tail, for every program,
fact and premise. -/
theorem LocatedEntryRelation.coveredCallLetRecursiveOfRunAt
    {keeps nextFact : CertiLean.Runtime.State → Prop}
    {extra nextExtra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {functions : Name → Option Clight.Function}
    (aboveAt :
      ∀ {allocation : BlockAllocation} {memory : Memory.State},
        rootAllocation.Extends allocation → rootMemory.PreservesReservedBlocks reserved memory →
          above (fun block => LocalBlock targetLocals block ∨ reserved block) allocation memory)
    {headroom : Nat} {frame : List CertiLean.Runtime.Value} {owned consumed kept : List FVarId}
    {declaration : LetDecl .impure} {next : Code .impure}
    (extraPreserve : KeepsPreserveTarget extra)
    (extraStore :
      ∀ ⦃allocation : BlockAllocation⦄ ⦃sourceState evaluatedState : CertiLean.Runtime.State⦄
        ⦃memory : Memory.State⦄ ⦃loweringState : ToClight.State⦄
        ⦃destination : LetLocal directContext LP64ClightContext.context loweringState declaration⦄
        ⦃result : CertiLean.Runtime.Value⦄
        (outcome :
          LetCallOutcome program runtime projectionIds targetLocals allocation sourceState
            evaluatedState memory destination result),
        nextExtra outcome.laterAllocation evaluatedState outcome.callMemory →
          nextExtra outcome.laterAllocation (evaluatedState.write declaration.fvarId result)
            outcome.finalMemory)
    {params : List (Param .impure)} {type : Expr} {cost : Nat} {function : Clight.Function}
    {ids : List FVarId}
    (callLet :
      CallLet program directContext lowered.function functions declaration)
    (notTail : Direct.isTailCall directContext (.let declaration next) = false)
    (lookup : functions callLet.name = some function)
    (arguments_eq : callLet.arguments.toList = ids.map fun id => (.fvar id : Arg .impure))
    (parameterTypes :
      CallParameterTypes directContext callLet.arguments.toList
        params)
    (resultTyped :
      ∀ result, GeneratedValueType result type →
        GeneratedValueType result declaration.type)
    (consumed_eq :
      CertiLean.Runtime.ownedArguments
          (params.map (·.borrow)) ids = consumed)
    (ownedIds : ∀ id ∈ ids, id ∈ owned)
    (reorder : owned.Perm (consumed ++ kept))
    (run :
      ∀ {state finalState : CertiLean.Runtime.State} {values : List CertiLean.Runtime.Value}
        {result : CertiLean.Runtime.Value} {callerFrame : List CertiLean.Runtime.Value},
        CoveredFact frame owned state → keeps state →
        EvalArgs (Runtime.model primitives) state callLet.arguments.toList values →
        ParametersTyped params values →
        CertiLean.Source.Ownership.Invariant.Entry
            (CertiLean.Runtime.ownedArguments
              (params.map (·.borrow)) values ++ callerFrame)
            state state →
        (∀ address, CertiLean.Runtime.Value.heap address ∈ values →
          (state.heap address).isSome) →
        primitives.call callLet.name values state finalState result →
        (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
          CountedClightCallRunAboveTo above extra nextExtra program runtime projectionIds
            function
            (GeneratedValueType · type) (headroom + cost)
            headroom values state finalState result)
    (transport :
      ∀ {sourceState evaluatedState : CertiLean.Runtime.State}
        {value : CertiLean.Runtime.Value},
        CoveredFact frame owned sourceState → keeps sourceState →
        SourceStateTyped directContext sourceState →
        CountsFit (headroom + cost) sourceState →
        EvalLet (Runtime.model primitives) sourceState declaration.type declaration.value
          evaluatedState value →
        nextFact (evaluatedState.write declaration.fvarId value))
    {root : Option LexicalRoot} {clightTail : List Clight.Statement}
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
        projectionIds directContext lowered functionContinuation executionContinuation targetLocals
        rootAllocation sourceJoins sourceResult resultRelation next clightTail root
        (entryPremises := [CountsReady headroom, fun _ sourceState _ => nextFact sourceState,
          nextExtra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation (.let declaration next) clightTail root
      (entryPremises := [CountsReady (headroom + cost),
        fun _ sourceState _ => CoveredFact frame owned sourceState ∧ keeps sourceState,
        extra]) := by
  have function_eq : callLet.function = function :=
    Option.some.inj (callLet.functionLookup.symm.trans lookup)
  have arguments :
      ∀ {sourceState : CertiLean.Runtime.State} {values : List CertiLean.Runtime.Value},
        CoveredFact frame owned sourceState →
        EvalArgs (Runtime.model primitives) sourceState callLet.arguments.toList values →
        CertiLean.Runtime.ownedArguments
            (params.map (·.borrow)) values =
            consumed.filterMap sourceState.read ∧
          ∀ address, CertiLean.Runtime.Value.heap address ∈ values →
            (sourceState.heap address).isSome := by
    intro sourceState values holds evaluation
    rw [arguments_eq] at evaluation
    exact coveredArguments consumed_eq (fun id member => .inl (ownedIds id member)) holds
      evaluation
  intro reservedValid rootAvoids rootBelow localsUnreserved _ _ _ _ _ located counts holds
    extraHolds sourceTyped
  exact countedCallLetRecursiveWith_of_lowering
    (fact := fun sourceState =>
      (CoveredFact frame owned sourceState ∧ keeps sourceState) ∧
        SourceStateTyped directContext sourceState)
    extraPreserve extraStore aboveAt callLet.toCallLetTarget
    notTail
    (AllocationRemainingFVarReads.callArgumentsSetups_of_variables callLet.argumentTypes
      (by
        intro argument member erased
        rw [arguments_eq] at member
        obtain ⟨id, _, rfl⟩ := List.mem_map.mp member
        cases erased))
    (by
      intro _ _ destination _ _ _ argumentsEmission argumentsLength argumentsLowering fresh
      exact ⟨_, _, callLet.lowering_setup destination argumentsEmission argumentsLength
        argumentsLowering fresh⟩)
    (fun {sourceState evaluatedState values result} holds sourceTyped evaluation called => by
      obtain ⟨ownedValues, allocated⟩ := arguments holds.1.1 evaluation
      have entry :
          CertiLean.Source.Ownership.Invariant.Entry
            ((consumed ++ kept).filterMap sourceState.read ++ frame) sourceState sourceState :=
        holds.1.1.1.perm reorder
      rw [List.filterMap_append, List.append_assoc, ← ownedValues] at entry
      obtain ⟨reads, call⟩ :=
        run holds.1.1 holds.1.2 evaluation
          (CallParameterTypes.parametersTyped sourceTyped parameterTypes evaluation) entry
          allocated called
      rw [function_eq]
      exact ⟨reads, call.mono (resultTyped _) (Nat.le_refl _) (Nat.le_refl _)⟩)
    (fun holds fits evaluation => transport holds.1.1 holds.1.2 holds.2 fits evaluation)
    nextRecursive reservedValid rootAvoids rootBelow localsUnreserved located counts
    ⟨holds, sourceTyped⟩ extraHolds sourceTyped

/-- **The covered call `let` of a counted declaration from the runs of its callee, to any fact.**
A call `let y := f ids` on owned locals `ids` of a name `f` that the call table `functions` maps
to `function`, with parameters `params`, result type `type` and cost `cost`, at the covered fact
together with a fact `keeps` before the call: every call of `f` from a covered state where `keeps`
holds, on the values of the arguments, is a counted run of `function` from the caller worlds of
`above` (`run`), and
the evaluation of the `let` from such a typed state with room for the counts ends, with the result
written, in a state of `nextFact` (`transport`), at which the continuation runs. It is
`LocatedEntryRelation.coveredCallLetRecursiveOfRunAt` with no third entry premise, at every
lexical root and before every Clight tail; with `nextFact`
the fact that always holds, it needs no call contract. -/
theorem LocatedEntryRelation.coveredCallLetRecursiveOfRunTo
    {keeps nextFact : CertiLean.Runtime.State → Prop}
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {functions : Name → Option Clight.Function}
    (aboveAt :
      ∀ {allocation : BlockAllocation} {memory : Memory.State},
        rootAllocation.Extends allocation → rootMemory.PreservesReservedBlocks reserved memory →
          above (fun block => LocalBlock targetLocals block ∨ reserved block) allocation memory)
    {headroom : Nat} {frame : List CertiLean.Runtime.Value} {owned consumed kept : List FVarId}
    {declaration : LetDecl .impure} {next : Code .impure}
    {params : List (Param .impure)} {type : Expr} {cost : Nat} {function : Clight.Function}
    {ids : List FVarId}
    (callLet :
      CallLet program directContext lowered.function functions declaration)
    (notTail : Direct.isTailCall directContext (.let declaration next) = false)
    (lookup : functions callLet.name = some function)
    (arguments_eq : callLet.arguments.toList = ids.map fun id => (.fvar id : Arg .impure))
    (parameterTypes :
      CallParameterTypes directContext callLet.arguments.toList
        params)
    (resultTyped :
      ∀ result, GeneratedValueType result type →
        GeneratedValueType result declaration.type)
    (consumed_eq :
      CertiLean.Runtime.ownedArguments
          (params.map (·.borrow)) ids = consumed)
    (ownedIds : ∀ id ∈ ids, id ∈ owned)
    (reorder : owned.Perm (consumed ++ kept))
    (run :
      ∀ {state finalState : CertiLean.Runtime.State} {values : List CertiLean.Runtime.Value}
        {result : CertiLean.Runtime.Value} {callerFrame : List CertiLean.Runtime.Value},
        CoveredFact frame owned state → keeps state →
        EvalArgs (Runtime.model primitives) state callLet.arguments.toList values →
        ParametersTyped params values →
        CertiLean.Source.Ownership.Invariant.Entry
            (CertiLean.Runtime.ownedArguments
              (params.map (·.borrow)) values ++ callerFrame)
            state state →
        (∀ address, CertiLean.Runtime.Value.heap address ∈ values →
          (state.heap address).isSome) →
        primitives.call callLet.name values state finalState result →
        (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
          CountedClightCallRunAbove above (fun _ _ _ => True) program runtime projectionIds
            function
            (GeneratedValueType · type) (headroom + cost)
            headroom values state finalState result)
    (transport :
      ∀ {sourceState evaluatedState : CertiLean.Runtime.State}
        {value : CertiLean.Runtime.Value},
        CoveredFact frame owned sourceState → keeps sourceState →
        SourceStateTyped directContext sourceState →
        CountsFit (headroom + cost) sourceState →
        EvalLet (Runtime.model primitives) sourceState declaration.type declaration.value
          evaluatedState value →
        nextFact (evaluatedState.write declaration.fvarId value))
    {root : Option LexicalRoot} {clightTail : List Clight.Statement}
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        sourceJoins sourceResult resultRelation headroom nextFact next root clightTail) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation (headroom + cost)
      (fun state => CoveredFact frame owned state ∧ keeps state) (.let declaration next) root
      clightTail := by
  intro reservedValid rootAvoids rootBelow localsUnreserved _ _ _ _ _ located counts holds
    sourceTyped
  exact LocatedEntryRelation.coveredCallLetRecursiveOfRunAt (extra := fun _ _ _ => True)
    (nextExtra := fun _ _ _ => True) aboveAt (extraPreserve := fun _ _ _ _ => trivial)
    (extraStore := fun _ _ _ _ _ _ _ _ _ => trivial) callLet notTail lookup arguments_eq
    parameterTypes resultTyped consumed_eq ownedIds reorder run transport
    (nextRecursive.append_entryPremises [fun _ _ _ => True]) reservedValid rootAvoids rootBelow
    localsUnreserved located counts holds trivial sourceTyped

/-- **The covered call `let` of a counted declaration from the runs of its callee.** A call
`let y := f ids` of the counted declaration `f` of `signatures` on owned locals `ids` (the `call`
rule of `CoveredRunReady`), at the covered fact together with a fact `keeps` before the call and a
fact `after` after it: every call of `f` from a covered state where `keeps` holds, on the values of
the arguments, is a counted run of the generated function of `f` from the caller worlds of `above`
(`run`); the calls keep the contract of `signatures` (`contract`); and `after` holds after every
call from such a state and the write of its result (`afterCall`). It is
`coveredCallLetRecursiveOfRunTo` with the covered fact after the call (`Entry.call_frame`). -/
theorem LocatedEntryRelation.coveredCallLetRecursiveOfRun
    {keeps after : CertiLean.Runtime.State → Prop}
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (contract :
      CertiLean.Runtime.CallContract (signatureFlagsCosts signatures)
        (signatureObjects signatures) primitives.call)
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
    (run :
      ∀ {state finalState : CertiLean.Runtime.State} {values : List CertiLean.Runtime.Value}
        {result : CertiLean.Runtime.Value} {callerFrame : List CertiLean.Runtime.Value},
        CoveredFact frame owned state → keeps state →
        EvalArgs (Runtime.model primitives) state callLet.arguments.toList values →
        ParametersTyped signature.callee.declaration.params.toList values →
        CertiLean.Source.Ownership.Invariant.Entry
            (CertiLean.Runtime.ownedArguments
              (signature.callee.declaration.params.toList.map (·.borrow)) values ++ callerFrame)
            state state →
        (∀ address, CertiLean.Runtime.Value.heap address ∈ values →
          (state.heap address).isSome) →
        primitives.call callLet.name values state finalState result →
        (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
          CountedClightCallRunAbove above (fun _ _ _ => True) program runtime projectionIds
            signature.callee.lowered.function
            (GeneratedValueType · signature.callee.declaration.type) (headroom + signature.cost)
            headroom values state finalState result)
    (afterCall :
      ∀ {state finalState : CertiLean.Runtime.State} {values : List CertiLean.Runtime.Value}
        {result : CertiLean.Runtime.Value},
        CoveredFact frame owned state → keeps state →
        primitives.call callLet.name values state finalState result →
        ∀ fvarId value, after (finalState.write fvarId value))
    {root : Option LexicalRoot} {clightTail : List Clight.Statement}
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        sourceJoins sourceResult resultRelation headroom
        (fun state => CoveredFact frame (declaration.fvarId :: kept) state ∧ after state) next
        root clightTail) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation (headroom + signature.cost)
      (fun state => CoveredFact frame owned state ∧ keeps state) (.let declaration next) root
      clightTail :=
  LocatedEntryRelation.coveredCallLetRecursiveOfRunTo aboveAt callLet notTail
    (by simp only [CountedSignature.functions, signature_eq, Option.map_some]) arguments_eq
    parameterTypes resultTyped consumed_eq ownedIds reorder run
    (fun {sourceState evaluatedState value} covered keepsAt typed fits evaluation => by
      have flags_eq : signatureFlagsCosts signatures callLet.name =
          some (signature.callee.declaration.params.toList.map (·.borrow), signature.cost) := by
        simp [signatureFlagsCosts, signature_eq]
      rw [callLet.value_eq] at evaluation
      obtain ⟨values, argumentsEvaluation, called⟩ := Source.evalLet_fap_inv evaluation
      have evaluated := argumentsEvaluation
      rw [arguments_eq] at evaluated
      obtain ⟨ownedValues, allocated⟩ :=
        coveredArguments consumed_eq (fun id member => .inl (ownedIds id member)) covered
          evaluated
      have boxedArguments :
          CertiLean.Runtime.ObjectArgumentsBoxed (signatureObjects signatures callLet.name).1
            values := by
        rw [signatureObjects_of_eq signature_eq]
        refine CallParameterTypes.objectArgumentsBoxed
          (SourceStateTyped.objectLocalsBoxed typed (owned := ids)) parameterTypes ?_
          argumentsEvaluation
        intro id member
        rw [arguments_eq] at member
        obtain ⟨other, otherMember, same⟩ := List.mem_map.mp member
        cases same
        exact otherMember
      obtain ⟨facts, children, cascade, -⟩ :=
        (covered.1.perm reorder).call_frame contract flags_eq covered.2 fits ownedValues
          allocated boxedArguments bounded called fresh
      exact ⟨⟨facts, children, cascade⟩, afterCall covered keepsAt called _ _⟩)
    nextRecursive

/-- **The covered call `let` of a counted declaration at the covered fact together with a kept
fact.** A call `let y := f ids` of the counted declaration `f` of `signatures` on owned locals
`ids` (the `call` rule of `CoveredRunReady`), at the covered fact together with a fact `keeps`
that the calls and the writes of locals keep (`keeping`): the callee runs from the source states
where `keeps` holds (`runs`), and the kept fact after the call is `CoveredKeeps.call` at the heap
frontier of the covered entry: `coveredCallLetRecursiveOfRun` at the runs of `runs`, at every
lexical root and before every Clight tail. -/
theorem LocatedEntryRelation.coveredCallLetRecursiveAboveWith
    {keeps : CertiLean.Runtime.State → Prop} (keeping : CoveredKeeps primitives keeps)
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (runs :
      CoveredCallRunsAboveWith keeps above program runtime projectionIds primitives signatures)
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
        (fun state => CoveredFact frame (declaration.fvarId :: kept) state ∧ keeps state) next
        root clightTail) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation (headroom + signature.cost)
      (fun state => CoveredFact frame owned state ∧ keeps state) (.let declaration next) root
      clightTail :=
  LocatedEntryRelation.coveredCallLetRecursiveOfRun runs.contract aboveAt callLet notTail
    signature_eq arguments_eq parameterTypes resultTyped consumed_eq ownedIds reorder fresh bounded
    (fun holds keepsBefore _ typed entry allocated called =>
      have ⟨reads, run⟩ := runs.run signature_eq typed entry holds.2 keepsBefore allocated called
      ⟨reads, run _ bounded⟩)
    (fun holds keepsBefore called fvarId value =>
      keeping.write fvarId value
        (keeping.call (CertiLean.Source.Ownership.Invariant.Entry.below holds.1) called
          keepsBefore))
    nextRecursive

/-- `coveredDecCallRecursive` at the covered fact together with a fact `keeps` before the step
and a fact `keepsAfter` after it, which every decrement of the value of `x` from a covered state
with `keeps` reaches (`stepKeeps`), at every lexical root and Clight tail. -/
theorem LocatedEntryRelation.coveredDecCallRecursiveWithStep
    {keeps keepsAfter : CertiLean.Runtime.State → Prop}
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (header :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    {objectId : FVarId} {check : Bool} {next : Code .impure} {headroom : Nat}
    {frame : List CertiLean.Runtime.Value} {owned kept : List FVarId}
    (reorder : owned.Perm (objectId :: kept))
    (stepKeeps :
      ∀ {source later : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value},
        CoveredFact frame owned source → keeps source → source.read objectId = some value →
          CertiLean.Runtime.ReferenceDecrement value 1 check false none source later →
            keepsAfter later)
    {root : Option LexicalRoot} {clightTail : List Clight.Statement}
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        reserved rootMemory sourceJoins sourceResult resultRelation headroom
        (fun state => CoveredFact frame kept state ∧ keepsAfter state) next root clightTail) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      reserved rootMemory sourceJoins sourceResult resultRelation headroom
      (fun state => CoveredFact frame owned state ∧ keeps state)
      (.dec objectId 1 check false none next) root clightTail :=
  LocatedEntryRelation.countedDecCallRecursive (certified := certified) includes
    decrementRefinement checkedProgramInput header functionNames
    (fun holds =>
      DecrementReady.of_cascadeHeap holds.1.1 (reorder.symm.mem_iff.mp List.mem_cons_self)
        holds.1.2.1 holds.1.2.2)
    (fun holds read step =>
      ⟨holds.1.decrement reorder read step, stepKeeps holds.1 holds.2 read step⟩)
    nextRecursive

/-- `coveredDecCallRecursive` at the covered fact together with a fact `keeps` that the
step keeps (`CoveredKeeps`): `coveredDecCallRecursiveWithStep` at `keepsAfter := keeps`. -/
theorem LocatedEntryRelation.coveredDecCallRecursiveWith
    {keeps : CertiLean.Runtime.State → Prop} (keeping : CoveredKeeps primitives keeps)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (header :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    {objectId : FVarId} {check : Bool} {next : Code .impure} {headroom : Nat}
    {frame : List CertiLean.Runtime.Value} {owned kept : List FVarId}
    (reorder : owned.Perm (objectId :: kept))
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        reserved rootMemory sourceJoins sourceResult resultRelation headroom
        (fun state => CoveredFact frame kept state ∧ keeps state) next) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      reserved rootMemory sourceJoins sourceResult resultRelation headroom
      (fun state => CoveredFact frame owned state ∧ keeps state)
      (.dec objectId 1 check false none next) :=
  LocatedEntryRelation.coveredDecCallRecursiveWithStep includes decrementRefinement
    checkedProgramInput header functionNames reorder
    (fun _ holds _ step => keeping.decrement step holds) nextRecursive

/-- `coveredDecKnownCallRecursive` at the covered fact together with a fact `keeps` before the
step and a fact `keepsAfter` after it, which every decrement of the value of `x` from a covered
state with `keeps` reaches (`stepKeeps`), at every lexical root. -/
theorem LocatedEntryRelation.coveredDecKnownCallRecursiveWithStep
    {keeps keepsAfter : CertiLean.Runtime.State → Prop}
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (header :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    {objectId : FVarId} {check : Bool} {objects : Nat} {next : Code .impure} {headroom : Nat}
    {frame : List CertiLean.Runtime.Value} {owned kept : List FVarId}
    (fit : objects < 2 ^ 32) (reorder : owned.Perm (objectId :: kept))
    (stepKeeps :
      ∀ {source later : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value},
        CoveredFact frame owned source → keeps source → source.read objectId = some value →
          CertiLean.Runtime.ReferenceDecrement value 1 check false (some objects) source later →
            keepsAfter later)
    {root : Option LexicalRoot}
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        reserved rootMemory sourceJoins sourceResult resultRelation headroom
        (fun state => CoveredFact frame kept state ∧ keepsAfter state) next root) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      reserved rootMemory sourceJoins sourceResult resultRelation headroom
      (fun state => CoveredFact frame owned state ∧ keeps state)
      (.dec objectId 1 check false (some objects) next) root :=
  countedOfTrueStep
    (LocatedEntryRelation.countedDecKnownCallRecursiveWith (certified := certified) includes
      decrementRefinement checkedProgramInput header directTarget functionNames fit
      (fun holds read =>
        CertiLean.Runtime.ReleaseReady.of_cascadeHeap holds.1.1
          (reorder.symm.mem_iff.mp List.mem_cons_self) read holds.1.2.1 holds.1.2.2)
      (fun holds read step =>
        ⟨holds.1.decrement reorder read step, stepKeeps holds.1 holds.2 read step⟩)
      (extra := fun _ _ _ => True)
      (by unfold KeepsDecrement; intros; trivial) (by unfold KeepsRelease; intros; trivial)
      (by unfold KeepsErase; intros; trivial) (by unfold KeepsFree; intros; trivial)
      (by unfold KeepsPreserveTarget; intros; trivial) (fun freed => nomatch freed))
    nextRecursive

/-- `coveredDecKnownCallRecursive` at the covered fact together with a fact `keeps` that the
step keeps (`CoveredKeeps`): `coveredDecKnownCallRecursiveWithStep` at `keepsAfter := keeps`. -/
theorem LocatedEntryRelation.coveredDecKnownCallRecursiveWith
    {keeps : CertiLean.Runtime.State → Prop} (keeping : CoveredKeeps primitives keeps)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (header :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    {objectId : FVarId} {check : Bool} {objects : Nat} {next : Code .impure} {headroom : Nat}
    {frame : List CertiLean.Runtime.Value} {owned kept : List FVarId}
    (fit : objects < 2 ^ 32) (reorder : owned.Perm (objectId :: kept))
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        reserved rootMemory sourceJoins sourceResult resultRelation headroom
        (fun state => CoveredFact frame kept state ∧ keeps state) next) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      reserved rootMemory sourceJoins sourceResult resultRelation headroom
      (fun state => CoveredFact frame owned state ∧ keeps state)
      (.dec objectId 1 check false (some objects) next) :=
  LocatedEntryRelation.coveredDecKnownCallRecursiveWithStep includes decrementRefinement
    checkedProgramInput header directTarget functionNames fit reorder
    (fun _ holds _ step => keeping.decrement step holds) nextRecursive

/-- `coveredIncRecursive` at the covered fact together with a fact `keeps` that the
step keeps (`CoveredKeeps`). -/
theorem LocatedEntryRelation.coveredIncRecursiveWith
    {keeps : CertiLean.Runtime.State → Prop} (keeping : CoveredKeeps primitives keeps)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (checkedProgramInput : program.input = certified.program)
    (header :
      OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    {objectId : FVarId} {count : Nat} {check : Bool} {next : Code .impure} {headroom : Nat}
    {frame : List CertiLean.Runtime.Value} {owned : List FVarId}
    (small : count ≤ 0x10000)
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        reserved rootMemory sourceJoins sourceResult resultRelation headroom
        (fun state =>
          CoveredFact frame (List.replicate count objectId ++ owned) state ∧ keeps state)
        next) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      reserved rootMemory sourceJoins sourceResult resultRelation (headroom + count)
      (fun state => CoveredFact frame owned state ∧ keeps state)
      (.inc objectId count check false next) :=
  LocatedEntryRelation.countedIncRecursive (certified := certified) includes
    checkedProgramInput header directTarget functionNames small
    (fun holds read step fits =>
      ⟨⟨holds.1.1.increment read step, holds.1.2.1.increment step,
        holds.1.2.2.increment step fun address object references _ lookup single => by
          have room := fits address object lookup
          rw [single] at room
          exact room⟩, keeping.increment step holds.2⟩)
    nextRecursive

/-- `coveredProjectionLetRecursive` at the covered fact together with a fact `keeps` that the
step keeps (`CoveredKeeps`). -/
theorem LocatedEntryRelation.coveredProjectionLetRecursiveWith
    {keeps : CertiLean.Runtime.State → Prop} (keeping : CoveredKeeps primitives keeps)
    (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq :
      program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      RuntimeRefinement.NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    {declaration : LetDecl .impure} {next : Code .impure} {index : Nat} {objectId : FVarId}
    (valueShape : declaration.value = .oproj index objectId)
    (objectType : Direct.isObjectType declaration.type = true)
    {headroom : Nat} {frame : List CertiLean.Runtime.Value} {owned : List FVarId}
    (fresh : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name)
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives
        Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved
        rootMemory sourceJoins sourceResult resultRelation headroom
        (fun state => CoveredFact frame owned state ∧ keeps state)
        next) :
    CountedLocatedRecursiveWith program runtime primitives
      Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom
      (fun state => CoveredFact frame owned state ∧ keeps state)
      (.let declaration next) :=
  LocatedEntryRelation.countedProjectionLetRecursive certificate composites_eq functionNames
    compatibility valueShape objectType
    (fun holds _ _ =>
      ⟨⟨holds.1.1.write fresh, holds.1.2.1.write _ _, holds.1.2.2.write _ _⟩,
        keeping.write _ _ holds.2⟩)
    nextRecursive

/-- **Soundness of `CoveredRunReady` at the covered fact together with a kept fact.**
`CoveredRunReady.countedReturnRecursiveAbove` at the covered fact together with a fact `keeps`
that every step keeps (`keeping`), when the calls of the names of `signatures` are counted runs
from the source states where `keeps` holds (`CoveredCallRunsAboveWith`). -/
theorem CoveredRunReady.countedReturnRecursiveAboveWith
    {keeps : CertiLean.Runtime.State → Prop} (keeping : CoveredKeeps primitives keeps)
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {returnType : Expr} {finalHeadroom : Nat} {frame : List CertiLean.Runtime.Value}
    (checkedProgramInput : program.input = certified.program)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      RuntimeRefinement.NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (runs :
      CoveredCallRunsAboveWith keeps above program runtime projectionIds primitives signatures)
    (aboveAt :
      ∀ {allocation : BlockAllocation} {memory : Memory.State},
        rootAllocation.Extends allocation → rootMemory.PreservesReservedBlocks reserved memory →
          above (fun block => LocalBlock targetLocals block ∨ reserved block) allocation memory)
    {headroom : Nat} {owned : List FVarId} {code : Code .impure}
    (ready :
      CoveredRunReady certified program runtime projectionIds primitives
        directContext returnType lowered.function signatures frame finalHeadroom headroom owned
        code)
    (bounded : 1 + headroom < 2 ^ 31) :
    CountedReturnRecursive program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      returnType sourceJoins sourceResult headroom finalHeadroom
      (fun state => CoveredFact frame owned state ∧ keeps state) code := by
  induction ready generalizing executionContinuation with
  | «return» fvarId ready le _ =>
      exact LocatedEntryRelation.countedReturnRecursive fvarId ready le
  | projection projectionIds_eq certificate composites_eq valueShape objectType fresh _
      nextRecursive =>
      subst projectionIds_eq
      exact LocatedEntryRelation.coveredProjectionLetRecursiveWith keeping certificate
        composites_eq functionNames compatibility valueShape objectType fresh
        (nextRecursive bounded)
  | inc includes header small _ nextRecursive =>
      exact LocatedEntryRelation.coveredIncRecursiveWith (certified := certified) keeping
        includes checkedProgramInput header directTarget functionNames small
        (nextRecursive (by omega))
  | decCall includes decrementRefinement header reorder _ nextRecursive =>
      exact LocatedEntryRelation.coveredDecCallRecursiveWith (certified := certified) keeping
        includes decrementRefinement checkedProgramInput header functionNames reorder
        (nextRecursive bounded)
  | persistentInc _ nextRecursive =>
      exact LocatedEntryRelation.countedPersistentIncRecursive (nextRecursive bounded)
  | persistentDec decrementRefinement _ nextRecursive =>
      exact LocatedEntryRelation.countedPersistentDecRecursive decrementRefinement
        (nextRecursive bounded)
  | call callLet notTail signature_eq arguments_eq parameterTypes resultTyped consumed_eq
      ownedIds reorder fresh _ _ nextRecursive =>
      exact LocatedEntryRelation.coveredCallLetRecursiveAboveWith keeping runs aboveAt callLet
        notTail signature_eq arguments_eq parameterTypes resultTyped consumed_eq ownedIds reorder
        fresh bounded (nextRecursive (by omega))
  | scalarLiteral directContext_eq literalRefinement valueShape scalarLiteral fresh _ _
      nextRecursive =>
      exact
        LocatedEntryRelation.countedScalarLiteralLetRecursive (certified := certified)
          ⟨directContext_eq⟩ literalRefinement valueShape scalarLiteral
          (fun holds evaluation => by
            obtain ⟨rfl, unheaped⟩ :=
              scalarLiteralLet_unheaped literalRefinement valueShape scalarLiteral evaluation
            exact ⟨⟨holds.1.1.writeOwned fresh unheaped, holds.1.2.1.write _ _,
              holds.1.2.2.write _ _⟩, keeping.write _ _ holds.2⟩)
          (nextRecursive bounded)
  | unbox projectionIds_eq certificate boxing valueShape declarationType fresh _ _ nextRecursive =>
      subst projectionIds_eq
      exact
        LocatedEntryRelation.countedUnboxLetRecursive certificate functionNames boxing
          .uint32 valueShape declarationType
          (fun holds evaluation =>
            ⟨⟨holds.1.1.writeOwned fresh
                (unboxLet_unheaped boxing valueShape evaluation).2,
              holds.1.2.1.write _ _, holds.1.2.2.write _ _⟩, keeping.write _ _ holds.2⟩)
          (nextRecursive bounded)
  | scalarIf discriminantType route joinPoints _ armsRecursive =>
      exact
        LocatedEntryRelation.countedScalarIfRecursive compatibility discriminantType route
          joinPoints (fun alternative member => armsRecursive alternative member bounded)
          fun _ _ _ _ holds _ _ => holds
  | scalarSwitch route discriminantLookup uint8 joinPoints _ armsRecursive =>
      exact
        LocatedEntryRelation.countedScalarSwitchRecursive route discriminantLookup uint8
          joinPoints
          (fun alternative member armContinuation armReturn => by
            have arm :=
              armsRecursive alternative member bounded (executionContinuation := armContinuation)
            unfold CountedReturnRecursive at arm
            rw [armReturn] at arm
            exact arm)
  | decKnownCall includes decrementRefinement header fit reorder _ nextRecursive =>
      exact LocatedEntryRelation.coveredDecKnownCallRecursiveWith (certified := certified)
        keeping includes decrementRefinement checkedProgramInput header directTarget
        functionNames fit reorder (nextRecursive bounded)
  | boxedScalar directContext_eq boxHeader literalRefinement valueShape fit objectType fresh _
      nextRecursive =>
      exact
        LocatedEntryRelation.countedBoxedScalarLetRecursive (certified := certified)
          ⟨checkedProgramInput, directContext_eq, functionNames⟩ boxHeader literalRefinement
          valueShape fit objectType
          (fun holds evaluation => by
            obtain ⟨rfl, rfl⟩ := valueShape.evalLet_result evaluation
            exact ⟨⟨holds.1.1.writeOwnedShared fresh (by nofun) _, holds.1.2.1.write _ _,
              holds.1.2.2.write _ _⟩, keeping.write _ _ holds.2⟩)
          (nextRecursive bounded)
  | natural directContext_eq literalHeader literalRefinement valueShape range objectType fresh _
      nextRecursive =>
      exact
        LocatedEntryRelation.countedNaturalLetRecursive (certified := certified)
          ⟨checkedProgramInput, directContext_eq, functionNames⟩ literalHeader literalRefinement
          valueShape range objectType
          (fun holds evaluation => by
            obtain ⟨rfl, unheaped⟩ :=
              naturalLet_unheaped literalRefinement valueShape range evaluation
            exact ⟨⟨holds.1.1.writeOwned fresh unheaped, holds.1.2.1.write _ _,
              holds.1.2.2.write _ _⟩, keeping.write _ _ holds.2⟩)
          (nextRecursive bounded)
  | @reference _ owned _ kept declaration _ info _ _ includes directContext_eq setterHeader
      valueShape arguments_eq reference objectTypes reorder fresh setterIncludes setters
      littleEndian _ nextRecursive =>
      exact
        LocatedEntryRelation.countedConstructorLetStripRecursive includes setterIncludes
          checkedProgramInput directContext_eq functionNames setterHeader setters littleEndian
          valueShape reference bounded
          (fact := fun state => CoveredFact frame owned state ∧ keeps state)
          (nextFact := fun state =>
            CoveredFact frame (declaration.fvarId :: kept) state ∧ keeps state)
          (fun holds typed evaluation => by
            refine ⟨holds.1.constructorLet valueShape arguments_eq reference objectTypes reorder
              fresh typed.objectLocalsBoxed evaluation, keeping.write _ _ ?_⟩
            rw [valueShape] at evaluation
            obtain ⟨values, -, rfl, rfl⟩ := EvalLet.referenceConstructor_eq reference evaluation
            exact keeping.allocate info values
              (CertiLean.Source.Ownership.Invariant.Entry.below holds.1.1) holds.2)
          (fun holds step =>
            ⟨CoveredFact.scalarSet holds.1 step,
              keeping.scalarSet (CertiLean.Source.Ownership.Invariant.Entry.below holds.1.1)
                step holds.2⟩)
          (fun holds step =>
            ⟨CoveredFact.usizeSet holds.1 step,
              keeping.usizeSet (CertiLean.Source.Ownership.Invariant.Entry.below holds.1.1)
                step holds.2⟩)
          (nextRecursive bounded)
  | unboxNarrow projectionIds_eq certificate boxing valueShape narrow fresh _ _ nextRecursive =>
      subst projectionIds_eq
      exact
        LocatedEntryRelation.countedUnboxLetRecursive certificate functionNames boxing
          (.narrow narrow) valueShape rfl
          (fun holds evaluation =>
            ⟨⟨holds.1.1.writeOwned fresh (unboxLet_unheaped boxing valueShape evaluation).2,
              holds.1.2.1.write _ _, holds.1.2.2.write _ _⟩, keeping.write _ _ holds.2⟩)
          (nextRecursive bounded)

/-- **A covered body has no `del`**: no constructor of `CoveredRunReady` is a `del`, the
alternatives of its case splits are covered, and the stores after a constructor have no `del`
(`ScalarSetChain.delFree`). -/
theorem CoveredRunReady.delFree {returnType : Expr} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {frame : List CertiLean.Runtime.Value} {finalHeadroom headroom : Nat}
    {owned : List FVarId} {code : Code .impure}
    (ready :
      CoveredRunReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom headroom owned code) :
    CertiLean.DelFree code := by
  induction ready with
  | scalarIf _ _ _ _ arms | scalarSwitch _ _ _ _ _ arms => exact .cases arms
  | reference _ _ _ _ _ _ _ _ _ _ _ _ _ free =>
      exact .let ((ScalarSetChain.strip_chain _ _).delFree free)
  | _ => constructor <;> assumption

end CertiLean.CompCert.V318.Concrete.Runtime
