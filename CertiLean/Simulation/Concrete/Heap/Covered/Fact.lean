/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Heap.Call.Contract
public import CertiLean.Simulation.Concrete.Heap.Call.Let
public import CertiLean.Simulation.Concrete.Heap.Counted.Steps
public import CertiLean.Simulation.Concrete.Heap.Covered.Locals
public import CertiLean.Simulation.Concrete.Heap.Covered.Store
public import CertiLean.Simulation.Concrete.Heap.Decrement.Known

/-!
# The covered fact of counted runs, the steps that keep it, and the covered call `let`

`CoveredFact frame owned state`: `OwnedLocalsCovered frame owned state` (`Heap/CoveredLocals.lean`)
with the heap scope `Source.Ownership.Invariant.ChildrenPresent` and `State.CascadeHeap`, the fact
of the counted body recursion of `Heap/CoveredRun.lean`.

* `CoveredFact.scalarSet`, `CoveredFact.usizeSet`: a scalar store and a machine-word store keep
  the covered fact.
* `CoveredFact.decrement_kindHeap`: a nonpersistent `dec` of an owned local, with or without a
  known object count, keeps `OwnedLocalsCovered` for the other owned locals, `ChildrenPresent`
  and `State.KindHeap kind`, at every payload kind `kind` whose payloads the release cascade
  frees; `CoveredFact.decrement` is its case of constructor payloads, at the covered fact.
* `ownedArguments_of_evalArgs`, `read_of_mem_evalArgs`: the owned argument values of variable
  arguments are the values of their owned identifiers, and every argument value is the value of
  one of them.
* `coveredArguments_of_owned`, `coveredArguments`: the argument premise of the call rule for
  variable arguments that are owned locals or locals whose heap values are allocated, from
  `OwnedLocalsCovered` and from the covered fact.
* `LocatedEntryRelation.coveredKindCallLetRecursiveWith`: the counted step of a call `let` of a
  module function at `OwnedLocalsCovered`, `ChildrenPresent` and `State.KindHeap kind`, at every
  payload kind `kind` of the call contract (`CallContractWith`) and further entry premise
  `extra`, for every program, function, continuation and result relation. At constructor
  payloads it is the call rule of the covered fact (`coveredCallLetRecursiveAbove`), and at
  `Payload.Leaf` the call `let` with big-number leaves (`LeafCovered`, `State.LeafCascade`).
-/

@[expose] public section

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

/-- The covered fact: `OwnedLocalsCovered` for the owned locals and the frame, and the heap scope
(`ChildrenPresent` and `State.CascadeHeap`). -/
def CoveredFact (frame : List CertiLean.Runtime.Value) (owned : List FVarId)
    (state : CertiLean.Runtime.State) : Prop :=
  CertiLean.Runtime.OwnedLocalsCovered frame owned state ∧
    CertiLean.Source.Ownership.Invariant.ChildrenPresent state ∧ state.CascadeHeap

/-- A scalar store keeps the covered fact (`OwnedLocalsCovered.scalarSet`,
`ChildrenPresent.scalarSet`, `State.CascadeHeap.scalarSet`). -/
theorem CoveredFact.scalarSet {frame : List CertiLean.Runtime.Value} {owned : List FVarId}
    {byteOrder : CertiLean.Runtime.ByteOrder} {object value : CertiLean.Runtime.Value}
    {wordIndex offset : Nat} {type : Expr} {state later : CertiLean.Runtime.State}
    (holds : CoveredFact frame owned state)
    (step :
      CertiLean.Runtime.ScalarSet byteOrder object wordIndex offset value type state later) :
    CoveredFact frame owned later :=
  ⟨holds.1.scalarSet step, holds.2.1.scalarSet step, holds.2.2.scalarSet step⟩

/-- A machine-word store keeps the covered fact (`OwnedLocalsCovered.usizeSet`,
`ChildrenPresent.usizeSet`, `State.CascadeHeap.usizeSet`). -/
theorem CoveredFact.usizeSet {frame : List CertiLean.Runtime.Value} {owned : List FVarId}
    {object value : CertiLean.Runtime.Value} {index : Nat}
    {state later : CertiLean.Runtime.State} (holds : CoveredFact frame owned state)
    (step : CertiLean.Runtime.USizeSet object index value state later) :
    CoveredFact frame owned later :=
  ⟨holds.1.usizeSet step, holds.2.1.usizeSet step, holds.2.2.usizeSet step⟩

/-- A nonpersistent `dec x 1 check false knownObjects` of the value of a local `x` of `owned`
keeps `OwnedLocalsCovered` for the other owned locals `kept`, `ChildrenPresent` and
`State.KindHeap kind`, at every payload kind `kind` whose payloads the release cascade frees at
the flags `closures` and `bigs` (`cascades`), for every frame, check, known object count and
state: at `none`, `OwnedLocalsCovered.decrement`, `Entry.releasable_of_decrement` and
`State.KindHeap.decrement`; at `some n`, `OwnedLocalsCovered.decrementKnownWith` at the worklist
`ReleaseReady.of_kindHeap`, and `State.KindHeap.release`. -/
theorem CoveredFact.decrement_kindHeap {frame : List CertiLean.Runtime.Value}
    {owned kept : List FVarId} {objectId : FVarId} {value : CertiLean.Runtime.Value}
    {check : Bool} {knownObjects : Option Nat} {source later : CertiLean.Runtime.State}
    {kind : CertiLean.Runtime.Payload → Prop} {closures bigs : Bool}
    (holds :
      CertiLean.Runtime.OwnedLocalsCovered frame owned source ∧
        CertiLean.Source.Ownership.Invariant.ChildrenPresent source ∧ source.KindHeap kind)
    (cascades : ∀ payload, kind payload → payload.Cascades closures bigs)
    (reorder : owned.Perm (objectId :: kept)) (read : source.read objectId = some value)
    (step :
      CertiLean.Runtime.ReferenceDecrement value 1 check false knownObjects source later) :
    CertiLean.Runtime.OwnedLocalsCovered frame kept later ∧
      CertiLean.Source.Ownership.Invariant.ChildrenPresent later ∧ later.KindHeap kind := by
  have ready := holds.1.perm reorder
  cases knownObjects with
  | some objects =>
    obtain ⟨covered, children, _, release⟩ := ready.decrementKnownWith holds.2.1
      (fun _ heap => CertiLean.Runtime.ReleaseReady.of_kindHeap ready List.mem_cons_self
        (heap ▸ read) holds.2.1 holds.2.2 cascades) read step
    exact ⟨covered, children, holds.2.2.release release⟩
  | none =>
    have entry :
        CertiLean.Source.Ownership.Invariant.Entry
          (value :: (kept.filterMap source.read ++ frame)) source source := by
      have h : CertiLean.Source.Ownership.Invariant.Entry _ source source := ready
      rw [List.filterMap_cons_some read, List.cons_append] at h
      exact h
    exact ⟨ready.decrement read step,
      (CertiLean.Source.Ownership.Invariant.Entry.releasable_of_decrement entry holds.2.1
        step).childrenPresent,
      holds.2.2.decrement step⟩

/-- A nonpersistent `dec x 1 check false knownObjects` of the value of a local `x` of `owned`
reaches the covered fact of the other owned locals `kept`, for every frame, check, known object
count and state: `CoveredFact.decrement_kindHeap` at constructor payloads. -/
theorem CoveredFact.decrement {frame : List CertiLean.Runtime.Value}
    {owned kept : List FVarId} {objectId : FVarId} {value : CertiLean.Runtime.Value}
    {check : Bool} {knownObjects : Option Nat} {source later : CertiLean.Runtime.State}
    (holds : CoveredFact frame owned source) (reorder : owned.Perm (objectId :: kept))
    (read : source.read objectId = some value)
    (step :
      CertiLean.Runtime.ReferenceDecrement value 1 check false knownObjects source later) :
    CoveredFact frame kept later :=
  have later := CoveredFact.decrement_kindHeap (kind := CertiLean.Runtime.Payload.Constructor)
    (closures := false) (bigs := false) ⟨holds.1, holds.2.1, holds.2.2.kindHeap⟩
    (fun _ constructor => .inl constructor) reorder read step
  ⟨later.1, later.2.1, later.2.2.cascadeHeap⟩

/-- The owned argument values of variable arguments are the values of their owned identifiers. -/
theorem ownedArguments_of_evalArgs {primitives : Runtime.Primitives}
    {state : CertiLean.Runtime.State} :
    ∀ {ids : List FVarId} {flags : List Bool} {values : List CertiLean.Runtime.Value},
      EvalArgs (Runtime.model primitives) state (ids.map fun id => (.fvar id : Arg .impure))
          values →
        CertiLean.Runtime.ownedArguments flags values =
          (CertiLean.Runtime.ownedArguments flags ids).filterMap state.read
  | [], flags, [], .nil => by
      simp [CertiLean.Runtime.ownedArguments]
  | _ :: _, [], _ :: _, .cons _ _ => by
      simp [CertiLean.Runtime.ownedArguments]
  | id :: ids, borrow :: flags, value :: values, .cons head tail => by
      have read : state.read id = some value := EvalArg.fvar_read head
      have rest := ownedArguments_of_evalArgs (flags := flags) tail
      cases borrow with
      | true =>
          simpa [CertiLean.Runtime.ownedArguments, List.zip_cons_cons]
            using rest
      | false =>
          have rest' : (flags.zip values).filterMap
                (fun (borrow, value) => if borrow then none else some value) =
              ((flags.zip ids).filterMap
                (fun (borrow, id) => if borrow then none else some id)).filterMap state.read :=
            rest
          simp [CertiLean.Runtime.ownedArguments, List.zip_cons_cons, read, rest']

/-- Every value of variable arguments is the value of one of their identifiers. -/
theorem read_of_mem_evalArgs {primitives : Runtime.Primitives}
    {state : CertiLean.Runtime.State} :
    ∀ {ids : List FVarId} {values : List CertiLean.Runtime.Value},
      EvalArgs (Runtime.model primitives) state (ids.map fun id => (.fvar id : Arg .impure))
          values →
        ∀ value ∈ values, ∃ id ∈ ids, state.read id = some value
  | [], [], .nil => fun _ member => by cases member
  | id :: ids, value :: values, .cons head tail => fun candidate member => by
      rcases List.mem_cons.mp member with rfl | member
      · exact ⟨id, List.mem_cons_self, EvalArg.fvar_read head⟩
      · obtain ⟨other, otherMember, read⟩ := read_of_mem_evalArgs tail candidate member
        exact ⟨other, List.mem_cons_of_mem _ otherMember, read⟩

/-- The `arguments` premise of `coveredCallLetRecursiveAbove` from the syntax of the call: the
arguments are the variables `ids`, the owned ones are `consumed`, and every argument is an owned
local, so its value is a token of `OwnedLocalsCovered` and is allocated, or a local whose heap
value is allocated at `state` (`live`), such as a local that is not owned and is passed at a
borrowed position. It reads only `OwnedLocalsCovered`, so it holds at every heap condition. -/
theorem coveredArguments_of_owned {primitives : Runtime.Primitives}
    {frame : List CertiLean.Runtime.Value}
    {owned consumed : List FVarId} {flags : List Bool} {ids : List FVarId}
    {state : CertiLean.Runtime.State} {values : List CertiLean.Runtime.Value}
    (consumed_eq : CertiLean.Runtime.ownedArguments flags ids = consumed)
    (live :
      ∀ id ∈ ids, id ∈ owned ∨
        ∀ address, state.read id = some (.heap address) → (state.heap address).isSome)
    (holds : CertiLean.Runtime.OwnedLocalsCovered frame owned state)
    (evaluation :
      EvalArgs (Runtime.model primitives) state (ids.map fun id => (.fvar id : Arg .impure))
        values) :
    CertiLean.Runtime.ownedArguments flags values = consumed.filterMap state.read ∧
      ∀ address, CertiLean.Runtime.Value.heap address ∈ values →
        (state.heap address).isSome := by
  refine ⟨consumed_eq ▸ ownedArguments_of_evalArgs evaluation, fun address member => ?_⟩
  obtain ⟨id, idMember, read⟩ := read_of_mem_evalArgs evaluation _ member
  rcases live id idMember with ownedMember | allocated
  · exact holds.live address
      (List.mem_append_left _ (List.mem_filterMap.mpr ⟨id, ownedMember, read⟩))
  · exact allocated address read

/-- The `arguments` premise of `coveredCallLetRecursiveAbove` from the syntax of the call, at the
covered fact: `coveredArguments_of_owned`. -/
theorem coveredArguments {primitives : Runtime.Primitives} {frame : List CertiLean.Runtime.Value}
    {owned consumed : List FVarId} {flags : List Bool} {ids : List FVarId}
    {state : CertiLean.Runtime.State} {values : List CertiLean.Runtime.Value}
    (consumed_eq : CertiLean.Runtime.ownedArguments flags ids = consumed)
    (live :
      ∀ id ∈ ids, id ∈ owned ∨
        ∀ address, state.read id = some (.heap address) → (state.heap address).isSome)
    (holds : CoveredFact frame owned state)
    (evaluation :
      EvalArgs (Runtime.model primitives) state (ids.map fun id => (.fvar id : Arg .impure))
        values) :
    CertiLean.Runtime.ownedArguments flags values = consumed.filterMap state.read ∧
      ∀ address, CertiLean.Runtime.Value.heap address ∈ values →
        (state.heap address).isSome :=
  coveredArguments_of_owned consumed_eq live holds.1 evaluation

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

/--
**The covered call `let` at every heap kind.**
A call `let y := f args` of a module function, not a self tail call, extends a simulation of its
continuation `next` under the entry premises `CountsReady nextHeadroom`, `OwnedLocalsCovered` for
`y`, the other owned locals `kept` and the frame, `ChildrenPresent`, `State.KindHeap kind` and
`extra` to one of the `let` under the same premises at `headroom` and the owned locals `owned`,
when:

* the call relation has the contract `CallContractWith (State.KindHeap kind)` (`contract`) at the
  borrow flags `flags` and the cost `cost ≤ headroom` of `f`, below the largest count
  (`bounded`);
* the owned arguments are the values of the owned locals `consumed`, every argument is allocated
  (`arguments`), and no argument at a parameter of object type is an unboxed scalar
  (`boxedArguments`);
* the callee's run keeps the reads and is a `CountedClightCallRunAboveTo above extra extra` from
  the caller worlds of `above` (`calls`, `aboveAt`), and `extra` crosses the argument setup
  (`extraPreserve`) and the store of the result (`extraStore`).

The step is `countedCallLetRecursiveWith_of_lowering` with the lowering of the call `let` of a
module declaration (`CallLet.lowering_setup`) and the frame of the call
(`OwnedLocalsCovered.call_frameWith`); writing the result keeps `State.KindHeap kind`
(`State.KindHeap.write`).
-/
theorem LocatedEntryRelation.coveredKindCallLetRecursiveWith
    {kind : CertiLean.Runtime.Payload → Prop}
    {extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {functions : Name → Option Clight.Function}
    {declaration : LetDecl .impure} {next : Code .impure} {headroom nextHeadroom : Nat}
    {frame : List CertiLean.Runtime.Value} {owned consumed kept : List FVarId}
    {signature : Name → Option (List Bool × Nat)} {objects : Name → List Bool × Bool}
    {flags : List Bool} {cost : Nat}
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {root : Option LexicalRoot} {clightTail : List Clight.Statement}
    (call : CallLet program directContext lowered.function functions declaration)
    (notTail : Direct.isTailCall directContext (.let declaration next) = false)
    (argumentsSetup :
      CallArgumentsSetups primitives program runtime projectionIds directContext targetLocals
        call.arguments.toList (call.function.parameters.map Prod.snd))
    (aboveAt :
      ∀ {allocation : BlockAllocation} {memory : Memory.State},
        rootAllocation.Extends allocation → rootMemory.PreservesReservedBlocks reserved memory →
          above (fun block => LocalBlock targetLocals block ∨ reserved block) allocation memory)
    (extraPreserve : KeepsPreserveTarget extra)
    (extraStore :
      ∀ ⦃allocation : BlockAllocation⦄ ⦃sourceState evaluatedState : CertiLean.Runtime.State⦄
        ⦃memory : Memory.State⦄ ⦃loweringState : ToClight.State⦄
        ⦃destination : LetLocal directContext LP64ClightContext.context loweringState declaration⦄
        ⦃result : CertiLean.Runtime.Value⦄
        (outcome :
          LetCallOutcome program runtime projectionIds targetLocals allocation sourceState
            evaluatedState memory destination result),
        extra outcome.laterAllocation evaluatedState outcome.callMemory →
          extra outcome.laterAllocation (evaluatedState.write declaration.fvarId result)
            outcome.finalMemory)
    (calls :
      ∀ {sourceState evaluatedState : CertiLean.Runtime.State}
        {values : List CertiLean.Runtime.Value} {result : CertiLean.Runtime.Value},
        CertiLean.Runtime.OwnedLocalsCovered frame owned sourceState ∧
            CertiLean.Source.Ownership.Invariant.ChildrenPresent sourceState ∧
              sourceState.KindHeap kind →
          SourceStateTyped directContext sourceState →
          EvalArgs (Runtime.model primitives) sourceState call.arguments.toList values →
          primitives.call call.name values sourceState evaluatedState result →
          (∀ fvarId, evaluatedState.read fvarId = sourceState.read fvarId) ∧
            CountedClightCallRunAboveTo above extra extra program runtime projectionIds
              call.function (fun value => GeneratedValueType value declaration.type) headroom
              nextHeadroom values sourceState evaluatedState result)
    (contract :
      CertiLean.Runtime.CallContractWith (CertiLean.Runtime.State.KindHeap kind) signature
        objects primitives.call)
    (flags_eq : signature call.name = some (flags, cost)) (cost_le : cost ≤ headroom)
    (reorder : owned.Perm (consumed ++ kept))
    (arguments :
      ∀ {sourceState : CertiLean.Runtime.State} {values : List CertiLean.Runtime.Value},
        CertiLean.Runtime.OwnedLocalsCovered frame owned sourceState ∧
            CertiLean.Source.Ownership.Invariant.ChildrenPresent sourceState ∧
              sourceState.KindHeap kind →
          EvalArgs (Runtime.model primitives) sourceState call.arguments.toList values →
          CertiLean.Runtime.ownedArguments flags values = consumed.filterMap sourceState.read ∧
            ∀ address, CertiLean.Runtime.Value.heap address ∈ values →
              (sourceState.heap address).isSome)
    (boxedArguments :
      ∀ {sourceState : CertiLean.Runtime.State} {values : List CertiLean.Runtime.Value},
        CertiLean.Runtime.OwnedLocalsCovered frame owned sourceState ∧
            CertiLean.Source.Ownership.Invariant.ChildrenPresent sourceState ∧
              sourceState.KindHeap kind →
          SourceStateTyped directContext sourceState →
          EvalArgs (Runtime.model primitives) sourceState call.arguments.toList values →
          CertiLean.Runtime.ObjectArgumentsBoxed (objects call.name).1 values)
    (fresh : ∀ other ∈ kept, other.name ≠ declaration.fvarId.name)
    (bounded : 1 + headroom < 2 ^ 31)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
        next clightTail root
        (entryPremises :=
          [CountsReady nextHeadroom, fun _ sourceState _ =>
            CertiLean.Runtime.OwnedLocalsCovered frame (declaration.fvarId :: kept)
                sourceState ∧
              CertiLean.Source.Ownership.Invariant.ChildrenPresent sourceState ∧
                sourceState.KindHeap kind, extra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation (.let declaration next) clightTail
      root
      (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ =>
          CertiLean.Runtime.OwnedLocalsCovered frame owned sourceState ∧
            CertiLean.Source.Ownership.Invariant.ChildrenPresent sourceState ∧
              sourceState.KindHeap kind, extra]) := by
  intro reservedValid rootAvoids rootBelow localsUnreserved _ _ _ _ _ located counts holds
    extraHolds sourceTyped
  exact countedCallLetRecursiveWith_of_lowering
    (fact := fun sourceState =>
      (CertiLean.Runtime.OwnedLocalsCovered frame owned sourceState ∧
          CertiLean.Source.Ownership.Invariant.ChildrenPresent sourceState ∧
            sourceState.KindHeap kind) ∧
        SourceStateTyped directContext sourceState)
    (nextFact := fun sourceState =>
      CertiLean.Runtime.OwnedLocalsCovered frame (declaration.fvarId :: kept) sourceState ∧
        CertiLean.Source.Ownership.Invariant.ChildrenPresent sourceState ∧
          sourceState.KindHeap kind)
    extraPreserve extraStore aboveAt call.toCallLetTarget notTail argumentsSetup
    (by
      intro _ _ destination _ _ _ argumentsEmission argumentsLength argumentsLowering fresh
      exact ⟨_, _, call.lowering_setup destination argumentsEmission argumentsLength
        argumentsLowering fresh⟩)
    (fun holds typed evaluation called => calls holds.1 typed evaluation called)
    (fun {sourceState evaluatedState value} holds fits evaluation => by
      rw [call.value_eq] at evaluation
      obtain ⟨values, argumentsEvaluation, called⟩ := Source.evalLet_fap_inv evaluation
      obtain ⟨ownedValues, allocated⟩ := arguments holds.1 argumentsEvaluation
      rw [← Nat.sub_add_cancel cost_le] at fits
      obtain ⟨covered, children, kinds, -⟩ :=
        (holds.1.1.perm reorder).call_frameWith contract (fun _ _ _ kinds => kinds.write _ _)
          flags_eq holds.1.2 fits ownedValues allocated
          (boxedArguments holds.1 holds.2 argumentsEvaluation) (by omega) called fresh
      exact ⟨covered, children, kinds⟩)
    nextRecursive reservedValid rootAvoids rootBelow localsUnreserved located counts
    ⟨holds, sourceTyped⟩ extraHolds sourceTyped

end CertiLean.CompCert.V318.Concrete.Runtime
