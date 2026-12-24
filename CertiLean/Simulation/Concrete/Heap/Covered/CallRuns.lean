/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.RefCount.RunCalls
import CertiLean.Simulation.Concrete.Heap.Call.ContractBound
import CertiLean.Simulation.Concrete.Heap.Call.Run
import CertiLean.Simulation.Concrete.Heap.Counted.Steps
import CertiLean.Simulation.Concrete.Heap.Covered.Fact
import CertiLean.Simulation.Concrete.Heap.Covered.Locals
import CertiLean.Simulation.Concrete.Heap.Covered.Share
import CertiLean.Simulation.Concrete.Heap.Covered.Store
import CertiLean.Simulation.Concrete.Heap.Decrement.Known
import CertiLean.Simulation.Concrete.SelfTail.Bind

/-!
# Calls that keep a covered heap

The calls, count steps and projections of a body whose owned objects are covered, one step each
(`LocatedEntryRelation.covered…`), and the assumption `CoveredCallRuns` on the calls of a program that
`Heap/CoveredRun.lean` takes.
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

/-- A nonpersistent `dec x 1 check false none` of an owned local `x` at the covered fact: the
`live` input of `countedDecCallRecursive` is `DecrementReady.of_cascadeHeap`, and its `transport`
is `CoveredFact.decrement`. The owned locals other than `x` are `kept`; the Clight code after the
block, `clightTail`, is any. -/
theorem LocatedEntryRelation.coveredDecCallRecursive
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
    {root : Option LexicalRoot} {clightTail : List Clight.Statement}
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        reserved rootMemory sourceJoins sourceResult resultRelation headroom
        (CoveredFact frame kept) next root clightTail) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      reserved rootMemory sourceJoins sourceResult resultRelation headroom
      (CoveredFact frame owned) (.dec objectId 1 check false none next) root clightTail :=
  LocatedEntryRelation.countedDecCallRecursive (certified := certified) includes
    decrementRefinement checkedProgramInput header functionNames
    (fun holds =>
      DecrementReady.of_cascadeHeap holds.1 (reorder.symm.mem_iff.mp List.mem_cons_self)
        holds.2.1 holds.2.2)
    (fun holds read step => holds.decrement reorder read step)
    nextRecursive

/-- A nonpersistent `dec x 1 check false (some objects)` with `objects < 2 ^ 32` of an owned local
`x` at the covered fact: `countedDecKnownCallRecursiveWith` at the premise `True`
(`countedOfTrueStep`), whose `live` input is `ReleaseReady.of_cascadeHeap` and whose `transport`
is `CoveredFact.decrement`. The owned locals other than `x` are `kept`. -/
theorem LocatedEntryRelation.coveredDecKnownCallRecursive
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
    {root : Option LexicalRoot}
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        reserved rootMemory sourceJoins sourceResult resultRelation headroom
        (CoveredFact frame kept) next root) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      reserved rootMemory sourceJoins sourceResult resultRelation headroom
      (CoveredFact frame owned) (.dec objectId 1 check false (some objects) next) root :=
  countedOfTrueStep
    (LocatedEntryRelation.countedDecKnownCallRecursiveWith (certified := certified) includes
      decrementRefinement checkedProgramInput header directTarget functionNames fit
      (fun holds read =>
        CertiLean.Runtime.ReleaseReady.of_cascadeHeap holds.1
          (reorder.symm.mem_iff.mp List.mem_cons_self) read holds.2.1 holds.2.2)
      (fun holds read step => holds.decrement reorder read step)
      (extra := fun _ _ _ => True)
      (by unfold KeepsDecrement; intros; trivial) (by unfold KeepsRelease; intros; trivial)
      (by unfold KeepsErase; intros; trivial) (by unfold KeepsFree; intros; trivial)
      (by unfold KeepsPreserveTarget; intros; trivial) (fun freed => nomatch freed))
    nextRecursive

/-- A nonpersistent `inc x n check false` with `n ≤ LEAN_RC_INC_MAX` at the covered fact: `x`
gains `n` owned copies. The `transport` of `countedIncRecursive` is
`OwnedLocalsCovered.increment`, `ChildrenPresent.increment` and `State.CascadeHeap.increment`,
whose room is the `CountsFit n` that the rule supplies, before every Clight tail. -/
theorem LocatedEntryRelation.coveredIncRecursive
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
    {root : Option LexicalRoot} {clightTail : List Clight.Statement}
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        reserved rootMemory sourceJoins sourceResult resultRelation headroom
        (CoveredFact frame (List.replicate count objectId ++ owned)) next root clightTail) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      reserved rootMemory sourceJoins sourceResult resultRelation (headroom + count)
      (CoveredFact frame owned) (.inc objectId count check false next) root clightTail :=
  LocatedEntryRelation.countedIncRecursive (certified := certified) includes
    checkedProgramInput header directTarget functionNames small
    (fun holds read step fits =>
      ⟨holds.1.increment read step, holds.2.1.increment step,
        holds.2.2.increment step fun address object references _ lookup single => by
          have room := fits address object lookup
          rw [single] at room
          exact room⟩)
    nextRecursive

/-- A projection `let y := x.i` with an object result type at the covered fact, when no owned
local has the name of `y` (`fresh`): `y` is borrowed, and the `transport` of
`countedProjectionLetRecursive` is `OwnedLocalsCovered.write`, `ChildrenPresent.write` and
`State.CascadeHeap.write`. -/
theorem LocatedEntryRelation.coveredProjectionLetRecursive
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
    {root : Option LexicalRoot}
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives
        Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved
        rootMemory sourceJoins sourceResult resultRelation headroom (CoveredFact frame owned)
        next root) :
    CountedLocatedRecursiveWith program runtime primitives
      Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom (CoveredFact frame owned)
      (.let declaration next) root :=
  LocatedEntryRelation.countedProjectionLetRecursive certificate composites_eq functionNames
    compatibility valueShape objectType
    (fun holds _ _ => ⟨holds.1.write fresh, holds.2.1.write _ _, holds.2.2.write _ _⟩)
    nextRecursive

/-- **The covered call `let` of a callee that runs from the caller worlds of `above`.**
`coveredCallLetRecursive` with the callee's run a `CountedClightCallRunAbove above`: the call
runs in a world and memory reached from the root, with the caller's locals added to the reserved
blocks, where `above` holds (`aboveAt`). It is `coveredKindCallLetRecursiveWith` at constructor
payloads (`State.KindHeap.cascadeHeap`, `State.CascadeHeap.kindHeap`) and the further premise that
always holds. -/
theorem LocatedEntryRelation.coveredCallLetRecursiveAbove
    {functions : Name → Option Clight.Function}
    {declaration : LetDecl .impure} {next : Code .impure} {headroom nextHeadroom : Nat}
    {frame : List CertiLean.Runtime.Value} {owned consumed kept : List FVarId}
    {signature : Name → Option (List Bool × Nat)} {objects : Name → List Bool × Bool}
    {flags : List Bool} {cost : Nat}
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    (call : CallLet program directContext lowered.function functions declaration)
    (notTail : Direct.isTailCall directContext (.let declaration next) = false)
    (argumentsSetup :
      CallArgumentsSetups primitives program runtime projectionIds directContext targetLocals
        call.arguments.toList (call.function.parameters.map Prod.snd))
    (aboveAt :
      ∀ {allocation : BlockAllocation} {memory : Memory.State},
        rootAllocation.Extends allocation → rootMemory.PreservesReservedBlocks reserved memory →
          above (fun block => LocalBlock targetLocals block ∨ reserved block) allocation memory)
    (calls :
      ∀ {sourceState evaluatedState : CertiLean.Runtime.State}
        {values : List CertiLean.Runtime.Value} {result : CertiLean.Runtime.Value},
        CoveredFact frame owned sourceState →
        SourceStateTyped directContext sourceState →
        EvalArgs (Runtime.model primitives) sourceState call.arguments.toList values →
        primitives.call call.name values sourceState evaluatedState result →
        (∀ fvarId, evaluatedState.read fvarId = sourceState.read fvarId) ∧
          CountedClightCallRunAbove above (fun _ _ _ => True) program runtime projectionIds
            call.function (fun value => GeneratedValueType value declaration.type) headroom
            nextHeadroom values sourceState evaluatedState result)
    (contract : CertiLean.Runtime.CallContract signature objects primitives.call)
    (flags_eq : signature call.name = some (flags, cost)) (cost_le : cost ≤ headroom)
    (reorder : owned.Perm (consumed ++ kept))
    (arguments :
      ∀ {sourceState : CertiLean.Runtime.State} {values : List CertiLean.Runtime.Value},
        CoveredFact frame owned sourceState →
        EvalArgs (Runtime.model primitives) sourceState call.arguments.toList values →
        CertiLean.Runtime.ownedArguments flags values = consumed.filterMap sourceState.read ∧
          ∀ address, CertiLean.Runtime.Value.heap address ∈ values →
            (sourceState.heap address).isSome)
    (boxedArguments :
      ∀ {sourceState : CertiLean.Runtime.State} {values : List CertiLean.Runtime.Value},
        CoveredFact frame owned sourceState → SourceStateTyped directContext sourceState →
        EvalArgs (Runtime.model primitives) sourceState call.arguments.toList values →
        CertiLean.Runtime.ObjectArgumentsBoxed (objects call.name).1 values)
    (fresh : ∀ other ∈ kept, other.name ≠ declaration.fvarId.name)
    (bounded : 1 + headroom < 2 ^ 31)
    {root : Option LexicalRoot}
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        sourceJoins sourceResult resultRelation nextHeadroom
        (CoveredFact frame (declaration.fvarId :: kept)) next root) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom (CoveredFact frame owned)
      (.let declaration next) root := by
  intro reservedValid rootAvoids rootBelow localsUnreserved _ _ _ _ _ located counts holds
    sourceTyped
  exact LocatedEntryRelation.coveredKindCallLetRecursiveWith
    (kind := CertiLean.Runtime.Payload.Constructor) (extra := fun _ _ _ => True) call notTail
    argumentsSetup aboveAt (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ => trivial)
    (fun holds typed evaluation called =>
      calls ⟨holds.1, holds.2.1, holds.2.2.cascadeHeap⟩ typed evaluation called)
    (contract.imp (fun _ kinds => kinds.cascadeHeap) fun _ cascade => cascade.kindHeap) flags_eq
    cost_le reorder (fun holds => arguments ⟨holds.1, holds.2.1, holds.2.2.cascadeHeap⟩)
    (fun holds => boxedArguments ⟨holds.1, holds.2.1, holds.2.2.cascadeHeap⟩) fresh bounded
    (by
      intro reservedValid rootAvoids rootBelow localsUnreserved _ _ _ _ _ located counts holds _
        sourceTyped
      exact nextRecursive reservedValid rootAvoids rootBelow localsUnreserved located counts
        ⟨holds.1, holds.2.1, holds.2.2.cascadeHeap⟩ sourceTyped)
    reservedValid rootAvoids rootBelow localsUnreserved located counts
    ⟨holds.1, holds.2.1, holds.2.2.kindHeap⟩ trivial sourceTyped

/-- A call `let y := f args` of a module function at the covered fact: under
`CertiLean.Runtime.CallContract` at the borrow flags `flags` and the cost `cost ≤ headroom` of
`f`, when the owned arguments are the values of the owned locals `consumed` and every argument is
allocated (`arguments`), the owned locals after the call are `y` and the others, `kept`. The room
of the contract is the `CountsFit headroom` that `countedCallLetRecursive` supplies, below the
largest count (`bounded`), and the
counted Clight run of the callee is its `calls` premise. It is `coveredCallLetRecursiveAbove` at
the premise that always holds. -/
theorem LocatedEntryRelation.coveredCallLetRecursive
    {functions : Name → Option Clight.Function}
    {declaration : LetDecl .impure} {next : Code .impure} {headroom nextHeadroom : Nat}
    {frame : List CertiLean.Runtime.Value} {owned consumed kept : List FVarId}
    {signature : Name → Option (List Bool × Nat)} {objects : Name → List Bool × Bool}
    {flags : List Bool} {cost : Nat}
    (call : CallLet program directContext lowered.function functions declaration)
    (notTail : Direct.isTailCall directContext (.let declaration next) = false)
    (argumentsSetup :
      CallArgumentsSetups primitives program runtime projectionIds directContext targetLocals
        call.arguments.toList (call.function.parameters.map Prod.snd))
    (calls :
      ∀ {sourceState evaluatedState : CertiLean.Runtime.State}
        {values : List CertiLean.Runtime.Value} {result : CertiLean.Runtime.Value},
        CoveredFact frame owned sourceState →
        SourceStateTyped directContext sourceState →
        EvalArgs (Runtime.model primitives) sourceState call.arguments.toList values →
        primitives.call call.name values sourceState evaluatedState result →
        (∀ fvarId, evaluatedState.read fvarId = sourceState.read fvarId) ∧
          CountedClightCallRun program runtime projectionIds call.function
            (fun value => GeneratedValueType value declaration.type) headroom nextHeadroom values
            sourceState evaluatedState result)
    (contract : CertiLean.Runtime.CallContract signature objects primitives.call)
    (flags_eq : signature call.name = some (flags, cost)) (cost_le : cost ≤ headroom)
    (reorder : owned.Perm (consumed ++ kept))
    (arguments :
      ∀ {sourceState : CertiLean.Runtime.State} {values : List CertiLean.Runtime.Value},
        CoveredFact frame owned sourceState →
        EvalArgs (Runtime.model primitives) sourceState call.arguments.toList values →
        CertiLean.Runtime.ownedArguments flags values = consumed.filterMap sourceState.read ∧
          ∀ address, CertiLean.Runtime.Value.heap address ∈ values →
            (sourceState.heap address).isSome)
    (boxedArguments :
      ∀ {sourceState : CertiLean.Runtime.State} {values : List CertiLean.Runtime.Value},
        CoveredFact frame owned sourceState → SourceStateTyped directContext sourceState →
        EvalArgs (Runtime.model primitives) sourceState call.arguments.toList values →
        CertiLean.Runtime.ObjectArgumentsBoxed (objects call.name).1 values)
    (fresh : ∀ other ∈ kept, other.name ≠ declaration.fvarId.name)
    (bounded : 1 + headroom < 2 ^ 31)
    {root : Option LexicalRoot}
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        sourceJoins sourceResult resultRelation nextHeadroom
        (CoveredFact frame (declaration.fvarId :: kept)) next root) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom (CoveredFact frame owned)
      (.let declaration next) root :=
  LocatedEntryRelation.coveredCallLetRecursiveAbove (above := fun _ _ _ => True) call notTail
    argumentsSetup (fun _ _ => trivial)
    (fun holds sourceTyped evaluation called =>
      let ⟨reads, run⟩ := calls holds sourceTyped evaluation called
      ⟨reads, run.above⟩)
    contract flags_eq cost_le reorder arguments boxedArguments fresh bounded nextRecursive

/-- The borrow flags of the parameters and the increment cost of the counted callees
`signatures`. -/
def signatureFlagsCosts
    (signatures : Name → Option (CountedSignature certified program runtime)) :
    Name → Option (List Bool × Nat) :=
  fun name => (signatures name).map fun signature =>
    (signature.callee.declaration.params.toList.map (·.borrow), signature.cost)

/-- The borrow flags of the parameters of the counted callees `signatures` and the cost relation
`bounds signature` of each. -/
def signatureFlagsBounds
    (signatures : Name → Option (CountedSignature certified program runtime))
    (bounds : CountedSignature certified program runtime → List CertiLean.Runtime.Value →
      CertiLean.Runtime.State → Nat → Prop) :
    Name → Option (List Bool × (List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      Nat → Prop)) :=
  fun name => (signatures name).map fun signature =>
    (signature.callee.declaration.params.toList.map (·.borrow), bounds signature)

/-- Whether the parameters and the result of the counted callees `signatures` have object types
(`Direct.isObjectType`); a name without a signature has none. -/
def signatureObjects
    (signatures : Name → Option (CountedSignature certified program runtime)) :
    Name → List Bool × Bool :=
  fun name => match signatures name with
    | some signature =>
        (signature.callee.declaration.params.toList.map fun parameter =>
          Direct.isObjectType parameter.type, Direct.isObjectType signature.callee.declaration.type)
    | none => ([], false)

/-- `signatureObjects` at a name of a signature. -/
theorem signatureObjects_of_eq
    {signatures : Name → Option (CountedSignature certified program runtime)} {name : Name}
    {signature : CountedSignature certified program runtime}
    (signature_eq : signatures name = some signature) :
    signatureObjects signatures name =
      (signature.callee.declaration.params.toList.map fun parameter =>
        Direct.isObjectType parameter.type,
        Direct.isObjectType signature.callee.declaration.type) := by
  simp only [signatureObjects, signature_eq]

/--
`CoveredCallRuns program runtime projectionIds primitives signatures`: the calls by
`primitives.call` of the names of `signatures`, at the covered fact of the caller. A call of a
name that `signatures` maps to `signature`, on arguments of the parameter types of the callee,
from a state at `Entry` (at the state itself) for the owned arguments and a frame, in the heap
scope, with every argument allocated:

* keeps the caller's reads and is a `CountedClightCallRun` of the generated function from
  `headroom + signature.cost` to `headroom`, at every headroom with
  `1 + (headroom + signature.cost) < 2 ^ 31` (`run`);
* keeps the caller's reads and, from room for `headroom + signature.cost`, returns at `Entry` for
  the result and the frame, in the heap scope, with room for `headroom` (`contract`,
  `CertiLean.Runtime.CallContract` at the parameters' borrow flags and the cost).
-/
structure CoveredCallRuns (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (primitives : Runtime.Primitives)
    (signatures : Name → Option (CountedSignature certified program runtime)) : Prop where
  /-- A call is a counted run of the generated function. -/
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
      (∀ address, CertiLean.Runtime.Value.heap address ∈ values →
        (state.heap address).isSome) →
      primitives.call name values state finalState result →
      (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
        ∀ headroom, 1 + (headroom + signature.cost) < 2 ^ 31 →
          CountedClightCallRun program runtime projectionIds signature.callee.lowered.function
            (GeneratedValueType · signature.callee.declaration.type) (headroom + signature.cost)
            headroom values state finalState result
  /-- A call keeps the caller's reads, the covered fact for the result and the frame, the heap
  scope, and the room of the counts less the cost. -/
  contract :
    CertiLean.Runtime.CallContract (signatureFlagsCosts signatures) (signatureObjects signatures)
      primitives.call

/-- `CoveredCallRunsAbove above program runtime projectionIds primitives signatures`:
`CoveredCallRuns` with each call a counted run from the caller worlds of `above` only
(`CountedClightCallRunAbove`). -/
structure CoveredCallRunsAbove (above : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (primitives : Runtime.Primitives)
    (signatures : Name → Option (CountedSignature certified program runtime)) : Prop where
  /-- A call is a counted run of the generated function from the caller worlds of `above`. -/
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

/-- `CoveredCallRuns` run from the caller worlds of every `above`. -/
theorem CoveredCallRuns.above
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    (runs : CoveredCallRuns program runtime projectionIds primitives signatures) :
    CoveredCallRunsAbove above program runtime projectionIds primitives signatures :=
  ⟨fun signature_eq typed entry scope allocated called =>
    let ⟨reads, run⟩ := runs.run signature_eq typed entry scope allocated called
    ⟨reads, fun headroom bounded =>
      (run headroom bounded).above⟩,
    runs.contract⟩

end CertiLean.CompCert.V318.Concrete.Runtime
