/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Leaf
import CertiLean.Simulation.Concrete.Call.Frame

/-!
# Recursive generated-body simulations with an optional root frame

`LocatedRecursiveWith frame invariant … resultRelation code clightTail root` is the recursion
property of generated bodies: from every located world-indexed entry of `code`, every source
execution of `code` has a recursive generated-body simulation under `resultRelation`.
`LocatedRecursive` (`Simulation.Concrete.StraightLine`), `FramedLocatedRecursive` and
`FramedLocatedRecursiveOn` (`Simulation.Concrete.Call.Framed`) are abbreviations of it.

* At `frame := none` it has no root premises. At `frame := some ⟨reserved, rootMemory, _⟩` it
  takes the four premises of the root frame (`RootFrame.withPremises`) and assumes that the entry
  memory preserves the `reserved` blocks of `rootMemory` (`RootFrame.withPreserves`).
* At `invariant := none` it has no premise on the source state. At `invariant := some invariant`
  it assumes `invariant` of the entry source state (`withInvariant`).
* At `entryPremises := []` (the default) it has no further entry premise. Each member `premise`
  of `entryPremises` adds the premise `premise allocation sourceState targetMemory` on the entry
  world, source state and target memory, in order, after the located entry
  (`withEntryPremises`). The counted, scalar, data, writable and closure recursions
  (`CountedLocatedRecursiveWith` and `FactLocatedRecursive` in `Simulation.Concrete.Heap.Counted`
  and `Simulation.Concrete.Data.RefCount`, `ScalarLocatedRecursive` and `DataLocatedRecursive` in
  `Simulation.Concrete.Data.ScalarRecursive`, `WritableLocatedRecursiveWith` in
  `Simulation.Concrete.Data.ScalarSet`, `ClosureLocatedRecursive` in
  `Simulation.Concrete.Closure.LetRecursive`) are abbreviations of it at their entry premises and
  result relations; `LocatedRecursiveWith.append_entryPremises` drops further entry premises, and
  `withEntryPremises_iff` reads the entry premises as one conjunction.

`LocatedRecursiveWith.introWith` (at every list of entry premises, `LocatedRecursiveWith.intro` at
none) and `LocatedRecursiveWith.elimWith` (likewise, `LocatedRecursiveWith.elim` at none) relate it
to the form whose premises are the propositions `RootFrame.Premises`, `RootFrame.Preserves` and
`InvariantHolds`, which are `True` at `none`. The frame facts `RootFrame.Preserves.existing` and
`RootFrame.Preserves.assignLocation` hold at every frame, so a step of the recursion is proved once,
for every frame, invariant and result relation.
`RootFrame.resultRelation` is the result relation of a leaf at a frame, and
`RootFrame.ReturnReady` and `LetPreservesWith` are the premises
of a `return` and of a `let` at a frame and an invariant.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/-- A world extending `earlier` avoids every set of blocks that `earlier` avoids and that lies
below its target frontier: an address of `earlier` keeps its block, and every address allocated
since has a block at or beyond that frontier (`BlockEmbedding.Extends.fresh`). -/
theorem BlockAllocation.Extends.avoids
    {reserved : Block → Prop} {earlier later : BlockAllocation}
    (extension : earlier.Extends later)
    (avoids : earlier.embedding.Avoids reserved)
    (below : ∀ block, reserved block → block.toNat < earlier.targetNext.toNat) :
    later.embedding.Avoids reserved := by
  intro address lower isReserved
  by_cases earlierBelow : address < earlier.sourceNext
  · have avoided := avoids address earlierBelow
    rw [← extension.toBlock_eq earlierBelow] at avoided
    exact avoided isReserved
  · have fresh := extension.fresh (Nat.le_of_not_lt earlierBelow) lower
    exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt fresh (below _ isReserved))

/-- `FramedResultRelation reserved rootMemory returnType resultRelation` relates a source result
to a Clight state when `resultRelation` does, if the state is a return state, its memory
preserves the `reserved` blocks of `rootMemory`, and if the source result is a return, its value
has the generated type `returnType` (`GeneratedValueType`). -/
def FramedResultRelation
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    (reserved : Block → Prop) (rootMemory : Memory.State) (returnType : Expr)
    (resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop) :
    ExecResult (Runtime.model primitives) →
      ClightSemantics.State (clightModel program runtime) → Prop :=
  fun sourceResult targetState =>
    resultRelation sourceResult targetState ∧
      (∀ value continuation finalMemory,
        targetState = .returning value continuation finalMemory →
          rootMemory.PreservesReservedBlocks reserved finalMemory) ∧
      ∀ (value : Runtime.Value) (state : Runtime.State),
        sourceResult = .returned value state → GeneratedValueType value returnType

/--
`LetPreserves invariant primitives declaration`: every evaluation of the value of `declaration`
over `primitives` from a source state with `invariant`, followed by the write of the destination,
ends in a source state with `invariant`.
-/
def LetPreserves (invariant : Runtime.State → Prop) (primitives : Runtime.Primitives)
    (declaration : LetDecl .impure) : Prop :=
  ∀ (state evaluatedState : Runtime.State) (value : Runtime.Value), invariant state →
    EvalLet (Runtime.model primitives) state declaration.type declaration.value evaluatedState
      value →
    invariant ((Runtime.model primitives).write evaluatedState declaration.fvarId value)

/-- Every `let` preserves the trivial invariant. -/
theorem letPreserves_true {primitives : Runtime.Primitives} {declaration : LetDecl .impure} :
    LetPreserves (fun _ => True) primitives declaration :=
  fun _ _ _ _ _ => trivial

/-- The root frame of a framed simulation: the `reserved` blocks, the root memory `rootMemory`
whose `reserved` blocks the memories of the simulation preserve, and the generated type
`returnType` of the returned values. -/
structure RootFrame where
  /-- The reserved blocks. -/
  reserved : Block → Prop
  /-- The root memory. -/
  rootMemory : Memory.State
  /-- The generated type of the returned values. -/
  returnType : Expr

/-- `RootFrame.withPremises frame targetLocals rootAllocation body` is `body` at `none`. At
`some ⟨reserved, rootMemory, _⟩` it is `body` under four premises: the `reserved` blocks are valid
in `rootMemory`, `rootAllocation` avoids them, the frontier of `rootMemory` is at most the target
frontier of `rootAllocation`, and no local of `targetLocals` has a `reserved` block. -/
def RootFrame.withPremises {program : CheckedProgram} {runtime : Runtime.Interface}
    (frame : Option RootFrame)
    (targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (rootAllocation : BlockAllocation) (body : Prop) : Prop :=
  match frame with
  | none => body
  | some ⟨reserved, rootMemory, _⟩ =>
    (∀ block, reserved block → rootMemory.validBlock block) →
    rootAllocation.embedding.Avoids reserved →
    rootMemory.nextBlock.toNat ≤ rootAllocation.targetNext.toNat →
    (∀ {identifier block type}, targetLocals identifier = some (block, type) → ¬ reserved block) →
    body

/-- `RootFrame.withPreserves frame targetMemory body` is `body` at `none`, and at
`some ⟨reserved, rootMemory, _⟩` it is `body` when `targetMemory` preserves the `reserved` blocks
of `rootMemory`. -/
def RootFrame.withPreserves (frame : Option RootFrame) (targetMemory : Memory.State)
    (body : Prop) : Prop :=
  match frame with
  | none => body
  | some ⟨reserved, rootMemory, _⟩ =>
    rootMemory.PreservesReservedBlocks reserved targetMemory → body

/-- `withInvariant invariant sourceState body` is `body` at `none`, and at `some invariant` it is
`body` when `invariant sourceState` holds. -/
def withInvariant (invariant : Option (Runtime.State → Prop)) (sourceState : Runtime.State)
    (body : Prop) : Prop :=
  match invariant with
  | none => body
  | some invariant => invariant sourceState → body

/-- `withEntryPremises premises allocation sourceState targetMemory body` is `body` under the
premises `premise allocation sourceState targetMemory` of the members `premise` of `premises`, in
order: `body` at `[]`. -/
def withEntryPremises
    (premises : List (BlockAllocation → Runtime.State → Memory.State → Prop))
    (allocation : BlockAllocation) (sourceState : Runtime.State) (targetMemory : Memory.State)
    (body : Prop) : Prop :=
  match premises with
  | [] => body
  | premise :: premises =>
    premise allocation sourceState targetMemory →
      withEntryPremises premises allocation sourceState targetMemory body

/-- Further entry premises after `premises` weaken `withEntryPremises`: `body` under `premises`
is `body` under `premises ++ more`. -/
theorem withEntryPremises_append
    {premises : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    (more : List (BlockAllocation → Runtime.State → Memory.State → Prop))
    {allocation : BlockAllocation} {sourceState : Runtime.State} {targetMemory : Memory.State}
    {body : Prop}
    (holds : withEntryPremises premises allocation sourceState targetMemory body) :
    withEntryPremises (premises ++ more) allocation sourceState targetMemory body := by
  induction premises with
  | nil =>
    induction more with
    | nil => exact holds
    | cons _ _ more => exact fun _ => more
  | cons _ _ premises => exact fun premise => premises (holds premise)

/-- `withEntryPremises premises allocation sourceState targetMemory body` is `body` under the
conjunction of the premises: `body` when every member of `premises` holds on `allocation`,
`sourceState` and `targetMemory`. -/
theorem withEntryPremises_iff
    {premises : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    {allocation : BlockAllocation} {sourceState : Runtime.State} {targetMemory : Memory.State}
    {body : Prop} :
    withEntryPremises premises allocation sourceState targetMemory body ↔
      ((∀ premise ∈ premises, premise allocation sourceState targetMemory) → body) := by
  induction premises with
  | nil => exact ⟨fun holds _ => holds, fun holds => holds fun _ member => nomatch member⟩
  | cons first rest restIff =>
      exact
        ⟨fun holds held =>
          restIff.mp (holds (held first (List.mem_cons.mpr (.inl rfl))))
            fun premise member => held premise (List.mem_cons.mpr (.inr member)),
         fun holds firstHeld =>
          restIff.mpr fun restHeld =>
            holds fun premise member => by
              rcases List.mem_cons.mp member with rfl | member
              · exact firstHeld
              · exact restHeld premise member⟩

/--
`LocatedRecursiveWith frame invariant … sourceResult resultRelation code clightTail root
entryPremises` holds when, under the root premises of `frame` (`RootFrame.withPremises`), from
every located world-indexed entry of `code` in the generated function `lowered` at
`functionContinuation`, followed by the Clight statements `clightTail` (empty by default), with
lexical entries anchored at `root` (`none` by default), at which the entry premises
`entryPremises` (none by default) hold on the entry world, source state and target memory
(`withEntryPremises`), a source state typed by `directContext` that satisfies `invariant`
(`withInvariant`), a world that `rootAllocation` extends and a memory that preserves the reserved
blocks of `frame` (`RootFrame.withPreserves`), every source execution of `code` with result
`sourceResult` has a recursive generated-body simulation followed by `clightTail`, running under
`executionContinuation`, with the result relation `resultRelation` pinned to `sourceResult`.
-/
def LocatedRecursiveWith
    (frame : Option RootFrame)
    (invariant : Option (Runtime.State → Prop))
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (primitives : Runtime.Primitives)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (directContext : Direct.Context)
    (lowered : ToClight.LoweredFunction)
    (functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime))
    (targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime))
    (rootAllocation : BlockAllocation)
    (sourceJoins : JoinEnv)
    (sourceResult : ExecResult (Runtime.model primitives))
    (resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop)
    (code : Code .impure)
    (clightTail : List Clight.Statement := [])
    (root : Option LexicalRoot := none)
    (entryPremises : List (BlockAllocation → Runtime.State → Memory.State → Prop) := []) :
    Prop :=
  RootFrame.withPremises frame targetLocals rootAllocation <|
  ∀ {loweringState : ToClight.State}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceState : Runtime.State},
    LocatedEntryRelation program runtime projectionIds
        directContext lowered.function lowered.stringTable
        functionContinuation loweringState targetLocals targetTemps allocation
        targetMemory sourceJoins sourceState code clightTail root →
    withEntryPremises entryPremises allocation sourceState targetMemory
      (SourceStateTyped directContext sourceState →
        withInvariant invariant sourceState
          (rootAllocation.Extends allocation →
            RootFrame.withPreserves frame targetMemory
              (Exec (Runtime.model primitives) sourceJoins sourceState code sourceResult →
                Nonempty
                  (RecursiveSimulation.RecursiveBasicBlockSimulation
                    (PinnedResultRelation resultRelation sourceResult)
                    directContext LP64ClightContext.context loweringState
                    (Clight1FunctionEntry program runtime) lowered.function
                    executionContinuation targetLocals targetTemps targetMemory
                    sourceJoins sourceState code sourceResult clightTail))))

/-- The root premises of `frame`: `True` at `none`, and at `some ⟨reserved, rootMemory, _⟩` the
four premises of `RootFrame.withPremises`. -/
def RootFrame.Premises {program : CheckedProgram} {runtime : Runtime.Interface}
    (frame : Option RootFrame)
    (targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (rootAllocation : BlockAllocation) : Prop :=
  match frame with
  | none => True
  | some ⟨reserved, rootMemory, _⟩ =>
    (∀ block, reserved block → rootMemory.validBlock block) ∧
    rootAllocation.embedding.Avoids reserved ∧
    rootMemory.nextBlock.toNat ≤ rootAllocation.targetNext.toNat ∧
    ∀ {identifier block type}, targetLocals identifier = some (block, type) → ¬ reserved block

/-- `RootFrame.Preserves frame memory`: `True` at `none`, and at `some ⟨reserved, rootMemory, _⟩`
`memory` preserves the `reserved` blocks of `rootMemory`. -/
def RootFrame.Preserves (frame : Option RootFrame) (memory : Memory.State) : Prop :=
  match frame with
  | none => True
  | some ⟨reserved, rootMemory, _⟩ => rootMemory.PreservesReservedBlocks reserved memory

/-- `InvariantHolds invariant state`: `True` at `none`, and `invariant state` at
`some invariant`. -/
def InvariantHolds (invariant : Option (Runtime.State → Prop)) (state : Runtime.State) : Prop :=
  match invariant with
  | none => True
  | some invariant => invariant state

/-- `LetPreservesWith invariant primitives declaration`: `True` at `none`, and
`LetPreserves invariant primitives declaration` at `some invariant`. -/
def LetPreservesWith (invariant : Option (Runtime.State → Prop))
    (primitives : Runtime.Primitives) (declaration : LetDecl .impure) : Prop :=
  match invariant with
  | none => True
  | some invariant => LetPreserves invariant primitives declaration

/-- `RootFrame.ReturnReady frame directContext fvarId`: `True` at `none`, and at
`some ⟨_, _, returnType⟩` the local `fvarId` has the representation of `returnType`
(`ReturnTypeReadiness.ReturnReady`). -/
def RootFrame.ReturnReady (frame : Option RootFrame) (directContext : Direct.Context)
    (fvarId : FVarId) : Prop :=
  match frame with
  | none => True
  | some ⟨_, _, returnType⟩ => ReturnTypeReadiness.ReturnReady directContext returnType fvarId

/-- The result relation of `frame` over `resultRelation`: `resultRelation` at `none`, and
`FramedResultRelation reserved rootMemory returnType resultRelation` at
`some ⟨reserved, rootMemory, returnType⟩`. -/
def RootFrame.resultRelation
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    (frame : Option RootFrame)
    (resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop) :
    ExecResult (Runtime.model primitives) →
      ClightSemantics.State (clightModel program runtime) → Prop :=
  match frame with
  | none => resultRelation
  | some ⟨reserved, rootMemory, returnType⟩ =>
    FramedResultRelation reserved rootMemory returnType resultRelation

/-- A memory that preserves the reserved blocks of `frame` keeps doing so across a later memory
that preserves its existing blocks, under the root premises of `frame`. -/
theorem RootFrame.Preserves.existing
    {program : CheckedProgram} {runtime : Runtime.Interface} {frame : Option RootFrame}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {memory later : Memory.State}
    (premises : RootFrame.Premises frame targetLocals rootAllocation)
    (preserved : RootFrame.Preserves frame memory)
    (existing : memory.PreservesExistingBlocks later) :
    RootFrame.Preserves frame later := by
  rcases frame with _ | ⟨reserved, rootMemory, returnType⟩
  · trivial
  · exact Memory.State.PreservesReservedBlocks.trans preserved
      (existing.preservesReservedBlocks fun block member =>
        Memory.State.PreservesReservedBlocks.validBlock preserved (premises.1 block member))

/-- A memory that preserves the reserved blocks of `frame` keeps doing so across an assignment to
the block of a local of `targetLocals`, under the root premises of `frame`. -/
theorem RootFrame.Preserves.assignLocation
    {program : CheckedProgram} {runtime : Runtime.Interface} {frame : Option RootFrame}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {composites} {memory assignedMemory : Memory.State}
    {identifier} {localType assignedType} {assignedBlock : Block}
    {offset} {bitfield} {value}
    (premises : RootFrame.Premises frame targetLocals rootAllocation)
    (preserved : RootFrame.Preserves frame memory)
    (lookup : targetLocals identifier = some (assignedBlock, localType))
    (assignment :
      Memory.assignLocation composites assignedType memory assignedBlock offset bitfield value =
        some assignedMemory) :
    RootFrame.Preserves frame assignedMemory := by
  rcases frame with _ | ⟨reserved, rootMemory, returnType⟩
  · trivial
  · exact Memory.State.PreservesReservedBlocks.assignLocation preserved (premises.2.2.2 lookup)
      assignment

/-- A `let` that preserves `invariant` (`LetPreservesWith`) carries `InvariantHolds invariant`
from a source state to the state after the evaluation of its value and the write of its
destination. -/
theorem LetPreservesWith.holds {invariant : Option (Runtime.State → Prop)}
    {primitives : Runtime.Primitives} {declaration : LetDecl .impure}
    {state evaluatedState : Runtime.State} {value : Runtime.Value}
    (preserves : LetPreservesWith invariant primitives declaration)
    (holds : InvariantHolds invariant state)
    (step :
      EvalLet (Runtime.model primitives) state declaration.type declaration.value evaluatedState
        value) :
    InvariantHolds invariant
      ((Runtime.model primitives).write evaluatedState declaration.fvarId value) := by
  rcases invariant with _ | invariant
  · trivial
  · exact preserves _ _ _ holds step

namespace LocatedRecursiveWith

variable
    {frame : Option RootFrame}
    {invariant : Option (Runtime.State → Prop)}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {code : Code .impure}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}

/-- `LocatedRecursiveWith` at the entry premises `entryPremises` holds when, from the root premises
of the frame (`RootFrame.Premises`), every located entry at which every member of `entryPremises`
holds on the entry world, source state and target memory, with a typed source state satisfying the
invariant (`InvariantHolds`), a world that the root allocation extends and a memory preserving the
frame (`RootFrame.Preserves`), has the recursive simulation of every source execution. -/
theorem introWith
    {entryPremises : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    (recursive :
      ∀ {loweringState : ToClight.State}
        {targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
        {allocation : BlockAllocation} {targetMemory : Memory.State}
        {sourceState : Runtime.State},
        RootFrame.Premises frame targetLocals rootAllocation →
        LocatedEntryRelation program runtime projectionIds directContext lowered.function
            lowered.stringTable functionContinuation loweringState targetLocals targetTemps
            allocation targetMemory sourceJoins sourceState code clightTail root →
        (∀ premise ∈ entryPremises, premise allocation sourceState targetMemory) →
        SourceStateTyped directContext sourceState →
        InvariantHolds invariant sourceState →
        rootAllocation.Extends allocation →
        RootFrame.Preserves frame targetMemory →
        Exec (Runtime.model primitives) sourceJoins sourceState code sourceResult →
        Nonempty
          (RecursiveSimulation.RecursiveBasicBlockSimulation
            (PinnedResultRelation resultRelation sourceResult)
            directContext LP64ClightContext.context loweringState
            (Clight1FunctionEntry program runtime) lowered.function
            executionContinuation targetLocals targetTemps targetMemory
            sourceJoins sourceState code sourceResult clightTail)) :
    LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult resultRelation code clightTail root entryPremises := by
  rcases frame with _ | ⟨reserved, rootMemory, returnType⟩ <;>
    rcases invariant with _ | invariant
  · exact fun located => withEntryPremises_iff.mpr fun held typed extension execution =>
      recursive trivial located held typed trivial extension trivial execution
  · exact fun located => withEntryPremises_iff.mpr fun held typed holds extension execution =>
      recursive trivial located held typed holds extension trivial execution
  · intro valid avoids below unreserved _ _ _ _ _ located
    exact withEntryPremises_iff.mpr fun held typed extension preserved execution =>
      recursive ⟨valid, avoids, below, unreserved⟩ located held typed trivial extension preserved
        execution
  · intro valid avoids below unreserved _ _ _ _ _ located
    exact withEntryPremises_iff.mpr fun held typed holds extension preserved execution =>
      recursive ⟨valid, avoids, below, unreserved⟩ located held typed holds extension preserved
        execution

/-- `LocatedRecursiveWith` holds when, from the root premises of the frame (`RootFrame.Premises`),
every located entry with a typed source state satisfying the invariant (`InvariantHolds`), a
world that the root allocation extends and a memory preserving the frame (`RootFrame.Preserves`)
has the recursive simulation of every source execution: `introWith` at no entry premise. -/
theorem intro
    (recursive :
      ∀ {loweringState : ToClight.State}
        {targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
        {allocation : BlockAllocation} {targetMemory : Memory.State}
        {sourceState : Runtime.State},
        RootFrame.Premises frame targetLocals rootAllocation →
        LocatedEntryRelation program runtime projectionIds directContext lowered.function
            lowered.stringTable functionContinuation loweringState targetLocals targetTemps
            allocation targetMemory sourceJoins sourceState code clightTail root →
        SourceStateTyped directContext sourceState →
        InvariantHolds invariant sourceState →
        rootAllocation.Extends allocation →
        RootFrame.Preserves frame targetMemory →
        Exec (Runtime.model primitives) sourceJoins sourceState code sourceResult →
        Nonempty
          (RecursiveSimulation.RecursiveBasicBlockSimulation
            (PinnedResultRelation resultRelation sourceResult)
            directContext LP64ClightContext.context loweringState
            (Clight1FunctionEntry program runtime) lowered.function
            executionContinuation targetLocals targetTemps targetMemory
            sourceJoins sourceState code sourceResult clightTail)) :
    LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult resultRelation code clightTail root :=
  introWith fun premises located _ => recursive premises located

/-- `LocatedRecursiveWith` gives, under the root premises of the frame (`RootFrame.Premises`),
the recursive simulation of every source execution from a located entry with a typed source state
satisfying the invariant (`InvariantHolds`), a world that the root allocation extends and a memory
preserving the frame (`RootFrame.Preserves`). -/
theorem elim
    (recursive :
      LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
        sourceResult resultRelation code clightTail root)
    (premises : RootFrame.Premises frame targetLocals rootAllocation)
    {loweringState : ToClight.State}
    {targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation} {targetMemory : Memory.State} {sourceState : Runtime.State}
    (located :
      LocatedEntryRelation program runtime projectionIds directContext lowered.function
        lowered.stringTable functionContinuation loweringState targetLocals targetTemps
        allocation targetMemory sourceJoins sourceState code clightTail root)
    (typed : SourceStateTyped directContext sourceState)
    (holds : InvariantHolds invariant sourceState)
    (extension : rootAllocation.Extends allocation)
    (preserved : RootFrame.Preserves frame targetMemory)
    (execution : Exec (Runtime.model primitives) sourceJoins sourceState code sourceResult) :
    Nonempty
      (RecursiveSimulation.RecursiveBasicBlockSimulation
        (PinnedResultRelation resultRelation sourceResult)
        directContext LP64ClightContext.context loweringState
        (Clight1FunctionEntry program runtime) lowered.function
        executionContinuation targetLocals targetTemps targetMemory
        sourceJoins sourceState code sourceResult clightTail) := by
  rcases frame with _ | ⟨reserved, rootMemory, returnType⟩ <;>
    rcases invariant with _ | invariant
  · exact recursive located typed extension execution
  · exact recursive located typed holds extension execution
  · exact recursive premises.1 premises.2.1 premises.2.2.1 premises.2.2.2 located typed extension
      preserved execution
  · exact recursive premises.1 premises.2.1 premises.2.2.1 premises.2.2.2 located typed holds
      extension preserved execution

/-- `LocatedRecursiveWith` at the entry premises `entryPremises` gives, under the root premises of
the frame (`RootFrame.Premises`), the recursive simulation of every source execution from a
located entry at which every member of `entryPremises` holds on the entry world, source state and
target memory, with a typed source state satisfying the invariant (`InvariantHolds`), a world that
the root allocation extends and a memory preserving the frame (`RootFrame.Preserves`). It is
`elim` at entry premises. -/
theorem elimWith
    {entryPremises : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    (recursive :
      LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
        sourceResult resultRelation code clightTail root entryPremises)
    (premises : RootFrame.Premises frame targetLocals rootAllocation)
    {loweringState : ToClight.State}
    {targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation} {targetMemory : Memory.State} {sourceState : Runtime.State}
    (located :
      LocatedEntryRelation program runtime projectionIds directContext lowered.function
        lowered.stringTable functionContinuation loweringState targetLocals targetTemps
        allocation targetMemory sourceJoins sourceState code clightTail root)
    (held : ∀ premise ∈ entryPremises, premise allocation sourceState targetMemory)
    (typed : SourceStateTyped directContext sourceState)
    (holds : InvariantHolds invariant sourceState)
    (extension : rootAllocation.Extends allocation)
    (preserved : RootFrame.Preserves frame targetMemory)
    (execution : Exec (Runtime.model primitives) sourceJoins sourceState code sourceResult) :
    Nonempty
      (RecursiveSimulation.RecursiveBasicBlockSimulation
        (PinnedResultRelation resultRelation sourceResult)
        directContext LP64ClightContext.context loweringState
        (Clight1FunctionEntry program runtime) lowered.function
        executionContinuation targetLocals targetTemps targetMemory
        sourceJoins sourceState code sourceResult clightTail) := by
  rcases frame with _ | ⟨reserved, rootMemory, returnType⟩ <;>
    rcases invariant with _ | invariant
  · exact withEntryPremises_iff.mp (recursive located) held typed extension execution
  · exact withEntryPremises_iff.mp (recursive located) held typed holds extension execution
  · exact
      withEntryPremises_iff.mp
        (recursive premises.1 premises.2.1 premises.2.2.1 premises.2.2.2 located) held typed
        extension preserved execution
  · exact
      withEntryPremises_iff.mp
        (recursive premises.1 premises.2.1 premises.2.2.1 premises.2.2.2 located) held typed
        holds extension preserved execution

/-- Further entry premises after `entryPremises` weaken `LocatedRecursiveWith`: a simulation
under the entry premises `entryPremises` is one under `entryPremises ++ more`. -/
theorem append_entryPremises
    {entryPremises : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    (more : List (BlockAllocation → Runtime.State → Memory.State → Prop))
    (recursive :
      LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
        sourceResult resultRelation code clightTail root entryPremises) :
    LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult resultRelation code clightTail root (entryPremises ++ more) := by
  rcases frame with _ | ⟨reserved, rootMemory, returnType⟩
  · exact fun located => withEntryPremises_append more (recursive located)
  · intro valid avoids below unreserved _ _ _ _ _ located
    exact withEntryPremises_append more (recursive valid avoids below unreserved located)

end LocatedRecursiveWith

end CertiLean.CompCert.V318.Concrete.Runtime
