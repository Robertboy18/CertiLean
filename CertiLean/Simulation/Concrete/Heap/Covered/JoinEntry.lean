/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Heap.Counted.JoinBodies
public import CertiLean.Simulation.Concrete.Heap.Covered.Run

/-!
# The covered fact at the entry of a join point

A jump `jmp j ids` binds the parameters of the join point `j` to the values of the variable
arguments `ids` in the current state. `CoveredFact.bindParams_jump` carries the covered fact
(`CoveredFact`) across that binding, for every frame, every list of owned locals and every pair of
states: the owned arguments of the jump become the owned parameters of `j`, the owned locals
`outer` that the jump keeps stay owned, and the owned locals `dropped` are left out (their
references are leaked, not released: `Source.Ownership.Invariant.Entry.sublist`). Binding keeps
the heap and the next address, so the heap scope (`ChildrenPresent` and `State.CascadeHeap`) is
kept.

This is the entry premise of the counted jump (`JumpStructuralEnvironment.countedJumpRecursive`,
`CountedJoinBodies.jump`) at the covered fact, with a body fact per join point that names the
owned parameters of the join point and the owned locals it keeps, and the room of its counts:

* `CountedLocatedRecursiveWith.iff_fits`: a counted simulation at a headroom `h` and a fact is one
  at headroom 0 and the fact together with `CountsFit h`, so bodies that need different room can
  share the headroom 0 of the join bodies; `LocatedRecursiveWith.counted_iff_fits` is the same at a
  further entry premise.
* `CountedJoinBodies.coveredJump`: the counted jump at the covered fact and a headroom `room`,
  under join bodies simulated at headroom 0 and the body fact
  `fun declaration => CoveredFact frame (ownedAt declaration.fvarId) ∧
  CountsFit (roomAt declaration.fvarId)`, when the room `roomAt j` of the join point is at most
  `room`.

They hold for every program, frame, map of owned locals, map of rooms and lexical root.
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

/-- Binding parameters keeps the value of every local whose name no parameter has, so the values
of a list of such locals are the same after the binding. -/
theorem filterMap_read_of_bindParams_fresh {primitives : Runtime.Primitives}
    {params : List (Param .impure)} {values : List CertiLean.Runtime.Value}
    {state boundState : CertiLean.Runtime.State}
    (bound :
      CertiLean.bindParams (Runtime.model primitives) params values state = some boundState) :
    ∀ {others : List FVarId},
      (∀ other ∈ others, ∀ param ∈ params, param.fvarId.name ≠ other.name) →
        others.filterMap boundState.read = others.filterMap state.read
  | [], _ => rfl
  | other :: others, fresh => by
      have rest := filterMap_read_of_bindParams_fresh bound (others := others)
        (fun candidate member => fresh candidate (List.mem_cons_of_mem _ member))
      simp only [List.filterMap_cons,
        bindParams_read_of_forall_ne bound (fresh other List.mem_cons_self), rest]

/-- **The covered fact at the entry of a join point, for all programs.** At a jump whose arguments
are the variables `ids`, binding the parameters `params` of the join point, with distinct names,
to the values of `ids` in a state at the covered fact for the owned locals `owned` and the frame
`frame` gives the covered fact for the owned parameters followed by the kept owned locals `outer`,
with the same frame, when `owned` is a permutation of the owned arguments (the arguments at the
owned positions of the parameters' borrow flags), `outer` and the dropped locals `dropped`, and no
parameter has the name of a kept local. The dropped references are leaked, not released. -/
theorem CoveredFact.bindParams_jump {primitives : Runtime.Primitives}
    {frame : List CertiLean.Runtime.Value} {owned outer dropped : List FVarId}
    {params : List (Param .impure)} {ids : List FVarId}
    {state boundState : CertiLean.Runtime.State} {values : List CertiLean.Runtime.Value}
    (holds : CoveredFact frame owned state)
    (reorder :
      owned.Perm
        (CertiLean.Runtime.ownedArguments (params.map (·.borrow)) ids ++ outer ++ dropped))
    (distinct : (params.map (·.fvarId.name)).Nodup)
    (fresh : ∀ other ∈ outer, ∀ param ∈ params, param.fvarId.name ≠ other.name)
    (evaluated :
      EvalArgs (Runtime.model primitives) state (ids.map fun id => (.fvar id : Arg .impure))
        values)
    (bound :
      CertiLean.bindParams (Runtime.model primitives) params values state = some boundState) :
    CoveredFact frame
      (CertiLean.Runtime.ownedArguments (params.map (·.borrow)) (params.map (·.fvarId)) ++
        outer)
      boundState := by
  obtain ⟨heap_eq, next_eq⟩ := CertiLean.Runtime.State.heap_next_of_bindParams bound
  have same : boundState = { state with locals := boundState.locals } := by
    obtain ⟨locals, heap, next⟩ := boundState
    obtain ⟨locals', heap', next'⟩ := state
    obtain rfl : heap = heap' := heap_eq
    obtain rfl : next = next' := next_eq
    rfl
  have reads := filterMap_ownedArguments (read := boundState.read)
    (bindParams_length_eq_of_some bound)
    (fun _ _ member => bindParams_read_of_mem_zip distinct bound member)
  have arguments := ownedArguments_of_evalArgs (flags := params.map (·.borrow)) evaluated
  have entry : Source.Ownership.Invariant.Entry
      ((CertiLean.Runtime.ownedArguments (params.map (·.borrow)) ids ++ outer ++
          dropped).filterMap state.read ++ frame) state state :=
    holds.1.perm reorder
  rw [List.filterMap_append, List.filterMap_append, ← arguments] at entry
  have kept := entry.sublist
    ((List.sublist_append_left
      (CertiLean.Runtime.ownedArguments (params.map (·.borrow)) values ++
        outer.filterMap state.read)
      (dropped.filterMap state.read)).append_right frame)
  refine ⟨?_, Source.Ownership.Invariant.ChildrenPresent.bindParams holds.2.1 bound, ?_⟩
  · show Source.Ownership.Invariant.Entry (_ ++ frame) boundState boundState
    rw [List.filterMap_append, reads, filterMap_read_of_bindParams_fresh bound fresh, same]
    exact ⟨Source.Ownership.Invariant.Rel.refl _, kept.below, kept.covers, kept.live⟩
  · intro address object lookup
    rw [heap_eq] at lookup
    exact holds.2.2 address object lookup

section

variable {program : CheckedProgram} {runtime : Runtime.Interface}
  {primitives : Runtime.Primitives} {projectionIds : ProjectionHeaderClight.Identifiers}
  {directContext : Direct.Context} {lowered : ToClight.LoweredFunction}
  {functionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
  {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
  {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
  {returnType : Expr} {headroom finalHeadroom : Nat}
  {sourceResult : ExecResult (Runtime.model primitives)} {env : JoinEnv}

/-- **A headroom as room in the fact, at a further entry premise, for all programs.** A counted
simulation at `headroom`, `fact` and a further entry premise `extra` is one at headroom 0, the fact
`fact ∧ CountsFit headroom` and `extra`, at every result relation, lexical root and Clight tail:
`CountsReady headroom` is `CountsReady 0` with room for increments by `headroom` for every object
(`CountsReady.of_zero`, `CountsFit.of_countsReady`), and `extra` is passed on as it is. -/
theorem LocatedRecursiveWith.counted_iff_fits
    {executionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
    {sourceJoins : JoinEnv}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {fact : CertiLean.Runtime.State → Prop}
    {extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {code : Code .impure} {root : Option LexicalRoot} {clightTail : List Clight.Statement} :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
        projectionIds directContext lowered functionContinuation executionContinuation targetLocals
        rootAllocation sourceJoins sourceResult resultRelation code clightTail root
        (entryPremises := [CountsReady headroom, fun _ sourceState _ => fact sourceState, extra]) ↔
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
        projectionIds directContext lowered functionContinuation executionContinuation targetLocals
        rootAllocation sourceJoins sourceResult resultRelation code clightTail root
        (entryPremises :=
          [CountsReady 0, fun _ sourceState _ => fact sourceState ∧ CountsFit headroom sourceState,
            extra]) := by
  constructor
  · intro recursive valid avoids below unreserved loweringState targetTemps allocation
      targetMemory sourceState located counts holds holdsExtra
    exact recursive valid avoids below unreserved located (CountsReady.of_zero counts holds.2)
      holds.1 holdsExtra
  · intro recursive valid avoids below unreserved loweringState targetTemps allocation
      targetMemory sourceState located counts holds holdsExtra
    exact recursive valid avoids below unreserved located (counts.mono (Nat.zero_le _))
      ⟨holds, CountsFit.of_countsReady counts⟩ holdsExtra

/-- **A headroom as room in the fact, for all programs.** A counted simulation at `headroom` and
`fact` is one at headroom 0 and the fact `fact ∧ CountsFit headroom`, at every result relation,
lexical root and Clight tail: `LocatedRecursiveWith.counted_iff_fits` at the further entry premise
`True` (`LocatedRecursiveWith.withTrue_iff`). -/
theorem CountedLocatedRecursiveWith.iff_fits
    {executionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
    {sourceJoins : JoinEnv}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {fact : CertiLean.Runtime.State → Prop} {code : Code .impure}
    {root : Option LexicalRoot} {clightTail : List Clight.Statement} :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        sourceJoins sourceResult resultRelation headroom fact code root clightTail ↔
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        sourceJoins sourceResult resultRelation 0
        (fun state => fact state ∧ CountsFit headroom state) code root clightTail := by
  unfold CountedLocatedRecursiveWith
  exact LocatedRecursiveWith.withTrue_iff.symm.trans
    (LocatedRecursiveWith.counted_iff_fits.trans LocatedRecursiveWith.withTrue_iff)

section CoveredJump

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {functionDeclaration : Decl .impure}
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    {root : Option LexicalRoot}
    (structural :
      JumpStructuralEnvironment program runtime projectionIds
        directContext lowered functionContinuation root)
    {executionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
    {fvarId : FVarId} {declaration : FunDecl .impure} {arguments : Array (Arg .impure)}
    (declared : env fvarId = some declaration)
    {frame : List CertiLean.Runtime.Value} {ownedAt : FVarId → List FVarId}
    {roomAt : FVarId → Nat}

include argumentsEnvironment header structural declared

/-- **The counted jump at the covered fact with a further entry premise, for all programs.**
Under join bodies simulated at headroom 0, the covered fact of the owned locals `ownedAt j` of each
join point `j` with room for increments by `roomAt j` and the further entry premise `extra`, a jump
`jmp j ids` with variable arguments has the counted simulation at the entry premises
`CountsReady room`, the covered fact for the owned locals `owned` and `extra`, for every headroom
`room` with `roomAt j ≤ room` (`roomFits`), when `extra` survives the binding (`KeepsJump extra`,
`extraJump`), the owned locals of `j` are its owned parameters followed by the kept owned locals
`outer`, `owned` is a permutation of the owned arguments of the jump, `outer` and the dropped
locals `dropped`, the parameters of `j` have distinct names and no parameter has the name of a
local of `outer`: `CountedJoinBodiesWith.jump` at headroom 0
(`LocatedRecursiveWith.counted_iff_fits`) with `CoveredFact.bindParams_jump` as its entry; binding
keeps the heap, so it keeps the room. -/
theorem CountedJoinBodiesWith.coveredJump
    {extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (bodies :
      CountedJoinBodiesWith program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved
        rootMemory returnType 0 finalHeadroom
        (fun joinDeclaration state =>
          CoveredFact frame (ownedAt joinDeclaration.fvarId) state ∧
            CountsFit (roomAt joinDeclaration.fvarId) state)
        extra sourceResult env root)
    {sourceJoins : JoinEnv} (sourceExtends : JoinEnv.Extends sourceJoins env)
    {owned outer dropped ids : List FVarId}
    (shape : arguments.toList = ids.map fun id => (.fvar id : Arg .impure))
    (joinOwned :
      ownedAt declaration.fvarId =
        CertiLean.Runtime.ownedArguments (declaration.params.toList.map (·.borrow))
            (declaration.params.toList.map (·.fvarId)) ++ outer)
    (reorder :
      owned.Perm
        (CertiLean.Runtime.ownedArguments (declaration.params.toList.map (·.borrow)) ids ++
          outer ++ dropped))
    (distinct : (declaration.params.toList.map (·.fvarId.name)).Nodup)
    (fresh :
      ∀ other ∈ outer, ∀ param ∈ declaration.params.toList, param.fvarId.name ≠ other.name)
    {room : Nat} (roomFits : roomAt declaration.fvarId ≤ room)
    (extraJump : KeepsJump extra) {clightTail : List Clight.Statement} :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
      primitives projectionIds directContext lowered functionContinuation
      executionContinuation targetLocals rootAllocation sourceJoins sourceResult
      (FramedResultRelation reserved rootMemory returnType
        (CountedResultRelation program runtime primitives projectionIds
          executionContinuation.callContinuation targetLocals rootAllocation finalHeadroom))
      (.jmp fvarId arguments) clightTail root
      (entryPremises :=
        [CountsReady room, fun _ sourceState _ => CoveredFact frame owned sourceState, extra]) :=
  LocatedRecursiveWith.counted_iff_fits.mpr <|
    bodies.jump argumentsEnvironment header structural declared sourceExtends
      (fun holds evaluated bound => by
        obtain ⟨heap_eq, _⟩ := CertiLean.Runtime.State.heap_next_of_bindParams bound
        refine ⟨?_, (holds.2.of_heap_eq heap_eq).mono roomFits⟩
        rw [joinOwned]
        rw [shape] at evaluated
        exact CoveredFact.bindParams_jump holds.1 reorder distinct fresh evaluated bound)
      extraJump.up

/-- **The counted jump at the covered fact, for all programs.** Under join bodies simulated at
headroom 0 and the covered fact of the owned locals `ownedAt j` of each join point `j` with room
for increments by `roomAt j`, a jump `jmp j ids` with variable arguments has the counted
simulation at the covered fact for the owned locals `owned` and every headroom `room` with
`roomAt j ≤ room` (`roomFits`), when the owned locals of `j` are its owned parameters followed by
the kept owned locals `outer`, `owned` is a permutation of the owned arguments of the jump,
`outer` and the dropped locals `dropped`, the parameters of `j` have distinct names and no
parameter has the name of a local of `outer`: `CountedJoinBodiesWith.coveredJump` at the further
entry premise `True` (`CountedJoinBodies.withTrue_iff`, `LocatedRecursiveWith.withTrue_iff`). -/
theorem CountedJoinBodies.coveredJump
    (bodies :
      CountedJoinBodies program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved
        rootMemory returnType 0 finalHeadroom
        (fun joinDeclaration state =>
          CoveredFact frame (ownedAt joinDeclaration.fvarId) state ∧
            CountsFit (roomAt joinDeclaration.fvarId) state)
        sourceResult env root)
    {sourceJoins : JoinEnv} (sourceExtends : JoinEnv.Extends sourceJoins env)
    {owned outer dropped ids : List FVarId}
    (shape : arguments.toList = ids.map fun id => (.fvar id : Arg .impure))
    (joinOwned :
      ownedAt declaration.fvarId =
        CertiLean.Runtime.ownedArguments (declaration.params.toList.map (·.borrow))
            (declaration.params.toList.map (·.fvarId)) ++ outer)
    (reorder :
      owned.Perm
        (CertiLean.Runtime.ownedArguments (declaration.params.toList.map (·.borrow)) ids ++
          outer ++ dropped))
    (distinct : (declaration.params.toList.map (·.fvarId.name)).Nodup)
    (fresh :
      ∀ other ∈ outer, ∀ param ∈ declaration.params.toList, param.fvarId.name ≠ other.name)
    {room : Nat} (roomFits : roomAt declaration.fvarId ≤ room)
    {clightTail : List Clight.Statement} :
    CountedReturnRecursive program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      returnType sourceJoins sourceResult room finalHeadroom (CoveredFact frame owned)
      (.jmp fvarId arguments) root clightTail := by
  unfold CountedReturnRecursive CountedLocatedRecursiveWith
  exact LocatedRecursiveWith.withTrue_iff.mp
    ((CountedJoinBodies.withTrue_iff.mp bodies).coveredJump argumentsEnvironment header structural
      declared sourceExtends shape joinOwned reorder distinct fresh roomFits
      fun _ _ _ _ held => held)

end CoveredJump

end

end CertiLean.CompCert.V318.Concrete.Runtime
