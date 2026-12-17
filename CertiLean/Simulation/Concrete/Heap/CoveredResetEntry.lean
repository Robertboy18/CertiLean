/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Heap.CoveredReuse
import CertiLean.Simulation.Concrete.Heap.ResetArmsWith

/-!
# The covered run of a whole `resetjp` block

Lean's reset and reuse expansion of an owned discriminant `x` declares the join point
`jp resetjp t f := body` and continues with the switch `let c := isShared x; cases c` that
`Source.Ownership.resetSwitchOf?` reads: the fast arm releases the fields of `x` and jumps to
`resetjp` with the cell of `x` as the token `t`, the slow arm increments the locals `masked` that
hold the other fields, decrements `x` and jumps with the erased value. This module runs the whole
block, from the switch to the body of `resetjp`.

* `ResetFastFact`: the fact along the fast arm of the reset switch, inside the open reuse cells
  `cells` of enclosing reset blocks: the fast-arm fact `ResetArmCellsFact` with the locals `masked`
  kept, the answer `0` of `isShared x` in `c`, the reads of the locals `masked`, the names of the
  projected locals, and the shape of the object fields.
* `ResetCellsFact.child_ne_cell`: no synchronous child of an object outside the open reuse cells
  is a reference to an open cell.
* `JumpStructuralEnvironment.countedCoveredResetEntryCellsRecursive`: the whole block
  `.jp decl next` has a counted simulation at `ResetCellsFact frame (x :: owned) cells []` together
  with `ResetPositions x released masked indices` and `ObjectLocalsBoxed` for `masked ++ owned`
  and any fact `keep` of the enclosing blocks that survives writes of the block's own locals and
  steps that change only counts and frees (`State.CountErasure`) and keep the objects at the open
  cells, from the headroom `headroom + masked.length`,
  inside every list `cells` of open reuse cells that frame values name, when the body of `resetjp`
  has one at `ResetReuseEntryHeldCells` for the held locals `masked ++ owned` and the cells `cells`
  and `keep` from `headroom`.
* `JumpStructuralEnvironment.countedCoveredResetEntryCellsErasedRecursive`: the same when the body
  has its simulation at that fact together with the read of the erased value by the token after
  the slow arm, which the jump of the slow arm gives; the theorem above is its case through the
  weaker entry fact.
* `JumpStructuralEnvironment.countedCoveredResetEntryCellsErasedExtra`: the same under one further
  entry premise `extra` with the laws of the block's steps (`ScalarHeapReady` has them all); the
  theorem above is its case at `extra := True`.
* `CertiLean.Runtime.Increment.heap_of_ne`: an increment changes no object but the one its
  value names.
* `JumpStructuralEnvironment.countedCoveredResetEntryRecursive`: its case at no open cell, at the
  covered fact `CoveredFact frame (x :: owned)`, when the body of `resetjp` has a simulation at
  `ResetReuseEntry` from `headroom`.
* `JumpStructuralEnvironment.countedCoveredResetReuseJoinRecursive`: the same when the body of
  `resetjp` is constructor and literal `let`s followed by the reuse block, and the body of `reusejp`
  has a counted simulation at `CoveredFact frame (z :: rest)` from `headroom`.

It holds for every program, every join declaration whose continuation `resetSwitchOf?` reads and
whose body is constructor and literal `let`s and a reuse join point followed by a switch that
`reuseSwitchOf?` reads, every frame and list of owned locals, and every split of the owned locals
between the stores of the fast reuse arm and the arguments of the slow reuse allocation; no fact is
left to the caller but the entry fact, the literal premises when a `let` binds a literal, and the
simulation of the body of `reusejp`.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- The values of the arguments `[first, .fvar second]`: two values, the second read by `second`. -/
private theorem evalArgs_second {rt : RuntimeModel} {state : rt.State} {first : Arg .impure}
    {second : FVarId} {values : List rt.Value}
    (evaluated : EvalArgs rt state [first, .fvar second] values) :
    ∃ firstValue secondValue, values = [firstValue, secondValue] ∧
      rt.read state second = some secondValue := by
  cases evaluated with
  | cons _ tail =>
      cases tail with
      | cons last rest =>
          cases rest
          exact ⟨_, _, rfl, EvalArg.fvar_read last⟩

/-- Binding the values of two arguments `[first, second]` to two parameters `token` and `flag`:
`flag` reads the value of `second`, and every local with neither name keeps its value. -/
private theorem bindPair_read {primitives : Runtime.Primitives} {first : Arg .impure}
    {second : FVarId} {arguments : Array (Arg .impure)} {token flag : Param .impure}
    {state boundState : CertiLean.Runtime.State} {values : List CertiLean.Runtime.Value}
    {value : CertiLean.Runtime.Value}
    (shape : arguments.toList = [first, .fvar second])
    (evaluated : EvalArgs (Runtime.model primitives) state arguments.toList values)
    (bound :
      CertiLean.bindParams (Runtime.model primitives) [token, flag] values state =
        some boundState)
    (read : state.read second = some value) :
    boundState.read flag.fvarId = some value ∧
      ∀ id : FVarId, id.name ≠ token.fvarId.name → id.name ≠ flag.fvarId.name →
        boundState.read id = state.read id := by
  rw [shape] at evaluated
  obtain ⟨firstValue, secondValue, rfl, secondRead⟩ :
      ∃ firstValue secondValue : CertiLean.Runtime.Value,
        values = [firstValue, secondValue] ∧ state.read second = some secondValue :=
    evalArgs_second evaluated
  have sameValue : secondValue = value := Option.some.inj (secondRead.symm.trans read)
  subst sameValue
  obtain rfl : (state.write token.fvarId firstValue).write flag.fvarId secondValue =
      boundState := Option.some.inj bound
  refine ⟨?_, fun id tokenNe flagNe => ?_⟩
  · rw [CertiLean.Runtime.State.read_write]
    simp
  · rw [CertiLean.Runtime.State.read_write_of_name_ne _ _ _ _ flagNe,
      CertiLean.Runtime.State.read_write_of_name_ne _ _ _ _ tokenNe]

/-- Binding the values of two arguments `[first, second]` to two parameters `token` and `flag`
keeps every fact `keep` that each write of a local named by no local of `guarded` keeps
(`keepWrite`), when no local of `guarded` has the name of `token` or of `flag`. -/
private theorem bindPair_keep {primitives : Runtime.Primitives} {first : Arg .impure}
    {second : FVarId} {arguments : Array (Arg .impure)} {token flag : Param .impure}
    {state boundState : CertiLean.Runtime.State} {values : List CertiLean.Runtime.Value}
    {keep : CertiLean.Runtime.State → Prop} {guarded : List FVarId}
    (keepWrite : ∀ {state : CertiLean.Runtime.State} {localId : FVarId}
        {value : CertiLean.Runtime.Value}, keep state →
      (∀ other ∈ guarded, other.name ≠ localId.name) → keep (state.write localId value))
    (tokenAway : ∀ other ∈ guarded, other.name ≠ token.fvarId.name)
    (flagAway : ∀ other ∈ guarded, other.name ≠ flag.fvarId.name)
    (shape : arguments.toList = [first, .fvar second])
    (evaluated : EvalArgs (Runtime.model primitives) state arguments.toList values)
    (bound :
      CertiLean.bindParams (Runtime.model primitives) [token, flag] values state =
        some boundState)
    (kept : keep state) : keep boundState := by
  rw [shape] at evaluated
  obtain ⟨firstValue, secondValue, rfl, -⟩ := evalArgs_second evaluated
  obtain rfl : (state.write token.fvarId firstValue).write flag.fvarId secondValue =
      boundState := Option.some.inj bound
  exact keepWrite (keepWrite kept tokenAway) flagAway

/-- `ResetFastFact frame owned masked x cells cell fields j c indices size code state`: the fact
along the fast arm of a reset switch on `x` with the check `c` and the join point `j`, at the reuse
cell `cell` with the object fields `fields`, inside enclosing reset blocks whose reuse cells
`cells` are open: the fast-arm fact with the locals `masked` kept (`arm`),
the answer `0` in `c` (`checkRead`), the reads of the fields at `indices` by the locals `masked`
(`maskedReads`), no projected local of the rest of the arm with the name of `c` (`checkFresh`), no
object field an unboxed scalar (`nonScalar`), and `size` object fields (`length`). -/
structure ResetFastFact (frame : List CertiLean.Runtime.Value) (owned masked : List FVarId)
    (x : FVarId) (cells : List CertiLean.Runtime.Address) (cell : CertiLean.Runtime.Address)
    (fields : List CertiLean.Runtime.Value) (j c : FVarId) (indices : List Nat) (size : Nat)
    (code : Code .impure) (state : CertiLean.Runtime.State) : Prop where
  arm : ResetArmCellsFact frame (masked ++ x :: owned) x cells cell fields j c code state
  checkRead : state.read c = some (.scalar (.uint8 0))
  maskedReads : masked.map state.read = indices.map (fun index => fields[index]?)
  checkFresh : ∃ fuel released, Source.Ownership.releasedFields j x c fuel code = some released ∧
    ∀ pair ∈ released, pair.1.name ≠ c.name
  nonScalar : ∀ value ∈ fields, ∀ scalar, value ≠ .scalar scalar
  length : fields.length = size

/-- With the reuse cells `cells` open and no pending field, no synchronous child of an object
outside the cells is `.heap cell` for an open cell `cell`, for every frame, list of owned locals,
list of cells, cell, address, object, list of children and state: the open cell has no edge from
an object outside the cells (`ResetCellsFact.cellEdges`), and a child counts as an edge. -/
theorem ResetCellsFact.child_ne_cell {frame : List CertiLean.Runtime.Value}
    {owned : List FVarId} {cells : List CertiLean.Runtime.Address}
    {cell address : CertiLean.Runtime.Address} {object : CertiLean.Runtime.HeapObject}
    {children : List CertiLean.Runtime.Value} {state : CertiLean.Runtime.State}
    (holds : ResetCellsFact frame owned cells [] state) (member : cell ∈ cells)
    (outside : address ∉ cells) (lookup : state.heap address = some object)
    (synchronous : object.payload.synchronousChildren? = some children) :
    ∀ value ∈ children, value ≠ .heap cell := by
  intro value found same
  subst same
  have contribution := CertiLean.Runtime.Heap.ownedContribution_le_ownedCountUpToExcept
    state.heap cell (holds.below address object lookup) outside
  have named := CertiLean.Runtime.ownedAddressCount_pos_of_mem found
  simp only [CertiLean.Runtime.Heap.ownedContribution, lookup,
    CertiLean.Runtime.HeapObject.synchronousOwnedCount, synchronous] at contribution
  have edges := holds.cellEdges member
  unfold CertiLean.Runtime.State.heapOwnedCountExcept at edges
  omega

/-- One increment changes no object but the one its value names, for every value, count, check
and persistence flag, pair of states and address. -/
theorem _root_.CertiLean.Runtime.Increment.heap_of_ne {value : CertiLean.Runtime.Value}
    {count : Nat} {check persistent : Bool} {state later : CertiLean.Runtime.State}
    {address : CertiLean.Runtime.Address}
    (step : CertiLean.Runtime.Increment value count check persistent state later)
    (other : value ≠ .heap address) : later.heap address = state.heap address := by
  cases step with
  | persistent | taggedChecked => rfl
  | heap =>
    exact CertiLean.Runtime.Heap.insert_other _ _ _ _ fun same => other (by rw [same])

namespace JumpStructuralEnvironment

open CertiLean.EmitC.GeneratedMain in
open CertiLean.EmitC.RuntimeRefinement in
open CertiLean.EmitC.SemanticBridge in
open CertiLean.CompCert.V318.Concrete.Laws in
/--
`countedCoveredResetEntryCellsErasedRecursive` under one further entry premise `extra` that a
`let` run as a call, a jump, an increment by `1` and a reference decrement with its release keep
(`KeepsLetAssign`, `KeepsJump`, `KeepsIncrementZero`, `KeepsDecrement`, `KeepsRelease`,
`KeepsPreserveTarget`; `ScalarHeapReady` meets them all): the covered reset block inside open reuse
cells has a simulation under `CountsReady (headroom + masked.length)`, its entry fact and `extra`
when the body has one under `CountsReady headroom`, its entry fact and `extra`. The steps are those
of `countedCoveredResetEntryCellsErasedRecursive` under the third premise: the `jp` step
(`LocatedRecursiveWith.joinPoint`), the switch (`countedResetSwitchRecursiveWith`), the fast arm
(`countedReleasedFieldsRecursiveWith`), the slow arm (`countedResetSlowArmCellsExtra`) and the two
jumps (`countedJumpRecursiveWith`). The other premises are those of
`countedCoveredResetEntryCellsErasedRecursive`.
-/
theorem countedCoveredResetEntryCellsErasedExtra
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {ids : DataRuntimeHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {headroom : Nat}
    {extra : BlockAllocation → Runtime.State → Memory.State → Prop}
    (projection_eq :
      ids.release.projection = Program.GeneratedMainInlineHeader.identifiers.projection)
    (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq : program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (exclusive :
      DataRuntimeHeaderClight.ExclusiveBoundaryCertificate LP64ClightContext.context
        runtimeHeader (DataRuntimeHeaderClight.exclusiveIdentifiers ids))
    (objectLayout :
      program.composites ids.release.projection.objectComposite =
        some ids.release.projection.objectLayout)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (incrementHeader :
      OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (decrementHeader :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    {root : Option LexicalRoot}
    (structural :
      JumpStructuralEnvironment program runtime ids.release.projection
        directContext lowered functionContinuation root)
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {fuel : Nat} {decl : FunDecl .impure} {next : Code .impure}
    {sw : Source.Ownership.ResetSwitch} {clightTail : List Clight.Statement}
    {token flag : Param .impure}
    {frame : List CertiLean.Runtime.Value} {owned : List FVarId} {indices : List Nat}
    {cells : List CertiLean.Runtime.Address}
    (switch : Source.Ownership.resetSwitchOf? fuel decl next = some sw)
    (params : decl.params.toList = [token, flag])
    (typed : Source.Ownership.resetArmsTyped next = true)
    (declarationType :
      ∀ {declaration : LetDecl .impure} {rest : Code .impure},
        next = .let declaration rest → declaration.type = ImpureType.uint8)
    (discriminantType : directContext.localType sw.check = some ImpureType.uint8)
    (releasedFresh : ∀ pair ∈ sw.released, sw.origin.name ≠ pair.1.name ∧
      ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ pair.1.name)
    (checkReleased : ∀ pair ∈ sw.released, pair.1.name ≠ sw.check.name)
    (checkFresh : ∀ other ∈ sw.masked ++ owned, other.name ≠ sw.check.name)
    (tokenFresh : ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ token.fvarId.name)
    (flagFresh : ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ flag.fvarId.name)
    (distinct : token.fvarId.name ≠ flag.fvarId.name)
    (named : ∀ cell ∈ cells, CertiLean.Runtime.Value.heap cell ∈ frame)
    {keep : CertiLean.Runtime.State → Prop} {guarded : List FVarId}
    (guardedFresh : ∀ other ∈ guarded, other.name ≠ sw.check.name ∧
      other.name ≠ token.fvarId.name ∧ other.name ≠ flag.fvarId.name ∧
      ∀ pair ∈ sw.released, other.name ≠ pair.1.name)
    (keepWrite : ∀ {state : CertiLean.Runtime.State} {localId : FVarId}
        {value : CertiLean.Runtime.Value}, keep state →
      (∀ other ∈ guarded, other.name ≠ localId.name) → keep (state.write localId value))
    (keepErasure : ∀ {state later : CertiLean.Runtime.State}, keep state →
      later.CountErasure state →
      (∀ cell ∈ cells, later.heap cell = state.heap cell) → keep later)
    (extraLetAssign : KeepsLetAssign extra) (extraJump : KeepsJump extra)
    (extraIncrement : KeepsIncrementZero extra) (extraDecrement : KeepsDecrement extra)
    (extraRelease : KeepsRelease extra) (extraPreserve : KeepsPreserveTarget extra)
    (bodyRecursive :
      ∀ {bodyContinuation :
          ClightSemantics.Continuation (clightModel program runtime)},
        bodyContinuation.callContinuation = executionContinuation.callContinuation →
          ∀ {surfaceBody : Surface.Statement}
            {bodyInitialState bodyFinalState : ToClight.State}
            {clightBodies : List Clight.Statement}
            (bodyLowering :
              SingletonEmittedCodeLowering directContext
                LP64ClightContext.context decl.value surfaceBody
                bodyInitialState bodyFinalState clightBodies),
            LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
              primitives ids.release.projection directContext lowered functionContinuation
              bodyContinuation targetLocals rootAllocation (sourceJoins.insert decl)
              sourceResult resultRelation decl.value bodyLowering.lowering.clightJoins root
              (entryPremises :=
                [CountsReady headroom,
                  fun _ sourceState _ => ResetReuseEntryHeldCells directContext frame
                    (sw.masked ++ owned) sw.masked indices sw.size token.fvarId flag.fvarId cells
                    sourceState ∧ keep sourceState ∧
                    (sourceState.read flag.fvarId = some (.scalar (.uint8 1)) →
                      sourceState.read token.fvarId = some CertiLean.Runtime.Value.erased),
                  extra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      ids.release.projection directContext lowered functionContinuation executionContinuation
      targetLocals rootAllocation sourceJoins sourceResult resultRelation (.jp decl next)
      clightTail root
      (entryPremises :=
        [CountsReady (headroom + sw.masked.length),
          fun _ source _ => (ResetCellsFact frame (sw.origin :: owned) cells [] source ∧
            (∀ cell, source.read sw.origin = some (.heap cell) →
              ResetPositions sw.origin sw.released sw.masked indices source) ∧
            ObjectLocalsBoxed directContext (sw.masked ++ owned) source) ∧ keep source,
          extra]) := by
  obtain ⟨_, _, _, _, _, _, _, names, _⟩ := Source.Ownership.resetSwitchOf?_shape switch
  -- Every jump of an arm selects `decl` in the extended join environment.
  have selected :
      ∀ {declaration : FunDecl .impure},
        sourceJoins.insert decl decl.fvarId = some declaration → declaration = decl := by
    intro declaration lookup
    have found : sourceJoins.insert decl decl.fvarId = some decl := by simp [JoinEnv.insert]
    exact Option.some.inj (lookup.symm.trans found)
  have slowMember :
      ∀ {other : FVarId}, other ∈ sw.masked ++ owned → other ∈ sw.masked ++ sw.origin :: owned := by
    intro other member
    rcases List.mem_append.mp member with masked | rest
    · exact List.mem_append_left _ masked
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ rest)
  -- A jump into `decl` whose binding gives `ResetReuseEntry` runs the body.
  have jumpAt :
      ∀ {jumpFact : CertiLean.Runtime.State → Prop} {args : Array (Arg .impure)},
        (∀ {state boundState : CertiLean.Runtime.State}
            {values : List CertiLean.Runtime.Value},
          jumpFact state →
          EvalArgs (Runtime.model primitives) state args.toList values →
          CertiLean.bindParams (Runtime.model primitives) [token, flag] values state =
            some boundState →
          ResetReuseEntryHeldCells directContext frame (sw.masked ++ owned) sw.masked indices
            sw.size token.fvarId flag.fvarId cells boundState ∧ keep boundState ∧
            (boundState.read flag.fvarId = some (.scalar (.uint8 1)) →
              boundState.read token.fvarId = some CertiLean.Runtime.Value.erased)) →
        LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
          primitives ids.release.projection directContext lowered functionContinuation
          (ClightSemantics.Continuation.afterSourceSeq clightTail executionContinuation)
          targetLocals rootAllocation (sourceJoins.insert decl) sourceResult resultRelation
          (.jmp decl.fvarId args) [] root
          (entryPremises := [CountsReady headroom, fun _ state _ => jumpFact state, extra]) := by
    intro jumpFact args bound
    exact structural.countedJumpRecursiveWith argumentsEnvironment header
      (fun lookup => by
        rw [selected lookup, params]
        exact fun holds evaluated bindings => bound holds evaluated bindings)
      extraJump
      (fun lookup => by
        rw [selected lookup]
        exact fun callContinuation_eq => bodyRecursive (callContinuation_eq.trans
          (ClightSemantics.Continuation.callContinuation_afterSourceSeq clightTail
            executionContinuation)))
  refine LocatedRecursiveWith.joinPoint ?_
  refine LocatedEntryRelation.countedResetSwitchRecursiveWith
    (keptFact := fun source => (ResetCellsFact frame (sw.origin :: owned) cells [] source ∧
      ResetPositions sw.origin sw.released sw.masked indices source ∧
      ObjectLocalsBoxed directContext (sw.masked ++ owned) source) ∧ keep source)
    switch checkedProgramInput exclusive objectLayout namesNodup functionNames compatibility
    declarationType discriminantType (fun holds => ?_) (fun holds read shared => ?_) extraLetAssign
    (fun {code} alternative parsed => ?_) (fun parsed => ?_)
  · -- The object of `x` is the constructor of the field positions.
    intro address object read lookup
    obtain ⟨cell, cellObject, fields, usizeFields, scalarBytes, cellRead, cellLookup, payload, -,
      -⟩ := holds.1.2.1 _ read
    have same : address = cell :=
      CertiLean.Runtime.Value.heap.inj (Option.some.inj (read.symm.trans cellRead))
    subst same
    obtain rfl := Option.some.inj (lookup.symm.trans cellLookup)
    exact ⟨fields, usizeFields, scalarBytes, payload⟩
  · -- The observation writes `c`, whose name `x`, no owned local and no local of `masked` has.
    have originFresh : sw.origin.name ≠ sw.check.name := fun same =>
      names (congrArg FVarId.mk same)
    have maskedFresh : ∀ other ∈ sw.masked, other.name ≠ sw.check.name := fun other member =>
      checkFresh other (List.mem_append_left _ member)
    cases shared
    refine ⟨⟨holds.1.1.write ?_, (holds.1.2.1 _ read).write originFresh maskedFresh,
      holds.1.2.2.write_fresh checkFresh⟩,
      keepWrite holds.2 fun other member => (guardedFresh other member).1⟩
    intro other member
    rcases List.mem_cons.mp member with rfl | member
    · exact originFresh
    · exact checkFresh other (List.mem_append_right _ member)
  · -- The fast arm, at the fast-arm fact of each reuse cell and list of fields.
    rw [projection_eq]
    suffices recursive : ∀ pair : CertiLean.Runtime.Address × List CertiLean.Runtime.Value,
        LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
          Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
          functionContinuation
          (ClightSemantics.Continuation.afterSourceSeq clightTail executionContinuation)
          targetLocals rootAllocation (sourceJoins.insert decl) sourceResult resultRelation code []
          root
          (entryPremises :=
            [CountsReady (headroom + sw.masked.length),
              fun _ state _ => ResetFastFact frame owned sw.masked sw.origin cells pair.1 pair.2
                decl.fvarId sw.check indices sw.size code state ∧ keep state ∧
                (∃ fuel released,
                  Source.Ownership.releasedFields decl.fvarId sw.origin sw.check fuel code =
                    some released ∧ ∀ pair ∈ released, ∀ other ∈ guarded, other.name ≠ pair.1.name),
              extra]) by
      intro valid avoids below unreserved _ _ _ _ source located counts holds held
      obtain ⟨pair, holdsAt⟩ :
          ∃ pair : CertiLean.Runtime.Address × List CertiLean.Runtime.Value,
          ResetFastFact frame owned sw.masked sw.origin cells pair.1 pair.2 decl.fvarId sw.check
            indices sw.size code source ∧ keep source ∧
            (∃ fuel released,
              Source.Ownership.releasedFields decl.fvarId sw.origin sw.check fuel code =
                some released ∧ ∀ pair ∈ released, ∀ other ∈ guarded, other.name ≠ pair.1.name)
      rotate_left
      · exact recursive pair valid avoids below unreserved located counts holdsAt held
      obtain ⟨⟨⟨covered, positions, -⟩, kept⟩, live, checkRead⟩ := holds
      obtain ⟨cell, object, fields, usizeFields, scalarBytes, read, lookup, payload, maskedReads,
        spread⟩ := id positions
      obtain ⟨cell', object', fields', usizeFields', scalarBytes', read', lookup', payload',
        split⟩ := ResetSplit.of_positions positions
      have sameCell : cell = cell' :=
        CertiLean.Runtime.Value.heap.inj (Option.some.inj (read.symm.trans read'))
      cases sameCell
      have sameObject : object = object' := Option.some.inj (lookup.symm.trans lookup')
      cases sameObject
      have samePayload := payload.symm.trans payload'
      injection samePayload with sameFields
      cases sameFields
      have outside : cell ∉ cells := fun inside =>
        covered.away_frame inside (named cell inside) (.heap cell)
          (List.mem_append_right _ (List.mem_filterMap.mpr ⟨sw.origin, List.mem_cons_self, read⟩))
          rfl
      have nonScalar : ∀ value ∈ fields, ∀ scalar, value ≠ .scalar scalar := by
        obtain ⟨children, childrenEq, present⟩ := covered.present cell object outside lookup
        have mine : object.payload.synchronousChildren? = some fields := by
          rw [payload]
          rfl
        have sameChildren : children = fields := Option.some.inj (childrenEq.symm.trans mine)
        subst sameChildren
        intro value member scalar same
        subst same
        exact present _ member
      have length : fields.length = sw.size := by
        have masks := congrArg List.length maskedReads
        have total := spread.length_eq
        simp only [List.length_map, List.length_append, List.length_range] at masks total
        show fields.length = sw.masked.length + sw.released.length
        omega
      exact ⟨(cell, fields), ⟨ResetArmCellsFact.ofCellsFact covered read lookup
        (live read lookup).1 payload parsed (alternative.typed typed) releasedFresh split outside,
        checkRead, maskedReads,
        ⟨fuel, sw.released, parsed, checkReleased⟩, nonScalar, length⟩, kept, fuel, sw.released,
        parsed, fun pair member other inside => (guardedFresh other inside).2.2.2 pair member⟩
    intro pair
    · obtain ⟨cell, fields⟩ := pair
      have fastJump :
          ∀ {args : Array (Arg .impure)}, args.toList = [.fvar sw.origin, .fvar sw.check] →
            LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
              primitives Program.GeneratedMainInlineHeader.identifiers.projection directContext
              lowered functionContinuation
              (ClightSemantics.Continuation.afterSourceSeq clightTail executionContinuation)
              targetLocals rootAllocation (sourceJoins.insert decl) sourceResult resultRelation
              (.jmp decl.fvarId args) [] root
              (entryPremises := [CountsReady (headroom + sw.masked.length),
                fun _ state _ => ResetFastFact frame owned sw.masked sw.origin cells cell fields
                decl.fvarId sw.check indices sw.size (.jmp decl.fvarId args) state ∧ keep state ∧
                (∃ fuel released, Source.Ownership.releasedFields decl.fvarId sw.origin sw.check fuel (.jmp decl.fvarId args) =
                  some released ∧ ∀ pair ∈ released, ∀ other ∈ guarded, other.name ≠ pair.1.name),
                extra]) := by
        intro args shape
        have jump := jumpAt (jumpFact := fun state => ResetFastFact frame owned sw.masked
            sw.origin cells cell fields decl.fvarId sw.check indices sw.size (.jmp decl.fvarId args)
              state ∧ keep state ∧
            (∃ fuel released, Source.Ownership.releasedFields decl.fvarId sw.origin sw.check fuel (.jmp decl.fvarId args) =
              some released ∧ ∀ pair ∈ released, ∀ other ∈ guarded, other.name ≠ pair.1.name)) (args := args)
          fun holds evaluated bound => by
            obtain ⟨holds, keptState, -⟩ := holds
            obtain ⟨cellFact, tokenRead, constructed⟩ :=
              ResetArmCellsFact.bindJump holds.arm tokenFresh flagFresh distinct evaluated bound
            obtain ⟨flagRead, same⟩ := bindPair_read shape evaluated bound holds.checkRead
            refine ⟨Or.inl ⟨cell, fields, flagRead, cellFact, tokenRead, constructed, ?_,
              holds.nonScalar, holds.length⟩, bindPair_keep keepWrite
                (fun other inside => (guardedFresh other inside).2.1)
                (fun other inside => (guardedFresh other inside).2.2.1) shape evaluated bound
                keptState, fun one => absurd (flagRead.symm.trans one) (by decide)⟩
            rw [← holds.maskedReads]
            exact List.map_congr_left fun other member =>
              same other (tokenFresh other (List.mem_append_left _ member))
                (flagFresh other (List.mem_append_left _ member))
        rw [projection_eq] at jump
        intro valid avoids below unreserved _ _ _ _ _ located counts holds held
        exact jump valid avoids below unreserved located
          (counts.mono (Nat.le_add_right headroom sw.masked.length)) holds held
      exact LocatedEntryRelation.countedReleasedFieldsRecursiveWith
        (fact := fun code state => ResetFastFact frame owned sw.masked sw.origin cells cell fields
          decl.fvarId sw.check indices sw.size code state ∧ keep state ∧
          (∃ fuel released, Source.Ownership.releasedFields decl.fvarId sw.origin sw.check fuel code =
            some released ∧ ∀ pair ∈ released, ∀ other ∈ guarded, other.name ≠ pair.1.name))
        (cells := cell :: cells) certificate composites_eq includes decrementRefinement
        checkedProgramInput decrementHeader functionNames compatibility
        (fun _ holds => holds.1.arm.objectType)
        (fun value holds read projection =>
          ResetArmCellsFact.decrementReady value holds.1.arm read projection)
        (fun {declaration _ _ source later _ _} value holds read projection decrement => by
          obtain ⟨holds, keptState, guardFuel, guardList, guardParsed, guardNames⟩ := holds
          obtain ⟨guardFuel', guardRest, guardNext, rfl⟩ :=
            Source.Ownership.releasedFields_pair value guardParsed
          obtain ⟨_, _, -, -, -, -, -, cellFact⟩ := holds.arm.projection value read projection
          obtain ⟨checkFuel, checkList, checkParsed, checkNames⟩ := holds.checkFresh
          obtain ⟨checkFuel', checkRest, checkNext, rfl⟩ :=
            Source.Ownership.releasedFields_pair value checkParsed
          obtain ⟨armFuel, armList, armParsed, armTyped, armRead, armCell, armFresh, armFact⟩ :=
            holds.arm
          obtain ⟨armFuel', armRest, armNext, rfl⟩ :=
            Source.Ownership.releasedFields_pair value armParsed
          have projectedFresh := (armFresh _ List.mem_cons_self).2
          have same : ∀ id : FVarId, id.name ≠ declaration.fvarId.name →
              later.read id = source.read id := fun id ne => by
            rw [decrement.preserves_read, CertiLean.Runtime.State.read_write_of_name_ne _ _ _ _ ne]
          refine ⟨⟨ResetArmCellsFact.referenceDecrement value holds.arm read projection decrement,
            ?_, ?_,
            ⟨checkFuel', checkRest, checkNext, fun pair member =>
              checkNames pair (List.mem_cons_of_mem _ member)⟩, holds.nonScalar, holds.length⟩,
            keepErasure (keepWrite keptState (guardNames _ List.mem_cons_self))
              decrement.countErasure fun _ member =>
                cellFact.heap_cell_of_referenceDecrement decrement (List.mem_cons_of_mem _ member),
            guardFuel', guardRest, guardNext, fun pair member =>
              guardNames pair (List.mem_cons_of_mem _ member)⟩
          · rw [same _ fun equal => checkNames _ List.mem_cons_self equal.symm]
            exact holds.checkRead
          · rw [← holds.maskedReads]
            exact List.map_congr_left fun other member =>
              same other (projectedFresh other (List.mem_append_left _ member)))
        extraLetAssign extraDecrement extraRelease extraPreserve fastJump parsed
  · -- The slow arm, up to its jump, keeps the answer `1`, `ObjectLocalsBoxed`, and that no local
    -- of `masked` reads an open cell.
    have arm := LocatedEntryRelation.countedResetSlowArmCellsExtra (root := root) (frame := frame)
      (owned := owned) (cells := cells) (headroom := headroom)
      (keep := fun state => state.read sw.check = some (.scalar (.uint8 1)) ∧
        ObjectLocalsBoxed directContext (sw.masked ++ owned) state ∧
        (∀ z ∈ sw.masked, ∀ value, state.read z = some value → ∀ cell ∈ cells,
          value ≠ .heap cell) ∧ keep state)
      (executionContinuation :=
        ClightSemantics.Continuation.afterSourceSeq clightTail executionContinuation)
      includes decrementRefinement checkedProgramInput incrementHeader decrementHeader
      directTarget functionNames named (fun kept member read => kept.2.2.1 _ member _ read)
      (fun kept away step =>
        ⟨(CertiLean.Runtime.Increment.preserves_read _ _ _ _ _ _ step _).trans kept.1,
          kept.2.1.of_read (CertiLean.Runtime.Increment.preserves_read _ _ _ _ _ _ step),
          fun z member value read => kept.2.2.1 z member value
            ((CertiLean.Runtime.Increment.preserves_read _ _ _ _ _ _ step z).symm.trans read),
          keepErasure kept.2.2.2 (CertiLean.Runtime.Increment.countErasure step)
            fun cell member => step.heap_of_ne (away cell member)⟩)
      (fun kept away step =>
        ⟨(step.preserves_read _).trans kept.1, kept.2.1.of_read step.preserves_read,
          fun z member value read => kept.2.2.1 z member value
            ((step.preserves_read z).symm.trans read),
          keepErasure kept.2.2.2 step.countErasure away⟩)
      extraIncrement extraDecrement extraRelease extraPreserve
      (fun shape reorder => jumpAt fun holds evaluated bound => by
        obtain ⟨flagRead, same⟩ := bindPair_read shape evaluated bound holds.2.1
        have erasedJump := ResetCellsFact.bindErasedJump
          (holds.1.perm (reorder.filterMap _)) shape
          (fun other member => tokenFresh other (slowMember member))
          (fun other member => flagFresh other (slowMember member)) distinct evaluated bound
        refine ⟨Or.inr ⟨flagRead, erasedJump.1, ?_⟩, bindPair_keep keepWrite
            (fun other inside => (guardedFresh other inside).2.1)
            (fun other inside => (guardedFresh other inside).2.2.1) shape evaluated bound
            holds.2.2.2.2, fun _ => erasedJump.2⟩
        intro id scalar type member read lookup
        rw [same id (tokenFresh id (slowMember member)) (flagFresh id (slowMember member))]
          at read
        exact holds.2.2.1 member read lookup)
      parsed
    intro valid avoids below unreserved _ _ _ _ _ located counts holds held
    obtain ⟨⟨⟨covered, positions, boxed⟩, kept⟩, checkRead⟩ := holds
    refine arm valid avoids below unreserved located counts ⟨covered, checkRead, boxed, ?_, kept⟩
      held
    -- A local of `masked` reads a field of the cell of `x`, which is outside the open cells.
    intro z member value read cell inside
    obtain ⟨address, object, fields, usizeFields, scalarBytes, originRead, lookup, payload,
      maskedReads, -⟩ := positions
    have outside : address ∉ cells := fun found =>
      covered.away_frame found (named address found) (.heap address)
        (List.mem_append_right _
          (List.mem_filterMap.mpr ⟨sw.origin, List.mem_cons_self, originRead⟩)) rfl
    have found : some value ∈ indices.map (fun index => fields[index]?) := by
      rw [← maskedReads]
      exact List.mem_map.mpr ⟨z, member, read⟩
    obtain ⟨index, -, field⟩ := List.mem_map.mp found
    exact covered.child_ne_cell inside outside lookup (by rw [payload]; rfl) value
      (List.mem_of_getElem? field)

open CertiLean.EmitC.GeneratedMain in
open CertiLean.EmitC.RuntimeRefinement in
open CertiLean.EmitC.SemanticBridge in
open CertiLean.CompCert.V318.Concrete.Laws in
/--
**The covered reset block at the entry fact of its body with the erased token, inside open reuse
cells.** `countedCoveredResetEntryCellsRecursive` when the body `decl.value` has its simulation at
the entry fact `ResetReuseEntryHeldCells directContext frame (masked ++ owned) masked indices
sw.size t f cells`, `keep`, and the read of the erased value by `t` whenever `f` reads `1`, for
every frame, list of owned locals, list of field indices, list of open reuse cells and fact `keep`
with the premises there: the jump of the slow arm binds `t` to the erased value
(`ResetCellsFact.bindErasedJump`), and after the fast arm `f` reads `0`. The proof is the one
described there: `countedCoveredResetEntryCellsErasedExtra` at the further
premise `True`.
-/
theorem countedCoveredResetEntryCellsErasedRecursive
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {ids : DataRuntimeHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {headroom : Nat}
    (projection_eq :
      ids.release.projection = Program.GeneratedMainInlineHeader.identifiers.projection)
    (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq : program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (exclusive :
      DataRuntimeHeaderClight.ExclusiveBoundaryCertificate LP64ClightContext.context
        runtimeHeader (DataRuntimeHeaderClight.exclusiveIdentifiers ids))
    (objectLayout :
      program.composites ids.release.projection.objectComposite =
        some ids.release.projection.objectLayout)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (incrementHeader :
      OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (decrementHeader :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    {root : Option LexicalRoot}
    (structural :
      JumpStructuralEnvironment program runtime ids.release.projection
        directContext lowered functionContinuation root)
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {fuel : Nat} {decl : FunDecl .impure} {next : Code .impure}
    {sw : Source.Ownership.ResetSwitch} {clightTail : List Clight.Statement}
    {token flag : Param .impure}
    {frame : List CertiLean.Runtime.Value} {owned : List FVarId} {indices : List Nat}
    {cells : List CertiLean.Runtime.Address}
    (switch : Source.Ownership.resetSwitchOf? fuel decl next = some sw)
    (params : decl.params.toList = [token, flag])
    (typed : Source.Ownership.resetArmsTyped next = true)
    (declarationType :
      ∀ {declaration : LetDecl .impure} {rest : Code .impure},
        next = .let declaration rest → declaration.type = ImpureType.uint8)
    (discriminantType : directContext.localType sw.check = some ImpureType.uint8)
    (releasedFresh : ∀ pair ∈ sw.released, sw.origin.name ≠ pair.1.name ∧
      ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ pair.1.name)
    (checkReleased : ∀ pair ∈ sw.released, pair.1.name ≠ sw.check.name)
    (checkFresh : ∀ other ∈ sw.masked ++ owned, other.name ≠ sw.check.name)
    (tokenFresh : ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ token.fvarId.name)
    (flagFresh : ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ flag.fvarId.name)
    (distinct : token.fvarId.name ≠ flag.fvarId.name)
    (named : ∀ cell ∈ cells, CertiLean.Runtime.Value.heap cell ∈ frame)
    {keep : CertiLean.Runtime.State → Prop} {guarded : List FVarId}
    (guardedFresh : ∀ other ∈ guarded, other.name ≠ sw.check.name ∧
      other.name ≠ token.fvarId.name ∧ other.name ≠ flag.fvarId.name ∧
      ∀ pair ∈ sw.released, other.name ≠ pair.1.name)
    (keepWrite : ∀ {state : CertiLean.Runtime.State} {localId : FVarId}
        {value : CertiLean.Runtime.Value}, keep state →
      (∀ other ∈ guarded, other.name ≠ localId.name) → keep (state.write localId value))
    (keepErasure : ∀ {state later : CertiLean.Runtime.State}, keep state →
      later.CountErasure state →
      (∀ cell ∈ cells, later.heap cell = state.heap cell) → keep later)
    (bodyRecursive :
      ∀ {bodyContinuation :
          ClightSemantics.Continuation (clightModel program runtime)},
        bodyContinuation.callContinuation = executionContinuation.callContinuation →
          ∀ {surfaceBody : Surface.Statement}
            {bodyInitialState bodyFinalState : ToClight.State}
            {clightBodies : List Clight.Statement}
            (bodyLowering :
              SingletonEmittedCodeLowering directContext
                LP64ClightContext.context decl.value surfaceBody
                bodyInitialState bodyFinalState clightBodies),
            LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
              primitives ids.release.projection directContext lowered functionContinuation
              bodyContinuation targetLocals rootAllocation (sourceJoins.insert decl)
              sourceResult resultRelation decl.value bodyLowering.lowering.clightJoins root
              (entryPremises :=
                [CountsReady headroom,
                  fun _ sourceState _ => ResetReuseEntryHeldCells directContext frame
                    (sw.masked ++ owned) sw.masked indices sw.size token.fvarId flag.fvarId cells
                    sourceState ∧ keep sourceState ∧
                    (sourceState.read flag.fvarId = some (.scalar (.uint8 1)) →
                      sourceState.read token.fvarId = some CertiLean.Runtime.Value.erased)])) :
    CountedLocatedRecursiveWith program runtime primitives ids.release.projection
      directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory sourceJoins sourceResult resultRelation
      (headroom + sw.masked.length)
      (fun source => (ResetCellsFact frame (sw.origin :: owned) cells [] source ∧
        (∀ cell, source.read sw.origin = some (.heap cell) →
          ResetPositions sw.origin sw.released sw.masked indices source) ∧
        ObjectLocalsBoxed directContext (sw.masked ++ owned) source) ∧ keep source)
      (.jp decl next) root clightTail :=
  LocatedRecursiveWith.withTrue_iff.mp
    (countedCoveredResetEntryCellsErasedExtra (extra := fun _ _ _ => True) projection_eq
      certificate composites_eq includes decrementRefinement checkedProgramInput directTarget
      exclusive objectLayout namesNodup incrementHeader decrementHeader functionNames compatibility
      argumentsEnvironment header structural switch params typed declarationType discriminantType
      releasedFresh checkReleased checkFresh tokenFresh flagFresh distinct named guardedFresh
      keepWrite keepErasure (by unfold KeepsLetAssign; intros; trivial)
      (by unfold KeepsJump; intros; trivial) (by unfold KeepsIncrementZero; intros; trivial)
      (by unfold KeepsDecrement; intros; trivial) (by unfold KeepsRelease; intros; trivial)
      (by unfold KeepsPreserveTarget; intros; trivial)
      fun {_} callContinuation_eq {_ _ _ _} bodyLowering =>
        LocatedRecursiveWith.withTrue_iff.mpr (bodyRecursive callContinuation_eq bodyLowering))

open CertiLean.EmitC.GeneratedMain in
open CertiLean.EmitC.RuntimeRefinement in
open CertiLean.EmitC.SemanticBridge in
open CertiLean.CompCert.V318.Concrete.Laws in
/--
**The covered reset block at the entry fact of its body, inside open reuse cells.** Under lexical
entries anchored at `root` and before the Clight tail `clightTail`, every join declaration
`jp resetjp t f := body` (`decl`, `params`) whose continuation `next` is a switch that
`resetSwitchOf?` reads (`sw`, with the origin `x`, the check `c`, the projections `released` and
the incremented locals `masked`) has a counted simulation from the headroom
`headroom + masked.length` at the fact `ResetCellsFact frame (x :: owned) cells []`,
`ResetPositions x released masked indices` and `ObjectLocalsBoxed directContext (masked ++ owned)`
together with a fact `keep`, for every frame, list of owned locals, list of field indices, list
`cells` of open reuse cells of enclosing reset blocks, each named by a frame value (`named`), and
every fact `keep` that each write of a local named by no local of `guarded` keeps (`keepWrite`) and
each step that changes only counts and frees objects (`State.CountErasure`) and keeps the objects at
the open cells keeps (`keepErasure`), when no local
of `guarded` has the name of `c`, `t`, `f` or a projected local (`guardedFresh`), the premises of the reset
switch hold (`typed`, `declarationType`, `discriminantType`, the names `releasedFresh`,
`checkFresh`, `tokenFresh`, `flagFresh`, `distinct`, and no projected local has the name of `c`,
`checkReleased`) and the body `decl.value` has a simulation at
`ResetReuseEntryHeldCells directContext frame (masked ++ owned) masked indices sw.size t f cells`
and `keep` from `headroom` under the join environment that contains `decl`, for every continuation
with the call continuation of `executionContinuation` and every emitted lowering of the body
(`bodyRecursive`). The block writes only `c`, the projected locals, `t` and `f`, and changes no
object at an open cell: a released field is not an open cell
(`ResetCellsFact.heap_cell_of_referenceDecrement` at `cell :: cells`), the slow arm increments no
open cell (`Increment.heap_of_ne`) and its release of `x` keeps the open cells. The steps: the `jp` step (`CountedLocatedRecursiveWith.joinPoint`); the switch
(`countedResetSwitchRecursive`, whose observation writes only `c`); the fast arm
(`countedReleasedFieldsRecursive` at `ResetFastFact` and the cells `cell :: cells`, entered by
`ResetArmCellsFact.ofCellsFact`: the cell of `x` is not open, as `x` owns it and a frame value
names every open cell); the slow arm (`countedResetSlowArmCellsWith`, which keeps the answer `1`,
`ObjectLocalsBoxed`, and that no local of `masked` reads an open cell: they read fields of the cell
of `x`, `ResetCellsFact.child_ne_cell`); and the two jumps (`countedJumpRecursive`), whose
bindings give `ResetReuseEntryHeldCells` and keep `keep` (`bindPair_keep`). The projection
identifiers are those of the generated inline header (`projection_eq`). It is
`countedCoveredResetEntryCellsErasedRecursive`, whose body fact adds the read of the erased token
after the slow arm.
-/
theorem countedCoveredResetEntryCellsRecursive
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {ids : DataRuntimeHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {headroom : Nat}
    (projection_eq :
      ids.release.projection = Program.GeneratedMainInlineHeader.identifiers.projection)
    (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq : program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (exclusive :
      DataRuntimeHeaderClight.ExclusiveBoundaryCertificate LP64ClightContext.context
        runtimeHeader (DataRuntimeHeaderClight.exclusiveIdentifiers ids))
    (objectLayout :
      program.composites ids.release.projection.objectComposite =
        some ids.release.projection.objectLayout)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (incrementHeader :
      OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (decrementHeader :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    {root : Option LexicalRoot}
    (structural :
      JumpStructuralEnvironment program runtime ids.release.projection
        directContext lowered functionContinuation root)
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {fuel : Nat} {decl : FunDecl .impure} {next : Code .impure}
    {sw : Source.Ownership.ResetSwitch} {clightTail : List Clight.Statement}
    {token flag : Param .impure}
    {frame : List CertiLean.Runtime.Value} {owned : List FVarId} {indices : List Nat}
    {cells : List CertiLean.Runtime.Address}
    (switch : Source.Ownership.resetSwitchOf? fuel decl next = some sw)
    (params : decl.params.toList = [token, flag])
    (typed : Source.Ownership.resetArmsTyped next = true)
    (declarationType :
      ∀ {declaration : LetDecl .impure} {rest : Code .impure},
        next = .let declaration rest → declaration.type = ImpureType.uint8)
    (discriminantType : directContext.localType sw.check = some ImpureType.uint8)
    (releasedFresh : ∀ pair ∈ sw.released, sw.origin.name ≠ pair.1.name ∧
      ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ pair.1.name)
    (checkReleased : ∀ pair ∈ sw.released, pair.1.name ≠ sw.check.name)
    (checkFresh : ∀ other ∈ sw.masked ++ owned, other.name ≠ sw.check.name)
    (tokenFresh : ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ token.fvarId.name)
    (flagFresh : ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ flag.fvarId.name)
    (distinct : token.fvarId.name ≠ flag.fvarId.name)
    (named : ∀ cell ∈ cells, CertiLean.Runtime.Value.heap cell ∈ frame)
    {keep : CertiLean.Runtime.State → Prop} {guarded : List FVarId}
    (guardedFresh : ∀ other ∈ guarded, other.name ≠ sw.check.name ∧
      other.name ≠ token.fvarId.name ∧ other.name ≠ flag.fvarId.name ∧
      ∀ pair ∈ sw.released, other.name ≠ pair.1.name)
    (keepWrite : ∀ {state : CertiLean.Runtime.State} {localId : FVarId}
        {value : CertiLean.Runtime.Value}, keep state →
      (∀ other ∈ guarded, other.name ≠ localId.name) → keep (state.write localId value))
    (keepErasure : ∀ {state later : CertiLean.Runtime.State}, keep state →
      later.CountErasure state →
      (∀ cell ∈ cells, later.heap cell = state.heap cell) → keep later)
    (bodyRecursive :
      ∀ {bodyContinuation :
          ClightSemantics.Continuation (clightModel program runtime)},
        bodyContinuation.callContinuation = executionContinuation.callContinuation →
          ∀ {surfaceBody : Surface.Statement}
            {bodyInitialState bodyFinalState : ToClight.State}
            {clightBodies : List Clight.Statement}
            (bodyLowering :
              SingletonEmittedCodeLowering directContext
                LP64ClightContext.context decl.value surfaceBody
                bodyInitialState bodyFinalState clightBodies),
            LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
              primitives ids.release.projection directContext lowered functionContinuation
              bodyContinuation targetLocals rootAllocation (sourceJoins.insert decl)
              sourceResult resultRelation decl.value bodyLowering.lowering.clightJoins root
              (entryPremises :=
                [CountsReady headroom,
                  fun _ sourceState _ => ResetReuseEntryHeldCells directContext frame
                    (sw.masked ++ owned) sw.masked indices sw.size token.fvarId flag.fvarId cells
                    sourceState ∧ keep sourceState])) :
    CountedLocatedRecursiveWith program runtime primitives ids.release.projection
      directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory sourceJoins sourceResult resultRelation
      (headroom + sw.masked.length)
      (fun source => (ResetCellsFact frame (sw.origin :: owned) cells [] source ∧
        (∀ cell, source.read sw.origin = some (.heap cell) →
          ResetPositions sw.origin sw.released sw.masked indices source) ∧
        ObjectLocalsBoxed directContext (sw.masked ++ owned) source) ∧ keep source)
      (.jp decl next) root clightTail := by
  refine countedCoveredResetEntryCellsErasedRecursive projection_eq certificate composites_eq
    includes decrementRefinement checkedProgramInput directTarget exclusive objectLayout namesNodup
    incrementHeader decrementHeader functionNames compatibility argumentsEnvironment header
    structural switch params typed declarationType discriminantType releasedFresh checkReleased
    checkFresh tokenFresh flagFresh distinct named guardedFresh keepWrite keepErasure ?_
  intro bodyContinuation callContinuation_eq surfaceBody bodyInitialState bodyFinalState
    clightBodies bodyLowering valid avoids below unreserved _ _ _ _ _ located
  exact withEntryPremises_iff.mpr fun held =>
    withEntryPremises_iff.mp
      (bodyRecursive callContinuation_eq bodyLowering valid avoids below unreserved located)
      fun premise member => by
        rcases List.mem_cons.mp member with rfl | member
        · exact held _ List.mem_cons_self
        · rcases List.mem_singleton.mp member with rfl
          obtain ⟨entry, kept, -⟩ := held _ (List.mem_cons_of_mem _ List.mem_cons_self)
          exact ⟨entry, kept⟩

open CertiLean.EmitC.GeneratedMain in
open CertiLean.EmitC.RuntimeRefinement in
open CertiLean.EmitC.SemanticBridge in
open CertiLean.CompCert.V318.Concrete.Laws in
/--
**The covered reset block at the entry fact of its body.** Under lexical entries anchored at
`root` and before the Clight tail `clightTail`, every join declaration `jp resetjp t f := body`
(`decl`, `params`) whose continuation `next` is a switch that `resetSwitchOf?` reads (`sw`, with
the origin `x`, the check `c`, the projections `released` and the incremented locals `masked`) has
a counted simulation from the headroom `headroom + masked.length` at the fact
`CoveredFact frame (x :: owned)`, `ResetPositions x released masked indices` and
`ObjectLocalsBoxed directContext (masked ++ owned)`, for every frame, list of owned locals and list
of field indices, when the premises of the reset switch hold (`typed`, `declarationType`,
`discriminantType`, the names `releasedFresh`, `checkFresh`, `tokenFresh`, `flagFresh`,
`distinct`, and no projected local has the name of `c`, `checkReleased`) and the body
`decl.value` has a simulation at `ResetReuseEntry directContext frame owned masked indices sw.size
t f` from `headroom` under the join environment that contains `decl`, for every continuation with
the call continuation of `executionContinuation` and every emitted lowering of the body
(`bodyRecursive`): `countedCoveredResetEntryCellsRecursive` at no open cell and the fact `True`, where
`ResetCellsFact` is `CoveredFact` (`ResetCellsFact.nil_iff`) and `ResetReuseEntryHeldCells` at
`masked ++ owned` is `ResetReuseEntry` (its abbreviation).
-/
theorem countedCoveredResetEntryRecursive
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {ids : DataRuntimeHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {headroom : Nat}
    (projection_eq :
      ids.release.projection = Program.GeneratedMainInlineHeader.identifiers.projection)
    (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq : program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (exclusive :
      DataRuntimeHeaderClight.ExclusiveBoundaryCertificate LP64ClightContext.context
        runtimeHeader (DataRuntimeHeaderClight.exclusiveIdentifiers ids))
    (objectLayout :
      program.composites ids.release.projection.objectComposite =
        some ids.release.projection.objectLayout)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (incrementHeader :
      OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (decrementHeader :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    {root : Option LexicalRoot}
    (structural :
      JumpStructuralEnvironment program runtime ids.release.projection
        directContext lowered functionContinuation root)
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {fuel : Nat} {decl : FunDecl .impure} {next : Code .impure}
    {sw : Source.Ownership.ResetSwitch} {clightTail : List Clight.Statement}
    {token flag : Param .impure}
    {frame : List CertiLean.Runtime.Value} {owned : List FVarId} {indices : List Nat}
    (switch : Source.Ownership.resetSwitchOf? fuel decl next = some sw)
    (params : decl.params.toList = [token, flag])
    (typed : Source.Ownership.resetArmsTyped next = true)
    (declarationType :
      ∀ {declaration : LetDecl .impure} {rest : Code .impure},
        next = .let declaration rest → declaration.type = ImpureType.uint8)
    (discriminantType : directContext.localType sw.check = some ImpureType.uint8)
    (releasedFresh : ∀ pair ∈ sw.released, sw.origin.name ≠ pair.1.name ∧
      ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ pair.1.name)
    (checkReleased : ∀ pair ∈ sw.released, pair.1.name ≠ sw.check.name)
    (checkFresh : ∀ other ∈ sw.masked ++ owned, other.name ≠ sw.check.name)
    (tokenFresh : ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ token.fvarId.name)
    (flagFresh : ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ flag.fvarId.name)
    (distinct : token.fvarId.name ≠ flag.fvarId.name)
    (bodyRecursive :
      ∀ {bodyContinuation :
          ClightSemantics.Continuation (clightModel program runtime)},
        bodyContinuation.callContinuation = executionContinuation.callContinuation →
          ∀ {surfaceBody : Surface.Statement}
            {bodyInitialState bodyFinalState : ToClight.State}
            {clightBodies : List Clight.Statement}
            (bodyLowering :
              SingletonEmittedCodeLowering directContext
                LP64ClightContext.context decl.value surfaceBody
                bodyInitialState bodyFinalState clightBodies),
            LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
              primitives ids.release.projection directContext lowered functionContinuation
              bodyContinuation targetLocals rootAllocation (sourceJoins.insert decl)
              sourceResult resultRelation decl.value bodyLowering.lowering.clightJoins root
              (entryPremises :=
                [CountsReady headroom,
                  fun _ sourceState _ => ResetReuseEntry directContext frame owned sw.masked
                    indices sw.size token.fvarId flag.fvarId sourceState])) :
    CountedLocatedRecursiveWith program runtime primitives ids.release.projection
      directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory sourceJoins sourceResult resultRelation
      (headroom + sw.masked.length)
      (fun source => CoveredFact frame (sw.origin :: owned) source ∧
        (∀ cell, source.read sw.origin = some (.heap cell) →
          ResetPositions sw.origin sw.released sw.masked indices source) ∧
        ObjectLocalsBoxed directContext (sw.masked ++ owned) source)
      (.jp decl next) root clightTail := by
  have general := countedCoveredResetEntryCellsRecursive (cells := []) (clightTail := clightTail)
    projection_eq certificate composites_eq includes decrementRefinement checkedProgramInput
    directTarget exclusive objectLayout namesNodup incrementHeader decrementHeader functionNames
    compatibility argumentsEnvironment header structural switch params typed declarationType
    discriminantType releasedFresh checkReleased checkFresh tokenFresh flagFresh distinct
    (fun _ member => absurd member List.not_mem_nil) (keep := fun _ => True) (guarded := [])
    (fun _ member => absurd member List.not_mem_nil) (fun _ _ => trivial) (fun _ _ _ => trivial)
    (by
      simp only [and_true]
      rw [show ResetReuseEntryHeldCells directContext frame (sw.masked ++ owned) sw.masked indices
          sw.size token.fvarId flag.fvarId [] = ResetReuseEntry directContext frame owned
            sw.masked indices sw.size token.fvarId flag.fvarId from
        funext fun _ => rfl]
      exact bodyRecursive)
  intro valid avoids below unreserved _ _ _ _ _ located counts holds
  exact general valid avoids below unreserved located counts
    ⟨⟨ResetCellsFact.nil_iff.mpr holds.1, holds.2⟩, trivial⟩

open CertiLean.EmitC.GeneratedMain in
open CertiLean.EmitC.RuntimeRefinement in
open CertiLean.EmitC.SemanticBridge in
open CertiLean.CompCert.V318.Concrete.Laws in
/--
**The covered reset block with a reuse body.** Under lexical entries anchored at `root` and before
the Clight tail `clightTail`, every join declaration
`jp resetjp t f := (lets; jp reusejp z := body; cases f ...)` (`value`, `params`) whose continuation
`next` is a switch that `resetSwitchOf?` reads (`sw`, with the origin `x`, the check `c`, the
projections `released` and the incremented locals `masked`), whose body starts with the
constructor `let`s `lets` that `ResetLets` takes from `masked`, `indices` and `owned` to `masked'`,
`indices'` and `owned'` (`chain`; no `let` and the same lists at `ResetLets.nil`), and whose
`cases f` is a switch that `reuseSwitchOf? reuseFuel t` reads (`rsw`, whose arms jump to
`reusejp`, `reuseTarget`) has a counted simulation from the headroom `headroom + masked.length` at
the fact `CoveredFact frame (x :: owned)`, `ResetPositions x released masked indices` and
`ObjectLocalsBoxed directContext (masked ++ owned)`, for every frame, list of owned locals and list
of field indices, when:
the premises of the reset switch hold (`typed`, `declarationType`, `discriminantType`, the names
`releasedFresh`, `checkFresh`, `tokenFresh`, `flagFresh`, `distinct`, and no projected local has
the name of `c`, `checkReleased`); the premises of the reuse switch hold (`flagType`, `reference`,
`room`, `fits`); the slow reuse arm allocates from the locals `consumed` of `masked' ++ owned'`, of
object type (`consumedArgs`, `consumedTypes`), and keeps the others, `restOwned` (`slowReorder`,
`allocFresh`); the fast reuse arm stores the locals `reuseStoredLocals rsw.stores` and keeps the
fields at the indices of `pairs`, which pair locals of `masked'` with their indices in `indices'`
(`keptPairs`), the indices of the stores and of `pairs` are the positions of the `sw.size` object
fields (`storedPositions`), and the same `restOwned` remain (`fastReorder`); `reusejp` has the one
parameter `z`, whose name no local of `restOwned` has (`reuseParams`, `zFresh`); and the body of
`reusejp` has a simulation at `CoveredFact frame (z :: restOwned)` and `State.CountedAt z` from
`headroom` under the join environment that contains both declarations, for every continuation with
the call continuation of `executionContinuation` and every emitted lowering of the body
(`reuseBodyRecursive`).
It is `countedCoveredResetEntryRecursive`, whose body is the constructor `let`s
(`LocatedEntryRelation.countedResetLetsRecursive`, which gives `ResetReuseEntry` at `owned'`,
`masked'` and `indices'`) followed by the reuse block at the owned locals `masked' ++ owned'`
(`LocatedEntryRelation.countedHeldReuseJoinCountedRecursive`, at `ResetReuseEntryHeld`, which is
`ResetReuseEntry` by its abbreviation).
-/
theorem countedCoveredResetReuseJoinCountedRecursive
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {ids : DataRuntimeHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {headroom : Nat}
    (projection_eq :
      ids.release.projection = Program.GeneratedMainInlineHeader.identifiers.projection)
    (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq : program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (exclusive :
      DataRuntimeHeaderClight.ExclusiveBoundaryCertificate LP64ClightContext.context
        runtimeHeader (DataRuntimeHeaderClight.exclusiveIdentifiers ids))
    (objectLayout :
      program.composites ids.release.projection.objectComposite =
        some ids.release.projection.objectLayout)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (incrementHeader :
      OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (decrementHeader :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (constructorIncludes :
      ConstructorRuntimeLayer.Includes runtime program ids.release.projection)
    (setterIncludes : ScalarSetRuntimeLayer.Includes runtime program)
    (objectSetHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (tagHeader :
      SetTagHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (setters : ScalarSetters program runtimeHeader)
    (littleEndian : primitives.byteOrder = .little)
    {root : Option LexicalRoot}
    (structural :
      JumpStructuralEnvironment program runtime ids.release.projection
        directContext lowered functionContinuation root)
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {fuel : Nat} {decl : FunDecl .impure} {next : Code .impure}
    {sw : Source.Ownership.ResetSwitch} {clightTail : List Clight.Statement}
    {token flag : Param .impure}
    {frame : List CertiLean.Runtime.Value} {owned : List FVarId} {indices : List Nat}
    {reuseJoin : FunDecl .impure} {typeName : Name} {resultType : Expr}
    {alternatives : List (Alt .impure)} {rsw : Source.Ownership.ReuseSwitch} {reuseFuel : Nat}
    {z : Param .impure} {consumed restOwned : List FVarId} {pairs : List (FVarId × Nat)}
    {lets : List (LetDecl .impure)} {masked' owned' : List FVarId} {indices' : List Nat}
    (switch : Source.Ownership.resetSwitchOf? fuel decl next = some sw)
    (value :
      decl.value = lets.foldr (fun declaration code => .let declaration code)
        (.jp reuseJoin (.cases (.mk typeName resultType flag.fvarId ⟨alternatives⟩))))
    (chain :
      ResetLets directContext token.fvarId flag.fvarId lets sw.masked indices owned masked'
        indices' owned')
    (literals : ResetLiterals primitives runtimeHeader lets)
    (params : decl.params.toList = [token, flag])
    (typed : Source.Ownership.resetArmsTyped next = true)
    (declarationType :
      ∀ {declaration : LetDecl .impure} {rest : Code .impure},
        next = .let declaration rest → declaration.type = ImpureType.uint8)
    (discriminantType : directContext.localType sw.check = some ImpureType.uint8)
    (releasedFresh : ∀ pair ∈ sw.released, sw.origin.name ≠ pair.1.name ∧
      ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ pair.1.name)
    (checkReleased : ∀ pair ∈ sw.released, pair.1.name ≠ sw.check.name)
    (checkFresh : ∀ other ∈ sw.masked ++ owned, other.name ≠ sw.check.name)
    (tokenFresh : ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ token.fvarId.name)
    (flagFresh : ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ flag.fvarId.name)
    (distinct : token.fvarId.name ≠ flag.fvarId.name)
    (reuseSwitch : Source.Ownership.reuseSwitchOf? reuseFuel token.fvarId alternatives = some rsw)
    (reuseTarget : rsw.target = reuseJoin.fvarId)
    (reuseParams : reuseJoin.params.toList = [z])
    (flagType : directContext.localType flag.fvarId = some ImpureType.uint8)
    (reference : ¬(rsw.info.size = 0 && rsw.info.usize = 0 && rsw.info.ssize = 0))
    (room : 1 + headroom < 2 ^ 31)
    (fits : ∀ y ∈ rsw.scalars, ScalarSlotFits y.1)
    (consumedArgs : rsw.args = consumed.map fun id => (.fvar id : Arg .impure))
    (consumedTypes :
      ∀ id ∈ consumed, ∃ type, directContext.localType id = some type ∧
        Direct.isObjectType type = true)
    (slowReorder : (masked' ++ owned').Perm (consumed ++ restOwned))
    (allocFresh : ∀ other ∈ restOwned, other.name ≠ rsw.alloc.fvarId.name)
    (keptPairs : ∀ pair ∈ pairs, pair ∈ masked'.zip indices')
    (storedPositions :
      (rsw.stores.map Prod.fst ++ pairs.map Prod.snd).Perm (List.range sw.size))
    (fastReorder :
      (reuseStoredLocals rsw.stores ++ (pairs.map Prod.fst ++ restOwned)).Perm
        (masked' ++ owned'))
    (zFresh : ∀ other ∈ restOwned, other.name ≠ z.fvarId.name)
    (reuseBodyRecursive :
      ∀ {bodyContinuation :
          ClightSemantics.Continuation (clightModel program runtime)},
        bodyContinuation.callContinuation = executionContinuation.callContinuation →
          ∀ {surfaceBody : Surface.Statement}
            {bodyInitialState bodyFinalState : ToClight.State}
            {clightBodies : List Clight.Statement}
            (bodyLowering :
              SingletonEmittedCodeLowering directContext
                LP64ClightContext.context reuseJoin.value surfaceBody
                bodyInitialState bodyFinalState clightBodies),
            LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
              primitives ids.release.projection directContext lowered functionContinuation
              bodyContinuation targetLocals rootAllocation
              ((sourceJoins.insert decl).insert reuseJoin)
              sourceResult resultRelation reuseJoin.value bodyLowering.lowering.clightJoins root
              (entryPremises :=
                [CountsReady headroom,
                  fun _ sourceState _ => CoveredFact frame (z.fvarId :: restOwned) sourceState ∧
                    sourceState.CountedAt z.fvarId])) :
    CountedLocatedRecursiveWith program runtime primitives ids.release.projection
      directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory sourceJoins sourceResult resultRelation
      (headroom + sw.masked.length)
      (fun source => CoveredFact frame (sw.origin :: owned) source ∧
        (∀ cell, source.read sw.origin = some (.heap cell) →
          ResetPositions sw.origin sw.released sw.masked indices source) ∧
        ObjectLocalsBoxed directContext (sw.masked ++ owned) source)
      (.jp decl next) root clightTail :=
  countedCoveredResetEntryRecursive projection_eq certificate composites_eq includes
    decrementRefinement checkedProgramInput directTarget exclusive objectLayout namesNodup
    incrementHeader decrementHeader functionNames compatibility argumentsEnvironment header
    structural switch params typed declarationType discriminantType releasedFresh checkReleased
    checkFresh tokenFresh flagFresh distinct (by
      rw [value]
      intro bodyContinuation callContinuation_eq surfaceBody bodyInitialState bodyFinalState
        clightBodies bodyLowering
      refine LocatedEntryRelation.countedResetLetsRecursive constructorIncludes
        checkedProgramInput argumentsEnvironment.directContext_eq functionNames objectSetHeader
        room chain literals ?_
      rw [show ResetReuseEntry directContext frame owned' masked' indices' sw.size token.fvarId
          flag.fvarId = ResetReuseEntryHeld directContext frame (masked' ++ owned') masked'
            indices' sw.size token.fvarId flag.fvarId from
        funext fun _ => rfl]
      exact LocatedEntryRelation.countedHeldReuseJoinCountedRecursive (held := masked' ++ owned')
        (masked := masked') (indices := indices') (size := sw.size) (token := token.fvarId)
        (flag := flag.fvarId) constructorIncludes setterIncludes argumentsEnvironment
        objectSetHeader tagHeader setters littleEndian compatibility header structural
        reuseSwitch reuseTarget reuseParams flagType reference room fits consumedArgs
        consumedTypes slowReorder allocFresh keptPairs storedPositions fastReorder zFresh
        (fun same => reuseBodyRecursive (same.trans callContinuation_eq)))

open CertiLean.EmitC.GeneratedMain in
open CertiLean.EmitC.RuntimeRefinement in
open CertiLean.EmitC.SemanticBridge in
open CertiLean.CompCert.V318.Concrete.Laws in
/--
**The covered reset block with a reuse body.** Under lexical entries anchored at `root` and before
the Clight tail `clightTail`, every join declaration
`jp resetjp t f := (lets; jp reusejp z := body; cases f ...)` (`value`, `params`) whose continuation
`next` is a switch that `resetSwitchOf?` reads (`sw`, with the origin `x`, the check `c`, the
projections `released` and the incremented locals `masked`), whose body starts with the
constructor `let`s `lets` that `ResetLets` takes from `masked`, `indices` and `owned` to `masked'`,
`indices'` and `owned'` (`chain`; no `let` and the same lists at `ResetLets.nil`), and whose
`cases f` is a switch that `reuseSwitchOf? reuseFuel t` reads (`rsw`, whose arms jump to
`reusejp`, `reuseTarget`) has a counted simulation from the headroom `headroom + masked.length` at
the fact `CoveredFact frame (x :: owned)`, `ResetPositions x released masked indices` and
`ObjectLocalsBoxed directContext (masked ++ owned)`, for every frame, list of owned locals and list
of field indices, when:
the premises of the reset switch hold (`typed`, `declarationType`, `discriminantType`, the names
`releasedFresh`, `checkFresh`, `tokenFresh`, `flagFresh`, `distinct`, and no projected local has
the name of `c`, `checkReleased`); the premises of the reuse switch hold (`flagType`, `reference`,
`room`, `fits`); the slow reuse arm allocates from the locals `consumed` of `masked' ++ owned'`, of
object type (`consumedArgs`, `consumedTypes`), and keeps the others, `restOwned` (`slowReorder`,
`allocFresh`); the fast reuse arm stores the locals `reuseStoredLocals rsw.stores` and keeps the
fields at the indices of `pairs`, which pair locals of `masked'` with their indices in `indices'`
(`keptPairs`), the indices of the stores and of `pairs` are the positions of the `sw.size` object
fields (`storedPositions`), and the same `restOwned` remain (`fastReorder`); `reusejp` has the one
parameter `z`, whose name no local of `restOwned` has (`reuseParams`, `zFresh`); and the body of
`reusejp` has a simulation at `CoveredFact frame (z :: restOwned)` from `headroom` under the join
environment that contains both declarations, for every continuation with the call continuation of
`executionContinuation` and every emitted lowering of the body (`reuseBodyRecursive`).
It is `countedCoveredResetReuseJoinCountedRecursive`, whose body premise also gives
`State.CountedAt z`.
-/
theorem countedCoveredResetReuseJoinRecursive
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {ids : DataRuntimeHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {headroom : Nat}
    (projection_eq :
      ids.release.projection = Program.GeneratedMainInlineHeader.identifiers.projection)
    (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq : program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (exclusive :
      DataRuntimeHeaderClight.ExclusiveBoundaryCertificate LP64ClightContext.context
        runtimeHeader (DataRuntimeHeaderClight.exclusiveIdentifiers ids))
    (objectLayout :
      program.composites ids.release.projection.objectComposite =
        some ids.release.projection.objectLayout)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (incrementHeader :
      OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (decrementHeader :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (constructorIncludes :
      ConstructorRuntimeLayer.Includes runtime program ids.release.projection)
    (setterIncludes : ScalarSetRuntimeLayer.Includes runtime program)
    (objectSetHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (tagHeader :
      SetTagHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (setters : ScalarSetters program runtimeHeader)
    (littleEndian : primitives.byteOrder = .little)
    {root : Option LexicalRoot}
    (structural :
      JumpStructuralEnvironment program runtime ids.release.projection
        directContext lowered functionContinuation root)
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {fuel : Nat} {decl : FunDecl .impure} {next : Code .impure}
    {sw : Source.Ownership.ResetSwitch} {clightTail : List Clight.Statement}
    {token flag : Param .impure}
    {frame : List CertiLean.Runtime.Value} {owned : List FVarId} {indices : List Nat}
    {reuseJoin : FunDecl .impure} {typeName : Name} {resultType : Expr}
    {alternatives : List (Alt .impure)} {rsw : Source.Ownership.ReuseSwitch} {reuseFuel : Nat}
    {z : Param .impure} {consumed restOwned : List FVarId} {pairs : List (FVarId × Nat)}
    {lets : List (LetDecl .impure)} {masked' owned' : List FVarId} {indices' : List Nat}
    (switch : Source.Ownership.resetSwitchOf? fuel decl next = some sw)
    (value :
      decl.value = lets.foldr (fun declaration code => .let declaration code)
        (.jp reuseJoin (.cases (.mk typeName resultType flag.fvarId ⟨alternatives⟩))))
    (chain :
      ResetLets directContext token.fvarId flag.fvarId lets sw.masked indices owned masked'
        indices' owned')
    (literals : ResetLiterals primitives runtimeHeader lets)
    (params : decl.params.toList = [token, flag])
    (typed : Source.Ownership.resetArmsTyped next = true)
    (declarationType :
      ∀ {declaration : LetDecl .impure} {rest : Code .impure},
        next = .let declaration rest → declaration.type = ImpureType.uint8)
    (discriminantType : directContext.localType sw.check = some ImpureType.uint8)
    (releasedFresh : ∀ pair ∈ sw.released, sw.origin.name ≠ pair.1.name ∧
      ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ pair.1.name)
    (checkReleased : ∀ pair ∈ sw.released, pair.1.name ≠ sw.check.name)
    (checkFresh : ∀ other ∈ sw.masked ++ owned, other.name ≠ sw.check.name)
    (tokenFresh : ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ token.fvarId.name)
    (flagFresh : ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ flag.fvarId.name)
    (distinct : token.fvarId.name ≠ flag.fvarId.name)
    (reuseSwitch : Source.Ownership.reuseSwitchOf? reuseFuel token.fvarId alternatives = some rsw)
    (reuseTarget : rsw.target = reuseJoin.fvarId)
    (reuseParams : reuseJoin.params.toList = [z])
    (flagType : directContext.localType flag.fvarId = some ImpureType.uint8)
    (reference : ¬(rsw.info.size = 0 && rsw.info.usize = 0 && rsw.info.ssize = 0))
    (room : 1 + headroom < 2 ^ 31)
    (fits : ∀ y ∈ rsw.scalars, ScalarSlotFits y.1)
    (consumedArgs : rsw.args = consumed.map fun id => (.fvar id : Arg .impure))
    (consumedTypes :
      ∀ id ∈ consumed, ∃ type, directContext.localType id = some type ∧
        Direct.isObjectType type = true)
    (slowReorder : (masked' ++ owned').Perm (consumed ++ restOwned))
    (allocFresh : ∀ other ∈ restOwned, other.name ≠ rsw.alloc.fvarId.name)
    (keptPairs : ∀ pair ∈ pairs, pair ∈ masked'.zip indices')
    (storedPositions :
      (rsw.stores.map Prod.fst ++ pairs.map Prod.snd).Perm (List.range sw.size))
    (fastReorder :
      (reuseStoredLocals rsw.stores ++ (pairs.map Prod.fst ++ restOwned)).Perm
        (masked' ++ owned'))
    (zFresh : ∀ other ∈ restOwned, other.name ≠ z.fvarId.name)
    (reuseBodyRecursive :
      ∀ {bodyContinuation :
          ClightSemantics.Continuation (clightModel program runtime)},
        bodyContinuation.callContinuation = executionContinuation.callContinuation →
          ∀ {surfaceBody : Surface.Statement}
            {bodyInitialState bodyFinalState : ToClight.State}
            {clightBodies : List Clight.Statement}
            (bodyLowering :
              SingletonEmittedCodeLowering directContext
                LP64ClightContext.context reuseJoin.value surfaceBody
                bodyInitialState bodyFinalState clightBodies),
            LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
              primitives ids.release.projection directContext lowered functionContinuation
              bodyContinuation targetLocals rootAllocation
              ((sourceJoins.insert decl).insert reuseJoin)
              sourceResult resultRelation reuseJoin.value bodyLowering.lowering.clightJoins root
              (entryPremises :=
                [CountsReady headroom,
                  fun _ sourceState _ => CoveredFact frame (z.fvarId :: restOwned) sourceState])) :
    CountedLocatedRecursiveWith program runtime primitives ids.release.projection
      directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory sourceJoins sourceResult resultRelation
      (headroom + sw.masked.length)
      (fun source => CoveredFact frame (sw.origin :: owned) source ∧
        (∀ cell, source.read sw.origin = some (.heap cell) →
          ResetPositions sw.origin sw.released sw.masked indices source) ∧
        ObjectLocalsBoxed directContext (sw.masked ++ owned) source)
      (.jp decl next) root clightTail :=
  countedCoveredResetReuseJoinCountedRecursive
    projection_eq certificate composites_eq includes decrementRefinement checkedProgramInput
    directTarget exclusive objectLayout namesNodup incrementHeader decrementHeader functionNames
    compatibility argumentsEnvironment header constructorIncludes setterIncludes objectSetHeader
    tagHeader setters littleEndian structural switch value chain literals params typed
    declarationType discriminantType releasedFresh checkReleased checkFresh tokenFresh flagFresh
    distinct reuseSwitch reuseTarget reuseParams flagType reference room fits consumedArgs
    consumedTypes slowReorder allocFresh keptPairs storedPositions fastReorder zFresh
    (fun same => by
      intro _ _ _ _ bodyLowering valid avoids below unreserved _ _ _ _ _ located counts holds
      exact reuseBodyRecursive same bodyLowering valid avoids below unreserved located counts
        holds.1)

end JumpStructuralEnvironment

end CertiLean.CompCert.V318.Concrete.Runtime
