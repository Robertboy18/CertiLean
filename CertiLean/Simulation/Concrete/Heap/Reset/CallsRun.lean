/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Heap.Reset.Arms
public import CertiLean.Simulation.Concrete.Heap.Reset.EntryRun
public import CertiLean.Simulation.Concrete.Heap.Reset.HeldSteps

import all Lean.Compiler.LCNF.Basic

/-!
# The source run of a covered reset block with calls or held steps before its reuse switch

A covered reset block `jp resetjp t f := (lets; code); next` whose code `code` between the
constructor and literal `let`s of the block and its reuse switch is a list of call `let`s and boxed
scalar `let`s (`ResetBodyReady`) or the held steps of `ResetHeldReady` (call `let`s, releases,
increments, stores and the other `let`s) runs in the source model alone (no target state) from its
entry fact to the reuse body, for every program, every primitive set whose decrements refine the
concrete ones (`DecrementRefinement`) and every call relation of the primitives with the ownership
contract at the signatures (`CallContract`) and its form beside a reuse cell
(`CallContractAround`).

* `ResetReuseEntryHeld.callLetRun`: a call `let` from `ResetReuseEntryHeld` at the owned locals
  before it, with these locals boxed and room for `headroom + signature.cost`, continues at
  `ResetReuseEntryHeld` with the result in place of the consumed arguments, boxed, with room for
  `headroom` (`ResetReuseEntryHeld.callWithReads`).
* `resetBodyRun`: the `let`s of `ResetBodyReady` from `ResetReuseEntryHeld` at the owned locals
  before them, with these locals boxed and room for `headroom + cost`, continue at
  `ResetReuseEntryHeld` at the owned locals after them, with those boxed and room for `headroom`.
  A call `let` is `ResetReuseEntryHeld.callLetRun`; a boxed scalar `let` is
  `ResetReuseEntryHeld.writeOwned`.
* `resetHeldRun`: the same for the steps of `ResetHeldReady`, when the literal step of the
  primitives is the concrete one (`LiteralRefinement`); an `inc` keeps the owned locals boxed
  (`ObjectLocalsBoxed.increment`).
* `resetReuseCallsRun`: the `resetReuseCalls` case of `CoveredJoinsReadyWith`: every run of the
  reset block from its entry fact with room for `headroom + cost + masked.length` is a run of the
  reuse body from the covered fact of `z` and the remaining owned locals with room for `headroom`
  (`resetEntryRun`, `resetLetsRun`, `resetBodyRun`, then `reuseHeldRun`).
* `resetHeldBodyRun`: the `let`s and held steps of a reset block from its entry state, up to the
  tail of the reuse body after its chain of stores into `z` (`resetLetsRun`, `resetHeldRun`,
  `reuseHeldRun`, then `ScalarSetChain.exec_tail`).
* `resetReuseHeldRun`: the `resetReuseHeld` case: the same from the entry fact of the block
  (`resetSwitch_origin_heap`, `resetEntryRun`, then `resetHeldBodyRun`).
* `ResetArmsReady.exec`: a run of the arms of a reset block is a run of the body of `keep`, or
  a deletion of the token and a run of the body of `delete`.
* `resetArmsRun`: the `resetArms` case: from the same entry fact, either a conclusion that every
  run of the body of `keep` from an entry state implies (for the case, the run of
  `resetHeldBodyRun`), or a run of the body of `delete` from the covered fact of the owned locals
  (`ResetReuseEntryHeldCells.deleteToken`).
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean
open CertiLean.EmitC

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {directContext : Direct.Context} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}

/-- A nonpersistent `inc` by `count` of the value of `objectId` keeps the owned locals boxed with
`count` copies of `objectId` in front, for every context, list of owned locals, pair of states and
value: the `inc` keeps the value of every local, and a nonpersistent increment of an unboxed scalar
has no step. -/
theorem ObjectLocalsBoxed.increment {context : Direct.Context} {owned : List FVarId}
    {objectId : FVarId} {state later : CertiLean.Runtime.State}
    {value : CertiLean.Runtime.Value} {count : Nat} {check : Bool}
    (boxed : ObjectLocalsBoxed context owned state)
    (read : state.read objectId = some value)
    (step : CertiLean.Runtime.Increment value count check false state later) :
    ObjectLocalsBoxed context (List.replicate count objectId ++ owned) later := by
  intro id scalar type member idRead lookup
  rw [CertiLean.Runtime.Increment.preserves_read _ _ _ _ _ _ step id] at idRead
  rcases List.mem_append.mp member with member | member
  · obtain rfl := List.eq_of_mem_replicate member
    rw [read] at idRead
    cases idRead
    cases step
  · exact boxed member idRead lookup

/-- **The source run of a call `let` before a reuse switch.** For every program, set of
signatures, primitive set whose calls have the ownership contract at the signatures (`contract`)
and beside a reuse cell (`around`), frame, list of masked locals and their positions, size of the
reuse cell, token, flag, join environment and continuation `rest`: every run of a call `let`
(`callLet`) of a callee with the signature `signature` on owned locals `ids` of `held`, followed by
`rest`, from a state of `ResetReuseEntryHeld` at `held` (a reordering of the owned arguments
`consumed` and the kept locals `kept`), with these locals boxed and room for
`headroom + signature.cost`, continues with a run of `rest` to the same outcome from a state of
`ResetReuseEntryHeld` at the result local in front of `kept`, with these locals boxed and room for
`headroom`, when the result local has a name that none of `kept`, the token, the flag and the
masked locals has and `1 + (headroom + signature.cost) < 2 ^ 31`. It is
`ResetReuseEntryHeld.callWithReads`: the arguments are boxed by
`CallParameterTypes.objectArgumentsBoxed`, the result by the result type of the callee. -/
theorem ResetReuseEntryHeld.callLetRun
    (contract :
      CertiLean.Runtime.CallContract (signatureFlagsCosts signatures)
        (signatureObjects signatures) primitives.call)
    (around :
      CertiLean.Runtime.CallContractAround (signatureFlagsCosts signatures)
        (signatureObjects signatures) primitives.call)
    {frame : List CertiLean.Runtime.Value} {masked : List FVarId} {indices : List Nat}
    {size headroom : Nat} {token flag : FVarId} {joins : JoinEnv} {rest : Code .impure}
    {outcome : ExecResult (Runtime.model primitives)}
    {held consumed kept : List FVarId} {declaration : LetDecl .impure}
    {signature : CountedSignature certified program runtime} {ids : List FVarId}
    (callLet :
      CallLet program directContext caller (CountedSignature.functions signatures) declaration)
    (signature_eq : signatures callLet.name = some signature)
    (arguments_eq : callLet.arguments.toList = ids.map fun id => (.fvar id : Arg .impure))
    (parameterTypes :
      CallParameterTypes directContext callLet.arguments.toList
        signature.callee.declaration.params.toList)
    (consumed_eq :
      CertiLean.Runtime.ownedArguments
          (signature.callee.declaration.params.toList.map (·.borrow)) ids = consumed)
    (ownedIds : ∀ id ∈ ids, id ∈ held)
    (reorder : held.Perm (consumed ++ kept))
    (fresh : ∀ other ∈ kept, other.name ≠ declaration.fvarId.name)
    (resultBoxed :
      Direct.isObjectType signature.callee.declaration.type = false →
        ScalarLocal directContext declaration.fvarId)
    (tokenFresh : token.name ≠ declaration.fvarId.name)
    (flagFresh : flag.name ≠ declaration.fvarId.name)
    (maskedFresh : ∀ other ∈ masked, other.name ≠ declaration.fvarId.name)
    (bounded : 1 + (headroom + signature.cost) < 2 ^ 31)
    {state : CertiLean.Runtime.State}
    (holds : ResetReuseEntryHeld directContext frame held masked indices size token flag state)
    (boxed : ObjectLocalsBoxed directContext held state)
    (fits : CountsFit (headroom + signature.cost) state)
    (execution : Exec (Runtime.model primitives) joins state (.let declaration rest) outcome) :
    ∃ later : CertiLean.Runtime.State,
      ResetReuseEntryHeld directContext frame (declaration.fvarId :: kept) masked indices size
        token flag later ∧
      ObjectLocalsBoxed directContext (declaration.fvarId :: kept) later ∧
      CountsFit headroom later ∧ Exec (Runtime.model primitives) joins later rest outcome := by
  obtain ⟨evaluatedState, value, evaluation, nextExecution⟩ :=
    (Exec.let_iff _ _ _ _ _ _).mp execution
  rw [callLet.value_eq] at evaluation
  obtain ⟨values, argumentsEvaluation, called⟩ := Source.evalLet_fap_inv evaluation
  have flags_eq : signatureFlagsCosts signatures callLet.name =
      some (signature.callee.declaration.params.toList.map (·.borrow), signature.cost) := by
    simp [signatureFlagsCosts, signature_eq]
  have objects_eq := signatureObjects_of_eq signature_eq
  have boxedArguments :
      CertiLean.Runtime.ObjectArgumentsBoxed
        (signatureObjects signatures callLet.name).1 values := by
    rw [objects_eq]
    refine CallParameterTypes.objectArgumentsBoxed (boxed.subset ownedIds) parameterTypes ?_
      argumentsEvaluation
    intro id member
    rw [arguments_eq] at member
    obtain ⟨other, otherMember, same⟩ := List.mem_map.mp member
    cases same
    exact otherMember
  rw [arguments_eq] at argumentsEvaluation
  have resultLocal : (signatureObjects signatures callLet.name).2 = false →
      ScalarLocal directContext declaration.fvarId := by
    rw [objects_eq]
    exact resultBoxed
  obtain ⟨nextHeld, reads, nextFits, resultValue⟩ :=
    holds.callWithReads contract around flags_eq consumed_eq ownedIds reorder fits
      argumentsEvaluation boxedArguments bounded called resultLocal fresh tokenFresh flagFresh
      maskedFresh
  refine ⟨_, nextHeld, ?_, nextFits, nextExecution⟩
  exact ((boxed.of_read reads).subset fun _ member =>
    reorder.symm.subset (List.mem_append_right _ member)).write
    (by
      intro scalar type isScalar lookup
      cases objectResult : (signatureObjects signatures callLet.name).2
      · exact resultLocal objectResult type lookup
      · exact absurd isScalar (resultValue objectResult scalar))

/-- **The source run of the call `let`s and boxed scalar `let`s before a reuse switch.** For
every program, set of signatures, primitive set whose calls have the ownership contract at the
signatures (`contract`) and beside a reuse cell (`around`), frame, list of masked locals and their
positions, size of the reuse cell, token, flag, join environment and continuation `inner`: every
run of the `let`s `lets` of `ResetBodyReady … held lets held' cost` followed by `inner`, from a
state of `ResetReuseEntryHeld` at the owned locals `held`, with these locals boxed and room for
`headroom + cost`, continues with a run of `inner` to the same outcome from a state of
`ResetReuseEntryHeld` at `held'`, with these locals boxed and room for `headroom`, when no `let`
binds the name of the token, the flag or a masked local (`namesFresh`) and
`1 + (headroom + cost) < 2 ^ 31`. A call `let` is `ResetReuseEntryHeld.callLetRun`; a boxed
scalar `let` is `ResetReuseEntryHeld.writeOwned` of a tagged value. -/
theorem resetBodyRun
    (contract :
      CertiLean.Runtime.CallContract (signatureFlagsCosts signatures)
        (signatureObjects signatures) primitives.call)
    (around :
      CertiLean.Runtime.CallContractAround (signatureFlagsCosts signatures)
        (signatureObjects signatures) primitives.call)
    {frame : List CertiLean.Runtime.Value} {masked : List FVarId} {indices : List Nat}
    {size headroom : Nat} {token flag : FVarId} {joins : JoinEnv} {inner : Code .impure}
    {outcome : ExecResult (Runtime.model primitives)}
    {held held' : List FVarId} {lets : List (LetDecl .impure)} {cost : Nat}
    (calls :
      ResetBodyReady certified program runtime directContext caller signatures held lets held'
        cost)
    (namesFresh :
      ∀ declaration ∈ lets, token.name ≠ declaration.fvarId.name ∧
        flag.name ≠ declaration.fvarId.name ∧
        ∀ other ∈ masked, other.name ≠ declaration.fvarId.name)
    (bounded : 1 + (headroom + cost) < 2 ^ 31)
    {state : CertiLean.Runtime.State}
    (holds : ResetReuseEntryHeld directContext frame held masked indices size token flag state)
    (boxed : ObjectLocalsBoxed directContext held state)
    (fits : CountsFit (headroom + cost) state)
    (execution :
      Exec (Runtime.model primitives) joins state
        (lets.foldr (fun declaration code => .let declaration code) inner) outcome) :
    ∃ later : CertiLean.Runtime.State,
      ResetReuseEntryHeld directContext frame held' masked indices size token flag later ∧
      ObjectLocalsBoxed directContext held' later ∧ CountsFit headroom later ∧
      Exec (Runtime.model primitives) joins later inner outcome := by
  induction calls generalizing state with
  | nil => exact ⟨state, holds, boxed, fits, execution⟩
  | @call held consumed kept held' declaration lets signature ids cost callLet signature_eq
      arguments_eq parameterTypes _ consumed_eq ownedIds reorder fresh resultBoxed _ restRun =>
      obtain ⟨tokenFresh, flagFresh, maskedFresh⟩ := namesFresh declaration List.mem_cons_self
      have callFits : CountsFit (headroom + cost + signature.cost) state := by
        rwa [show headroom + cost + signature.cost = headroom + (signature.cost + cost) by omega]
      obtain ⟨later, nextHeld, nextBoxed, nextFits, nextExecution⟩ :=
        ResetReuseEntryHeld.callLetRun contract around callLet signature_eq arguments_eq
          parameterTypes consumed_eq ownedIds reorder fresh resultBoxed tokenFresh flagFresh
          maskedFresh (by omega) holds boxed callFits execution
      exact restRun
        (fun declaration member => namesFresh declaration (List.mem_cons_of_mem _ member))
        (by omega) nextHeld nextBoxed nextFits nextExecution
  | boxedScalar valueShape fit objectType fresh _ restRun =>
      obtain ⟨evaluatedState, value, evaluation, nextExecution⟩ :=
        (Exec.let_iff _ _ _ _ _ _).mp execution
      obtain ⟨rfl, rfl⟩ := valueShape.evalLet_result evaluation
      obtain ⟨tokenFresh, flagFresh, maskedFresh⟩ := namesFresh _ List.mem_cons_self
      exact restRun
        (fun declaration member => namesFresh declaration (List.mem_cons_of_mem _ member))
        bounded
        (holds.writeOwned fresh maskedFresh tokenFresh flagFresh (by nofun)
          fun same _ => by cases same)
        (boxed.write fun same _ => by cases same) fits nextExecution

/-- **The source run of the steps before a reuse switch.** For every program, set of signatures,
primitive set whose decrements refine the concrete ones (`refinement`), whose literal step is the
concrete one (`literalRefinement`) and whose calls have the ownership contract at the signatures
(`contract`) and beside a reuse cell (`around`), frame, list of masked locals and their positions,
size of the reuse cell, token, flag, join environment, continuation `inner` and list of locals
`known`: every run of the code `code` of
`ResetHeldReady … signatures token flag masked inner known held code held' cost` from a state of
`ResetReuseEntryHeld` at the owned locals `held`, with these locals boxed and room for
`headroom + cost`, continues with a run of `inner` to the same outcome from a state of
`ResetReuseEntryHeld` at `held'`, with these locals boxed and room for `headroom`, when
`1 + (headroom + cost) < 2 ^ 31`. A call `let` is `ResetReuseEntryHeld.callLetRun`; a release is
`ResetReuseEntryHeld.decrement` and `CountsFit.decrement`; an `inc` of an owned local or of a
field projection of one is `ResetReuseEntryHeldCells.incrementReach` and `CountsFit.increment`
(the projected value is a synchronous child of the object of an owned local, `HeldReach`); a scalar
literal `let` and the projection keep the owned locals (`ResetReuseEntryHeld.writeFresh`); scalar
and machine-word stores keep the fact and the counts (`ResetReuseEntryHeldCells.scalarSet`,
`.usizeSet`); a constructor `let` is `ResetReuseEntryHeldCells.constructorLetBoxed` with
`CountsFit.allocateConstructor`; a boxed scalar `let`, a `Nat` literal `let` and a tagged box bind
a tagged value (`ResetReuseEntryHeld.writeOwned`). The locals of `known` are not used: the source
run of a store needs no count of its object. -/
theorem resetHeldRun
    (refinement : CertiLean.Runtime.DecrementRefinement primitives)
    (literalRefinement : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (contract :
      CertiLean.Runtime.CallContract (signatureFlagsCosts signatures)
        (signatureObjects signatures) primitives.call)
    (around :
      CertiLean.Runtime.CallContractAround (signatureFlagsCosts signatures)
        (signatureObjects signatures) primitives.call)
    {frame : List CertiLean.Runtime.Value} {masked : List FVarId} {indices : List Nat}
    {size headroom : Nat} {token flag : FVarId} {joins : JoinEnv} {inner : Code .impure}
    {outcome : ExecResult (Runtime.model primitives)}
    {known held held' : List FVarId} {code : Code .impure} {cost : Nat}
    (steps :
      ResetHeldReady (runtimeHeader := runtimeHeader) certified program runtime primitives
        directContext caller signatures token flag masked inner known held code held' cost)
    (bounded : 1 + (headroom + cost) < 2 ^ 31)
    {state : CertiLean.Runtime.State}
    (holds : ResetReuseEntryHeld directContext frame held masked indices size token flag state)
    (boxed : ObjectLocalsBoxed directContext held state)
    (fits : CountsFit (headroom + cost) state)
    (execution : Exec (Runtime.model primitives) joins state code outcome) :
    ∃ later : CertiLean.Runtime.State,
      ResetReuseEntryHeld directContext frame held' masked indices size token flag later ∧
      ObjectLocalsBoxed directContext held' later ∧ CountsFit headroom later ∧
      Exec (Runtime.model primitives) joins later inner outcome := by
  induction steps generalizing state with
  | done => exact ⟨state, holds, boxed, fits, execution⟩
  | @call _ held consumed kept held' declaration code signature ids cost callLet signature_eq
      arguments_eq parameterTypes _ consumed_eq ownedIds reorder fresh resultBoxed _ tokenFresh
      flagFresh maskedFresh _ ih =>
      have callFits : CountsFit (headroom + cost + signature.cost) state := by
        rwa [show headroom + cost + signature.cost = headroom + (signature.cost + cost) by omega]
      obtain ⟨later, nextHeld, nextBoxed, nextFits, nextExecution⟩ :=
        ResetReuseEntryHeld.callLetRun contract around callLet signature_eq arguments_eq
          parameterTypes consumed_eq ownedIds reorder fresh resultBoxed tokenFresh flagFresh
          maskedFresh (by omega) holds boxed callFits execution
      exact ih (by omega) nextHeld nextBoxed nextFits nextExecution
  | boxedScalar valueShape _ _ fresh tokenFresh flagFresh maskedFresh _ ih =>
      obtain ⟨evaluatedState, value, evaluation, nextExecution⟩ :=
        (Exec.let_iff _ _ _ _ _ _).mp execution
      obtain ⟨rfl, rfl⟩ := valueShape.evalLet_result evaluation
      exact ih bounded
        (holds.writeOwned fresh maskedFresh tokenFresh flagFresh (by nofun)
          fun same _ => by cases same)
        (boxed.write fun same _ => by cases same) (fits.write _ _) nextExecution
  | @dec _ held kept held' objectId check code cost reorder _ ih =>
      obtain ⟨value, later, read, step, nextExecution⟩ :=
        (Exec.decrement_iff _ _ _ _ _ _ _ _ _ _).mp execution
      have read : state.read objectId = some value := read
      have step := refinement.decrement step
      exact ih bounded (ResetReuseEntryHeld.decrement holds reorder read step)
        ((boxed.of_read step.preserves_read).subset fun _ member =>
          reorder.symm.subset (List.mem_cons_of_mem _ member))
        (fits.decrement step) nextExecution
  | @inc _ held held' objectId count check code cost member _ _ ih =>
      obtain ⟨value, later, read, step, nextExecution⟩ :=
        (Exec.increment_iff _ _ _ _ _ _ _ _ _).mp execution
      have read : state.read objectId = some value := read
      have room : CountsFit count state := fits.mono (by omega)
      have incFits : CountsFit (headroom + cost + count) state := by
        rwa [show headroom + cost + count = headroom + (count + cost) by omega]
      exact ih (by omega)
        (ResetReuseEntryHeld.incrementReach holds read step (Or.inl member)
          fun address object references _ lookup single => by
            have own := room address object lookup
            rw [single] at own
            exact own)
        (boxed.increment read step) (incFits.increment step) nextExecution
  | @projectionInc _ held held' declaration index holder count check code cost valueShape _
      member fresh tokenFresh flagFresh maskedFresh _ _ ih =>
      obtain ⟨evaluatedState, value, evaluation, incExecution⟩ :=
        (Exec.let_iff _ _ _ _ _ _).mp execution
      rw [valueShape] at evaluation
      obtain ⟨object, holderRead, projection⟩ :=
        (EvalLet.objectProjection_iff _ _ _ _ _ _ _).mp evaluation
      rcases projection with ⟨lookup, payload, field⟩
      have holderRead : state.read holder = some (.heap _) := holderRead
      obtain ⟨incValue, later, read, step, nextExecution⟩ :=
        (Exec.increment_iff _ _ _ _ _ _ _ _ _).mp incExecution
      have read :
          (state.write declaration.fvarId value).read declaration.fvarId = some incValue := read
      have written : (state.write declaration.fvarId value).read declaration.fvarId =
          some value :=
        (CertiLean.Runtime.State.read_write _ _ _ _).trans
          (ite_eq_left_of_eq_true _ _ (eq_true rfl))
      have reach : HeldReach held declaration.fvarId (state.write declaration.fvarId value) :=
        Or.inr ⟨holder, member, _, _, _, _,
          (CertiLean.Runtime.State.read_write_of_name_ne _ _ _ _ (fresh holder member)).trans
            holderRead,
          lookup, by rw [payload] <;> rfl, written, List.mem_of_getElem? field⟩
      have room : CountsFit count (state.write declaration.fvarId value) :=
        (fits.write _ _).mono (by omega)
      have incFits :
          CountsFit (headroom + cost + count) (state.write declaration.fvarId value) := by
        rw [show headroom + cost + count = headroom + (count + cost) by omega]
        exact fits.write _ _
      exact ih (by omega)
        (ResetReuseEntryHeld.incrementReach
          (holds.writeFresh fresh maskedFresh tokenFresh flagFresh) read step reach
          fun address object references _ lookup single => by
            have own := room address object lookup
            rw [single] at own
            exact own)
        ((boxed.write_fresh fresh).increment read step) (incFits.increment step) nextExecution
  | scalarLiteral valueShape isScalar fresh tokenFresh flagFresh maskedFresh _ ih =>
      obtain ⟨evaluatedState, value, evaluation, nextExecution⟩ :=
        (Exec.let_iff _ _ _ _ _ _).mp execution
      obtain ⟨rfl, -⟩ := scalarLiteralLet_unheaped literalRefinement valueShape isScalar evaluation
      exact ih bounded (holds.writeFresh fresh maskedFresh tokenFresh flagFresh)
        (boxed.write_fresh fresh) (fits.write _ _) nextExecution
  | scalarSet _ _ _ _ _ ih =>
      obtain ⟨_, _, _, -, -, step, nextExecution⟩ :=
        (Exec.scalarSet_iff _ _ _ _ _ _ _ _ _ _).mp execution
      exact ih bounded (ResetReuseEntryHeldCells.scalarSet holds step)
        (boxed.of_read (by cases step; intro id; rfl)) (fits.scalarSet step) nextExecution
  | usizeSet _ _ _ _ ih =>
      obtain ⟨_, _, _, -, -, step, nextExecution⟩ :=
        (Exec.usizeSet_iff _ _ _ _ _ _ _ _).mp execution
      exact ih bounded (ResetReuseEntryHeldCells.usizeSet holds step)
        (boxed.of_read (by cases step; intro id; rfl)) (fits.usizeSet step) nextExecution
  | constructor valueShape arguments_eq reference objectTypes reorder fresh tokenFresh flagFresh
      maskedFresh _ ih =>
      obtain ⟨evaluatedState, value, evaluation, nextExecution⟩ :=
        (Exec.let_iff _ _ _ _ _ _).mp execution
      obtain ⟨moved, movedBoxed⟩ := ResetReuseEntryHeldCells.constructorLetBoxed (cells := [])
        valueShape arguments_eq reference objectTypes reorder (fun _ member => member) id fresh
        maskedFresh tokenFresh flagFresh (fun _ member => nomatch member) holds boxed evaluation
      have shaped := evaluation
      rw [valueShape] at shaped
      obtain ⟨values, -, rfl, rfl⟩ := EvalLet.referenceConstructor_eq reference shaped
      exact ih bounded moved movedBoxed ((fits.allocateConstructor bounded _ _).write _ _)
        nextExecution
  | @natural _ held held' declaration code literal cost valueShape range _ _ fresh tokenFresh
      flagFresh maskedFresh _ ih =>
      obtain ⟨evaluatedState, value, evaluation, nextExecution⟩ :=
        (Exec.let_iff _ _ _ _ _ _).mp execution
      have small : literal < CertiLean.Runtime.smallNatBound RuntimeLimits.lean64 := by
        rw [CertiLean.Runtime.smallNatBound_lean64]
        exact Nat.lt_trans range (by decide)
      rw [valueShape] at evaluation
      obtain ⟨rfl, rfl⟩ :=
        CertiLean.EmitC.Simulation.naturalImmediateSourceResult literalRefinement small
          evaluation
      exact ih bounded
        (holds.writeOwned fresh maskedFresh tokenFresh flagFresh (by nofun)
          fun same _ => by cases same)
        (boxed.write fun same _ => by cases same) (fits.write _ _) nextExecution
  | taggedBox facts valueShape tagged fresh tokenFresh flagFresh maskedFresh _ ih =>
      obtain ⟨evaluatedState, value, evaluation, nextExecution⟩ :=
        (Exec.let_iff _ _ _ _ _ _).mp execution
      obtain ⟨_, _, boxedStep⟩ := (EvalLet.box_iff _ _ _ _ _ _ _).mp (valueShape ▸ evaluation)
      cases facts.boxing.box _ _ _ _ _ boxedStep <;>
        first
        | exact absurd tagged (by decide)
        | exact ih bounded
            (holds.writeOwned fresh maskedFresh tokenFresh flagFresh (by nofun)
              fun same _ => by cases same)
            (boxed.write fun same _ => by cases same) (fits.write _ _) nextExecution

/-- **The source run of a covered reset block with calls before its reuse switch, up to the reuse
body.** For every program, set of signatures, primitive set whose decrements refine the concrete
ones (`refinement`) and whose calls have the ownership contract at the signatures (`contract`) and
beside a reuse cell (`around`), frame, join environment, list of owned locals and headroom and
cost with `1 + (headroom + cost) < 2 ^ 31` (`bounded`): every run of the reset block
`jp resetjp t f := (lets; callLets; jp reusejp z := body; cases f ...); next` with the source
premises of the `resetReuseCalls` case of `CoveredJoinsReadyWith` (the reset switch `sw` that
`resetSwitchOf?` reads from `next`, the `let`s of `ResetLets`, the call `let`s and boxed scalar
`let`s of `ResetBodyReady` from `masked' ++ owned'` to `held` at the cost `cost`, which bind no
name of `t`, `f` or a masked local, the reuse switch `rsw` on `held` that `reuseSwitchOf?` reads,
whose arms jump to `reusejp`, and the locals and positions of its arms), from a state of the entry
fact of that case with room for `headroom + cost + masked.length`, is a run of `body` to the same
outcome from a state of the covered fact of `z :: restOwned` with room for `headroom`, in the join
environment that contains both join declarations. It is `resetEntryRun`, `resetLetsRun`,
`resetBodyRun`, then `reuseHeldRun` at `held`. -/
theorem resetReuseCallsRun
    (refinement : CertiLean.Runtime.DecrementRefinement primitives)
    (contract :
      CertiLean.Runtime.CallContract (signatureFlagsCosts signatures)
        (signatureObjects signatures) primitives.call)
    (around :
      CertiLean.Runtime.CallContractAround (signatureFlagsCosts signatures)
        (signatureObjects signatures) primitives.call)
    {joins : JoinEnv} {fuel : Nat} {decl : FunDecl .impure} {next : Code .impure}
    {sw : Source.Ownership.ResetSwitch} {token flag : Param .impure}
    {frame : List CertiLean.Runtime.Value} {owned : List FVarId} {indices : List Nat}
    {headroom cost : Nat} {reuseJoin : FunDecl .impure} {typeName : Name} {resultType : Expr}
    {alternatives : List (Alt .impure)} {rsw : Source.Ownership.ReuseSwitch} {reuseFuel : Nat}
    {z : Param .impure} {consumed restOwned : List FVarId} {pairs : List (FVarId × Nat)}
    {lets callLets : List (LetDecl .impure)} {masked' owned' held : List FVarId}
    {indices' : List Nat}
    {state : CertiLean.Runtime.State} {outcome : ExecResult (Runtime.model primitives)}
    (bounded : 1 + (headroom + cost) < 2 ^ 31)
    (switch : Source.Ownership.resetSwitchOf? fuel decl next = some sw)
    (value :
      decl.value = lets.foldr (fun declaration code => .let declaration code)
        (callLets.foldr (fun declaration code => .let declaration code)
          (.jp reuseJoin (.cases (.mk typeName resultType flag.fvarId ⟨alternatives⟩)))))
    (chain :
      ResetLets directContext token.fvarId flag.fvarId lets sw.masked indices owned masked'
        indices' owned')
    (literals : ResetLiterals primitives runtimeHeader lets)
    (calls :
      ResetBodyReady certified program runtime directContext caller signatures
        (masked' ++ owned') callLets held cost)
    (namesFresh :
      ∀ declaration ∈ callLets, token.fvarId.name ≠ declaration.fvarId.name ∧
        flag.fvarId.name ≠ declaration.fvarId.name ∧
        ∀ other ∈ masked', other.name ≠ declaration.fvarId.name)
    (params : decl.params.toList = [token, flag])
    (typed : Source.Ownership.resetArmsTyped next = true)
    (releasedFresh : ∀ pair ∈ sw.released, sw.origin.name ≠ pair.1.name ∧
      ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ pair.1.name)
    (checkReleased : ∀ pair ∈ sw.released, pair.1.name ≠ sw.check.name)
    (checkFresh : ∀ other ∈ sw.masked ++ owned, other.name ≠ sw.check.name)
    (tokenFresh : ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ token.fvarId.name)
    (flagFresh : ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ flag.fvarId.name)
    (distinct : token.fvarId.name ≠ flag.fvarId.name)
    (reuseSwitch :
      Source.Ownership.reuseSwitchOf? reuseFuel token.fvarId alternatives = some rsw)
    (reuseTarget : rsw.target = reuseJoin.fvarId)
    (reuseParams : reuseJoin.params.toList = [z])
    (reference : ¬(rsw.info.size = 0 && rsw.info.usize = 0 && rsw.info.ssize = 0))
    (consumedArgs : rsw.args = consumed.map fun id => (.fvar id : Arg .impure))
    (consumedTypes :
      ∀ id ∈ consumed, ∃ type, directContext.localType id = some type ∧
        Direct.isObjectType type = true)
    (slowReorder : held.Perm (consumed ++ restOwned))
    (allocFresh : ∀ other ∈ restOwned, other.name ≠ rsw.alloc.fvarId.name)
    (keptPairs : ∀ pair ∈ pairs, pair ∈ masked'.zip indices')
    (storedPositions :
      (rsw.stores.map Prod.fst ++ pairs.map Prod.snd).Perm (List.range sw.size))
    (fastReorder :
      (reuseStoredLocals rsw.stores ++ (pairs.map Prod.fst ++ restOwned)).Perm held)
    (zFresh : ∀ other ∈ restOwned, other.name ≠ z.fvarId.name)
    (holds : CoveredFact frame (sw.origin :: owned) state ∧
      ResetPositions sw.origin sw.released sw.masked indices state ∧
      ObjectLocalsBoxed directContext (sw.masked ++ owned) state)
    (fits : CountsFit (headroom + cost + sw.masked.length) state)
    (execution : Exec (Runtime.model primitives) joins state (.jp decl next) outcome) :
    ∃ bodyState : CertiLean.Runtime.State,
      CoveredFact frame (z.fvarId :: restOwned) bodyState ∧ CountsFit headroom bodyState ∧
        Exec (Runtime.model primitives) ((joins.insert decl).insert reuseJoin) bodyState
          reuseJoin.value outcome := by
  obtain ⟨atEntry, entry, boxed, -, entryFits, entryExecution⟩ :=
    resetEntryRun refinement switch params typed releasedFresh checkReleased checkFresh
      tokenFresh flagFresh distinct holds fits execution
  rw [value] at entryExecution
  obtain ⟨later, laterEntry, laterBoxed, laterFits, laterExecution⟩ :=
    resetLetsRun bounded chain literals entry boxed entryFits entryExecution
  obtain ⟨atSwitch, switchEntry, -, switchFits, switchExecution⟩ :=
    resetBodyRun contract around calls namesFresh bounded laterEntry laterBoxed laterFits
      laterExecution
  exact reuseHeldRun (by omega) reuseSwitch reuseTarget reuseParams reference consumedArgs
    consumedTypes slowReorder allocFresh keptPairs storedPositions fastReorder zFresh switchEntry
    switchFits switchExecution

/-- Every run of a reset block `jp resetjp t f := body; next` whose continuation `next` is the
`isShared` switch on `x` (`switch`) starts from a state in which `x` reads a heap cell, for every
primitive set, join environment and outcome: `isShared` has a step only at a heap cell. -/
theorem resetSwitch_origin_heap {primitives : Runtime.Primitives} {joins : JoinEnv} {fuel : Nat}
    {decl : FunDecl .impure} {next : Code .impure} {sw : Source.Ownership.ResetSwitch}
    {state : CertiLean.Runtime.State} {outcome : ExecResult (Runtime.model primitives)}
    (switch : Source.Ownership.resetSwitchOf? fuel decl next = some sw)
    (execution : Exec (Runtime.model primitives) joins state (.jp decl next) outcome) :
    ∃ cell, state.read sw.origin = some (.heap cell) := by
  replace execution := (Exec.joinPoint_iff _ _ _ _ _ _).mp execution
  obtain ⟨_, _, letDecl, cases, fastCode, slowCode, -, rfl, -, hvalue, -⟩ :=
    Source.Ownership.resetSwitchOf?_eq_some switch
  obtain ⟨evaluated, _, heval, -⟩ := (Exec.let_iff _ _ _ _ _ _).mp execution
  rw [hvalue] at heval
  obtain ⟨value, hread, hshared⟩ := (EvalLet.isShared_iff _ _ _ _ _ _).mp heval
  have hshared : CertiLean.Runtime.IsShared value state evaluated _ := hshared
  cases hshared
  exact ⟨_, hread⟩

/-- **The source run of the `let`s and held steps of a reset block, up to the tail of its reuse
body.** For every program, set of signatures, primitive set whose decrements refine the concrete
ones (`refinement`), whose literal step is the concrete one (`literalRefinement`) and whose calls
have the ownership contract at the signatures (`contract`) and beside a reuse cell (`around`),
frame, join environment, token, flag, list of owned locals and headroom and cost with
`1 + (headroom + cost) < 2 ^ 31` (`bounded`): every run of `lets; code`, where `lets` are the `let`s
of `ResetLets` and `code` runs the steps of `ResetHeldReady` from `masked' ++ owned'` to `held` at
the cost `cost` before `jp reusejp z := body; cases f ...` (the reuse switch `rsw` on `held` that
`reuseSwitchOf?` reads, whose arms jump to `reusejp`, the locals and positions of its arms, and the
chain of stores `stores` into `z` from `body` to `reuseTail`), from a state of `ResetReuseEntry`
with the owned and masked locals boxed and room for `headroom + cost`, is a run of `reuseTail` to
the same outcome from a state of the covered fact of `z :: restOwned` with room for `headroom`, in
the join environment with the reuse join declaration. It is `resetLetsRun`, `resetHeldRun`,
`reuseHeldRun` at `held`, and the stores keep the covered fact and the counts
(`ScalarSetChain.exec_tail`, `CoveredFact.scalarSet`, `CountsFit.scalarSet` and their machine-word
forms). -/
theorem resetHeldBodyRun
    (refinement : CertiLean.Runtime.DecrementRefinement primitives)
    (literalRefinement : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (contract :
      CertiLean.Runtime.CallContract (signatureFlagsCosts signatures)
        (signatureObjects signatures) primitives.call)
    (around :
      CertiLean.Runtime.CallContractAround (signatureFlagsCosts signatures)
        (signatureObjects signatures) primitives.call)
    {joins : JoinEnv} {token flag : FVarId} {frame : List CertiLean.Runtime.Value}
    {masked owned : List FVarId} {indices : List Nat} {size headroom cost : Nat}
    {reuseJoin : FunDecl .impure} {typeName : Name} {resultType : Expr}
    {alternatives : List (Alt .impure)} {rsw : Source.Ownership.ReuseSwitch} {reuseFuel : Nat}
    {z : Param .impure} {consumed restOwned : List FVarId} {pairs : List (FVarId × Nat)}
    {lets : List (LetDecl .impure)} {code : Code .impure} {masked' owned' held : List FVarId}
    {indices' : List Nat} {reuseTail : Code .impure}
    {state : CertiLean.Runtime.State} {outcome : ExecResult (Runtime.model primitives)}
    (bounded : 1 + (headroom + cost) < 2 ^ 31)
    (chain : ResetLets directContext token flag lets masked indices owned masked' indices' owned')
    (literals : ResetLiterals primitives runtimeHeader lets)
    (steps :
      ResetHeldReady (runtimeHeader := runtimeHeader) certified program runtime primitives
        directContext caller signatures token flag masked'
        (.jp reuseJoin (.cases (.mk typeName resultType flag ⟨alternatives⟩)))
        (lets.map (·.fvarId)) (masked' ++ owned') code held cost)
    (reuseSwitch : Source.Ownership.reuseSwitchOf? reuseFuel token alternatives = some rsw)
    (reuseTarget : rsw.target = reuseJoin.fvarId)
    (reuseParams : reuseJoin.params.toList = [z])
    (reference : ¬(rsw.info.size = 0 && rsw.info.usize = 0 && rsw.info.ssize = 0))
    (consumedArgs : rsw.args = consumed.map fun id => (.fvar id : Arg .impure))
    (consumedTypes :
      ∀ id ∈ consumed, ∃ type, directContext.localType id = some type ∧
        Direct.isObjectType type = true)
    (slowReorder : held.Perm (consumed ++ restOwned))
    (allocFresh : ∀ other ∈ restOwned, other.name ≠ rsw.alloc.fvarId.name)
    (keptPairs : ∀ pair ∈ pairs, pair ∈ masked'.zip indices')
    (storedPositions : (rsw.stores.map Prod.fst ++ pairs.map Prod.snd).Perm (List.range size))
    (fastReorder :
      (reuseStoredLocals rsw.stores ++ (pairs.map Prod.fst ++ restOwned)).Perm held)
    (zFresh : ∀ other ∈ restOwned, other.name ≠ z.fvarId.name)
    (stores : ScalarSetChain z.fvarId reuseTail reuseJoin.value)
    (holds : ResetReuseEntry directContext frame owned masked indices size token flag state)
    (boxed : ObjectLocalsBoxed directContext (masked ++ owned) state)
    (fits : CountsFit (headroom + cost) state)
    (execution :
      Exec (Runtime.model primitives) joins state
        (lets.foldr (fun declaration code => .let declaration code) code) outcome) :
    ∃ bodyState : CertiLean.Runtime.State,
      CoveredFact frame (z.fvarId :: restOwned) bodyState ∧ CountsFit headroom bodyState ∧
        Exec (Runtime.model primitives) (joins.insert reuseJoin) bodyState reuseTail outcome := by
  obtain ⟨later, laterEntry, laterBoxed, laterFits, laterExecution⟩ :=
    resetLetsRun bounded chain literals holds boxed fits execution
  obtain ⟨atSwitch, switchEntry, -, switchFits, switchExecution⟩ :=
    resetHeldRun refinement literalRefinement contract around steps bounded laterEntry laterBoxed
      laterFits laterExecution
  obtain ⟨bodyState, bodyHolds, bodyFits, bodyExecution⟩ :=
    reuseHeldRun (by omega) reuseSwitch reuseTarget reuseParams reference consumedArgs
      consumedTypes slowReorder allocFresh keptPairs storedPositions fastReorder zFresh switchEntry
      switchFits switchExecution
  obtain ⟨tailState, ⟨tailHolds, tailFits⟩, tailExecution⟩ :=
    ScalarSetChain.exec_tail
      (fact := fun source =>
        CoveredFact frame (z.fvarId :: restOwned) source ∧ CountsFit headroom source)
      (fun holds step => ⟨holds.1.scalarSet step, holds.2.scalarSet step⟩)
      (fun holds step => ⟨holds.1.usizeSet step, holds.2.usizeSet step⟩)
      stores ⟨bodyHolds, bodyFits⟩ bodyExecution
  exact ⟨tailState, tailHolds, tailFits, tailExecution⟩

/-- **The source run of a covered reset block with held steps before its reuse switch, up to the
tail of its reuse body.** For every program, set of signatures, primitive set whose decrements
refine the concrete ones (`refinement`), whose literal step is the concrete one
(`literalRefinement`) and whose calls have the ownership contract at the signatures (`contract`)
and beside a reuse cell (`around`), frame, join environment, list of owned locals and headroom and
cost with `1 + (headroom + cost) < 2 ^ 31` (`bounded`): every run of the reset block
`jp resetjp t f := (lets; code); next`, where `code` runs the steps of `ResetHeldReady` from
`masked' ++ owned'` to `held` at the cost `cost` before `jp reusejp z := body; cases f ...`, with
the source premises of the `resetReuseHeld` case of `CoveredJoinsReadyWith` (the reset switch `sw`
that `resetSwitchOf?` reads from `next`, the `let`s of `ResetLets`, the reuse switch `rsw` on
`held` that `reuseSwitchOf?` reads, whose arms jump to `reusejp`, the locals and positions of its
arms, and the chain of stores `stores` into `z` from `body` to `reuseTail`), from a state of the
entry fact of that case (the field positions asked only where `x` reads a heap cell) with room for
`headroom + cost + masked.length`, is a run of `reuseTail` to the same outcome from a state of the
covered fact of `z :: restOwned` with room for `headroom`, in the join environment that contains
both join declarations. The run of the switch reads a heap cell at `x`
(`resetSwitch_origin_heap`), so the positions hold; then it is `resetEntryRun` and
`resetHeldBodyRun`. -/
theorem resetReuseHeldRun
    (refinement : CertiLean.Runtime.DecrementRefinement primitives)
    (literalRefinement : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (contract :
      CertiLean.Runtime.CallContract (signatureFlagsCosts signatures)
        (signatureObjects signatures) primitives.call)
    (around :
      CertiLean.Runtime.CallContractAround (signatureFlagsCosts signatures)
        (signatureObjects signatures) primitives.call)
    {joins : JoinEnv} {fuel : Nat} {decl : FunDecl .impure} {next : Code .impure}
    {sw : Source.Ownership.ResetSwitch} {token flag : Param .impure}
    {frame : List CertiLean.Runtime.Value} {owned : List FVarId} {indices : List Nat}
    {headroom cost : Nat} {reuseJoin : FunDecl .impure} {typeName : Name} {resultType : Expr}
    {alternatives : List (Alt .impure)} {rsw : Source.Ownership.ReuseSwitch} {reuseFuel : Nat}
    {z : Param .impure} {consumed restOwned : List FVarId} {pairs : List (FVarId × Nat)}
    {lets : List (LetDecl .impure)} {code : Code .impure} {masked' owned' held : List FVarId}
    {indices' : List Nat} {reuseTail : Code .impure}
    {state : CertiLean.Runtime.State} {outcome : ExecResult (Runtime.model primitives)}
    (bounded : 1 + (headroom + cost) < 2 ^ 31)
    (switch : Source.Ownership.resetSwitchOf? fuel decl next = some sw)
    (value : decl.value = lets.foldr (fun declaration code => .let declaration code) code)
    (chain :
      ResetLets directContext token.fvarId flag.fvarId lets sw.masked indices owned masked'
        indices' owned')
    (literals : ResetLiterals primitives runtimeHeader lets)
    (steps :
      ResetHeldReady (runtimeHeader := runtimeHeader) certified program runtime primitives
        directContext caller signatures token.fvarId flag.fvarId masked'
        (.jp reuseJoin (.cases (.mk typeName resultType flag.fvarId ⟨alternatives⟩)))
        (lets.map (·.fvarId)) (masked' ++ owned') code held cost)
    (params : decl.params.toList = [token, flag])
    (typed : Source.Ownership.resetArmsTyped next = true)
    (releasedFresh : ∀ pair ∈ sw.released, sw.origin.name ≠ pair.1.name ∧
      ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ pair.1.name)
    (checkReleased : ∀ pair ∈ sw.released, pair.1.name ≠ sw.check.name)
    (checkFresh : ∀ other ∈ sw.masked ++ owned, other.name ≠ sw.check.name)
    (tokenFresh : ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ token.fvarId.name)
    (flagFresh : ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ flag.fvarId.name)
    (distinct : token.fvarId.name ≠ flag.fvarId.name)
    (reuseSwitch :
      Source.Ownership.reuseSwitchOf? reuseFuel token.fvarId alternatives = some rsw)
    (reuseTarget : rsw.target = reuseJoin.fvarId)
    (reuseParams : reuseJoin.params.toList = [z])
    (reference : ¬(rsw.info.size = 0 && rsw.info.usize = 0 && rsw.info.ssize = 0))
    (consumedArgs : rsw.args = consumed.map fun id => (.fvar id : Arg .impure))
    (consumedTypes :
      ∀ id ∈ consumed, ∃ type, directContext.localType id = some type ∧
        Direct.isObjectType type = true)
    (slowReorder : held.Perm (consumed ++ restOwned))
    (allocFresh : ∀ other ∈ restOwned, other.name ≠ rsw.alloc.fvarId.name)
    (keptPairs : ∀ pair ∈ pairs, pair ∈ masked'.zip indices')
    (storedPositions :
      (rsw.stores.map Prod.fst ++ pairs.map Prod.snd).Perm (List.range sw.size))
    (fastReorder :
      (reuseStoredLocals rsw.stores ++ (pairs.map Prod.fst ++ restOwned)).Perm held)
    (zFresh : ∀ other ∈ restOwned, other.name ≠ z.fvarId.name)
    (stores : ScalarSetChain z.fvarId reuseTail reuseJoin.value)
    (holds : CoveredFact frame (sw.origin :: owned) state ∧
      (∀ cell, state.read sw.origin = some (.heap cell) →
        ResetPositions sw.origin sw.released sw.masked indices state) ∧
      ObjectLocalsBoxed directContext (sw.masked ++ owned) state)
    (fits : CountsFit (headroom + cost + sw.masked.length) state)
    (execution : Exec (Runtime.model primitives) joins state (.jp decl next) outcome) :
    ∃ bodyState : CertiLean.Runtime.State,
      CoveredFact frame (z.fvarId :: restOwned) bodyState ∧ CountsFit headroom bodyState ∧
        Exec (Runtime.model primitives) ((joins.insert decl).insert reuseJoin) bodyState
          reuseTail outcome := by
  obtain ⟨covered, positions, boxed⟩ := holds
  obtain ⟨cell, read⟩ := resetSwitch_origin_heap switch execution
  obtain ⟨atEntry, entry, entryBoxed, -, entryFits, entryExecution⟩ :=
    resetEntryRun refinement switch params typed releasedFresh checkReleased checkFresh
      tokenFresh flagFresh distinct ⟨covered, positions cell read, boxed⟩ fits execution
  rw [value] at entryExecution
  exact resetHeldBodyRun refinement literalRefinement contract around bounded chain literals steps
    reuseSwitch reuseTarget reuseParams reference consumedArgs consumedTypes slowReorder allocFresh
    keptPairs storedPositions fastReorder zFresh stores entry entryBoxed entryFits entryExecution

/-- **The source run of the arms of a reset block body.** For every primitive set, context, token,
join environment that binds the names of `keep` and `delete` to these join declarations without
parameters (`keepFound`, `deleteFound`, `keepParams`, `deleteParams`), code and state: every run of
arms `code` with `ResetArmsReady directContext token keep delete code` from `state` is a run of the
body of `keep` from `state` to the same outcome, or deletes the value that `token` reads and runs
the body of `delete` from the state after the deletion: a byte `cases` block keeps the state and
runs one of its arms, which are ready. -/
theorem ResetArmsReady.exec {primitives : Runtime.Primitives} {directContext : Direct.Context}
    {token : FVarId} {keepJoin deleteJoin : FunDecl .impure} {joins : JoinEnv}
    {code : Code .impure} {state : CertiLean.Runtime.State}
    {outcome : ExecResult (Runtime.model primitives)}
    (keepFound : joins keepJoin.fvarId = some keepJoin)
    (deleteFound : joins deleteJoin.fvarId = some deleteJoin)
    (keepParams : keepJoin.params.toList = [])
    (deleteParams : deleteJoin.params.toList = [])
    (arms : ResetArmsReady directContext token keepJoin.fvarId deleteJoin.fvarId code)
    (execution : Exec (Runtime.model primitives) joins state code outcome) :
    Exec (Runtime.model primitives) joins state keepJoin.value outcome ∨
      ∃ value later, state.read token = some value ∧
        primitives.delete value state later ∧
        Exec (Runtime.model primitives) joins later deleteJoin.value outcome := by
  induction arms with
  | keep =>
      obtain ⟨declaration, values, boundState, lookup, evaluated, binding, bodyExecution⟩ :=
        (Exec.jump_iff _ _ _ _ _ _).mp execution
      obtain rfl := Option.some.inj (lookup.symm.trans keepFound)
      obtain rfl : values = [] := by cases evaluated; rfl
      rw [keepParams] at binding
      obtain rfl : state = boundState := Option.some.inj binding
      exact Or.inl bodyExecution
  | delete =>
      obtain ⟨value, later, read, delete, jumpExecution⟩ :=
        (Exec.delete_iff _ _ _ _ _ _).mp execution
      obtain ⟨declaration, values, boundState, lookup, evaluated, binding, bodyExecution⟩ :=
        (Exec.jump_iff _ _ _ _ _ _).mp jumpExecution
      obtain rfl := Option.some.inj (lookup.symm.trans deleteFound)
      obtain rfl : values = [] := by cases evaluated; rfl
      rw [deleteParams] at binding
      obtain rfl : later = boundState := Option.some.inj binding
      exact Or.inr ⟨value, later, read, delete, bodyExecution⟩
  | cases _ _ _ ih =>
      obtain ⟨_, _, body, -, -, selection, bodyExecution⟩ :=
        (Exec.cases_iff _ _ _ _ _).mp execution
      obtain ⟨alternative, member, rfl⟩ := selectAlt?_mem selection
      exact ih alternative member bodyExecution

/-- **The source run of a covered reset block with arms, up to the body it continues with.** For
every primitive set whose decrements refine the concrete ones (`refinement`), frame, join
environment, list of owned locals, headroom and conclusion `keep` that every run of the body of
`keep` from an entry state of the block implies (`keepRun`: from a state of `ResetReuseEntry` with
the owned and masked locals boxed and room for `headroom`): every run of the reset block
`jp resetjp t f := (jp keep := body; jp delete := fresh; arms); next` with the source premises of
the `resetArms` case of `CoveredJoinsReadyWith` on its entry (the reset switch `sw` that
`resetSwitchOf?` reads from `next`, the join points `keep` and `delete` without parameters and the
arms of `ResetArmsReady`), from a state of the entry fact of that case with room for
`headroom + masked.length`, gives `keep` (the arms jump to `keep`), or is a run of the body `fresh`
of `delete` from a state of the covered fact of the owned locals `masked ++ owned` with room for
`headroom` in the join environment of the three join declarations (the arms delete `t`, then jump
to `delete`). The run of the switch reads a heap cell at `x` (`resetSwitch_origin_heap`), then it is
`resetEntryRun` and `ResetArmsReady.exec`; after a deletion `ResetReuseEntryHeldCells.deleteToken`
gives the covered fact, and the deletion frees at most one cell. The `resetArms` case itself is
this lemma at `headroom + cost` with `keepRun` the run of `resetHeldBodyRun` from the body of
`keep`. -/
theorem resetArmsRun
    (refinement : CertiLean.Runtime.DecrementRefinement primitives)
    {joins : JoinEnv} {fuel : Nat} {decl : FunDecl .impure} {next : Code .impure}
    {sw : Source.Ownership.ResetSwitch} {token flag : Param .impure}
    {frame : List CertiLean.Runtime.Value} {owned : List FVarId} {indices : List Nat}
    {headroom : Nat} {keepJoin deleteJoin : FunDecl .impure} {arms : Code .impure} {keep : Prop}
    {state : CertiLean.Runtime.State} {outcome : ExecResult (Runtime.model primitives)}
    (switch : Source.Ownership.resetSwitchOf? fuel decl next = some sw)
    (value : decl.value = .jp keepJoin (.jp deleteJoin arms))
    (keepParams : keepJoin.params.toList = [])
    (deleteParams : deleteJoin.params.toList = [])
    (joinsDistinct : keepJoin.fvarId ≠ deleteJoin.fvarId)
    (armsReady :
      ResetArmsReady directContext token.fvarId keepJoin.fvarId deleteJoin.fvarId arms)
    (params : decl.params.toList = [token, flag])
    (typed : Source.Ownership.resetArmsTyped next = true)
    (releasedFresh : ∀ pair ∈ sw.released, sw.origin.name ≠ pair.1.name ∧
      ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ pair.1.name)
    (checkReleased : ∀ pair ∈ sw.released, pair.1.name ≠ sw.check.name)
    (checkFresh : ∀ other ∈ sw.masked ++ owned, other.name ≠ sw.check.name)
    (tokenFresh : ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ token.fvarId.name)
    (flagFresh : ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ flag.fvarId.name)
    (distinct : token.fvarId.name ≠ flag.fvarId.name)
    (keepRun : ∀ atEntry : CertiLean.Runtime.State,
      ResetReuseEntry directContext frame owned sw.masked indices sw.size token.fvarId
        flag.fvarId atEntry →
      ObjectLocalsBoxed directContext (sw.masked ++ owned) atEntry →
      CountsFit headroom atEntry →
      Exec (Runtime.model primitives) (((joins.insert decl).insert keepJoin).insert deleteJoin)
        atEntry keepJoin.value outcome → keep)
    (holds : CoveredFact frame (sw.origin :: owned) state ∧
      (∀ cell, state.read sw.origin = some (.heap cell) →
        ResetPositions sw.origin sw.released sw.masked indices state) ∧
      ObjectLocalsBoxed directContext (sw.masked ++ owned) state)
    (fits : CountsFit (headroom + sw.masked.length) state)
    (execution : Exec (Runtime.model primitives) joins state (.jp decl next) outcome) :
    keep ∨ ∃ bodyState : CertiLean.Runtime.State,
      CoveredFact frame (sw.masked ++ owned) bodyState ∧ CountsFit headroom bodyState ∧
        Exec (Runtime.model primitives) (((joins.insert decl).insert keepJoin).insert deleteJoin)
          bodyState deleteJoin.value outcome := by
  obtain ⟨covered, positions, boxed⟩ := holds
  obtain ⟨cell, read⟩ := resetSwitch_origin_heap switch execution
  obtain ⟨atEntry, entry, entryBoxed, erased, entryFits, entryExecution⟩ :=
    resetEntryRun refinement switch params typed releasedFresh checkReleased checkFresh
      tokenFresh flagFresh distinct ⟨covered, positions cell read, boxed⟩ fits execution
  rw [value] at entryExecution
  replace entryExecution := (Exec.joinPoint_iff _ _ _ _ _ _).mp entryExecution
  replace entryExecution := (Exec.joinPoint_iff _ _ _ _ _ _).mp entryExecution
  rcases armsReady.exec (by simp [JoinEnv.insert, joinsDistinct]) (by simp [JoinEnv.insert])
      keepParams deleteParams entryExecution with
    keepExecution | ⟨tokenValue, later, tokenRead, delete, deleteExecution⟩
  · exact Or.inl (keepRun atEntry entry entryBoxed entryFits keepExecution)
  · replace delete := refinement.delete delete
    have deleted := ResetCellsFact.nil_iff.mp
      (entry.deleteToken erased (fun _ _ member => nomatch member) tokenRead delete)
    have deleteFits : CountsFit headroom later := by
      cases delete with
      | tagged => exact entryFits
      | scalar => exact entryFits
      | heap _ =>
          exact fun _ _ found =>
            entryFits _ _ (CertiLean.Runtime.State.eraseObject_heap_some found).2
    exact Or.inr ⟨later, deleted, deleteFits, deleteExecution⟩

end CertiLean.CompCert.V318.Concrete.Runtime
