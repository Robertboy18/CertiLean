/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.IntOfNat
public import CertiLean.Contract.MallocGhost
public import CertiLean.Contract.Rows.Nat.ArithBig
public import CertiLean.Contract.Rows.Nat.Bitwise
public import CertiLean.Contract.Rows.Nat.Division
public import CertiLean.Contract.Rows.Nat.Mul
public import CertiLean.Contract.Rows.Nat.Shift
public import CertiLean.Contract.Rows.Nat.Xor
public import CertiLean.Runtime.Header.Inline.Nat.ArithDefinitions

import all CertiLean.Source.Extern
import all Init.Meta.Defs
import all Init.Prelude

/-!
# The call runs of the Nat arithmetic of `lean.h` for the source steps, under the contracts

`NatArithBig.natAdd_callReturn`, `NatArithBig.natSub_callReturn`,
`NatDivision.natDivision_callReturn`, `NatBitwise.natBitwise_callReturn` and
`NatXor.natXor_callReturn` run the Clight1 `lean_nat_add`, `lean_nat_sub`, `lean_nat_div`,
`lean_nat_land`, `lean_nat_lor` and `lean_nat_lxor` on every pair of numbers that a ghost reads
(`NatArithBig.CallReturnsNat`). This
module relates such a run of an operation of `Contract.NatArith` with a source step
(`NatArith.Stepped`: `Nat.add`, `Nat.sub`, `Nat.mul`, `Nat.div`, `Nat.land`, `Nat.lor`,
`Nat.xor`) to
that source step, for every Clight function with such a run:

* `mpzOf_of_natOf`: a pointer that a ghost reads as a number points to a block whose MPZ object
  it reads as that number, which is at least `2 ^ 63`.
* `clightCallRunAt`: under every invariant `good` at which the ghost admits the contracts and ties
  the source heap in every later memory (`reads`), which the call keeps (`keeps`) and which grows
  with a fresh MPZ object that the ghost reads (`grows`), a source step of the operation has a
  `ClightCallRunAt good` of every function that returns the number of the operation
  (`returns`). A result below `2 ^ 63` is the tagged word; a larger one is the fresh block of the
  contract call, which the final world maps the fresh source address to
  (`AllocationStateRelation.allocateFresh`). Its proof is `clightCallRunAt_ofEvaluation`, the
  same run from the literal evaluation of any number `n` that the call returns on the related
  arguments, the instance at two arguments of `clightCallRunAt_ofLiteral` (every list of
  arguments, and a call that returns past a memory related to a later source state,
  `CallReturnsNatAfter`).
* `literalReturn`: the end of such a run, from a memory past the call that the ghost reads as `n`:
  a world extending the one of the call relates the final source state to it and the result to the
  returned value, for an internal call (`clightCallRunAt_ofLiteral`) and for an external one.
* `mpzTied_reads` and `mpzTied_grows`: the premises `reads` and `grows` at the memory-reading
  invariant `MpzTied ghost entry` at every ghost of the route (`MpzGhost.Route`), for every family
  of contracts and every MPZ object of a result; the slow paths of the `Int` arithmetic share them.
* `clightCallRunAt_mpzTied`: the instance at that invariant, where the three premises hold.
* `arguments_of_prim`, `functions` and `callsRefineAt_prim`: the typed calls of the modeled
  externs refine over the map of the source name to the function under that invariant
  (`CallsRefineAt`), for every module that declares no name with that canonical name.
* `selectedMap` and `callsRefineAt_selectedMap`: the function map of a list of kinds, each with a
  function map, and, under every invariant, the refinement of the calls over it from their
  refinement over the map of each kind; the `Nat` and the `Int` arithmetic select their kinds
  with it.

`natAdd_callReturn`, `natSub_callReturn`, `natDivision_callReturn` and
`NatMul.natMul_callReturn` give `returns` for `Nat.add`, `Nat.sub`, `Nat.div` and `Nat.mul`
(`Slice.returnsApply`), and `returns` of `Nat.mod` on the pairs whose remainder builds its result
(`Slice.modReturns`).

* `kindDefinitions_lp64`: at `LP64ClightContext.context`, the definitions of a kind of
  `NatArithClight.Kind` (`NatArithClight.kindDefinitions`) are the external of the contract of its
  slow path (`Contract.NatArith.family`), the external of `lean_nat_overflow_mul` for `.mul`
  (`lp64Overflow`), and its Clight1 body at the LP64 identifiers (`lp64Function`).
-/

@[expose] public section

namespace CertiLean.Tactic.Header.NatArithRun

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain
open CertiLean.Tactic.Header.NatArithBig

/-- `objectPointer headerIds` is the `lean_object *` of the inline header (`headerIds`). -/
local notation "objectPointer" => InlineHeaderClight.objectPointerType

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}

/-- A pointer that the ghost reads as `n` points to a block whose MPZ object the ghost reads as
`n`, and `n` is at least `2 ^ 63`. -/
theorem mpzOf_of_natOf {ghost : MpzGhost} {memory : Memory.State} {block : Block} {n : Nat}
    (read : ghost.natOf memory (.pointer block Offset.zero) = some n) :
    Source.Model.bound ≤ n ∧ ghost.mpzOf memory block = some (n : Int) := by
  simp only [MpzGhost.natOf, ite_true] at read
  split at read
  · next m found =>
      split at read
      · next large =>
          cases read
          exact ⟨large, found⟩
      · cases read
  · cases read

/-- The premise `returns` of `clightCallRunAt`: the call of `function` on every `x` and `y` that
the ghost reads as `a` and `b` in every memory that preserves the blocks of `memory`, where the
ghost also admits the contracts of the family, on which the runtime returns (`op.Guard a b`),
returns `op.apply a b` (`CallReturnsNat`). -/
def ReturnsApply (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (ghost : MpzGhost) (op : Contract.NatArith) (function : Clight.Function) : Prop :=
  ∀ ⦃x y : Value⦄ ⦃a b : Nat⦄ (memory : Memory.State), op.Guard a b →
    (∀ later : Memory.State, memory.PreservesExistingBlocks later →
      Contract.NatArith.family.Admits ghost later ∧ ghost.natOf later x = some a ∧
        ghost.natOf later y = some b) →
      CallReturnsNat program runtime ghost function [x, y] memory (op.apply a b)

/-- `NatArithBig.CallReturnsNat` whose final memory preserves the blocks of a memory `dropped`
rather than those of `memory`: the call of the internal function `function` on `arguments` from
`memory` runs back to every caller with a value that the ghost reads as `n`, in a final memory that
preserves the blocks of `dropped`; from `2 ^ 63` on the value points to a block at or beyond the
frontier of `dropped` and below that of the final memory, with the count 1 at a writable location.
At `dropped = memory` it is `CallReturnsNat`; for `lean_nat_abs`, `dropped` has the count of the
argument after one increment and one drop. -/
def CallReturnsNatAfter (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (ghost : MpzGhost) (function : Clight.Function) (arguments : List Value)
    (memory dropped : Memory.State) (n : Nat) : Prop :=
  ∃ (result : Value) (finalMemory : Memory.State),
    dropped.PreservesExistingBlocks finalMemory ∧
    ghost.natOf finalMemory result = some n ∧
    (Source.Model.bound ≤ n → ∃ block : Block, result = .pointer block Offset.zero ∧
      dropped.nextBlock.toNat ≤ block.toNat ∧ block.toNat < finalMemory.nextBlock.toNat ∧
      DecRef.CountAt finalMemory block Offset.zero 1 ∧
      finalMemory.validAccess .int32 block 0 .writable = true) ∧
    ∀ (caller : Clight.Function) (target : Clight.Ident)
      (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
      (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
      (continuation : ClightSemantics.Continuation (clightModel program runtime)),
      ∃ traces, ClightSemantics.Steps (clightModel program runtime)
        (Laws.Clight1FunctionEntry program runtime)
        (.calling (.internal function) arguments
          (.call (some target) caller callerLocals callerTemps continuation) memory)
        traces
        (.executing caller .skip continuation callerLocals
          (callerTemps.set target result) finalMemory)

/--
**The return of the number of a literal evaluation.** Let a call from a memory `memory` that keeps
the `reserved` blocks valid return `resultValue` in `finalMemory` past a memory `dropped` that is
related to a source state `kept` at the world `allocation` (`droppedRelation`), where `good` holds,
which keeps the `reserved` blocks of `memory` and whose blocks `finalMemory` preserves; let the
ghost read `resultValue` in `finalMemory` as `n`, and from `2 ^ 63` on let `resultValue` point to a
block at or beyond the frontier of `dropped` and below that of `finalMemory` with the count 1 at a
writable location (`fresh`). Then for every invariant `good` with the premises `keeps` and
`grows` of `clightCallRunAt` at `kept`, the literal evaluation of `n` from `kept` to `finalState`
with the result `result` has a world extending `allocation` that relates `finalState` to
`finalMemory`, where `good` holds and which relates `result` to `resultValue`: below `2 ^ 63` the
tagged word at the world of the preserved target, from `2 ^ 63` on the fresh block, which the
final world maps the fresh source address to (`AllocationStateRelation.allocateFresh`). It is the
return of both `clightCallRunAt_ofLiteral` (an internal call) and the external calls of the
contracts.
-/
theorem literalReturn
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {ghost : MpzGhost} {projectionIds : ProjectionHeaderClight.Identifiers}
    {resultTyped : CertiLean.Runtime.Value → Prop} {result : CertiLean.Runtime.Value}
    {kept finalState : CertiLean.Runtime.State} {n : Nat}
    (keeps : ∀ ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
      ⦃memory laterMemory : Memory.State⦄,
      AllocationStateRelation projectionIds reserved allocation kept memory →
        good allocation kept memory → allocation.Extends laterAllocation →
          memory.PreservesExistingBlocks laterMemory → good laterAllocation kept laterMemory)
    (grows : ∀ ⦃n : Nat⦄, Source.Model.bound ≤ n →
      finalState = (kept.allocate (CertiLean.Runtime.HeapObject.initialMPZ n)).1 →
      ∀ ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
        ⦃memory laterMemory : Memory.State⦄,
        AllocationStateRelation projectionIds reserved allocation kept memory →
          good allocation kept memory → allocation.Extends laterAllocation →
            laterAllocation.sourceNext = allocation.sourceNext + 1 →
              memory.PreservesExistingBlocks laterMemory →
                ghost.mpzOf laterMemory (laterAllocation.embedding allocation.sourceNext) =
                  some (n : Int) →
                DecRef.CountAt laterMemory (laterAllocation.embedding allocation.sourceNext)
                  Offset.zero 1 →
                laterMemory.validAccess .int32 (laterAllocation.embedding allocation.sourceNext) 0
                  .writable = true →
                  good laterAllocation finalState laterMemory)
    (evaluation : CertiLean.Runtime.LiteralEvaluation CertiLean.RuntimeLimits.lean64
      (.nat n) kept finalState result)
    (typed : resultTyped result)
    {reserved : Block → Prop} {allocation : BlockAllocation}
    {memory dropped finalMemory : Memory.State} {resultValue : Value}
    (droppedRelation : AllocationStateRelation projectionIds reserved allocation kept dropped)
    (droppedHolds : good allocation kept dropped)
    (valid : ∀ block, reserved block → memory.validBlock block)
    (reservedDropped : memory.PreservesReservedBlocks reserved dropped)
    (preservation : dropped.PreservesExistingBlocks finalMemory)
    (reading : ghost.natOf finalMemory resultValue = some n)
    (fresh : Source.Model.bound ≤ n → ∃ block : Block, resultValue = .pointer block Offset.zero ∧
      dropped.nextBlock.toNat ≤ block.toNat ∧ block.toNat < finalMemory.nextBlock.toNat ∧
      DecRef.CountAt finalMemory block Offset.zero 1 ∧
      finalMemory.validAccess .int32 block 0 .writable = true) :
    ∃ finalAllocation : BlockAllocation, allocation.Extends finalAllocation ∧
      memory.PreservesReservedBlocks reserved finalMemory ∧
      AllocationStateRelation projectionIds reserved finalAllocation finalState finalMemory ∧
      good finalAllocation finalState finalMemory ∧
      finalAllocation.ValueRelation result resultValue ∧ resultTyped result := by
  have droppedValid : ∀ block, reserved block → dropped.validBlock block :=
    fun block member => reservedDropped.validBlock (valid block member)
  have frame : memory.PreservesReservedBlocks reserved finalMemory :=
    reservedDropped.trans (preservation.preservesReservedBlocks droppedValid)
  cases evaluation with
  | natImmediate small =>
      rw [CertiLean.Runtime.smallNatBound_lean64] at small
      have fits : n < Source.Model.bound := small
      rcases Contract.NatComparison.natOf_shape reading with ⟨w, rfl, odd, -⟩ | ⟨block, rfl⟩
      · obtain ⟨-, rfl⟩ := Contract.NatArith.tagged_of_natOf odd reading
        obtain ⟨laterAllocation, extension, -, laterRelation⟩ :=
          droppedRelation.preserveTarget preservation
        exact ⟨laterAllocation, extension, frame, laterRelation,
          keeps droppedRelation droppedHolds extension preservation,
          ⟨.tagged _ (by rw [CertiLean.Runtime.smallNatBound_lean64]; exact small), trivial⟩,
          typed⟩
      · exact absurd (mpzOf_of_natOf reading).1 (Nat.not_le.mpr fits)
  | natMPZ large =>
      rw [CertiLean.Runtime.smallNatBound_lean64] at large
      obtain ⟨block, rfl, above, below, count, writable⟩ := fresh large
      obtain ⟨-, mpz⟩ := mpzOf_of_natOf reading
      have notReserved : ¬ reserved block := fun reservedBlock => by
        have stale := droppedValid block reservedBlock
        unfold Memory.State.validBlock at stale
        omega
      obtain ⟨laterAllocation, extension, laterNext, mapped, laterRelation, allocated⟩ :=
        droppedRelation.allocateFresh preservation above below notReserved
          (CertiLean.Runtime.HeapObject.initialMPZ n)
          (CertiLean.Runtime.HeapObject.initialMPZ_valid _)
          (fun _ _ _ => by simp [CertiLean.Runtime.HeapObject.initialMPZ])
      exact ⟨laterAllocation, extension, frame, laterRelation,
        grows large rfl droppedRelation droppedHolds extension laterNext preservation
          (by rw [mapped]; exact mpz) (by rw [mapped]; exact count)
          (by rw [mapped]; exact writable),
        allocated, typed⟩

/--
**A call that returns the number of a literal evaluation refines it under every invariant that the
call keeps, on every list of arguments.** Let the call of `function` on every list of values
related to `vs`, from every memory related to `state` where `good` holds, return `n` past a memory
`dropped` (`returns`, `CallReturnsNatAfter`) that is related to a source state `kept`, where `good`
holds and which keeps the `reserved` blocks of the call memory (at `kept = state` and
`dropped = memory` it is a call with `CallReturnsNat`). Then the literal evaluation of `n` from
`kept` to `finalState` with the result `result` has a `ClightCallRunAt good` of `function` on `vs`
from `state`, for every invariant `good` with the premises `keeps` and `grows` of
`clightCallRunAt` at `kept`: a result below `2 ^ 63` is the tagged word, a larger one the fresh
block of the call, which the final world maps the fresh source address to
(`AllocationStateRelation.allocateFresh`).
-/
theorem clightCallRunAt_ofLiteral
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {function : Clight.Function} {ghost : MpzGhost}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {resultTyped : CertiLean.Runtime.Value → Prop} {vs : List CertiLean.Runtime.Value}
    {result : CertiLean.Runtime.Value} {state kept finalState : CertiLean.Runtime.State}
    {n : Nat}
    (returns : ∀ ⦃reserved : Block → Prop⦄ ⦃allocation : BlockAllocation⦄ ⦃memory : Memory.State⦄
      ⦃xs : List Value⦄,
      AllocationStateRelation projectionIds reserved allocation state memory →
        good allocation state memory → allocation.ArgumentsRelation vs xs →
          ∃ dropped : Memory.State,
            AllocationStateRelation projectionIds reserved allocation kept dropped ∧
            good allocation kept dropped ∧ memory.PreservesReservedBlocks reserved dropped ∧
            CallReturnsNatAfter program runtime ghost function xs memory dropped n)
    (keeps : ∀ ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
      ⦃memory laterMemory : Memory.State⦄,
      AllocationStateRelation projectionIds reserved allocation kept memory →
        good allocation kept memory → allocation.Extends laterAllocation →
          memory.PreservesExistingBlocks laterMemory → good laterAllocation kept laterMemory)
    (grows : ∀ ⦃n : Nat⦄, Source.Model.bound ≤ n →
      finalState = (kept.allocate (CertiLean.Runtime.HeapObject.initialMPZ n)).1 →
      ∀ ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
        ⦃memory laterMemory : Memory.State⦄,
        AllocationStateRelation projectionIds reserved allocation kept memory →
          good allocation kept memory → allocation.Extends laterAllocation →
            laterAllocation.sourceNext = allocation.sourceNext + 1 →
              memory.PreservesExistingBlocks laterMemory →
                ghost.mpzOf laterMemory (laterAllocation.embedding allocation.sourceNext) =
                  some (n : Int) →
                DecRef.CountAt laterMemory (laterAllocation.embedding allocation.sourceNext)
                  Offset.zero 1 →
                laterMemory.validAccess .int32 (laterAllocation.embedding allocation.sourceNext) 0
                  .writable = true →
                  good laterAllocation finalState laterMemory)
    (evaluation : CertiLean.Runtime.LiteralEvaluation CertiLean.RuntimeLimits.lean64
      (.nat n) kept finalState result)
    (typed : resultTyped result) :
    ClightCallRunAt good program runtime projectionIds function resultTyped vs state
      finalState result := by
  intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary relation holds valid relatedArguments _
  obtain ⟨dropped, droppedRelation, droppedHolds, reservedDropped, resultValue, finalMemory,
      preservation, reading, fresh, run⟩ := returns relation holds relatedArguments
  obtain ⟨traces, steps⟩ := run caller temporary callerLocals callerTemps continuation
  obtain ⟨finalAllocation, rest⟩ := literalReturn keeps grows evaluation typed droppedRelation
    droppedHolds valid reservedDropped preservation reading fresh
  exact ⟨resultValue, finalMemory, finalAllocation, traces, steps, rest⟩

/--
**A call that returns the number of a literal evaluation refines it under every invariant that the
call keeps.** Let `va` and `vb` represent `a` and `b` at `state`, and let the call of `function`
on every `x` and `y` related to them, that the ghost reads as `a` and `b`, return `n`
(`returns`). Then the literal evaluation of `n` from `state` to `finalState` with the result
`result` has a `ClightCallRunAt good` of `function` on `[va, vb]`, for every invariant `good` with
the premises `reads`, `keeps` and `grows` of `clightCallRunAt`, at every contract family `family`
whose admission `returns` needs and `reads` gives: `clightCallRunAt_ofLiteral` at the two related
arguments.
-/
theorem clightCallRunAt_ofEvaluation {S K : Type} {family : Contract.Family S K}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {function : Clight.Function} {ghost : MpzGhost}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {resultTyped : CertiLean.Runtime.Value → Prop} {va vb result : CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {a b n : Nat}
    (ha : Source.Model.NatRep state a va) (hb : Source.Model.NatRep state b vb)
    (returns : ∀ ⦃allocation : BlockAllocation⦄ ⦃x y : Value⦄ (memory : Memory.State),
      allocation.ValueRelation va x → allocation.ValueRelation vb y →
      (∀ later : Memory.State, memory.PreservesExistingBlocks later →
        family.Admits ghost later ∧ ghost.natOf later x = some a ∧
          ghost.natOf later y = some b) →
        CallReturnsNat program runtime ghost function [x, y] memory n)
    (reads : ∀ ⦃reserved : Block → Prop⦄ ⦃allocation : BlockAllocation⦄
      ⦃memory laterMemory : Memory.State⦄,
      AllocationStateRelation projectionIds reserved allocation state memory →
        good allocation state memory → memory.PreservesExistingBlocks laterMemory →
          family.Admits ghost laterMemory ∧
            ghost.Ties allocation state.heap laterMemory)
    (keeps : ∀ ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
      ⦃memory laterMemory : Memory.State⦄,
      AllocationStateRelation projectionIds reserved allocation state memory →
        good allocation state memory → allocation.Extends laterAllocation →
          memory.PreservesExistingBlocks laterMemory → good laterAllocation state laterMemory)
    (grows : ∀ ⦃n : Nat⦄, Source.Model.bound ≤ n →
      finalState = (state.allocate (CertiLean.Runtime.HeapObject.initialMPZ n)).1 →
      ∀ ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
        ⦃memory laterMemory : Memory.State⦄,
        AllocationStateRelation projectionIds reserved allocation state memory →
          good allocation state memory → allocation.Extends laterAllocation →
            laterAllocation.sourceNext = allocation.sourceNext + 1 →
              memory.PreservesExistingBlocks laterMemory →
                ghost.mpzOf laterMemory (laterAllocation.embedding allocation.sourceNext) =
                  some (n : Int) →
                DecRef.CountAt laterMemory (laterAllocation.embedding allocation.sourceNext)
                  Offset.zero 1 →
                laterMemory.validAccess .int32 (laterAllocation.embedding allocation.sourceNext) 0
                  .writable = true →
                  good laterAllocation finalState laterMemory)
    (evaluation : CertiLean.Runtime.LiteralEvaluation CertiLean.RuntimeLimits.lean64
      (.nat n) state finalState result)
    (typed : resultTyped result) :
    ClightCallRunAt good program runtime projectionIds function resultTyped [va, vb] state
      finalState result :=
  clightCallRunAt_ofLiteral (kept := state) (fun reserved _ memory _ relation holds related => by
      cases related with
      | cons relatedX rest =>
          cases rest with
          | cons relatedY rest =>
              cases rest
              exact ⟨memory, relation, holds,
                Memory.State.PreservesReservedBlocks.refl reserved memory,
                returns memory relatedX relatedY fun _ preserved => by
                  obtain ⟨admits, ties⟩ := reads relation holds preserved
                  exact ⟨admits, MpzGhost.natOf_of_natRep ties ha relatedX,
                    MpzGhost.natOf_of_natRep ties hb relatedY⟩⟩)
    keeps grows evaluation typed

/--
**A Clight function of an operation refines its source step under every invariant that the call
keeps.** Let `op` have a source step (`Stepped`) and the call of `function` return `op.apply a b`
on every pair of numbers that the ghost reads (`returns`). Then a source step of `op` from
`state` to `finalState` with the result `result` has a `ClightCallRunAt good` of `function`, for
every invariant `good` of the world, the source state and the memory such that:
* `reads`: at a world that `AllocationStateRelation` relates to a memory where `good` holds, the
  ghost admits the contracts of the family and ties the source heap in every memory that
  preserves the blocks of that memory;
* `keeps`: `good` at such a world gives `good` at every world that extends it, at every memory
  that preserves the blocks of that memory, with the same source state;
* `grows`: when the step allocates the MPZ object of a result `n ≥ 2 ^ 63`, `good` holds at
  the final state at every world that extends the world by one source address mapped to a block
  that the ghost reads as `n` and whose `m_rc` field is a writable location holding the count 1,
  in every memory that preserves the blocks.
`clightCallRunAt_mpzTied` is the instance at the memory-reading invariant `MpzTied`.
-/
theorem clightCallRunAt
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {op : Contract.NatArith} (stepped : op.Stepped) {function : Clight.Function}
    {ghost : MpzGhost} (returns : ReturnsApply program runtime ghost op function)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {resultTyped : CertiLean.Runtime.Value → Prop} {va vb result : CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State}
    (reads : ∀ ⦃reserved : Block → Prop⦄ ⦃allocation : BlockAllocation⦄
      ⦃memory laterMemory : Memory.State⦄,
      AllocationStateRelation projectionIds reserved allocation state memory →
        good allocation state memory → memory.PreservesExistingBlocks laterMemory →
          Contract.NatArith.family.Admits ghost laterMemory ∧
            ghost.Ties allocation state.heap laterMemory)
    (keeps : ∀ ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
      ⦃memory laterMemory : Memory.State⦄,
      AllocationStateRelation projectionIds reserved allocation state memory →
        good allocation state memory → allocation.Extends laterAllocation →
          memory.PreservesExistingBlocks laterMemory → good laterAllocation state laterMemory)
    (grows : ∀ ⦃n : Nat⦄, Source.Model.bound ≤ n →
      finalState = (state.allocate (CertiLean.Runtime.HeapObject.initialMPZ n)).1 →
      ∀ ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
        ⦃memory laterMemory : Memory.State⦄,
        AllocationStateRelation projectionIds reserved allocation state memory →
          good allocation state memory → allocation.Extends laterAllocation →
            laterAllocation.sourceNext = allocation.sourceNext + 1 →
              memory.PreservesExistingBlocks laterMemory →
                ghost.mpzOf laterMemory (laterAllocation.embedding allocation.sourceNext) =
                  some (n : Int) →
                DecRef.CountAt laterMemory (laterAllocation.embedding allocation.sourceNext)
                  Offset.zero 1 →
                laterMemory.validAccess .int32 (laterAllocation.embedding allocation.sourceNext) 0
                  .writable = true →
                  good laterAllocation finalState laterMemory)
    (step : Source.Model.Prim op.source [va, vb] state finalState result)
    (typed : resultTyped result) :
    ClightCallRunAt good program runtime projectionIds function resultTyped [va, vb] state
      finalState result := by
  obtain ⟨a, b, ha, hb, guard, evaluation⟩ := Contract.NatArith.prim_inv stepped step
  exact clightCallRunAt_ofEvaluation ha hb
    (fun _ _ _ memory _ _ reads => returns memory guard reads)
    reads keeps grows evaluation typed

/-- **The premise `reads` of `clightCallRunAt` at the ghost of the route.** At a world that
`AllocationStateRelation` relates to `memory` where `MpzTied ghost entry` holds, every ghost
`ghost` of the route (`MpzGhost.Route`) admits the contracts of every family
(`MpzGhost.Route.satisfiable`: the blocks of the entry world stay valid) and ties the source heap
(`MpzTied.of_preservesExistingBlocks`) in every memory that preserves the blocks of `memory`. -/
theorem mpzTied_reads {S K : Type} (family : Contract.Family S K)
    {ghost : MpzGhost} {entry : BlockAllocation}
    [route : ghost.Route entry] {projectionIds : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {allocation : BlockAllocation}
    {state : CertiLean.Runtime.State} {memory laterMemory : Memory.State}
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (tied : MpzTied ghost entry allocation state memory)
    (preserved : memory.PreservesExistingBlocks laterMemory) :
    family.Admits ghost laterMemory ∧
      ghost.Ties allocation state.heap laterMemory := by
  have framed := route.framed
  refine ⟨family.admits_of_satisfiable (route.satisfiable fun address below => ?_),
    (MpzTied.of_preservesExistingBlocks framed relation tied
      (BlockAllocation.Extends.refl allocation) preserved).2⟩
  rw [← tied.1.toBlock_eq below]
  apply preserved.validBlock
  unfold Memory.State.validBlock
  rw [relation.targetNext_eq]
  exact allocation.embedding.maps_below (Nat.lt_of_lt_of_le below tied.1.sourceBound)

/-- **The premise `grows` of `clightCallRunAt` at the ghost of the route.** When
`MpzTied ghost entry` holds at a world that `AllocationStateRelation` relates to `memory`, at
every ghost `ghost` of the route (`MpzGhost.Route`), it holds after the allocation of an MPZ object
holding `value` at every world that extends the world by one source address mapped to a block that
the ghost reads as `value`, in every memory that preserves the blocks: the tie carries across the
fresh object (`MpzGhost.Ties.of_mpzGrown` at `MpzGrown.allocate`). -/
theorem mpzTied_grows {object : CertiLean.Runtime.HeapObject} {value : Int}
    (holding : object.payload = .mpz value) {ghost : MpzGhost} {entry : BlockAllocation}
    [route : ghost.Route entry] {projectionIds : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {allocation laterAllocation : BlockAllocation}
    {state : CertiLean.Runtime.State} {memory laterMemory : Memory.State}
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (tied : MpzTied ghost entry allocation state memory)
    (extension : allocation.Extends laterAllocation)
    (laterNext : laterAllocation.sourceNext = allocation.sourceNext + 1)
    (preserved : memory.PreservesExistingBlocks laterMemory)
    (reading : ghost.mpzOf laterMemory
      (laterAllocation.embedding allocation.sourceNext) = some value) :
    MpzTied ghost entry laterAllocation (state.allocate object).1
      laterMemory := by
  have framed := route.framed
  refine ⟨tied.1.trans extension,
    MpzGhost.Ties.of_mpzGrown tied.2 (fun _ _ found => relation.heapAddressBelow found)
      relation.sourceNext_eq extension (MpzGrown.allocate _ _) (fun address below => ?_)
      (fun address stored storedValue above laterBelow found payload => ?_)⟩
  · have valid : memory.validBlock (allocation.embedding address) := by
      unfold Memory.State.validBlock
      rw [relation.targetNext_eq]
      exact allocation.embedding.maps_below below
    exact framed.agrees (preserved.agrees _ valid)
  · have fresh : address = state.next := by
      rw [relation.sourceNext_eq]
      rw [laterNext] at laterBelow
      exact Nat.le_antisymm (Nat.le_of_lt_succ laterBelow) above
    subst fresh
    rw [CertiLean.Runtime.State.allocate_lookup] at found
    cases found
    rw [holding] at payload
    cases payload
    rw [← relation.sourceNext_eq] at reading
    exact reading

/--
**The non-vacuity of `clightCallRunAt`: its premises hold at the ghost of the route.** At the
memory-reading invariant `MpzTied (MpzGhost.withWord entry entryHeap) entry` and the ghost
`MpzGhost.withWord entry entryHeap` (which has the frame law, `MpzGhost.withWord_framed`), every
source step of the operation has a `ClightCallRunAt` of the function: `mpzTied_reads` gives
`reads`, `MpzTied.of_preservesExistingBlocks` gives `keeps` and `mpzTied_grows` gives `grows`.
-/
theorem clightCallRunAt_mpzTied {op : Contract.NatArith} (stepped : op.Stepped)
    {function : Clight.Function} {entry : BlockAllocation} {entryHeap : CertiLean.Runtime.Heap}
    (returns : ReturnsApply program runtime (MpzGhost.withWord entry entryHeap) op function)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {resultTyped : CertiLean.Runtime.Value → Prop} {va vb result : CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State}
    (step : Source.Model.Prim op.source [va, vb] state finalState result)
    (typed : resultTyped result) :
    ClightCallRunAt (MpzTied (MpzGhost.withWord entry entryHeap) entry) program runtime
      projectionIds function resultTyped [va, vb] state finalState result :=
  clightCallRunAt stepped returns
    (fun _ _ _ _ relation tied preserved =>
      mpzTied_reads Contract.NatArith.family relation tied preserved)
    (MpzTied.of_preservesExistingBlocks (MpzGhost.withWord_framed entry entryHeap))
    (fun _ _ allocates _ _ _ _ _ relation tied extension laterNext preserved reading _ _ => by
      subst allocates
      exact mpzTied_grows rfl relation tied extension laterNext preserved reading)
    step typed

/-- A source step of an operation with one has two arguments. -/
theorem arguments_of_prim {op : Contract.NatArith} (stepped : op.Stepped)
    {arguments : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (step : Source.Model.Prim op.source arguments state finalState result) :
    ∃ va vb, arguments = [va, vb] := by
  generalize named : op.source = name at step
  cases step with
  | row call =>
    subst named
    rcases stepped with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact absurd (Source.Model.rowCall?_mem call) (by decide +kernel)
  | cAlias aliased ne _ =>
    subst named aliased
    rcases stepped with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact absurd (by decide +kernel) ne
  | uintToNat kind =>
    subst named
    rcases stepped with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact absurd (Source.ScalarKind.mem_narrowToNatNames kind) (by decide +kernel)
  | uintOfNat kind =>
    subst named
    rcases stepped with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact absurd (Source.ScalarKind.ofNatName_mem kind) (by decide +kernel)
  | intOfInt kind =>
    subst named
    rcases stepped with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact absurd (Source.ScalarKind.ofIntName_mem kind) (by decide +kernel)
  | intArith =>
    rcases stepped with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact absurd named (Source.Model.IntOp.name_ne (by decide +kernel))
  | _ =>
    first
      | exact ⟨_, _, rfl⟩
      | (rcases stepped with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact absurd named (by decide))
      | (subst named
         rcases stepped with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
           cases ‹Source.ScalarKind› <;> exact absurd ‹_ = _› (by decide +kernel))

/-- The Clight function `function` of an operation `op`: every name whose canonical name
(`Source.canonical`) is the source name of `op` maps to `function`, and no other name maps to a
function. -/
def functions (op : Contract.NatArith) (function : Clight.Function) :
    Lean.Name → Option Clight.Function :=
  fun name => if Source.canonical name = op.source then some function else none

/--
**An operation refines on the call route under every invariant at which its steps run.** For every
invariant `good` and every operation `op` with a source step, if every source step of `op` on two
arguments has a `ClightCallRunAt good` of `function` (`run`), then for every module `P` that
declares no name whose canonical name is the source name of `op` (`undeclared`), the typed calls of
the modeled externs (`Source.Model.prim`) refine over `functions op function` under `good`
(`CallsRefineAt`): a call of the source name, or of another constant with its C function
(`Source.Model.Prim.toCanonical`), keeps the locals of the caller, and `run` runs it on Clight.
-/
theorem callsRefineAt_prim_of
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {op : Contract.NatArith} (stepped : op.Stepped) {function : Clight.Function}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (run : ∀ {resultTyped : CertiLean.Runtime.Value → Prop}
      {va vb result : CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State},
      Source.Model.Prim op.source [va, vb] state finalState result → resultTyped result →
        ClightCallRunAt good program runtime projectionIds function resultTyped [va, vb] state
          finalState result)
    {P : List (Lean.Compiler.LCNF.Decl .impure)}
    (undeclared : ∀ d ∈ P, Source.canonical d.name ≠ op.source) :
    CallsRefineAt good program runtime projectionIds P (functions op function)
      Source.Model.prim := by
  intro name arguments state finalState result ⟨_, call⟩ function mapped
  unfold functions at mapped
  split at mapped
  case isFalse => cases mapped
  case isTrue named =>
    cases mapped
    have step : Source.Model.Prim op.source arguments state finalState result := by
      rw [← named]
      exact Source.Model.Prim.toCanonical call
    obtain ⟨va, vb, rfl⟩ := arguments_of_prim stepped step
    obtain ⟨_, _, -, -, -, evaluation⟩ := Contract.NatArith.prim_inv stepped step
    refine ⟨?_, run step ?_⟩
    · cases evaluation <;> exact fun _ => rfl
    · rintro ⟨d, member, declared⟩
      exact (undeclared d member (by rw [declared]; exact named)).elim

/--
**An operation refines on the call route under the memory-reading invariant.** Under the
premises of `clightCallRunAt_mpzTied`, for every module `P` that declares no name whose canonical
name is the source name of `op` (`undeclared`), the typed calls of the modeled externs
(`Source.Model.prim`) refine over `functions op function` under
`MpzTied (MpzGhost.withWord entry entryHeap) entry` (`CallsRefineAt`): `callsRefineAt_prim_of` at
`clightCallRunAt_mpzTied`, including the call that allocates an MPZ object.
-/
theorem callsRefineAt_prim {op : Contract.NatArith} (stepped : op.Stepped)
    {function : Clight.Function} {entry : BlockAllocation} {entryHeap : CertiLean.Runtime.Heap}
    (returns : ReturnsApply program runtime (MpzGhost.withWord entry entryHeap) op function)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Lean.Compiler.LCNF.Decl .impure)}
    (undeclared : ∀ d ∈ P, Source.canonical d.name ≠ op.source) :
    CallsRefineAt (MpzTied (MpzGhost.withWord entry entryHeap) entry) program runtime
      projectionIds P (functions op function) Source.Model.prim :=
  callsRefineAt_prim_of stepped (clightCallRunAt_mpzTied stepped returns) undeclared

/-- The function map of the kinds `selected`, each with the function map `map kind`: a name maps
to its function under the map of the first kind of `selected` that maps it, and no name maps to a
function under the empty list. -/
def selectedMap {κ : Type} (map : κ → Lean.Name → Option Clight.Function) :
    List κ → Lean.Name → Option Clight.Function
  | [] => fun _ => none
  | kind :: rest => fun name => (map kind name).or (selectedMap map rest name)

/-- **The calls refine over a selection.** For every invariant `good` and every list `selected`
of kinds, if the calls `calls` refine over the map `map kind` of each kind of `selected`
(`CallsRefineAt`), they refine over `selectedMap map selected` (`CallsRefineAt.or` for each
kind). -/
theorem callsRefineAt_selectedMap {κ : Type}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Lean.Compiler.LCNF.Decl .impure)}
    {map : κ → Lean.Name → Option Clight.Function}
    {calls :
      Lean.Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop} :
    ∀ {selected : List κ},
      (∀ kind ∈ selected, CallsRefineAt good program runtime projectionIds P (map kind) calls) →
      CallsRefineAt good program runtime projectionIds P (selectedMap map selected) calls
  | [], _ => by
    intro _ _ _ _ _ _ _ mapped
    exact absurd mapped (by simp [selectedMap])
  | kind :: _, each =>
    CallsRefineAt.or (each kind List.mem_cons_self)
      (callsRefineAt_selectedMap fun other member => each other (List.mem_cons_of_mem _ member))

/-- The operation of `Contract.NatArith` of a kind of `NatArithClight.Kind`. -/
def kindOp : NatArithClight.Kind → Contract.NatArith
  | .add => .add
  | .sub => .sub
  | .div => .div
  | .mod => .mod
  | .mul => .mul
  | .land => .land
  | .lor => .lor
  | .xor => .xor
  | .shiftRight => .shiftRight

/-- The identifiers of `lean_nat_add` in `LP64ClightContext.context`
(`NatArithClight.addIdentifiersIn`). -/
def lp64AddIdentifiers : NatAddClight.Identifiers where
  isScalar := LP64ClightContext.sourceIdentifier NatCompareClight.isScalarName
  unbox := LP64ClightContext.sourceIdentifier NatCompareClight.unboxName
  usizeToNat := LP64ClightContext.sourceIdentifier "lean_usize_to_nat"
  big := LP64ClightContext.sourceIdentifier NatArithClight.Kind.add.bigName
  first := LP64ClightContext.sourceIdentifier "a1"
  second := LP64ClightContext.sourceIdentifier "a2"
  firstUnboxTemporary := LP64ClightContext.sourceIdentifier "lean_header_temporary_first_unbox"
  secondUnboxTemporary := LP64ClightContext.sourceIdentifier "lean_header_temporary_second_unbox"
  sumTemporary := LP64ClightContext.sourceIdentifier "lean_header_temporary_sum"
  callTemporary := LP64ClightContext.sourceIdentifier "lean_header_temporary_call"
  firstScalarTemporary := LP64ClightContext.sourceIdentifier "lean_header_temporary_first_scalar"
  scalarsTemporary := LP64ClightContext.sourceIdentifier "lean_header_temporary_scalars"
  secondScalarTemporary :=
    LP64ClightContext.sourceIdentifier "lean_header_temporary_second_scalar"

/-- The identifiers of `lean_nat_sub` in `LP64ClightContext.context`
(`NatArithClight.subIdentifiersIn`). -/
def lp64SubIdentifiers : NatSubClight.Identifiers where
  isScalar := LP64ClightContext.sourceIdentifier NatCompareClight.isScalarName
  unbox := LP64ClightContext.sourceIdentifier NatCompareClight.unboxName
  box := LP64ClightContext.sourceIdentifier "lean_box"
  big := LP64ClightContext.sourceIdentifier NatArithClight.Kind.sub.bigName
  first := LP64ClightContext.sourceIdentifier "a1"
  second := LP64ClightContext.sourceIdentifier "a2"
  firstValue := LP64ClightContext.sourceIdentifier "n1"
  secondValue := LP64ClightContext.sourceIdentifier "n2"
  firstUnboxTemporary := LP64ClightContext.sourceIdentifier "lean_header_temporary_first_unbox"
  secondUnboxTemporary := LP64ClightContext.sourceIdentifier "lean_header_temporary_second_unbox"
  zeroTemporary := LP64ClightContext.sourceIdentifier "lean_header_temporary_zero"
  differenceTemporary := LP64ClightContext.sourceIdentifier "lean_header_temporary_difference"
  callTemporary := LP64ClightContext.sourceIdentifier "lean_header_temporary_call"
  firstScalarTemporary := LP64ClightContext.sourceIdentifier "lean_header_temporary_first_scalar"
  scalarsTemporary := LP64ClightContext.sourceIdentifier "lean_header_temporary_scalars"
  secondScalarTemporary :=
    LP64ClightContext.sourceIdentifier "lean_header_temporary_second_scalar"

/-- The identifiers of `lean_nat_div` in `LP64ClightContext.context`
(`NatArithClight.subIdentifiersIn` at `.div`): those of `lean_nat_sub` with the slow path
`lean_nat_big_div`. -/
def lp64DivIdentifiers : NatSubClight.Identifiers :=
  { lp64SubIdentifiers with
    big := LP64ClightContext.sourceIdentifier NatArithClight.Kind.div.bigName }

/-- The identifiers of `lean_nat_mod` in `LP64ClightContext.context`
(`NatArithClight.subIdentifiersIn` at `.mod`): those of `lean_nat_sub` with the slow path
`lean_nat_big_mod`. -/
def lp64ModIdentifiers : NatSubClight.Identifiers :=
  { lp64SubIdentifiers with
    big := LP64ClightContext.sourceIdentifier NatArithClight.Kind.mod.bigName }

/-- The identifiers of `lean_nat_land` in `LP64ClightContext.context`
(`NatArithClight.subIdentifiersIn` at `.land`): those of `lean_nat_sub` with the slow path
`lean_nat_big_land`. -/
def lp64LandIdentifiers : NatSubClight.Identifiers :=
  { lp64SubIdentifiers with
    big := LP64ClightContext.sourceIdentifier NatArithClight.Kind.land.bigName }

/-- The identifiers of `lean_nat_lor` in `LP64ClightContext.context`
(`NatArithClight.subIdentifiersIn` at `.lor`): those of `lean_nat_sub` with the slow path
`lean_nat_big_lor`. -/
def lp64LorIdentifiers : NatSubClight.Identifiers :=
  { lp64SubIdentifiers with
    big := LP64ClightContext.sourceIdentifier NatArithClight.Kind.lor.bigName }

/-- The identifiers of `lean_nat_lxor` in `LP64ClightContext.context`
(`NatArithClight.subIdentifiersIn` at `.xor`): those of `lean_nat_sub` with the slow path
`lean_nat_big_xor`. -/
def lp64XorIdentifiers : NatSubClight.Identifiers :=
  { lp64SubIdentifiers with
    big := LP64ClightContext.sourceIdentifier NatArithClight.Kind.xor.bigName }

/-- The identifiers of `lean_nat_shiftr` in `LP64ClightContext.context`
(`NatArithClight.shiftIdentifiersIn`): those of `lean_nat_sub` with the slow path
`lean_nat_big_shiftr` and the locals `s1`, `s2` and `r`. -/
def lp64ShiftRightIdentifiers : NatArithClight.ShiftIdentifiers where
  toIdentifiers :=
    { lp64SubIdentifiers with
      big := LP64ClightContext.sourceIdentifier NatArithClight.Kind.shiftRight.bigName
      firstValue := LP64ClightContext.sourceIdentifier "s1"
      secondValue := LP64ClightContext.sourceIdentifier "s2" }
  shifted := LP64ClightContext.sourceIdentifier "r"

/-- The identifiers of `lean_nat_mul` in `LP64ClightContext.context`
(`NatArithClight.mulIdentifiersIn`). -/
def lp64MulIdentifiers : NatMulClight.Identifiers where
  isScalar := LP64ClightContext.sourceIdentifier NatCompareClight.isScalarName
  unbox := LP64ClightContext.sourceIdentifier NatCompareClight.unboxName
  box := LP64ClightContext.sourceIdentifier "lean_box"
  big := LP64ClightContext.sourceIdentifier NatArithClight.Kind.mul.bigName
  overflow := LP64ClightContext.sourceIdentifier NatMulClight.overflowName
  first := LP64ClightContext.sourceIdentifier "a1"
  second := LP64ClightContext.sourceIdentifier "a2"
  firstValue := LP64ClightContext.sourceIdentifier "n1"
  secondValue := LP64ClightContext.sourceIdentifier "n2"
  product := LP64ClightContext.sourceIdentifier "r"
  firstUnboxTemporary := LP64ClightContext.sourceIdentifier "lean_header_temporary_first_unbox"
  secondUnboxTemporary := LP64ClightContext.sourceIdentifier "lean_header_temporary_second_unbox"
  boxTemporary := LP64ClightContext.sourceIdentifier "lean_header_temporary_box"
  overflowTemporary := LP64ClightContext.sourceIdentifier "lean_header_temporary_overflow"
  fitsTemporary := LP64ClightContext.sourceIdentifier "lean_header_temporary_fits"
  callTemporary := LP64ClightContext.sourceIdentifier "lean_header_temporary_call"
  firstScalarTemporary := LP64ClightContext.sourceIdentifier "lean_header_temporary_first_scalar"
  scalarsTemporary := LP64ClightContext.sourceIdentifier "lean_header_temporary_scalars"
  secondScalarTemporary :=
    LP64ClightContext.sourceIdentifier "lean_header_temporary_second_scalar"

/-- The Clight1 function of a kind at the LP64 identifiers. -/
def lp64Function : NatArithClight.Kind → Clight.Function
  | .add =>
    NatAddClight.clight1NatAddFunction Contract.NatComparison.objectPointer lp64AddIdentifiers
  | .sub =>
    NatSubClight.clight1NatSubFunction Contract.NatComparison.objectPointer lp64SubIdentifiers
  | .div =>
    NatArithClight.Division.div.function Contract.NatComparison.objectPointer lp64DivIdentifiers
  | .mod =>
    NatArithClight.Division.mod.function Contract.NatComparison.objectPointer lp64ModIdentifiers
  | .mul =>
    NatMulClight.function Contract.NatComparison.objectPointer NatMulClight.limit
      lp64MulIdentifiers
  | .land =>
    NatArithClight.TaggedBitwise.land.function Contract.NatComparison.objectPointer
      lp64LandIdentifiers
  | .lor =>
    NatArithClight.TaggedBitwise.lor.function Contract.NatComparison.objectPointer
      lp64LorIdentifiers
  | .xor => NatArithClight.xorFunction Contract.NatComparison.objectPointer lp64XorIdentifiers
  | .shiftRight =>
    NatArithClight.shiftRightFunction Contract.NatComparison.objectPointer
      lp64ShiftRightIdentifiers

/-- The definition of `lean_nat_overflow_mul` at its LP64 identifier: the external of the
contract `Contract.NatArith.family.entry .overflowMul`. -/
def overflowDefinition : Clight.Ident × Clight.GlobDef :=
  (LP64ClightContext.sourceIdentifier NatMulClight.overflowName, .function
    (RuntimeHeaderClight.externalFundef LP64ClightContext.context
      (Contract.NatArith.family.entry .overflowMul).spec))

/-- The externals of a kind besides its slow path at `LP64ClightContext.context`
(`NatArithClight.Kind.overflowDefinitions`): `overflowDefinition` for `.mul`, none for the other
kinds. -/
def lp64Overflow : NatArithClight.Kind → List (Clight.Ident × Clight.GlobDef)
  | .mul => [overflowDefinition]
  | _ => []

/-- At `LP64ClightContext.context`, the definitions of `kind` are the external of the contract
of its slow path, `RuntimeHeaderClight.externalFundef` of the spec of
`Contract.NatArith.family.entry (.big (kindOp kind))`, at the identifier of `kind.bigName`, the
externals `lp64Overflow kind`, and the Clight1 function `lp64Function kind` at the identifier of
`kind.symbol`. -/
theorem kindDefinitions_lp64 (kind : NatArithClight.Kind) :
    NatArithClight.kindDefinitions LP64ClightContext.context kind =
      .ok ((LP64ClightContext.sourceIdentifier kind.bigName, .function
          (RuntimeHeaderClight.externalFundef LP64ClightContext.context
            (Contract.NatArith.family.entry (.big (kindOp kind))).spec)) ::
        lp64Overflow kind ++ [(LP64ClightContext.sourceIdentifier kind.symbol,
          .function (.internal (lp64Function kind)))]) := by
  cases kind <;> rfl

/-- The identifiers of the initialization slice (`lean_box` and its parameter) that
`RuntimeHeaderClight.identifiers` builds for `LP64ClightContext.context`. -/
def lp64InitializationIds : InitializationHeaderClight.Identifiers :=
  CertiLean.EndToEnd.okValue (RuntimeHeaderClight.identifiers LP64ClightContext.context)
    (by decide +kernel)

/-- The identifiers of the literal slice (`lean_usize_to_nat`, its parameter, its temporaries
and `lean_big_usize_to_nat`) that `LiteralInlineClight.identifiers` builds for
`LP64ClightContext.context`. -/
def lp64LiteralIds : LiteralInlineClight.Identifiers :=
  CertiLean.EndToEnd.okValue (LiteralInlineClight.identifiers LP64ClightContext.context)
    (by decide +kernel)

/-- The definition of `lean_unbox` that `Slice` takes, at the identifier of
`NatCompareClight.unboxName`: in the LP64 header (`false`) the external of the contract
`Contract.unboxEntry`, in the generated-main inline header (`true`) the Clight1 body
`Clight1Header.unboxFunction` at its identifiers. -/
def unboxDefinition : Bool → Clight.GlobDef
  | false => .function
      (RuntimeHeaderClight.externalFundef LP64ClightContext.context Contract.unboxEntry.spec)
  | true => .function
      (.internal (Clight1Header.unboxFunction Program.GeneratedMainInlineHeader.identifiers))

/-- The call of `lean_unbox` at the identifier of `NatCompareClight.unboxName` from every caller
`function` with no parameter or local variable of that name, in every program with distinct
definition names that defines it by `unboxDefinition`, at every runtime that includes the
contracts of the layer: the external of `Contract.unboxEntry` (`Unbox.UnboxCall.external`) or the
Clight1 body of the inline header (`Unbox.UnboxCall.internal`). -/
theorem unboxCall_of_member (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (member : ∃ inline, (LP64ClightContext.sourceIdentifier NatCompareClight.unboxName,
      unboxDefinition inline) ∈ program.input.definitions)
    {ghost : MpzGhost} (layer : ContractLayer.Includes runtime ghost) {function : Clight.Function}
    (absent : LP64ClightContext.sourceIdentifier NatCompareClight.unboxName ∉
      (function.parameters ++ function.variables).map Prod.fst) :
    Unbox.UnboxCall program runtime function
      (LP64ClightContext.sourceIdentifier NatCompareClight.unboxName)
      (objectPointer Program.GeneratedMainInlineHeader.identifiers) := by
  obtain ⟨inline, member⟩ := member
  cases inline
  · exact .external ⟨namesNodup, member, absent⟩ layer
  · exact .internal (headerIds := Program.GeneratedMainInlineHeader.identifiers) rfl
      ⟨namesNodup, member, absent⟩

/-- The program facts of the Clight1 body of `kind` at the LP64 identifiers (`lp64Function`):
distinct definition names; the adapted external `lean_is_scalar`; the header's `lean_unbox`, the
external of `Contract.unboxEntry` or the Clight1 body of the inline header (`unboxDefinition`); the
external slow path of `kind` (`lean_nat_big_add`, `lean_nat_big_sub`, `lean_nat_big_div`,
`lean_nat_big_mod`, `lean_nat_big_mul`, `lean_nat_big_land`, `lean_nat_big_lor` or
`lean_nat_big_xor`) of its contract; and the header's `lean_usize_to_nat` (the Clight1 body over
`lp64InitializationIds` and `lp64LiteralIds`), `lean_box` (the Clight1 body over
`lp64InitializationIds`) and external `lean_big_usize_to_nat` (the contract's
`Contract.NatArith.family.entry .usizeToNat`). Only `lean_nat_add` calls `lean_usize_to_nat` and
`lean_big_usize_to_nat`, and the bodies of `lean_nat_land` and `lean_nat_lor` call neither
`lean_unbox` nor `lean_box`; the LP64 and the inline header define all of them in every program. For
`.mul`, the external `lean_nat_overflow_mul` of the contract
`Contract.NatArith.family.entry .overflowMul` (`overflowDefinition`). -/
structure Slice (program : CheckedProgram) (kind : NatArithClight.Kind) : Prop where
  namesNodup : (program.input.definitions.map Prod.fst).Nodup
  isScalarMember :
    (LP64ClightContext.sourceIdentifier NatCompareClight.isScalarName,
        .function (AdaptedHeader.isScalarFundef Contract.NatComparison.objectPointer)) ∈
      program.input.definitions
  unboxMember : ∃ inline,
    (LP64ClightContext.sourceIdentifier NatCompareClight.unboxName, unboxDefinition inline) ∈
      program.input.definitions
  bigMember :
    (LP64ClightContext.sourceIdentifier kind.bigName, .function
        (RuntimeHeaderClight.externalFundef LP64ClightContext.context
          (Contract.NatArith.family.entry (.big (kindOp kind))).spec)) ∈
      program.input.definitions
  usizeToNatMember :
    (lp64LiteralIds.usizeToNat, .function (.internal
        (Clight1.LiteralHeader.usizeToNatFunction LP64ClightContext.context
          lp64InitializationIds lp64LiteralIds))) ∈
      program.input.definitions
  boxMember :
    (lp64InitializationIds.box, .function (.internal
        (Clight1.InitializationHeader.boxFunction LP64ClightContext.context
          lp64InitializationIds))) ∈
      program.input.definitions
  bigUSizeToNatMember :
    (lp64LiteralIds.bigUSizeToNat, .function
        (RuntimeHeaderClight.externalFundef LP64ClightContext.context
          (Contract.NatArith.family.entry .usizeToNat).spec)) ∈
      program.input.definitions
  overflowMember : kind = .mul → overflowDefinition ∈ program.input.definitions

/-- The call of `lean_unbox` in the Clight1 body of `kind` at the LP64 identifiers, in every
program with the slice of `kind`, at every runtime that includes the contracts of the layer: the
external of `Contract.unboxEntry` (`Unbox.UnboxCall.external`) or the Clight1 body of the inline
header (`Unbox.UnboxCall.internal`), as the slice defines it (`unboxCall_of_member`). -/
theorem Slice.unboxCall {kind : NatArithClight.Kind} (slice : Slice program kind)
    {ghost : MpzGhost} (layer : ContractLayer.Includes runtime ghost) :
    Unbox.UnboxCall program runtime (lp64Function kind)
      (LP64ClightContext.sourceIdentifier NatCompareClight.unboxName)
      (objectPointer Program.GeneratedMainInlineHeader.identifiers) :=
  unboxCall_of_member slice.namesNodup slice.unboxMember layer (by cases kind <;> decide +kernel)

/-- **The premise `returns` from the program facts.** In every program with the slice of a kind
`kind` other than `.mod` (`Slice`), at every runtime that includes the adapted `lean_is_scalar`, the contracts of the
layer (the header's `lean_unbox`) and the contracts of `Contract.NatArith.family` at a ghost
with the frame law, the Clight1 body of `kind` at the LP64 identifiers returns the number of
its operation on every pair of numbers that the ghost reads (`ReturnsApply`): `natAdd_callReturn`,
`natSub_callReturn`, `natDivision_callReturn` and `NatMul.natMul_callReturn` with the call of
`lean_unbox` of `Slice.unboxCall`, `NatBitwise.natBitwise_callReturn` for `lean_nat_land` and
`lean_nat_lor`, `NatXor.natXor_callReturn` for `lean_nat_lxor`, and
`NatShift.natShiftRight_callReturn` for `lean_nat_shiftr` on the pairs of its `Guard`. -/
theorem Slice.returnsApply {kind : NatArithClight.Kind} (slice : Slice program kind)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost}
    (layer : ContractLayer.Includes runtime ghost)
    (contracts : ContractLayer.IncludesOf Contract.NatArith.family.entries runtime ghost)
    (framed : ghost.Framed) (ne : kind ≠ .mod) :
    ReturnsApply program runtime ghost (kindOp kind) (lp64Function kind) := by
  cases kind
  · exact fun _ _ _ _ memory _ reads =>
      natAdd_callReturn (ids := lp64AddIdentifiers)
        (headerIds := Program.GeneratedMainInlineHeader.identifiers) lp64InitializationIds
        (literalIds := lp64LiteralIds) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel)
        ⟨slice.namesNodup, slice.isScalarMember, by decide +kernel⟩
        (slice.unboxCall layer)
        ⟨slice.namesNodup, slice.usizeToNatMember, by decide +kernel⟩
        ⟨slice.namesNodup, slice.boxMember, by decide +kernel⟩
        ⟨slice.namesNodup, slice.bigUSizeToNatMember, by decide +kernel⟩
        ⟨slice.namesNodup, slice.bigMember, by decide +kernel⟩ rfl
        isScalar contracts framed memory reads
  · exact fun _ _ _ _ memory _ reads =>
      natSub_callReturn (ids := lp64SubIdentifiers)
        (headerIds := Program.GeneratedMainInlineHeader.identifiers) lp64InitializationIds
        (by decide +kernel)
        ⟨slice.namesNodup, slice.isScalarMember, by decide +kernel⟩
        (slice.unboxCall layer)
        ⟨slice.namesNodup, slice.boxMember, by decide +kernel⟩ rfl
        ⟨slice.namesNodup, slice.bigMember, by decide +kernel⟩
        isScalar contracts framed memory reads
  · exact fun _ _ _ _ memory _ reads =>
      NatDivision.natDivision_callReturn .div (ids := lp64DivIdentifiers)
        (headerIds := Program.GeneratedMainInlineHeader.identifiers) lp64InitializationIds
        (by decide +kernel)
        ⟨slice.namesNodup, slice.isScalarMember, by decide +kernel⟩
        (slice.unboxCall layer)
        ⟨slice.namesNodup, slice.boxMember, by decide +kernel⟩ rfl
        ⟨slice.namesNodup, slice.bigMember, by decide +kernel⟩
        isScalar contracts framed rfl memory reads
  · exact absurd rfl ne
  · exact fun _ _ _ _ memory _ reads =>
      NatMul.natMul_callReturn (ids := lp64MulIdentifiers)
        (headerIds := Program.GeneratedMainInlineHeader.identifiers) lp64InitializationIds
        (by decide +kernel)
        ⟨slice.namesNodup, slice.isScalarMember, by decide +kernel⟩
        (slice.unboxCall layer)
        ⟨slice.namesNodup, slice.boxMember, by decide +kernel⟩ rfl
        ⟨slice.namesNodup, slice.overflowMember rfl, by decide +kernel⟩
        ⟨slice.namesNodup, slice.bigMember, by decide +kernel⟩
        isScalar contracts framed memory reads
  · exact fun _ _ _ _ memory _ reads =>
      NatBitwise.natBitwise_callReturn .land (ids := lp64LandIdentifiers)
        (headerIds := Program.GeneratedMainInlineHeader.identifiers) (by decide +kernel)
        ⟨slice.namesNodup, slice.isScalarMember, by decide +kernel⟩
        ⟨slice.namesNodup, slice.bigMember, by decide +kernel⟩
        isScalar contracts framed memory reads
  · exact fun _ _ _ _ memory _ reads =>
      NatBitwise.natBitwise_callReturn .lor (ids := lp64LorIdentifiers)
        (headerIds := Program.GeneratedMainInlineHeader.identifiers) (by decide +kernel)
        ⟨slice.namesNodup, slice.isScalarMember, by decide +kernel⟩
        ⟨slice.namesNodup, slice.bigMember, by decide +kernel⟩
        isScalar contracts framed memory reads
  · exact fun _ _ _ _ memory _ reads =>
      NatXor.natXor_callReturn (ids := lp64XorIdentifiers)
        (headerIds := Program.GeneratedMainInlineHeader.identifiers) lp64InitializationIds
        (by decide +kernel) (by decide +kernel)
        ⟨slice.namesNodup, slice.isScalarMember, by decide +kernel⟩
        (slice.unboxCall layer)
        ⟨slice.namesNodup, slice.boxMember, by decide +kernel⟩ rfl
        ⟨slice.namesNodup, slice.bigMember, by decide +kernel⟩
        isScalar contracts framed memory reads
  · exact fun _ _ _ _ memory guard reads =>
      NatShift.natShiftRight_callReturn (ids := lp64ShiftRightIdentifiers)
        (headerIds := Program.GeneratedMainInlineHeader.identifiers) lp64InitializationIds
        (by decide +kernel)
        ⟨slice.namesNodup, slice.isScalarMember, by decide +kernel⟩
        (slice.unboxCall layer)
        ⟨slice.namesNodup, slice.boxMember, by decide +kernel⟩ rfl
        ⟨slice.namesNodup, slice.bigMember, by decide +kernel⟩
        isScalar contracts framed memory guard reads

/-- **The premise `returns` of `lean_nat_mod` from the program facts.** In every program with the
slice of `.mod`, at the runtime of `Slice.returnsApply`, the Clight1 body of `lean_nat_mod` at
the LP64 identifiers returns `a % b` on every pair of numbers that the ghost reads and whose
remainder builds its result (`Contract.NatArith.mod.effect x y = .built`):
`natDivision_callReturn` at `.mod` with the call of `lean_unbox` of `Slice.unboxCall`. -/
theorem Slice.modReturns (slice : Slice program .mod)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost}
    (layer : ContractLayer.Includes runtime ghost)
    (contracts : ContractLayer.IncludesOf Contract.NatArith.family.entries runtime ghost)
    (framed : ghost.Framed) :
    ∀ ⦃x y : Value⦄ ⦃a b : Nat⦄ (memory : Memory.State),
      Contract.NatArith.mod.effect x y = .built →
      (∀ later : Memory.State, memory.PreservesExistingBlocks later →
        Contract.NatArith.family.Admits ghost later ∧ ghost.natOf later x = some a ∧
          ghost.natOf later y = some b) →
        CallReturnsNat program runtime ghost (lp64Function .mod) [x, y] memory
          (Contract.NatArith.mod.apply a b) :=
  fun _ _ _ _ memory built reads =>
    NatDivision.natDivision_callReturn .mod (ids := lp64ModIdentifiers)
      (headerIds := Program.GeneratedMainInlineHeader.identifiers) lp64InitializationIds
      (by decide +kernel)
      ⟨slice.namesNodup, slice.isScalarMember, by decide +kernel⟩
      (slice.unboxCall layer)
      ⟨slice.namesNodup, slice.boxMember, by decide +kernel⟩ rfl
      ⟨slice.namesNodup, slice.bigMember, by decide +kernel⟩
      isScalar contracts framed built memory reads

end CertiLean.Tactic.Header.NatArithRun
