/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.CompCert.V318.Concrete.Memory.StoreStore
import CertiLean.Runtime.Contract.Increment
import CertiLean.Runtime.Contract.NatAbs
import CertiLean.Simulation.Concrete.Heap.Counts
import CertiLean.Tactic.Header.Bool
import CertiLean.Tactic.Header.IntArithRoute
import CertiLean.Tactic.Header.NatArithBig

/-!
# `lean_nat_abs` on every `Int`

On a nonnegative argument `i`, `lean_nat_abs` (lean.h:2213-2220) runs `lean_inc(i)` and then
`lean_int_to_nat(i)`, which on an MPZ object calls `lean_big_int_to_nat`, an external that consumes
its argument (`Contract.Effect.consumed`). On a count with room for one more reference the
increment and the drop of the release cancel, so the object's block holds what it held before; on
a count without room (single-threaded `2 ^ 31 - 1`, thread-shared `0x5FFFFFFF`) the increment
leaves the exact range and the field stays in the drop band
(`RefCount.Encodes.decRef_incRefN_one_of_live`), so the theorems below take the count `rc'` that
the increment and the drop leave (`rc` itself with room) and the memory with `rc'` stored in the
count (the memory itself with room).
On a negative argument, `lean_nat_abs` runs `lean_int_neg(i)` and then `lean_int_to_nat` on the
negation, which it consumes. For every program, every runtime and every ghost with the frame law
(all programs, not one example):

* `RefCount.Encodes.decRef_incRefN_one`: a count other than `stuck` with room for one more
  reference comes back after one increment and one drop (the count `1` of a fresh object among
  them);
* `RefCount.decrementNonfinal_increment_one`,
  `RefCount.decrementNonfinal_increment_one_of_not_fits` and
  `RefCount.Encodes.decRef_incRefN_one_of_live`: for every live count, one increment and one drop of
  the field encode one logical increment and one non-final decrement, which give the count back
  with room and `stuck` without;
* `Memory.functionEntry_freeLocalsAfterStore`: the cleanup of a body whose memory preserves the
  blocks of a store into a block of the caller preserves the blocks of the same store into the
  incoming memory (`Memory.State.PreservesExistingBlocks.storeExisting`,
  `Memory.LocalAllocationInvariant.ofAgreesAt_of_le`);
* `Contract.Releases.agreesAt_of_increment`: when one increment and one drop take the count `rc`
  of the object to `rc'`, the release after the increment (from any memory that agrees with the
  memory of the increment at the block) leaves the block as the store of `rc'` into the memory
  before the increment leaves it;
* `intToNat_heap_incremented_callReturn`: the call of the Clight1 `lean_int_to_nat` on such an
  object, from the memory that the increment leaves, returns a value that the ghost reads as
  `i.toNat`, in a final memory that preserves every block of that store; a large result points to
  a fresh block with the count 1 at a writable location;
* `natAbs_heap_nonnegative_callReturn`: the call of the Clight1 `lean_nat_abs` on such an object
  (`lean_box(0)`, the contract of `lean_int_lt`, `lean_inc`, then `lean_int_to_nat`) returns a
  value that the ghost reads as `i.toNat` in a final memory that preserves the blocks of the call
  memory with the argument's count after the increment and the drop
  (`NatArithRun.CallReturnsNatAfter`), at every live count, the counts without room included;
* `intToNat_consumed_callReturn`: the call of the Clight1 `lean_int_to_nat` on a value that the
  ghost reads as a nonnegative `j`, and that, when it is an object, is a valid block with the count
  1 at a writable location (the fresh result of a call), returns a value that the ghost reads as
  `j.toNat`; every other valid block stays as it was;
* `natAbs_negative_callReturn`: the call of the Clight1 `lean_nat_abs` on a value that the ghost
  reads as a negative `i` (a tagged word or an MPZ object: `lean_box(0)`, the contract of
  `lean_int_lt`, `lean_int_neg` through its return `IntArithBig.CallReturnsInt`, then
  `lean_int_to_nat` on the negation) returns a value that the ghost reads as `(-i).toNat`;
* `natAbs_tagged_nonnegative_callReturn`: the call of the Clight1 `lean_nat_abs` on a tagged word
  that the ghost reads as `i ≥ 0` returns the word (`lean_inc` of a tagged word changes no memory);
* `natAbs_callReturn`: the call of the Clight1 `lean_nat_abs` on every value that the ghost reads
  as an `Int` `i` returns a value that it reads as `i.natAbs` (`NatArithRun.CallReturnsNatAfter`,
  at the memory with the dropped count for a nonnegative object and at the call memory otherwise),
  from the three cases above;
* `negReturns_of_returnsEval`: the premise on `lean_int_neg` of the two theorems above from the
  return `IntArithRun.ReturnsEval` of a function of `lean_int_neg`, when the ghost admits the
  contracts of `Contract.IntArith.family` in every memory whose frontier is not below that of the
  call memory.

The example at the end gives the premises on `lean_int_neg` at the Clight1 `lean_int_neg` of the
LP64 lowering, from `IntArithRun.Slice.returnsEval`.
-/

namespace CertiLean.Runtime

/-- On a field `rc` that encodes a count other than `stuck` with room for one more reference
(`IncrementFits 1`), one increment and one drop give `rc` back: `rc + 1 - 1` on a count of one
thread, `rc - 1 + 1` on a thread-shared count (`lean_dec_ref_cold`), and `0` on an uncounted
object. A stuck count is excluded: its increment and drop need not give the same word back. -/
theorem RefCount.Encodes.decRef_incRefN_one {references : RefCount} {rc : Int32}
    (encodes : references.Encodes rc) (fits : references.IncrementFits 1)
    (live : references ≠ .stuck) :
    RcModel.decRef (RcModel.incRefN rc 1) = some rc := by
  rw [RcModel.incRefN_ofNat rc (k := 1) (by decide)]
  have one : (OfNat.ofNat 1 : UInt32).toInt32 = 1 := rfl
  rw [one]
  cases references with
  | uncounted =>
      simp only [RefCount.Encodes] at encodes
      subst encodes
      decide
  | singleThreaded m =>
      obtain ⟨positive, value⟩ := encodes
      simp only [RefCount.IncrementFits] at fits
      have st : RcModel.isSt rc = true := (RcModel.isSt_iff rc).mpr (by omega)
      have sum : (rc + 1).toInt = rc.toInt + 1 := by
        rw [Int32.toInt_add]
        have := Int32.le_toInt rc
        rw [Int.bmod_eq_of_le] <;> simp <;> omega
      have above : 1 < rc + 1 := by
        rw [Int32.lt_iff_toInt_lt, sum]
        simp
        omega
      simp only [st, ↓reduceIte, RcModel.decRef_of_one_lt above, Int32.add_sub_cancel]
  | multiThreaded m =>
      obtain ⟨positive, below, value⟩ := encodes
      simp only [RefCount.IncrementFits] at fits
      have st : RcModel.isSt rc = false := by
        rw [Bool.eq_false_iff]
        intro single
        have := (RcModel.isSt_iff rc).mp single
        omega
      have mt : rc.toUInt32 > RcModel.LEAN_RC_STICKY.toUInt32 :=
        (RcModel.gt_sticky_iff rc).mpr ⟨by omega, by omega⟩
      have difference : (rc - 1).toInt = rc.toInt - 1 := by
        rw [Int32.toInt_sub]
        have := Int32.le_toInt rc
        rw [Int.bmod_eq_of_le] <;> simp <;> omega
      have drop : RcModel.LEAN_RC_STICKY_DROP < rc - 1 := by
        rw [Int32.lt_iff_toInt_lt, difference, RcModel.toInt_LEAN_RC_STICKY_DROP]
        omega
      have live' : rc - 1 < -1 := by
        rw [Int32.lt_iff_toInt_lt, difference]
        simp
        omega
      simp only [st, mt, Bool.false_eq_true, ↓reduceIte, RcModel.decRef_of_live_mt drop live',
        Int32.sub_add_cancel]
  | stuck => exact absurd rfl live

/-- One increment and one non-final decrement of a live count (`RefCount.Live`) with room for one
more reference (`IncrementFits 1`) give the count back. -/
theorem RefCount.decrementNonfinal_increment_one {references : RefCount}
    (live : references.Live) (fits : references.IncrementFits 1) :
    (references.increment 1).decrementNonfinal = some references := by
  cases references with
  | uncounted => rfl
  | stuck => rfl
  | singleThreaded n =>
      simp only [RefCount.Live] at live
      simp only [RefCount.IncrementFits] at fits
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      simp only [RefCount.increment, fits, ↓reduceIte]
      rfl
  | multiThreaded n =>
      simp only [RefCount.Live] at live
      simp only [RefCount.IncrementFits] at fits
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      simp only [RefCount.increment, fits, ↓reduceIte]
      rfl

/-- One increment and one non-final decrement of a count without room for one more reference
give `stuck`: the increment leaves the exact range (`RefCount.increment`), and a stuck count
ignores the decrement. -/
theorem RefCount.decrementNonfinal_increment_one_of_not_fits {references : RefCount}
    (full : ¬ references.IncrementFits 1) :
    (references.increment 1).decrementNonfinal = some .stuck := by
  rw [RefCount.increment_eq_stuck_of_not_incrementFits full]
  rfl

/-- On a field `rc` that encodes a live count, for every count (`stuck` and a count without room
included), one increment and one drop of the field (`lean_inc`, then the `lean_dec` of
`lean_big_int_to_nat` on an object that is not released) leave a field that encodes one logical
increment and one non-final decrement of the count: the count itself when it has room
(`RefCount.decrementNonfinal_increment_one`), `stuck` otherwise
(`RefCount.decrementNonfinal_increment_one_of_not_fits`). -/
theorem RefCount.Encodes.decRef_incRefN_one_of_live {references : RefCount} {rc : Int32}
    (encodes : references.Encodes rc) (live : references.Live) :
    ∃ next rc', RcModel.decRef (RcModel.incRefN rc 1) = some rc' ∧
      (references.increment 1).decrementNonfinal = some next ∧ next.Encodes rc' := by
  have small : (1 : USize) ≤ RcModel.LEAN_RC_INC_MAX := by
    rw [USize.le_iff_toNat_le, USize.toNat_one, RcModel.toNat_LEAN_RC_INC_MAX]
    decide
  have incremented := encodes.incRefN small
  rw [USize.toNat_one] at incremented
  rcases incremented.decRef with ⟨-, final⟩ | done
  · exfalso
    cases references with
    | uncounted => cases final
    | stuck => cases final
    | singleThreaded n =>
        simp only [RefCount.Live] at live
        simp only [RefCount.increment] at final
        split at final
        · cases final
          omega
        · cases final
    | multiThreaded n =>
        simp only [RefCount.Live] at live
        simp only [RefCount.increment] at final
        split at final
        · cases final
          omega
        · cases final
  · exact done

end CertiLean.Runtime

namespace CertiLean.CompCert.V318.Concrete.Memory

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/-- **Cleanup after a store into a block of the caller.** As
`functionEntry_freeLocalsAfterPreservation`, for a later memory that preserves the blocks of the
store of `value` at a block `block` valid at entry into the body memory: the cleanup has an exact
memory, which preserves the blocks of the same store into the incoming memory. -/
theorem functionEntry_freeLocalsAfterStore (program : CheckedProgram)
    (runtime : Runtime.Interface) {function : Clight.Function} {arguments : List Value}
    {initialMemory bodyMemory laterMemory initialStored bodyStored : State}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    (entry : ClightSemantics.FunctionEntry1 (clightModel program runtime)
      (allocator program runtime) function arguments initialMemory locals temps bodyMemory)
    {chunk : Clight.MemoryChunk} {block : Block} {offset : Int} {value : Value}
    (valid : initialMemory.validBlock block)
    (initialStore : initialMemory.store chunk block offset value = some initialStored)
    (bodyStore : bodyMemory.store chunk block offset value = some bodyStored)
    (bodyPreservation : bodyStored.PreservesExistingBlocks laterMemory) :
    ∃ finalMemory,
      (clightModel program runtime).freeLocals
          ((clightModel program runtime).blocksOfLocals locals) laterMemory finalMemory ∧
      initialStored.PreservesExistingBlocks finalMemory := by
  have fresh := functionEntry_blocksOfLocalsFresh program runtime entry
  have bodyInvariant := functionEntry_localAllocationInvariant program runtime entry
  have localAgrees : ∀ {identifier localBlock type}, locals identifier = some (localBlock, type) →
      bodyMemory.AgreesAt laterMemory localBlock := by
    intro identifier localBlock type lookup
    have apart : localBlock ≠ block := fun same =>
      fresh (localBlock, 0, _)
        (List.mem_map.mpr ⟨(identifier, (localBlock, type)),
          (locals.elementsLookup identifier (localBlock, type)).mpr lookup, rfl⟩)
        (by rw [same]; exact valid)
    have below : bodyStored.validBlock localBlock := by
      have current := bodyInvariant.blockValid lookup
      unfold State.validBlock at current ⊢
      rw [State.nextBlock_store bodyStore]
      exact current
    exact (State.store_agreesAt_of_ne apart bodyStore).trans (bodyPreservation.agrees _ below)
  have laterInvariant : LocalAllocationInvariant program.composites locals laterMemory :=
    bodyInvariant.ofAgreesAt_of_le
      (by
        rw [← State.nextBlock_store bodyStore]
        exact bodyPreservation.frontierMonotone)
      localAgrees
  obtain ⟨finalMemory, freedEquation⟩ :=
    laterInvariant.freeLocalsExists (functionEntry_localBlocksInjective program runtime entry)
  obtain ⟨stored, storedEquation, storedPreservation⟩ :=
    (functionEntry_preservesExistingBlocks program runtime entry).storeExisting valid initialStore
  obtain rfl := Option.some.inj (bodyStore.symm.trans storedEquation)
  refine ⟨finalMemory, freedEquation, ?_⟩
  exact (storedPreservation.trans bodyPreservation).freeList
    (fun range member current => fresh range member (by
      unfold State.validBlock at current ⊢
      rw [State.nextBlock_store initialStore] at current
      exact current))
    freedEquation

end CertiLean.CompCert.V318.Concrete.Memory

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/-- The count write of an increment of the object at `block` changes no other block. -/
theorem RefCountRuntimeLayer.IncrementMemory.agreesAt_of_ne {memory incremented : Memory.State}
    {block other : Block} {n : USize}
    (increment : RefCountRuntimeLayer.IncrementMemory memory block n incremented)
    (ne : other ≠ block) : memory.AgreesAt incremented other := by
  obtain ⟨_, _, stored | ⟨_, rfl⟩⟩ := increment
  · exact Memory.State.store_agreesAt_of_ne ne stored
  · exact Memory.State.AgreesAt.refl _ _

/-- The increment by `n` of the count `rc` of the object at `block` leaves the count
`RcModel.incRefN rc n` there. -/
theorem RefCountRuntimeLayer.IncrementMemory.countAt {memory incremented : Memory.State}
    {block : Block} {n : USize} {rc : Int32} (count : DecRef.CountAt memory block Offset.zero rc)
    (increment : RefCountRuntimeLayer.IncrementMemory memory block n incremented) :
    DecRef.CountAt incremented block Offset.zero (CertiLean.Runtime.RcModel.incRefN rc n) := by
  obtain ⟨_, count₀, effect⟩ := increment
  cases count.unique count₀
  rcases effect with stored | ⟨stays, rfl⟩
  · exact DecRef.CountAt.of_store stored
  · rw [stays]
    exact count

/-- **A release after an increment.** Let one increment and one drop take
the count `rc` of the object at `block` in `memory` to `rc'`
(`RcModel.decRef (RcModel.incRefN rc 1) = some rc'`). After the increment
(`IncrementMemory memory block 1 incremented`), the release of the object (`Contract.Releases`)
from a memory `later` that agrees with `incremented` at `block` leaves a memory that agrees at
`block` with `dropped`, which is the store of `rc'` into `memory`, or `memory` itself when
`rc' = rc`: the drop stores the count that follows the one the increment wrote. -/
theorem Contract.Releases.agreesAt_of_increment {ghost : MpzGhost}
    {memory incremented later middle dropped : Memory.State} {block : Block} {rc rc' : Int32}
    (count : DecRef.CountAt memory block Offset.zero rc)
    (drops : CertiLean.Runtime.RcModel.decRef (CertiLean.Runtime.RcModel.incRefN rc 1) =
      some rc')
    (increment : RefCountRuntimeLayer.IncrementMemory memory block 1 incremented)
    (agreement : incremented.AgreesAt later block)
    (releases : Contract.Releases ghost later (.pointer block Offset.zero) middle)
    (drop : memory.store .int32 block 0 (.int rc'.toUInt32) = some dropped ∨
      (rc' = rc ∧ dropped = memory)) :
    dropped.AgreesAt middle block := by
  have countLater :
      DecRef.CountAt later block Offset.zero (CertiLean.Runtime.RcModel.incRefN rc 1) :=
    (agreement.load _ _).symm.trans (increment.countAt count)
  obtain ⟨_, count₀, effect⟩ := increment
  cases count.unique count₀
  obtain ⟨_, _, same, count₂, outcome⟩ := releases
  cases same
  cases countLater.unique count₂
  simp only [drops] at outcome
  obtain ⟨⟨fixed, rfl⟩ | ⟨-, stored₂⟩, -⟩ := outcome
  · subst fixed
    rcases drop with stored | ⟨same, rfl⟩
    · rcases effect with stored₀ | ⟨stays, rfl⟩
      · rw [stored₀, Option.some.injEq] at stored
        subst stored
        exact agreement
      · rw [stays] at stored
        cases Memory.State.store_int32_of_load count stored
        exact agreement
    · rcases effect with stored₀ | ⟨-, rfl⟩
      · rw [same] at stored₀
        cases Memory.State.store_int32_of_load count stored₀
        exact agreement
      · exact agreement
  · obtain ⟨back, restored, agrees⟩ := agreement.exists_store stored₂
    rcases drop with stored | ⟨same, rfl⟩
    · rcases effect with stored₀ | ⟨-, rfl⟩
      · rw [Memory.State.store_store stored₀ restored, Option.some.injEq] at stored
        subst stored
        exact agrees
      · rw [restored, Option.some.injEq] at stored
        subst stored
        exact agrees
    · subst same
      rcases effect with stored₀ | ⟨-, rfl⟩
      · cases Memory.State.store_int32_of_load count (Memory.State.store_store stored₀ restored)
        exact agrees
      · cases Memory.State.store_int32_of_load count restored
        exact agrees

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.Tactic.Header.NatAbs

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.NatAbsClight (Identifiers toNatFunction)
open CertiLean.EmitC.NatCompareClight (clight1CompareFunction)
open CertiLean.Runtime.Header.Inline (CallTarget ExternalTarget)

variable {program : CheckedProgram} {runtime : Runtime.Interface} {ids : Identifiers}

/--
**`lean_int_to_nat` after `lean_inc` on a nonnegative MPZ object.** In every program with the
slice of `lean_int_to_nat` (`Contract.NatAbs.Slice`) whose `ids.big` names the external of the
contract of `lean_big_int_to_nat` (`ExternalTarget`), at every runtime that includes the adapted
`lean_is_scalar` and the contracts of `Contract.NatAbs.family` at a ghost with the frame law: let
the object at `block`, valid in `memory`, have a count `rc` that one increment and one drop take
to `rc'` (`drops`, at every live count), let `dropped` be `memory` with `rc'` stored in that count
at a writable location, or `memory` itself at the count 0 of a persistent object, whose count
`lean_inc` and `lean_dec` do not write (`drop`), let the ghost read the object as `i ≥ 0`, and let
`incremented` be the memory of the increment of the count. When every memory that preserves the
blocks of `incremented` admits the contracts, the call of `lean_int_to_nat` on the object from
`incremented` runs back to every caller with a value that the ghost reads as `i.toNat` in a final
memory that preserves every block of `dropped`; a result below `2 ^ 63` is the tagged word of
`i.toNat`, and a result at or above `2 ^ 63` points to a block at or beyond the frontier of
`memory` and below that of the final memory, with the count 1 at a writable location. At a count
with room for one more reference `rc' = rc` and `dropped` is `memory`.
-/
theorem intToNat_heap_incremented_callReturn (slice : Contract.NatAbs.Slice program ids)
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    (bigTarget : ExternalTarget program (toNatFunction Contract.NatComparison.objectPointer ids)
      ids.big (Contract.NatAbs.family.entry .bigIntToNat).external
      [Contract.NatComparison.objectPointer] Contract.NatComparison.objectPointer
      Clight.defaultCallingConvention)
    {ghost : MpzGhost}
    (contracts : ContractLayer.IncludesOf Contract.NatAbs.family.entries runtime ghost)
    (framed : ghost.Framed) {block : Block} {i : Int} (nonnegative : 0 ≤ i) {rc rc' : Int32}
    {memory incremented dropped : Memory.State} (valid : memory.validBlock block)
    (count : DecRef.CountAt memory block Offset.zero rc)
    (drops : CertiLean.Runtime.RcModel.decRef (CertiLean.Runtime.RcModel.incRefN rc 1) =
      some rc')
    (drop : (memory.store .int32 block 0 (.int rc'.toUInt32) = some dropped ∧
        memory.validAccess .int32 block 0 .writable = true) ∨ (rc = 0 ∧ dropped = memory))
    (increment : RefCountRuntimeLayer.IncrementMemory memory block 1 incremented)
    (reading : ghost.intOf memory (.pointer block Offset.zero) = some i)
    (admits : ∀ later : Memory.State, incremented.PreservesExistingBlocks later →
      Contract.NatAbs.family.Admits ghost later) :
    ∃ result finalMemory, dropped.PreservesExistingBlocks finalMemory ∧
      ghost.natOf finalMemory result = some i.toNat ∧
      (i.toNat < Source.Model.bound → result = .long (taggedWord i.toNat)) ∧
      (Source.Model.bound ≤ i.toNat → ∃ fresh : Block, result = .pointer fresh Offset.zero ∧
        memory.nextBlock.toNat ≤ fresh.toNat ∧ fresh.toNat < finalMemory.nextBlock.toNat ∧
        DecRef.CountAt finalMemory fresh Offset.zero 1 ∧
        finalMemory.validAccess .int32 fresh 0 .writable = true) ∧
      ∃ traces, ∀ (caller : Clight.Function) (target : Clight.Ident)
        (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
        (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
        (continuation : ClightSemantics.Continuation (clightModel program runtime)),
        ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
          (.calling (.internal (toNatFunction Contract.NatComparison.objectPointer ids))
            [.pointer block Offset.zero]
            (.call (some target) caller callerLocals callerTemps continuation) incremented)
          traces
          (.executing caller .skip continuation callerLocals
            (callerTemps.set target result) finalMemory) := by
  have frontierIncremented := increment.nextBlock_eq
  have dropStore : memory.store .int32 block 0 (.int rc'.toUInt32) = some dropped ∨
      (rc' = rc ∧ dropped = memory) := by
    rcases drop with ⟨stored, -⟩ | ⟨rfl, rfl⟩
    · exact .inl stored
    · rw [CertiLean.Runtime.RcModel.incRefN_zero, CertiLean.Runtime.RcModel.decRef_zero,
        Option.some.injEq] at drops
      exact .inr ⟨drops.symm, rfl⟩
  have writable : CertiLean.Runtime.RcModel.incRefN rc 1 ≠ 0 →
      memory.validAccess .int32 block 0 .writable = true := by
    intro nonzero
    rcases drop with ⟨-, writable⟩ | ⟨rfl, -⟩
    · exact writable
    · exact absurd (CertiLean.Runtime.RcModel.incRefN_zero 1) nonzero
  have validAfter : ∀ {other : Block}, memory.validBlock other → incremented.validBlock other := by
    intro other current
    unfold Memory.State.validBlock at current ⊢
    rw [frontierIncremented]
    exact current
  have reads : ∀ later : Memory.State, incremented.PreservesExistingBlocks later →
      Contract.NatAbs.family.Admits ghost later ∧
        ghost.intOf later (.pointer block Offset.zero) = some i ∧
        Contract.CountReady later (.pointer block Offset.zero) := by
    intro later preserved
    have agrees := preserved.agrees block (validAfter valid)
    refine ⟨admits later preserved, ?_, _, _, rfl,
      (agrees.load _ _).symm.trans (increment.countAt count),
      fun nonzero => (agrees.validAccess .int32 0 .writable).symm.trans
        ((increment.validAccess_eq block).trans (writable nonzero))⟩
    simp only [MpzGhost.intOf, ite_true, framed.agrees agrees, framed.incrementMemory increment]
      at reading ⊢
    exact reading
  obtain ⟨bodyMemory, result, callMemory, finalMemory, bodyPreservation,
      ⟨middle, releases, builds⟩, finalAgrees, frontier, agreesAt, steps⟩ :=
    Contract.NatAbs.intToNat_heap_callReturn slice isScalar bigTarget contracts nonnegative
      incremented (validAfter valid) reads
  have kept := builds.preservesExistingBlocks
  have middleFrontier := releases.nextBlock_eq
  have bodyFrontier : memory.nextBlock.toNat ≤ middle.nextBlock.toNat := by
    rw [middleFrontier, ← frontierIncremented]
    exact bodyPreservation.frontierMonotone
  have droppedFrontier : dropped.nextBlock = memory.nextBlock := by
    rcases dropStore with stored | ⟨-, rfl⟩
    · exact Memory.State.nextBlock_store stored
    · rfl
  have toMiddle : ∀ other, memory.validBlock other → dropped.AgreesAt middle other := by
    intro other current
    by_cases here : other = block
    · subst here
      exact releases.agreesAt_of_increment count drops increment
        (bodyPreservation.agrees _ (validAfter current)) dropStore
    · have kept : memory.AgreesAt dropped other := by
        rcases dropStore with stored | ⟨-, rfl⟩
        · exact Memory.State.store_agreesAt_of_ne here stored
        · exact Memory.State.AgreesAt.refl _ _
      exact (((kept).symm.trans
        (increment.agreesAt_of_ne here)).trans
        (bodyPreservation.agrees other (validAfter current))).trans (releases.agreesAt here)
  have preservation : dropped.PreservesExistingBlocks finalMemory := by
    refine ⟨?_, fun other droppedCurrent => ?_⟩
    · rw [frontier, droppedFrontier]
      exact Nat.le_trans bodyFrontier kept.frontierMonotone
    · have current : memory.validBlock other := by
        unfold Memory.State.validBlock at droppedCurrent ⊢
        rw [← droppedFrontier]
        exact droppedCurrent
      have currentMiddle : middle.validBlock other := by
        unfold Memory.State.validBlock at current ⊢
        omega
      exact ((toMiddle other current).trans (kept.agrees other currentMiddle)).trans
        (finalAgrees other (validAfter current))
  have back := builds.natOf
  have natReading : ghost.natOf finalMemory result = some i.toNat := by
    rcases builds with ⟨fits, rfl, -⟩ | ⟨-, rfl, -⟩
    · exact MpzGhost.natOf_taggedWord ghost finalMemory fits
    · have agrees := framed.agrees agreesAt
      rw [middleFrontier] at back ⊢
      simp only [MpzGhost.natOf, ite_true] at back ⊢
      rw [agrees]
      exact back
  refine ⟨result, finalMemory, preservation, natReading, fun small => ?_, fun large => ?_, steps⟩
  · rcases builds with ⟨-, rfl, -⟩ | ⟨large, -, -⟩
    · rfl
    · exact absurd small (Nat.not_lt.mpr large)
  rcases builds with ⟨fits, -, -⟩ | ⟨-, rfl, allocation, -, -, freshCount, writable⟩
  · exact absurd large (Nat.not_le.mpr fits)
  · have freshValid := allocation.freshBlockValid
    rw [middleFrontier] at freshValid freshCount writable ⊢
    refine ⟨bodyMemory.nextBlock, rfl, ?_, ?_, ?_, ?_⟩
    · rw [← frontierIncremented]
      exact bodyPreservation.frontierMonotone
    · rw [frontier]
      exact freshValid
    · unfold DecRef.CountAt at freshCount ⊢
      rw [← agreesAt.load]
      exact freshCount
    · rw [← agreesAt.validAccess .int32 0 .writable]
      exact writable

/--
**`lean_nat_abs` on a nonnegative MPZ object.** In every program with the slice of
`lean_int_to_nat` (`Contract.NatAbs.Slice`) whose `ids.big` names the external of the contract of
`lean_big_int_to_nat`, in which the calls of `lean_nat_abs` name the Clight1 `lean_box`,
`lean_int_lt` (with its slice), `lean_inc` and `lean_int_to_nat` (`CallTarget`,
`ExternalTarget`), at every runtime that includes the adapted `lean_is_scalar`, the reference-count
rules and the contracts at a ghost with the frame law: let the object at `block`, valid in
`memory`, have a count `rc` that one increment and one drop take to `rc'` (`drops`), let `dropped`
be `memory` with `rc'` stored in that count at a writable location, or `memory` itself at the count
0 of a persistent object (`drop`), and let the ghost
read the object as `i ≥ 0`. When every memory whose frontier is not below that of `memory` admits
the contracts of `Contract.NatAbs.family`, the call of `lean_nat_abs` on the object returns a
value that the ghost reads as `i.toNat` in a final memory that preserves every block of `dropped`
(`NatArithRun.CallReturnsNatAfter`).
-/
theorem natAbs_heap_nonnegative_callReturn (slice : Contract.NatAbs.Slice program ids)
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    (refCounts : RefCountRuntimeLayer.Includes runtime)
    (bigTarget : ExternalTarget program (toNatFunction Contract.NatComparison.objectPointer ids)
      ids.big (Contract.NatAbs.family.entry .bigIntToNat).external
      [Contract.NatComparison.objectPointer] Contract.NatComparison.objectPointer
      Clight.defaultCallingConvention)
    {boxIds : InitializationHeaderClight.Identifiers}
    (boxTarget : CallTarget program (NatAbsClight.function Contract.NatComparison.objectPointer ids)
      ids.box (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds))
    {compareIds : NatCompareClight.Identifiers}
    (compareSlice : Contract.NatComparison.intLt.Slice program compareIds)
    (lessTarget : CallTarget program
      (NatAbsClight.function Contract.NatComparison.objectPointer ids) ids.intLt
      (clight1CompareFunction Contract.NatComparison.intLt.fastPath
        Contract.NatComparison.intLt.operation Contract.NatComparison.objectPointer compareIds))
    (incTarget : ExternalTarget program
      (NatAbsClight.function Contract.NatComparison.objectPointer ids) ids.inc
      (RefCountRuntimeLayer.unaryExternal LP64ClightContext.context "lean_inc")
      [Contract.NatComparison.objectPointer] .void Clight.defaultCallingConvention)
    (toNatTarget : CallTarget program
      (NatAbsClight.function Contract.NatComparison.objectPointer ids) ids.toNat
      (toNatFunction Contract.NatComparison.objectPointer ids))
    {ghost : MpzGhost} (compareContracts : ContractLayer.Includes runtime ghost)
    (contracts : ContractLayer.IncludesOf Contract.NatAbs.family.entries runtime ghost)
    (framed : ghost.Framed) {block : Block} {i : Int} (nonnegative : 0 ≤ i) {rc rc' : Int32}
    {memory dropped : Memory.State} (valid : memory.validBlock block)
    (count : DecRef.CountAt memory block Offset.zero rc)
    (drops : CertiLean.Runtime.RcModel.decRef (CertiLean.Runtime.RcModel.incRefN rc 1) =
      some rc')
    (drop : (memory.store .int32 block 0 (.int rc'.toUInt32) = some dropped ∧
        memory.validAccess .int32 block 0 .writable = true) ∨ (rc = 0 ∧ dropped = memory))
    (reading : ghost.intOf memory (.pointer block Offset.zero) = some i)
    (admits : ∀ later : Memory.State, memory.nextBlock.toNat ≤ later.nextBlock.toNat →
      Contract.NatAbs.family.Admits ghost later) :
    NatArithRun.CallReturnsNatAfter program runtime ghost
      (NatAbsClight.function Contract.NatComparison.objectPointer ids)
      [.pointer block Offset.zero] memory dropped i.toNat := by
  obtain ⟨locals, temps, bodyMemory, entry⟩ :=
    Laws.functionEntry_nonempty program runtime
      (NatAbsClight.function Contract.NatComparison.objectPointer ids)
      [.pointer block Offset.zero] memory (by simp [NatAbsClight.function])
      (fun _ member => by
        rw [List.mem_singleton.1 member]
        exact .pointer _ _)
      rfl
  have bodyPreservation : memory.PreservesExistingBlocks bodyMemory :=
    Memory.functionEntry_preservesExistingBlocks program runtime entry
  obtain ⟨read⟩ := GeneratedMain.Clight1Execution.Parameters.selected_nonempty entry
    (by exact .head _ _)
    ((byValueAssignment program runtime).byValueReadback (.pointer _ _) (fun _ => rfl))
  obtain ⟨boxMemory, boxPreservation, boxRun⟩ :=
    (Bool.computes_box (program := program) (runtime := runtime) boxIds 0).callReturn bodyMemory
  have toBox := bodyPreservation.trans boxPreservation
  obtain ⟨lessMemory, lessPreservation, lessRun⟩ :=
    Contract.NatComparison.compare_callReturn compareSlice isScalar compareContracts
      (x := .pointer block Offset.zero) (y := .long (taggedWord (0 : UInt64).toNat)) (a := i)
      (b := 0) boxMemory
      (fun later preserved => by
        simp only [Contract.NatComparison.domain, Contract.NumberDomain.read, MpzGhost.intOf,
          ite_true, framed.agrees ((toBox.trans preserved).agrees _ valid)] at reading ⊢
        exact reading)
      (fun _ _ => rfl)
  have toLess := toBox.trans lessPreservation
  have bodyToLess := boxPreservation.trans lessPreservation
  have agreesLess := toLess.agrees block valid
  have validLess : lessMemory.validBlock block := by
    have frontier := toLess.frontierMonotone
    unfold Memory.State.validBlock at valid ⊢
    omega
  have countLess : DecRef.CountAt lessMemory block Offset.zero rc :=
    (agreesLess.load _ _).symm.trans count
  have readingLess : ghost.intOf lessMemory (.pointer block Offset.zero) = some i := by
    simp only [MpzGhost.intOf, ite_true, framed.agrees agreesLess] at reading ⊢
    exact reading
  have droppedFrontier : dropped.nextBlock = memory.nextBlock := by
    rcases drop with ⟨stored, -⟩ | ⟨-, rfl⟩
    · exact Memory.State.nextBlock_store stored
    · rfl
  obtain ⟨bodyStored, droppedLess, incMemory, dropLess, increment, lessStored, cleanup⟩ :
      ∃ bodyStored droppedLess incMemory : Memory.State,
        ((lessMemory.store .int32 block 0 (.int rc'.toUInt32) = some droppedLess ∧
            lessMemory.validAccess .int32 block 0 .writable = true) ∨
          (rc = 0 ∧ droppedLess = lessMemory)) ∧
        RefCountRuntimeLayer.IncrementMemory lessMemory block 1 incMemory ∧
        bodyStored.PreservesExistingBlocks droppedLess ∧
        ∀ later : Memory.State, bodyStored.PreservesExistingBlocks later → ∃ finalMemory,
          (clightModel program runtime).freeLocals
              ((clightModel program runtime).blocksOfLocals locals) later finalMemory ∧
            dropped.PreservesExistingBlocks finalMemory := by
    rcases drop with ⟨stored, writable⟩ | ⟨rfl, rfl⟩
    · have writableLess : lessMemory.validAccess .int32 block 0 .writable = true :=
        (agreesLess.validAccess .int32 0 .writable).symm.trans writable
      obtain ⟨bodyStored, bodyStore, -⟩ :=
        (bodyPreservation.agrees block valid).symm.exists_store stored
      obtain ⟨droppedLess, storedLess, lessStored⟩ :=
        bodyToLess.storeExisting (bodyPreservation.validBlock valid) bodyStore
      obtain ⟨incMemory, increment⟩ :=
        RefCountRuntimeLayer.exists_incrementMemory (n := 1) countLess writableLess
      exact ⟨bodyStored, droppedLess, incMemory, .inl ⟨storedLess, writableLess⟩, increment,
        lessStored, fun _ preserved =>
          Memory.functionEntry_freeLocalsAfterStore program runtime entry valid stored bodyStore
            preserved⟩
    · exact ⟨bodyMemory, lessMemory, lessMemory, .inr ⟨rfl, rfl⟩,
        ⟨0, countLess, .inr ⟨CertiLean.Runtime.RcModel.incRefN_zero 1, rfl⟩⟩, bodyToLess,
        fun _ preserved =>
          Memory.functionEntry_freeLocalsAfterPreservation program runtime entry preserved⟩
  obtain ⟨result, returnMemory, returnPreservation, natReading, tagged, large, toNatTraces,
      toNatRun⟩ :=
    intToNat_heap_incremented_callReturn slice isScalar bigTarget contracts framed
      nonnegative validLess countLess drops dropLess increment readingLess
      (fun later preserved => admits later (by
        have frontier := preserved.frontierMonotone
        rw [increment.nextBlock_eq] at frontier
        exact Nat.le_trans toLess.frontierMonotone frontier))
  have invariant := Memory.functionEntry_localAllocationInvariant program runtime entry
  have localFresh : ∀ {identifier localBlock type}, locals identifier = some (localBlock, type) →
      ¬ memory.validBlock localBlock := by
    intro identifier localBlock type lookup
    exact Memory.functionEntry_blocksOfLocalsFresh program runtime entry (localBlock, 0, _)
      (List.mem_map.mpr ⟨(identifier, (localBlock, type)),
        (locals.elementsLookup identifier (localBlock, type)).mpr lookup, rfl⟩)
  have lessRead := Laws.LocalRead.afterEntryPreservation entry read bodyToLess
  have incRead : Clight1.InternalExecution.LocalRead (clightModel program runtime) locals incMemory
      ids.argument Contract.NatComparison.objectPointer (.pointer block Offset.zero) :=
    { block := lessRead.block
      lookup := lessRead.lookup
      dereference := by
        change Memory.dereferenceLocation _ incMemory lessRead.block Offset.zero .full = some _
        have apart : lessRead.block ≠ block := fun same =>
          localFresh lessRead.lookup (by rw [same]; exact valid)
        rw [← (increment.agreesAt_of_ne apart).dereferenceLocation]
        exact lessRead.dereference }
  obtain ⟨finalMemory, freeLocals, finalPreservation⟩ :=
    cleanup _ (lessStored.trans returnPreservation)
  let boxFunction :=
    (Laws.globalEnvironment program runtime bodyMemory).resolveFunctionMember
      boxTarget.namesNodup boxTarget.member locals (entry.localAbsent boxTarget.absent)
  let lessFunction :=
    (Laws.globalEnvironment program runtime boxMemory).resolveFunctionMember
      lessTarget.namesNodup lessTarget.member locals (entry.localAbsent lessTarget.absent)
  let incFunction :=
    (Laws.globalEnvironment program runtime lessMemory).resolveFunctionMember
      incTarget.namesNodup incTarget.member locals (entry.localAbsent incTarget.absent)
  let toNatCallee :=
    (Laws.globalEnvironment program runtime incMemory).resolveFunctionMember
      toNatTarget.namesNodup toNatTarget.member locals (entry.localAbsent toNatTarget.absent)
  have notLess : (if Contract.NatComparison.intLt.test i 0 then (1 : UInt32) else 0) = 0 := by
    simp [Contract.NatComparison.test, Int.not_lt.mpr nonnegative]
  have frontierFinal := Memory.State.nextBlock_freeList freeLocals
  have keptFresh : ∀ {fresh : Block}, lessMemory.nextBlock.toNat ≤ fresh.toNat →
      returnMemory.AgreesAt finalMemory fresh := by
    intro fresh beyond
    refine returnMemory.freeList_agreesAt_of_blocks_ne (fun range member same => ?_) freeLocals
    obtain ⟨_, _, lookup⟩ := Runtime.localBlock_of_mem_blocksOfLocals member
    have below := invariant.blockValid lookup
    have frontier := bodyToLess.frontierMonotone
    rw [← same] at below
    unfold Memory.State.validBlock at below
    omega
  refine ⟨result, finalMemory, finalPreservation, ?_, fun bigResult => ?_, ?_⟩
  · by_cases small : i.toNat < Source.Model.bound
    · rw [tagged small]
      exact MpzGhost.natOf_taggedWord ghost finalMemory small
    · obtain ⟨fresh, rfl, beyond, -⟩ := large (Nat.le_of_not_lt small)
      simp only [MpzGhost.natOf, ite_true] at natReading ⊢
      rw [framed.agrees (keptFresh beyond)]
      exact natReading
  · obtain ⟨fresh, rfl, beyond, inside, freshCount, freshWritable⟩ := large bigResult
    have agrees := keptFresh beyond
    refine ⟨fresh, rfl, ?_, ?_, ?_, ?_⟩
    · rw [droppedFrontier]
      exact Nat.le_trans toLess.frontierMonotone beyond
    · rw [frontierFinal]
      exact inside
    · exact (agrees.load _ _).symm.trans freshCount
    · exact (agrees.validAccess .int32 0 .writable).symm.trans freshWritable
  · have returnCast : (clightModel program runtime).cast result
        Contract.NatComparison.objectPointer Contract.NatComparison.objectPointer returnMemory =
          some result := by
      cases result <;> first | rfl | simp [MpzGhost.natOf] at natReading
    refine NatAbsClight.clight1_natAbs_nonnegative_steps entry
      (fun _ => (Laws.LocalRead.afterEntryPreservation entry read boxPreservation).evaluation)
      rfl rfl
      boxFunction.evaluation boxFunction.findFunction rfl rfl
      (fun caller target callerLocals callerTemps continuation =>
        boxRun caller target callerLocals callerTemps continuation) rfl
      lessFunction.evaluation lessFunction.findFunction rfl rfl
      (fun caller target callerLocals callerTemps continuation =>
        lessRun caller target callerLocals callerTemps continuation) (by rw [notLess]; rfl) rfl
      (fun _ => lessRead.evaluation) rfl incFunction.evaluation incFunction.findFunction rfl
      (fun caller callerLocals callerTemps continuation =>
        ⟨_, .cons (.externalFunction (refCounts.call (.heapInc (.inl rfl) increment)))
          (.cons .returnState (.refl _))⟩)
      rfl (fun _ => incRead.evaluation) rfl toNatCallee.evaluation toNatCallee.findFunction rfl
      (fun caller target callerLocals callerTemps continuation =>
        ⟨toNatTraces, toNatRun caller target callerLocals callerTemps continuation⟩)
      returnCast freeLocals

/--
**`lean_nat_abs` on a nonnegative tagged `Int`.** In every program with the slice of
`lean_int_to_nat` in which the calls of `lean_nat_abs` name the Clight1 `lean_box`, `lean_int_lt`
(with its slice), `lean_inc` and `lean_int_to_nat` (`CallTarget`, `ExternalTarget`), at every
runtime that includes the adapted `lean_is_scalar`, the reference-count rules and the contracts at
a ghost: let the ghost read the word `word` as `i ≥ 0`. The call of `lean_nat_abs` on `word`
returns `word` itself, which the ghost reads as `i.toNat` (`NatArithBig.CallReturnsNat`):
`lean_inc` of a tagged word changes no memory and `lean_int_to_nat` returns a tagged argument.
-/
theorem natAbs_tagged_nonnegative_callReturn (slice : Contract.NatAbs.Slice program ids)
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    (refCounts : RefCountRuntimeLayer.Includes runtime)
    {boxIds : InitializationHeaderClight.Identifiers}
    (boxTarget : CallTarget program (NatAbsClight.function Contract.NatComparison.objectPointer ids)
      ids.box (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds))
    {compareIds : NatCompareClight.Identifiers}
    (compareSlice : Contract.NatComparison.intLt.Slice program compareIds)
    (lessTarget : CallTarget program
      (NatAbsClight.function Contract.NatComparison.objectPointer ids) ids.intLt
      (clight1CompareFunction Contract.NatComparison.intLt.fastPath
        Contract.NatComparison.intLt.operation Contract.NatComparison.objectPointer compareIds))
    (incTarget : ExternalTarget program
      (NatAbsClight.function Contract.NatComparison.objectPointer ids) ids.inc
      (RefCountRuntimeLayer.unaryExternal LP64ClightContext.context "lean_inc")
      [Contract.NatComparison.objectPointer] .void Clight.defaultCallingConvention)
    (toNatTarget : CallTarget program
      (NatAbsClight.function Contract.NatComparison.objectPointer ids) ids.toNat
      (toNatFunction Contract.NatComparison.objectPointer ids))
    {ghost : MpzGhost} (compareContracts : ContractLayer.Includes runtime ghost)
    {word : UInt64} {i : Int} (nonnegative : 0 ≤ i) {memory : Memory.State}
    (reading : ghost.intOf memory (.long word) = some i) :
    NatArithBig.CallReturnsNat program runtime ghost
      (NatAbsClight.function Contract.NatComparison.objectPointer ids)
      [.long word] memory i.toNat := by
  have odd : word % 2 = 1 := by
    simp only [MpzGhost.intOf] at reading
    split at reading
    · rename_i tagged
      exact tagged.1
    · simp at reading
  have payload : word.toNat / 2 = i.toNat ∧ word.toNat / 2 < 2 ^ 32 := by
    simp only [MpzGhost.intOf] at reading
    split at reading
    · simp only [Option.some.injEq] at reading
      unfold Source.Model.intOfPayload at reading
      split at reading <;> omega
    · simp at reading
  obtain ⟨locals, temps, bodyMemory, entry⟩ :=
    Laws.functionEntry_nonempty program runtime
      (NatAbsClight.function Contract.NatComparison.objectPointer ids)
      [.long word] memory (by simp [NatAbsClight.function])
      (fun _ member => by
        rw [List.mem_singleton.1 member]
        exact .pointer _ _)
      rfl
  have bodyPreservation : memory.PreservesExistingBlocks bodyMemory :=
    Memory.functionEntry_preservesExistingBlocks program runtime entry
  obtain ⟨read⟩ := GeneratedMain.Clight1Execution.Parameters.selected_nonempty entry
    (by exact .head _ _)
    ((byValueAssignment program runtime).byValueReadback (.pointer _ _) (fun _ => rfl))
  obtain ⟨boxMemory, boxPreservation, boxRun⟩ :=
    (Bool.computes_box (program := program) (runtime := runtime) boxIds 0).callReturn bodyMemory
  obtain ⟨lessMemory, lessPreservation, lessRun⟩ :=
    Contract.NatComparison.compare_callReturn compareSlice isScalar compareContracts
      (x := .long word) (y := .long (taggedWord (0 : UInt64).toNat)) (a := i) (b := 0) boxMemory
      (fun _ _ => by
        simp only [Contract.NatComparison.domain, Contract.NumberDomain.read]
        exact reading)
      (fun _ _ => rfl)
  have bodyToLess := boxPreservation.trans lessPreservation
  obtain ⟨returnMemory, returnPreservation, toNatTraces, toNatRun⟩ :=
    Contract.NatAbs.intToNat_tagged_callReturn slice isScalar odd lessMemory
  have lessRead := Laws.LocalRead.afterEntryPreservation entry read bodyToLess
  obtain ⟨finalMemory, freeLocals, finalPreservation⟩ :=
    Memory.functionEntry_freeLocalsAfterPreservation program runtime entry
      (bodyToLess.trans returnPreservation)
  let boxFunction :=
    (Laws.globalEnvironment program runtime bodyMemory).resolveFunctionMember
      boxTarget.namesNodup boxTarget.member locals (entry.localAbsent boxTarget.absent)
  let lessFunction :=
    (Laws.globalEnvironment program runtime boxMemory).resolveFunctionMember
      lessTarget.namesNodup lessTarget.member locals (entry.localAbsent lessTarget.absent)
  let incFunction :=
    (Laws.globalEnvironment program runtime lessMemory).resolveFunctionMember
      incTarget.namesNodup incTarget.member locals (entry.localAbsent incTarget.absent)
  let toNatCallee :=
    (Laws.globalEnvironment program runtime lessMemory).resolveFunctionMember
      toNatTarget.namesNodup toNatTarget.member locals (entry.localAbsent toNatTarget.absent)
  have notLess : (if Contract.NatComparison.intLt.test i 0 then (1 : UInt32) else 0) = 0 := by
    simp [Contract.NatComparison.test, Int.not_lt.mpr nonnegative]
  have bound_eq : Source.Model.bound = 2 ^ 63 := rfl
  refine ⟨.long word, finalMemory, finalPreservation, ?_, fun bigResult => ?_, ?_⟩
  · simp only [MpzGhost.natOf, odd, ite_true, payload.1]
  · exact absurd bigResult (by omega)
  · refine NatAbsClight.clight1_natAbs_nonnegative_steps entry
      (fun _ => (Laws.LocalRead.afterEntryPreservation entry read boxPreservation).evaluation)
      rfl rfl
      boxFunction.evaluation boxFunction.findFunction rfl rfl
      (fun caller target callerLocals callerTemps continuation =>
        boxRun caller target callerLocals callerTemps continuation) rfl
      lessFunction.evaluation lessFunction.findFunction rfl rfl
      (fun caller target callerLocals callerTemps continuation =>
        lessRun caller target callerLocals callerTemps continuation) (by rw [notLess]; rfl) rfl
      (fun _ => lessRead.evaluation) rfl incFunction.evaluation incFunction.findFunction rfl
      (fun caller callerLocals callerTemps continuation =>
        ⟨_, .cons (.externalFunction (refCounts.call (.taggedInc odd)))
          (.cons .returnState (.refl _))⟩)
      rfl (fun _ => lessRead.evaluation) rfl toNatCallee.evaluation toNatCallee.findFunction rfl
      (fun caller target callerLocals callerTemps continuation =>
        ⟨toNatTraces, toNatRun caller target callerLocals callerTemps continuation⟩)
      rfl freeLocals

/--
**`lean_int_to_nat` on a value that it may consume.** In every program with the slice of
`lean_int_to_nat` whose `ids.big` names the external of the contract of `lean_big_int_to_nat`, at
every runtime that includes the adapted `lean_is_scalar` and the contracts of
`Contract.NatAbs.family` at a ghost with the frame law: let the ghost read `v` in `memory` as
`j ≥ 0`, and when `v` points to an object, let that object be valid with the count 1 at a writable
location. When every memory that preserves the blocks of `memory` admits the contracts, the call of
`lean_int_to_nat` on `v` from `memory` runs back to every caller with a value that the ghost reads
as `j.toNat` in a final memory whose frontier is not below that of `memory` and that agrees with
`memory` on every valid block other than the object of `v`; a result at or above `2 ^ 63` points to
a block at or beyond the frontier of `memory` and below that of the final memory, with the count 1
at a writable location. A tagged `v` is returned as it is; an object is released
(`Contract.Effect.consumed`).
-/
theorem intToNat_consumed_callReturn (slice : Contract.NatAbs.Slice program ids)
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    (bigTarget : ExternalTarget program (toNatFunction Contract.NatComparison.objectPointer ids)
      ids.big (Contract.NatAbs.family.entry .bigIntToNat).external
      [Contract.NatComparison.objectPointer] Contract.NatComparison.objectPointer
      Clight.defaultCallingConvention)
    {ghost : MpzGhost}
    (contracts : ContractLayer.IncludesOf Contract.NatAbs.family.entries runtime ghost)
    (framed : ghost.Framed) {v : Value} {j : Int} (nonnegative : 0 ≤ j) {memory : Memory.State}
    (reading : ghost.intOf memory v = some j)
    (fresh : ∀ block, v = .pointer block Offset.zero → memory.validBlock block ∧
      DecRef.CountAt memory block Offset.zero 1 ∧
      memory.validAccess .int32 block 0 .writable = true)
    (admits : ∀ later : Memory.State, memory.PreservesExistingBlocks later →
      Contract.NatAbs.family.Admits ghost later) :
    ∃ result finalMemory, memory.nextBlock.toNat ≤ finalMemory.nextBlock.toNat ∧
      (∀ other, memory.validBlock other →
        (∀ block, v = .pointer block Offset.zero → other ≠ block) →
        memory.AgreesAt finalMemory other) ∧
      ghost.natOf finalMemory result = some j.toNat ∧
      (Source.Model.bound ≤ j.toNat → ∃ block : Block, result = .pointer block Offset.zero ∧
        memory.nextBlock.toNat ≤ block.toNat ∧ block.toNat < finalMemory.nextBlock.toNat ∧
        DecRef.CountAt finalMemory block Offset.zero 1 ∧
        finalMemory.validAccess .int32 block 0 .writable = true) ∧
      ∃ traces, ∀ (caller : Clight.Function) (target : Clight.Ident)
        (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
        (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
        (continuation : ClightSemantics.Continuation (clightModel program runtime)),
        ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
          (.calling (.internal (toNatFunction Contract.NatComparison.objectPointer ids)) [v]
            (.call (some target) caller callerLocals callerTemps continuation) memory)
          traces
          (.executing caller .skip continuation callerLocals
            (callerTemps.set target result) finalMemory) := by
  rcases Contract.NatComparison.read_shape (c := .intEq) reading with ⟨w, rfl, odd⟩ |
    ⟨block, rfl⟩
  · obtain ⟨finalMemory, preservation, traces, steps⟩ :=
      Contract.NatAbs.intToNat_tagged_callReturn slice isScalar odd memory
    have payload : w.toNat / 2 = j.toNat ∧ w.toNat / 2 < 2 ^ 32 := by
      simp only [MpzGhost.intOf] at reading
      split at reading
      · simp only [Option.some.injEq] at reading
        unfold Source.Model.intOfPayload at reading
        split at reading <;> omega
      · simp at reading
    have natReading : ghost.natOf finalMemory (.long w) = some j.toNat := by
      simp only [MpzGhost.natOf, odd, ite_true, payload.1]
    have bound_eq : Source.Model.bound = 2 ^ 63 := rfl
    refine ⟨.long w, finalMemory, preservation.frontierMonotone,
      fun other valid _ => preservation.agrees other valid, natReading, fun large => ?_,
      traces, steps⟩
    omega
  obtain ⟨valid, count, writable⟩ := fresh block rfl
  have reads : ∀ later : Memory.State, memory.PreservesExistingBlocks later →
      Contract.NatAbs.family.Admits ghost later ∧
        ghost.intOf later (.pointer block Offset.zero) = some j ∧
        Contract.CountReady later (.pointer block Offset.zero) := by
    intro later preserved
    have agrees := preserved.agrees block valid
    refine ⟨admits later preserved, ?_, _, _, rfl, (agrees.load _ _).symm.trans count,
      fun _ => (agrees.validAccess .int32 0 .writable).symm.trans writable⟩
    simp only [MpzGhost.intOf, ite_true, framed.agrees agrees] at reading ⊢
    exact reading
  obtain ⟨bodyMemory, result, callMemory, finalMemory, bodyPreservation,
      ⟨middle, releases, builds⟩, finalAgrees, frontier, agreesAt, steps⟩ :=
    Contract.NatAbs.intToNat_heap_callReturn slice isScalar bigTarget contracts nonnegative
      memory valid reads
  have kept := builds.preservesExistingBlocks
  have middleFrontier := releases.nextBlock_eq
  have bodyFrontier : memory.nextBlock.toNat ≤ middle.nextBlock.toNat := by
    rw [middleFrontier]
    exact bodyPreservation.frontierMonotone
  have back := builds.natOf
  have natReading : ghost.natOf finalMemory result = some j.toNat := by
    rcases builds with ⟨fits, rfl, -⟩ | ⟨-, rfl, -⟩
    · exact MpzGhost.natOf_taggedWord ghost finalMemory fits
    · have agrees := framed.agrees agreesAt
      rw [middleFrontier] at back ⊢
      simp only [MpzGhost.natOf, ite_true] at back ⊢
      rw [agrees]
      exact back
  refine ⟨result, finalMemory, ?_, fun other current apart => ?_, natReading, fun large => ?_,
    steps⟩
  · rw [frontier]
    exact Nat.le_trans bodyFrontier kept.frontierMonotone
  · have currentMiddle : middle.validBlock other := by
      unfold Memory.State.validBlock at current ⊢
      omega
    exact (((bodyPreservation.agrees other current).trans
      (releases.agreesAt (apart block rfl))).trans (kept.agrees other currentMiddle)).trans
        (finalAgrees other current)
  rcases builds with ⟨fits, -, -⟩ | ⟨-, rfl, allocation, -, -, freshCount, freshWritable⟩
  · exact absurd large (Nat.not_le.mpr fits)
  · have freshValid := allocation.freshBlockValid
    rw [middleFrontier] at freshValid freshCount freshWritable ⊢
    refine ⟨bodyMemory.nextBlock, rfl, bodyPreservation.frontierMonotone, ?_, ?_, ?_⟩
    · rw [frontier]
      exact freshValid
    · unfold DecRef.CountAt at freshCount ⊢
      rw [← agreesAt.load]
      exact freshCount
    · rw [← agreesAt.validAccess .int32 0 .writable]
      exact freshWritable

/--
**`lean_nat_abs` on a negative `Int`.** In every program with the slice of `lean_int_to_nat`
whose `ids.big` names the external of the contract of `lean_big_int_to_nat`, in which the calls of
`lean_nat_abs` name the Clight1 `lean_box`, `lean_int_lt` (with its slice), a function
`negFunction` of the type of `lean_int_neg` and `lean_int_to_nat` (`CallTarget`), at every
runtime that includes the adapted `lean_is_scalar` and the contracts at a ghost with the frame
law: let the ghost read `x` as `i < 0` in every memory that preserves the blocks of `memory`, and
let `negFunction` return `-i` (`IntArithBig.CallReturnsInt`) from every memory whose frontier is
not below that of `memory` and at which `x` reads `i` at every later memory
(`negReturns_of_returnsEval`; `IntArithRun.Slice.returnsEval` for the Clight1 `lean_int_neg`).
When every memory whose frontier is not below that of `memory` admits the contracts of
`Contract.NatAbs.family`, the call of `lean_nat_abs` on `x` returns a value that the ghost reads
as `(-i).toNat` (`NatArithBig.CallReturnsNat`): the negation is released by `lean_int_to_nat`, and
`x` is not touched. This covers a tagged `x` (also `-2 ^ 31`, whose negation is an object) and an
MPZ object.
-/
theorem natAbs_negative_callReturn (slice : Contract.NatAbs.Slice program ids)
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    (bigTarget : ExternalTarget program (toNatFunction Contract.NatComparison.objectPointer ids)
      ids.big (Contract.NatAbs.family.entry .bigIntToNat).external
      [Contract.NatComparison.objectPointer] Contract.NatComparison.objectPointer
      Clight.defaultCallingConvention)
    {boxIds : InitializationHeaderClight.Identifiers}
    (boxTarget : CallTarget program (NatAbsClight.function Contract.NatComparison.objectPointer ids)
      ids.box (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds))
    {compareIds : NatCompareClight.Identifiers}
    (compareSlice : Contract.NatComparison.intLt.Slice program compareIds)
    (lessTarget : CallTarget program
      (NatAbsClight.function Contract.NatComparison.objectPointer ids) ids.intLt
      (clight1CompareFunction Contract.NatComparison.intLt.fastPath
        Contract.NatComparison.intLt.operation Contract.NatComparison.objectPointer compareIds))
    {negFunction : Clight.Function}
    (negTarget : CallTarget program
      (NatAbsClight.function Contract.NatComparison.objectPointer ids) ids.intNeg negFunction)
    (negSignature : ClightSemantics.fundefType (.internal negFunction) =
      .function [Contract.NatComparison.objectPointer] Contract.NatComparison.objectPointer
        Clight.defaultCallingConvention)
    (toNatTarget : CallTarget program
      (NatAbsClight.function Contract.NatComparison.objectPointer ids) ids.toNat
      (toNatFunction Contract.NatComparison.objectPointer ids))
    {ghost : MpzGhost} (compareContracts : ContractLayer.Includes runtime ghost)
    (contracts : ContractLayer.IncludesOf Contract.NatAbs.family.entries runtime ghost)
    (framed : ghost.Framed) {x : Value} {i : Int} (negative : i < 0) {memory : Memory.State}
    (reads : ∀ later : Memory.State, memory.PreservesExistingBlocks later →
      ghost.intOf later x = some i)
    (negReturns : ∀ start : Memory.State, memory.nextBlock.toNat ≤ start.nextBlock.toNat →
      (∀ later : Memory.State, start.PreservesExistingBlocks later → ghost.intOf later x = some i) →
      IntArithBig.CallReturnsInt program runtime ghost negFunction [x] start (-i))
    (admits : ∀ later : Memory.State, memory.nextBlock.toNat ≤ later.nextBlock.toNat →
      Contract.NatAbs.family.Admits ghost later) :
    NatArithBig.CallReturnsNat program runtime ghost
      (NatAbsClight.function Contract.NatComparison.objectPointer ids) [x] memory (-i).toNat := by
  have argumentCast : ∀ m : Memory.State, (clightModel program runtime).cast x
      Contract.NatComparison.objectPointer Contract.NatComparison.objectPointer m = some x := by
    rcases Contract.NatComparison.read_shape (c := .intEq)
      (reads memory (Memory.State.PreservesExistingBlocks.refl memory)) with ⟨w, rfl, -⟩ |
      ⟨block, rfl⟩ <;> intro _ <;> rfl
  obtain ⟨locals, temps, bodyMemory, entry⟩ :=
    Laws.functionEntry_nonempty program runtime
      (NatAbsClight.function Contract.NatComparison.objectPointer ids)
      [x] memory (by simp [NatAbsClight.function])
      (fun _ member => by
        rw [List.mem_singleton.1 member]
        exact .pointer _ _)
      rfl
  have bodyPreservation : memory.PreservesExistingBlocks bodyMemory :=
    Memory.functionEntry_preservesExistingBlocks program runtime entry
  obtain ⟨read⟩ := GeneratedMain.Clight1Execution.Parameters.selected_nonempty entry
    (by exact .head _ _)
    ((byValueAssignment program runtime).byValueReadback (.pointer _ _) argumentCast)
  obtain ⟨boxMemory, boxPreservation, boxRun⟩ :=
    (Bool.computes_box (program := program) (runtime := runtime) boxIds 0).callReturn bodyMemory
  have toBox := bodyPreservation.trans boxPreservation
  obtain ⟨lessMemory, lessPreservation, lessRun⟩ :=
    Contract.NatComparison.compare_callReturn compareSlice isScalar compareContracts
      (x := x) (y := .long (taggedWord (0 : UInt64).toNat)) (a := i) (b := 0) boxMemory
      (fun later preserved => by
        simp only [Contract.NatComparison.domain, Contract.NumberDomain.read]
        exact reads later (toBox.trans preserved))
      (fun _ _ => rfl)
  have toLess := toBox.trans lessPreservation
  have bodyToLess := boxPreservation.trans lessPreservation
  obtain ⟨negated, negMemory, negPreservation, negReading, negFresh, negRun⟩ :=
    negReturns lessMemory toLess.frontierMonotone fun later preserved =>
      reads later (toLess.trans preserved)
  have negBlock : ∀ other, negated = .pointer other Offset.zero →
      lessMemory.nextBlock.toNat ≤ other.toNat ∧ other.toNat < negMemory.nextBlock.toNat ∧
        DecRef.CountAt negMemory other Offset.zero 1 ∧
        negMemory.validAccess .int32 other 0 .writable = true := by
    intro other same
    subst same
    have notSmall : ¬ Source.Model.IntSmall (-i) := by
      cases object : ghost.mpzOf negMemory other with
      | none => simp [MpzGhost.intOf, object] at negReading
      | some k =>
          simp only [MpzGhost.intOf, ite_true, object] at negReading
          split at negReading
          · simp at negReading
          · rename_i notSmall
            simp only [Option.some.injEq] at negReading
            rw [← negReading]
            exact notSmall
    obtain ⟨fresh, same, beyond, inside, count, writable⟩ := negFresh notSmall
    cases same
    exact ⟨beyond, inside, count, writable⟩
  have toNeg := toLess.trans negPreservation
  obtain ⟨result, returnMemory, returnFrontier, returnAgrees, natReading, large, toNatTraces,
      toNatRun⟩ :=
    intToNat_consumed_callReturn slice isScalar bigTarget contracts framed
      (by omega : 0 ≤ -i) negReading
      (fun other same => by
        obtain ⟨-, inside, count, writable⟩ := negBlock other same
        exact ⟨inside, count, writable⟩)
      (fun later preserved => admits later
        (Nat.le_trans toNeg.frontierMonotone preserved.frontierMonotone))
  have bodyToReturn : bodyMemory.PreservesExistingBlocks returnMemory := by
    have bodyToNeg := bodyToLess.trans negPreservation
    refine ⟨Nat.le_trans bodyToNeg.frontierMonotone returnFrontier, fun other current => ?_⟩
    have currentNeg : negMemory.validBlock other := by
      have frontier := bodyToNeg.frontierMonotone
      unfold Memory.State.validBlock at current ⊢
      omega
    refine (bodyToNeg.agrees other current).trans
      (returnAgrees other currentNeg fun fresh same apart => ?_)
    obtain ⟨beyond, -⟩ := negBlock fresh same
    have frontier := bodyToLess.frontierMonotone
    rw [apart] at current
    unfold Memory.State.validBlock at current
    omega
  have invariant := Memory.functionEntry_localAllocationInvariant program runtime entry
  have lessRead := Laws.LocalRead.afterEntryPreservation entry read bodyToLess
  obtain ⟨finalMemory, freeLocals, finalPreservation⟩ :=
    Memory.functionEntry_freeLocalsAfterPreservation program runtime entry bodyToReturn
  let boxFunction :=
    (Laws.globalEnvironment program runtime bodyMemory).resolveFunctionMember
      boxTarget.namesNodup boxTarget.member locals (entry.localAbsent boxTarget.absent)
  let lessFunction :=
    (Laws.globalEnvironment program runtime boxMemory).resolveFunctionMember
      lessTarget.namesNodup lessTarget.member locals (entry.localAbsent lessTarget.absent)
  let negCallee :=
    (Laws.globalEnvironment program runtime lessMemory).resolveFunctionMember
      negTarget.namesNodup negTarget.member locals (entry.localAbsent negTarget.absent)
  let toNatCallee :=
    (Laws.globalEnvironment program runtime negMemory).resolveFunctionMember
      toNatTarget.namesNodup toNatTarget.member locals (entry.localAbsent toNatTarget.absent)
  have isLess : (if Contract.NatComparison.intLt.test i 0 then (1 : UInt32) else 0) = 1 := by
    simp [Contract.NatComparison.test, negative]
  have frontierFinal := Memory.State.nextBlock_freeList freeLocals
  have keptFresh : ∀ {fresh : Block}, bodyMemory.nextBlock.toNat ≤ fresh.toNat →
      returnMemory.AgreesAt finalMemory fresh := by
    intro fresh beyond
    refine returnMemory.freeList_agreesAt_of_blocks_ne (fun range member same => ?_) freeLocals
    obtain ⟨_, _, lookup⟩ := Runtime.localBlock_of_mem_blocksOfLocals member
    have below := invariant.blockValid lookup
    rw [← same] at below
    unfold Memory.State.validBlock at below
    omega
  have beyondBody : ∀ {fresh : Block}, negMemory.nextBlock.toNat ≤ fresh.toNat →
      bodyMemory.nextBlock.toNat ≤ fresh.toNat := fun beyond =>
    Nat.le_trans (bodyToLess.trans negPreservation).frontierMonotone beyond
  refine ⟨result, finalMemory, finalPreservation, ?_, fun bigResult => ?_, ?_⟩
  · by_cases small : (-i).toNat < Source.Model.bound
    · rcases Contract.NatComparison.read_shape (c := .eq) (ghost := ghost)
        (memory := returnMemory) (v := result) (a := ((-i).toNat : Int))
        (by simp only [Contract.NatComparison.domain, Contract.NumberDomain.read, natReading,
          Option.map_some]) with ⟨w, rfl, -⟩ | ⟨fresh, rfl⟩
      · simp only [MpzGhost.natOf] at natReading ⊢
        exact natReading
      · simp only [MpzGhost.natOf, ite_true] at natReading
        split at natReading
        · split at natReading
          · simp only [Option.some.injEq] at natReading
            omega
          · simp at natReading
        · simp at natReading
    · obtain ⟨fresh, rfl, beyond, -⟩ := large (Nat.le_of_not_lt small)
      simp only [MpzGhost.natOf, ite_true] at natReading ⊢
      rw [framed.agrees (keptFresh (beyondBody beyond))]
      exact natReading
  · obtain ⟨fresh, rfl, beyond, inside, freshCount, freshWritable⟩ := large bigResult
    have agrees := keptFresh (beyondBody beyond)
    refine ⟨fresh, rfl, Nat.le_trans toNeg.frontierMonotone beyond, ?_, ?_, ?_⟩
    · rw [frontierFinal]
      exact inside
    · exact (agrees.load _ _).symm.trans freshCount
    · exact (agrees.validAccess .int32 0 .writable).symm.trans freshWritable
  · have returnCast : (clightModel program runtime).cast result
        Contract.NatComparison.objectPointer Contract.NatComparison.objectPointer returnMemory =
          some result := by
      cases result <;> first | rfl | simp [MpzGhost.natOf] at natReading
    have negatedCast : (clightModel program runtime).cast negated
        Contract.NatComparison.objectPointer Contract.NatComparison.objectPointer negMemory =
          some negated := by
      cases negated <;> first | rfl | simp [MpzGhost.intOf] at negReading
    refine NatAbsClight.clight1_natAbs_negative_steps entry
      (fun _ => (Laws.LocalRead.afterEntryPreservation entry read boxPreservation).evaluation)
      (argumentCast _) rfl boxFunction.evaluation boxFunction.findFunction rfl rfl
      (fun caller target callerLocals callerTemps continuation =>
        boxRun caller target callerLocals callerTemps continuation) rfl
      lessFunction.evaluation lessFunction.findFunction rfl rfl
      (fun caller target callerLocals callerTemps continuation =>
        lessRun caller target callerLocals callerTemps continuation) (by rw [isLess]; rfl) rfl
      (fun _ => lessRead.evaluation) (argumentCast _)
      (fun temps => by
        have evaluation := negCallee.evaluation temps
        rw [negSignature] at evaluation
        exact evaluation)
      negCallee.findFunction negSignature
      (fun caller target callerLocals callerTemps continuation =>
        negRun caller target callerLocals callerTemps continuation)
      toNatCallee.evaluation toNatCallee.findFunction rfl negatedCast
      (fun caller target callerLocals callerTemps continuation =>
        ⟨toNatTraces, toNatRun caller target callerLocals callerTemps continuation⟩)
      returnCast freeLocals

/--
**`lean_nat_abs` on every `Int`.** In every program with the slice of `lean_int_to_nat` whose
`ids.big` names the external of the contract of `lean_big_int_to_nat`, in which the calls of
`lean_nat_abs` name the Clight1 `lean_box`, `lean_int_lt` (with its slice), `lean_inc`, a function
`negFunction` of the type of `lean_int_neg` and `lean_int_to_nat` (`CallTarget`,
`ExternalTarget`), at every runtime that includes the adapted `lean_is_scalar`, the
reference-count rules and the contracts at a ghost with the frame law: let the ghost read `x` as
`i` in every memory that preserves the blocks of `memory`; when `i ≥ 0` and `x` points to an
object, let the object be valid with a count `rc` that one increment and one drop take to `rc'`,
and let `dropped` be `memory` with `rc'` stored in that count at a writable location, or `memory`
itself at the count 0 (`counted`);
otherwise let `dropped` be `memory` (`otherwise`); and let `negFunction` return `-i`
(`IntArithBig.CallReturnsInt`) from every memory whose frontier is not below that of `memory` and
at which `x` reads `i` at every later memory. When every memory whose frontier is not below that of
`memory` admits the contracts of `Contract.NatAbs.family`, the call of `lean_nat_abs` on `x`
returns a value that the ghost reads as `i.natAbs` in a final memory that preserves every block of
`dropped` (`NatArithRun.CallReturnsNatAfter`). The cases are `natAbs_negative_callReturn`,
`natAbs_tagged_nonnegative_callReturn` and `natAbs_heap_nonnegative_callReturn`.
-/
theorem natAbs_callReturn (slice : Contract.NatAbs.Slice program ids)
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    (refCounts : RefCountRuntimeLayer.Includes runtime)
    (bigTarget : ExternalTarget program (toNatFunction Contract.NatComparison.objectPointer ids)
      ids.big (Contract.NatAbs.family.entry .bigIntToNat).external
      [Contract.NatComparison.objectPointer] Contract.NatComparison.objectPointer
      Clight.defaultCallingConvention)
    {boxIds : InitializationHeaderClight.Identifiers}
    (boxTarget : CallTarget program (NatAbsClight.function Contract.NatComparison.objectPointer ids)
      ids.box (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds))
    {compareIds : NatCompareClight.Identifiers}
    (compareSlice : Contract.NatComparison.intLt.Slice program compareIds)
    (lessTarget : CallTarget program
      (NatAbsClight.function Contract.NatComparison.objectPointer ids) ids.intLt
      (clight1CompareFunction Contract.NatComparison.intLt.fastPath
        Contract.NatComparison.intLt.operation Contract.NatComparison.objectPointer compareIds))
    (incTarget : ExternalTarget program
      (NatAbsClight.function Contract.NatComparison.objectPointer ids) ids.inc
      (RefCountRuntimeLayer.unaryExternal LP64ClightContext.context "lean_inc")
      [Contract.NatComparison.objectPointer] .void Clight.defaultCallingConvention)
    {negFunction : Clight.Function}
    (negTarget : CallTarget program
      (NatAbsClight.function Contract.NatComparison.objectPointer ids) ids.intNeg negFunction)
    (negSignature : ClightSemantics.fundefType (.internal negFunction) =
      .function [Contract.NatComparison.objectPointer] Contract.NatComparison.objectPointer
        Clight.defaultCallingConvention)
    (toNatTarget : CallTarget program
      (NatAbsClight.function Contract.NatComparison.objectPointer ids) ids.toNat
      (toNatFunction Contract.NatComparison.objectPointer ids))
    {ghost : MpzGhost} (compareContracts : ContractLayer.Includes runtime ghost)
    (contracts : ContractLayer.IncludesOf Contract.NatAbs.family.entries runtime ghost)
    (framed : ghost.Framed) {x : Value} {i : Int} {memory dropped : Memory.State}
    (reads : ∀ later : Memory.State, memory.PreservesExistingBlocks later →
      ghost.intOf later x = some i)
    (counted : 0 ≤ i → ∀ block : Block, x = .pointer block Offset.zero →
      memory.validBlock block ∧ ∃ rc rc' : Int32, DecRef.CountAt memory block Offset.zero rc ∧
        CertiLean.Runtime.RcModel.decRef (CertiLean.Runtime.RcModel.incRefN rc 1) =
          some rc' ∧
        ((memory.store .int32 block 0 (.int rc'.toUInt32) = some dropped ∧
            memory.validAccess .int32 block 0 .writable = true) ∨
          (rc = 0 ∧ dropped = memory)))
    (otherwise : (i < 0 ∨ ∀ block : Block, x ≠ .pointer block Offset.zero) → dropped = memory)
    (negReturns : i < 0 → ∀ start : Memory.State, memory.nextBlock.toNat ≤ start.nextBlock.toNat →
      (∀ later : Memory.State, start.PreservesExistingBlocks later → ghost.intOf later x = some i) →
      IntArithBig.CallReturnsInt program runtime ghost negFunction [x] start (-i))
    (admits : ∀ later : Memory.State, memory.nextBlock.toNat ≤ later.nextBlock.toNat →
      Contract.NatAbs.family.Admits ghost later) :
    NatArithRun.CallReturnsNatAfter program runtime ghost
      (NatAbsClight.function Contract.NatComparison.objectPointer ids) [x] memory dropped
      i.natAbs := by
  by_cases negative : i < 0
  · obtain rfl := otherwise (.inl negative)
    have natAbs_eq : i.natAbs = (-i).toNat := by omega
    rw [natAbs_eq]
    exact natAbs_negative_callReturn slice isScalar bigTarget boxTarget compareSlice lessTarget
      negTarget negSignature toNatTarget compareContracts contracts framed negative reads
      (negReturns negative) admits
  have nonnegative : 0 ≤ i := by omega
  have natAbs_eq : i.natAbs = i.toNat := by omega
  rw [natAbs_eq]
  have reading := reads memory (Memory.State.PreservesExistingBlocks.refl memory)
  rcases Contract.NatComparison.read_shape (c := .intEq) reading with ⟨w, rfl, -⟩ | ⟨block, rfl⟩
  · obtain rfl := otherwise (.inr fun _ same => by cases same)
    exact natAbs_tagged_nonnegative_callReturn slice isScalar refCounts boxTarget compareSlice
      lessTarget incTarget toNatTarget compareContracts nonnegative reading
  · obtain ⟨valid, rc, rc', count, drops, drop⟩ := counted nonnegative block rfl
    exact natAbs_heap_nonnegative_callReturn slice isScalar refCounts bigTarget boxTarget
      compareSlice lessTarget incTarget toNatTarget compareContracts contracts framed nonnegative
      valid count drops drop reading admits

/-- The premises of the theorems above on the ghost and the count hold together: the ghost
`MpzGhost.ofExtent` has the frame law and admits the contracts at every memory, and the count `1`
of a fresh object comes back after one increment and one drop. -/
example (memory incremented : Memory.State) :
    MpzGhost.ofExtent.Framed ∧
      (∀ later : Memory.State, incremented.PreservesExistingBlocks later →
        Contract.NatAbs.family.Admits MpzGhost.ofExtent later) ∧
      (∀ later : Memory.State, memory.nextBlock.toNat ≤ later.nextBlock.toNat →
        Contract.NatAbs.family.Admits MpzGhost.ofExtent later) ∧
      CertiLean.Runtime.RcModel.decRef (CertiLean.Runtime.RcModel.incRefN 1 1) = some 1 :=
  ⟨MpzGhost.ofExtent_framed, fun later _ => Contract.NatAbs.family.ofExtent_admits later,
    fun later _ => Contract.NatAbs.family.ofExtent_admits later,
    CertiLean.Runtime.RefCount.Encodes.decRef_incRefN_one (references := .singleThreaded 1)
      ⟨by decide, rfl⟩ (show 1 + 1 < 2 ^ 31 by decide) nofun⟩

/-- **The premise `negReturns` from the return of a function of `lean_int_neg`.** When `function`
returns the negation of every value that the ghost reads, from every memory from which the ghost
also admits the contracts of `Contract.IntArith.family` at every memory that preserves its blocks
(`IntArithRun.ReturnsEval` of `IntArithRun.intOp .neg`), and the ghost admits these contracts in
every memory whose frontier is not below that of `memory`, then `function` returns `-i` from every
memory whose frontier is not below that of `memory` and at which `x` reads `i` at every later
memory: the premise `negReturns` of `natAbs_negative_callReturn` and `natAbs_callReturn`. -/
theorem negReturns_of_returnsEval {ghost : MpzGhost} {function : Clight.Function}
    (returns : IntArithRun.ReturnsEval program runtime ghost (IntArithRun.intOp .neg) function)
    {memory : Memory.State}
    (intAdmits : ∀ later : Memory.State, memory.nextBlock.toNat ≤ later.nextBlock.toNat →
      Contract.IntArith.family.Admits ghost later)
    {x : Value} {i : Int} (start : Memory.State)
    (grown : memory.nextBlock.toNat ≤ start.nextBlock.toNat)
    (reads : ∀ later : Memory.State, start.PreservesExistingBlocks later →
      ghost.intOf later x = some i) :
    IntArithBig.CallReturnsInt program runtime ghost function [x] start (-i) :=
  returns (xs := [x]) (is := [i]) start rfl fun later preserved =>
    ⟨intAdmits later (Nat.le_trans grown preserved.frontierMonotone), by
      simp only [List.map_cons, List.map_nil, reads later preserved]⟩

/-- The premises `negSignature` and `negReturns` of `natAbs_callReturn` hold for the Clight1
`lean_int_neg` of the LP64 lowering (`IntArithRun.lp64Function .neg`) in every program with its
slice, at every runtime that includes the adapted `lean_is_scalar` and the contracts at a ghost
with the frame law that admits the contracts of `Contract.IntArith.family` in every memory whose
frontier is not below that of `memory` (`MpzGhost.ofExtent` in every memory,
`Contract.Family.ofExtent_admits`; `MpzGhost.withWord` where the blocks of its entry world are
valid, `Contract.Family.withWord_admits`): `negReturns_of_returnsEval` at
`IntArithRun.Slice.returnsEval`. -/
example (slice : IntArithRun.Slice program .neg) (isScalar : IsScalarRuntimeLayer.Includes runtime)
    {ghost : MpzGhost} (layer : ContractLayer.Includes runtime ghost)
    (contracts : ContractLayer.IncludesOf Contract.IntArith.family.entries runtime ghost)
    (framed : ghost.Framed) {memory : Memory.State}
    (intAdmits : ∀ later : Memory.State, memory.nextBlock.toNat ≤ later.nextBlock.toNat →
      Contract.IntArith.family.Admits ghost later)
    {x : Value} {i : Int} :
    ClightSemantics.fundefType (.internal (IntArithRun.lp64Function .neg)) =
      .function [Contract.NatComparison.objectPointer] Contract.NatComparison.objectPointer
        Clight.defaultCallingConvention ∧
    ∀ start : Memory.State, memory.nextBlock.toNat ≤ start.nextBlock.toNat →
      (∀ later : Memory.State, start.PreservesExistingBlocks later → ghost.intOf later x = some i) →
      IntArithBig.CallReturnsInt program runtime ghost (IntArithRun.lp64Function .neg) [x] start
        (-i) :=
  ⟨rfl, negReturns_of_returnsEval (slice.returnsEval isScalar layer contracts framed) intAdmits⟩

/-- At `MpzGhost.ofExtent`, the premise `intAdmits` of `negReturns_of_returnsEval` holds at every
memory (`Contract.Family.ofExtent_admits`). -/
example (memory : Memory.State) :
    ∀ later : Memory.State, memory.nextBlock.toNat ≤ later.nextBlock.toNat →
      Contract.IntArith.family.Admits MpzGhost.ofExtent later :=
  fun later _ => Contract.IntArith.family.ofExtent_admits later

end CertiLean.Tactic.Header.NatAbs
