/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Header.NatDivision
import CertiLean.Tactic.Header.NatRemainder
import CertiLeanTest.Header.NatArithBig
import CertiLeanTest.Header.ArraySize
import CertiLean.Tactic.Axioms

/-!
# `lean_nat_div` and `lean_nat_mod` in checked programs, under the contracts

Scope: `Tactic.Header.NatDivision.computes_natDivision_small`, `natDivision_big_callReturn` and
`natDivision_callReturn`, and `Tactic.Header.NatRemainder.natRemainder_callRetains`.

* `divisionProgram op`: a checked program with the adapted external `lean_is_scalar`, the inline
  header's `lean_unbox`, the Clight1 `lean_box` of LP64, the external of the contract of the slow
  path of `op` and the Clight1 function of `op` (`NatArithClight.Division.function`) at the
  identifiers of `NatSubSmall`.
* `natDivision_computes`: the premises of `computes_natDivision_small` hold there, for both
  operations and the tagged words of every `a < 2 ^ 63` and `b < 2 ^ 63`;
  `natDiv_zero_computes` and `natMod_zero_computes` are its instances on the zero divisor, with
  the results `0` and `7` on `7`.
* `natDivision_big_returns`: the premises of `natDivision_big_callReturn` hold there, on the
  block that `MpzGhost.ofExtent` reads as `2 ^ 63` and the tagged `3`.
* `natDivision_tagged_returns` and `natDivision_heap_returns`: the premises of
  `natDivision_callReturn` hold there, on the tagged words of every `a, b < 2 ^ 63`, and on the
  same block and the tagged `3`.
* `natMod_retains`: the premises of `natRemainder_callRetains` hold there, on the same block
  after the store of the count `1` and the tagged zero: `lean_nat_mod` returns the block itself.
* `retained_relation_holds`: the premises of `retained_relation` hold at the source state of one
  MPZ object and that memory, in the world that maps the object to the block.
* `retained_callRunAt_holds`: the premises of `retained_callRunAt` hold there for `lean_nat_mod`,
  at an invariant that holds at that world and memory: the block of address 0 is valid, reads
  `2 ^ 63` and has a writable count.
* `natMod_clightCallRunAt_holds`: the premises of `natMod_clightCallRunAt` hold there for
  `lean_nat_mod` at the same invariant, and the source step of `Nat.mod` on `[.heap 0, .tagged 0]`
  is its retained branch.
* `mpzCounted_holds`: the invariant with counts `MpzCounted` holds at that world and memory, and
  so its `retainedReads` at the object and its `retainedKeeps` after the increment of the object.
-/

namespace CertiLeanTest.Header.NatDivision

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain
open CertiLean.Tactic.Header.NatDivision
open CertiLean.Tactic.Header.NatArithBig (CallReturnsNat)
open CertiLean.Tactic.Header.NatRemainder (CallRetainsNat natRemainder_callRetains
  retained_relation natRemainder_retainsApply retained_callRunAt natMod_clightCallRunAt
  countReady_of_preserved MpzCounted MpzCounted.retainedReads MpzCounted.retainedKeeps)
open CertiLeanTest.Header.ArraySize (single single_heap singleWorld)
open CertiLean.EmitC.NatArithClight (Division)
open CertiLeanTest.Header.NatSubSmall (headerIds ids boxIds natSubId)
open CertiLeanTest.Header.NatArithBig (pointer testRuntime)

/-- The program input of the adapted `lean_is_scalar`, the header's `lean_unbox`, the Clight1
`lean_box` of LP64, the external of the contract of the slow path of `op` and the function of
`op`. -/
def divisionInput (op : Division) : Clight.ProgramInput where
  compositeTypes := []
  definitions :=
    [(ids.isScalar, .function (AdaptedHeader.isScalarFundef pointer)),
      (ids.unbox, .function (.internal (Clight1Header.unboxFunction headerIds))),
      (ids.box, .function (.internal
        (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds))),
      (ids.big, .function (.external
        (Contract.NatArith.family.entry (.big op.contract)).external [pointer, pointer] pointer
        Clight.defaultCallingConvention)),
      (natSubId, .function (.internal (op.function pointer ids)))]
  publicNames := []
  main := natSubId

/-- The checked program of `divisionInput op`. -/
def divisionProgram (op : Division) : CheckedProgram where
  input := divisionInput op
  composites := CompositeEnvironment.empty
  compositeCheck := rfl

/-- The names of `divisionInput op` are distinct. -/
theorem names_nodup (op : Division) :
    ((divisionProgram op).input.definitions.map Prod.fst).Nodup := by
  cases op <;> decide

/-- **The satisfiability instance of `computes_natDivision_small`.** At every runtime
`IsScalarRuntimeLayer.extend base`, the function of `op` in `divisionProgram op` has an execution
returning `taggedWord (op.contract.apply a b)` on `taggedWord a` and `taggedWord b` for every
`a < 2 ^ 63` and `b < 2 ^ 63`. -/
theorem natDivision_computes (op : Division) (base : Interface) {a b : Nat}
    (firstSmall : a < 2 ^ 63) (secondSmall : b < 2 ^ 63) :
    Computes (divisionProgram op) (IsScalarRuntimeLayer.extend base) (op.function pointer ids)
      [.long (taggedWord a), .long (taggedWord b)]
      (.long (taggedWord (op.contract.apply a b))) :=
  computes_natDivision_small op boxIds (by decide)
    ⟨names_nodup op, .head _, by cases op <;> decide⟩
    (.internal rfl ⟨names_nodup op, .tail _ (.head _), by cases op <;> decide⟩)
    ⟨names_nodup op, .tail _ (.tail _ (.head _)), by cases op <;> decide⟩
    rfl (IsScalarRuntimeLayer.includes_extend base) firstSmall secondSmall

/-- **`lean_nat_div` by zero**: on the tagged `7` and the tagged `0` it has an execution
returning the tagged `0` (`lean_box(0)`). -/
theorem natDiv_zero_computes (base : Interface) :
    Computes (divisionProgram .div) (IsScalarRuntimeLayer.extend base)
      (Division.div.function pointer ids)
      [.long (taggedWord 7), .long (taggedWord 0)] (.long (taggedWord 0)) :=
  natDivision_computes .div base (a := 7) (b := 0) (by decide) (by decide)

/-- **`lean_nat_mod` by zero**: on the tagged `7` and the tagged `0` it has an execution
returning the tagged `7` (`lean_box(n1)`). -/
theorem natMod_zero_computes (base : Interface) :
    Computes (divisionProgram .mod) (IsScalarRuntimeLayer.extend base)
      (Division.mod.function pointer ids)
      [.long (taggedWord 7), .long (taggedWord 0)] (.long (taggedWord 7)) :=
  natDivision_computes .mod base (a := 7) (b := 0) (by decide) (by decide)

/-- **The satisfiability instance of `natDivision_big_callReturn`.** At `testRuntime base`, from
the memory after an allocation on `[0, 16 + code (2 ^ 63))`, whose block `MpzGhost.ofExtent` reads
as `2 ^ 63`, on the pointer to that block and the tagged `3`, on which both slow paths build their
result, the function of `op` runs back to every caller with a result that `ofExtent` reads in the
final memory as `op.contract.apply (2 ^ 63) 3`. -/
theorem natDivision_big_returns (op : Division) (base : Interface) (start : Memory.State) :
    CallReturnsNat (divisionProgram op) (testRuntime base) MpzGhost.ofExtent
      (op.function pointer ids) [.pointer start.nextBlock Offset.zero, .long (taggedWord 3)]
      (start.allocate 0 (16 + MpzGhost.code ((2 ^ 63 : Nat) : Int))).1
      (op.contract.apply (2 ^ 63) 3) := by
  have valid := start.allocate_validBlock_new 0 (16 + MpzGhost.code ((2 ^ 63 : Nat) : Int))
  have fresh : (start.allocate 0 (16 + MpzGhost.code ((2 ^ 63 : Nat) : Int))).2 =
      start.nextBlock := rfl
  rw [fresh] at valid
  refine natDivision_big_callReturn op (program := divisionProgram op)
    (runtime := testRuntime base) (ids := ids) (headerIds := headerIds) (by decide)
    ⟨names_nodup op, .head _, by cases op <;> decide⟩
    ⟨names_nodup op, .tail _ (.tail _ (.tail _ (.head _))), by cases op <;> decide⟩
    ((IsScalarRuntimeLayer.includes_extend base).lift _)
    (Contract.NatArith.family.includes_ofExtent (IsScalarRuntimeLayer.extend base))
    MpzGhost.ofExtent_framed (Or.inl ⟨_, _, rfl, rfl⟩) (by cases op <;> rfl) _
    fun later preservation =>
      ⟨Contract.NatArith.family.ofExtent_admits later, ?_,
        MpzGhost.natOf_taggedWord _ _ (by decide)⟩
  simp only [MpzGhost.natOf, ite_true]
  rw [MpzGhost.ofExtent_preserved preservation valid, MpzGhost.ofExtent_allocate]
  rfl

/-- **The satisfiability instance of `natDivision_callReturn` on the fast path.** At
`testRuntime base`, from every memory, on the tagged words of `a < 2 ^ 63` and `b < 2 ^ 63`, the
function of `op` runs back to every caller with a result that `ofExtent` reads in the final
memory as `op.contract.apply a b`. -/
theorem natDivision_tagged_returns (op : Division) (base : Interface) (memory : Memory.State)
    {a b : Nat} (firstSmall : a < 2 ^ 63) (secondSmall : b < 2 ^ 63) :
    CallReturnsNat (divisionProgram op) (testRuntime base) MpzGhost.ofExtent
      (op.function pointer ids) [.long (taggedWord a), .long (taggedWord b)] memory
      (op.contract.apply a b) :=
  natDivision_callReturn op (program := divisionProgram op) (runtime := testRuntime base)
    (ids := ids) (headerIds := headerIds) boxIds (by decide)
    ⟨names_nodup op, .head _, by cases op <;> decide⟩
    (.internal rfl ⟨names_nodup op, .tail _ (.head _), by cases op <;> decide⟩)
    ⟨names_nodup op, .tail _ (.tail _ (.head _)), by cases op <;> decide⟩
    rfl ⟨names_nodup op, .tail _ (.tail _ (.tail _ (.head _))), by cases op <;> decide⟩
    ((IsScalarRuntimeLayer.includes_extend base).lift _)
    (Contract.NatArith.family.includes_ofExtent (IsScalarRuntimeLayer.extend base))
    MpzGhost.ofExtent_framed (by cases op <;> rfl) memory fun later _ =>
      ⟨Contract.NatArith.family.ofExtent_admits later,
        MpzGhost.natOf_taggedWord _ _ firstSmall, MpzGhost.natOf_taggedWord _ _ secondSmall⟩

/-- **The satisfiability instance of `natDivision_callReturn` on a heap argument.** At
`testRuntime base`, from the memory after an allocation on `[0, 16 + code (2 ^ 63))`, on the
pointer to that block and the tagged `3`, the function of `op` runs back to every caller with a
result that `ofExtent` reads in the final memory as `op.contract.apply (2 ^ 63) 3`. -/
theorem natDivision_heap_returns (op : Division) (base : Interface) (start : Memory.State) :
    CallReturnsNat (divisionProgram op) (testRuntime base) MpzGhost.ofExtent
      (op.function pointer ids) [.pointer start.nextBlock Offset.zero, .long (taggedWord 3)]
      (start.allocate 0 (16 + MpzGhost.code ((2 ^ 63 : Nat) : Int))).1
      (op.contract.apply (2 ^ 63) 3) := by
  have valid := start.allocate_validBlock_new 0 (16 + MpzGhost.code ((2 ^ 63 : Nat) : Int))
  have fresh : (start.allocate 0 (16 + MpzGhost.code ((2 ^ 63 : Nat) : Int))).2 =
      start.nextBlock := rfl
  rw [fresh] at valid
  refine natDivision_callReturn op (program := divisionProgram op) (runtime := testRuntime base)
    (ids := ids) (headerIds := headerIds) boxIds (by decide)
    ⟨names_nodup op, .head _, by cases op <;> decide⟩
    (.internal rfl ⟨names_nodup op, .tail _ (.head _), by cases op <;> decide⟩)
    ⟨names_nodup op, .tail _ (.tail _ (.head _)), by cases op <;> decide⟩
    rfl ⟨names_nodup op, .tail _ (.tail _ (.tail _ (.head _))), by cases op <;> decide⟩
    ((IsScalarRuntimeLayer.includes_extend base).lift _)
    (Contract.NatArith.family.includes_ofExtent (IsScalarRuntimeLayer.extend base))
    MpzGhost.ofExtent_framed (by cases op <;> rfl) _ fun later preservation =>
      ⟨Contract.NatArith.family.ofExtent_admits later, ?_,
        MpzGhost.natOf_taggedWord _ _ (by decide)⟩
  simp only [MpzGhost.natOf, ite_true]
  rw [MpzGhost.ofExtent_preserved preservation valid, MpzGhost.ofExtent_allocate]
  rfl

/-- **The satisfiability instance of `natRemainder_callRetains`.** At `testRuntime base`, from
the memory after an allocation on `[0, 16 + code (2 ^ 63))`, whose block `MpzGhost.ofExtent` reads
as `2 ^ 63`, and the store of the count `1` at offset 0 of that block, on the pointer to the block
and the tagged zero, `lean_nat_mod` returns the pointer itself with its count incremented. -/
theorem natMod_retains (base : Interface) (start : Memory.State) :
    ∃ counted : Memory.State,
      CallRetainsNat (divisionProgram .mod) (testRuntime base) MpzGhost.ofExtent
        (Division.mod.function pointer ids)
        [.pointer start.nextBlock Offset.zero, .long (taggedWord 0)] counted
        (.pointer start.nextBlock Offset.zero) := by
  have valid := start.allocate_validBlock_new 0 (16 + MpzGhost.code ((2 ^ 63 : Nat) : Int))
  have fresh : (start.allocate 0 (16 + MpzGhost.code ((2 ^ 63 : Nat) : Int))).2 =
      start.nextBlock := rfl
  have writable : (start.allocate 0 (16 + MpzGhost.code ((2 ^ 63 : Nat) : Int))).1.validAccess
      .int32 start.nextBlock 0 .writable = true := by
    rw [← fresh]
    exact Memory.State.allocate_validAccess _ _ _ _ _ _ (Int.le_refl _) (by decide) rfl
  rw [fresh] at valid
  obtain ⟨counted, stored⟩ := DecRef.store_some (.int (1 : Int32).toUInt32) writable
  have countedValid : counted.validBlock start.nextBlock := by
    unfold Memory.State.validBlock at valid ⊢
    rw [Memory.State.nextBlock_store stored]
    exact valid
  refine ⟨counted, natRemainder_callRetains (program := divisionProgram .mod)
    (runtime := testRuntime base) (ids := ids) (headerIds := headerIds) (by decide)
    ⟨names_nodup .mod, .head _, by decide⟩
    ⟨names_nodup .mod, .tail _ (.tail _ (.tail _ (.head _))), by decide⟩
    ((IsScalarRuntimeLayer.includes_extend base).lift _)
    (Contract.NatArith.family.includes_ofExtent (IsScalarRuntimeLayer.extend base))
    (a := 2 ^ 63) counted countedValid fun later preservation =>
      ⟨Contract.NatArith.family.ofExtent_admits later, ?_, start.nextBlock, 1, rfl,
        ((preservation.agrees _ countedValid).load _ _).symm.trans
          (DecRef.CountAt.of_store (offset := Offset.zero) stored),
        ((preservation.agrees _ countedValid).validAccess .int32 0 .writable).symm.trans
          ((Memory.State.validAccess_store stored _ _ _ _).trans writable)⟩⟩
  simp only [MpzGhost.natOf, ite_true]
  rw [MpzGhost.ofExtent_preserved preservation countedValid, MpzGhost.ofExtent_store stored,
    MpzGhost.ofExtent_allocate]
  rfl

/-- The source state of one MPZ object of `2 ^ 63` at address 0. -/
abbrev mpzState : CertiLean.Runtime.State :=
  single (CertiLean.Runtime.HeapObject.initialMPZ (2 ^ 63))

/-- **One MPZ object related.** For every projection naming, `mpzState` is related to every memory
in the world that maps address 0 to a valid block, with no reserved block: the object is no
constructor, so no block is read. -/
theorem mpzRelation (projectionIds : ProjectionHeaderClight.Identifiers) {memory : Memory.State}
    {block : Block} (valid : memory.validBlock block) :
    AllocationStateRelation projectionIds (fun _ => False) (singleWorld memory block valid)
      mpzState memory := by
  have lookup : ∀ {address found}, mpzState.heap address = some found →
      address = 0 ∧ found = CertiLean.Runtime.HeapObject.initialMPZ (2 ^ 63) := by
    intro address found here
    rw [single_heap] at here
    split at here
    · exact ⟨by assumption, (Option.some.inj here).symm⟩
    · cases here
  refine
    { sourceNext_eq := rfl, targetNext_eq := rfl, sourceWellFormed := ?_,
      avoidsReserved := fun _ _ reserved => reserved, constructors := ?_ }
  · refine ⟨fun address found here => ?_, fun address found here => ?_⟩
    · obtain ⟨rfl, -⟩ := lookup here
      exact Nat.zero_lt_one
    · obtain ⟨-, rfl⟩ := lookup here
      exact CertiLean.Runtime.HeapObject.initialMPZ_valid _
  · intro address found _ _ _ here payload
    obtain ⟨-, rfl⟩ := lookup here
    cases payload

/-- **The satisfiability instance of `retained_relation`.** For every projection naming, the source
state `single (initialMPZ (2 ^ 63))` and the memory after an allocation and the store of the count
`1` are related in the world that maps address 0 to the block; the source increment of address 0
and the count write there exist, and `retained_relation` relates the incremented state to the
memory after the write (with no other activity: the call keeps every block). -/
theorem retained_relation_holds (projectionIds : ProjectionHeaderClight.Identifiers)
    (start : Memory.State) :
    ∃ (allocation : BlockAllocation) (memory callMemory : Memory.State)
      (later : CertiLean.Runtime.State),
      AllocationStateRelation projectionIds (fun _ => False) allocation
          (single (CertiLean.Runtime.HeapObject.initialMPZ (2 ^ 63))) memory ∧
        CertiLean.Runtime.Increment (.heap 0) 1 true false
          (single (CertiLean.Runtime.HeapObject.initialMPZ (2 ^ 63))) later ∧
        RefCountRuntimeLayer.IncrementMemory memory (allocation.embedding 0) 1 callMemory ∧
        ∃ laterAllocation : BlockAllocation,
          AllocationStateRelation projectionIds (fun _ => False) laterAllocation later
            callMemory := by
  have valid := start.allocate_validBlock_new 0 8
  have fresh : (start.allocate 0 8).2 = start.nextBlock := rfl
  have writable : (start.allocate 0 8).1.validAccess .int32 start.nextBlock 0 .writable = true := by
    rw [← fresh]
    exact Memory.State.allocate_validAccess _ _ _ _ _ _ (Int.le_refl _) (by decide) rfl
  rw [fresh] at valid
  obtain ⟨counted, stored⟩ := DecRef.store_some (.int (1 : Int32).toUInt32) writable
  have countedValid : counted.validBlock start.nextBlock := by
    unfold Memory.State.validBlock at valid ⊢
    rw [Memory.State.nextBlock_store stored]
    exact valid
  obtain ⟨callMemory, increment⟩ := RefCountRuntimeLayer.exists_incrementMemory (n := 1)
    (DecRef.CountAt.of_store (offset := Offset.zero) stored)
    ((Memory.State.validAccess_store stored _ _ _ _).trans writable)
  have relation := mpzRelation projectionIds countedValid
  have step : CertiLean.Runtime.Increment (.heap 0) 1 true false
      (single (CertiLean.Runtime.HeapObject.initialMPZ (2 ^ 63))) _ :=
    .heap (by rw [single_heap]; rfl)
  obtain ⟨laterAllocation, -, -, -, laterRelation⟩ :=
    retained_relation relation (Memory.State.PreservesExistingBlocks.refl _) step increment
      (fun _ _ => Memory.State.AgreesAt.refl _ _) rfl
  exact ⟨_, counted, callMemory, _, relation, step, increment, laterAllocation, laterRelation⟩

/-- **The satisfiability instance of `retained_callRunAt`.** At `testRuntime base`, for every
projection naming, the invariant `good` (address 0 maps to the block of an allocation on
`[0, 16 + code (2 ^ 63))`, which is valid, reads `2 ^ 63` under `MpzGhost.ofExtent` and has a
writable count) holds at `mpzState` and the memory after the store of the count `1`, related in
the world of that block, and the source increment of address 0 has a `ClightCallRunAt good` of
`lean_nat_mod` on `[.heap 0, .tagged 0]`: `reads` and `keeps` hold at `good`. -/
theorem retained_callRunAt_holds (base : Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (start : Memory.State) :
    ∃ (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
      (later : CertiLean.Runtime.State) (allocation : BlockAllocation) (memory : Memory.State),
      AllocationStateRelation projectionIds (fun _ => False) allocation mpzState memory ∧
        good allocation mpzState memory ∧
        ClightCallRunAt good (divisionProgram .mod) (testRuntime base) projectionIds
          (Division.mod.function pointer ids) (fun _ => True) [.heap 0, .tagged 0] mpzState later
          (.heap 0) := by
  have valid := start.allocate_validBlock_new 0 (16 + MpzGhost.code ((2 ^ 63 : Nat) : Int))
  have fresh : (start.allocate 0 (16 + MpzGhost.code ((2 ^ 63 : Nat) : Int))).2 =
      start.nextBlock := rfl
  have writable : (start.allocate 0 (16 + MpzGhost.code ((2 ^ 63 : Nat) : Int))).1.validAccess
      .int32 start.nextBlock 0 .writable = true := by
    rw [← fresh]
    exact Memory.State.allocate_validAccess _ _ _ _ _ _ (Int.le_refl _) (by decide) rfl
  rw [fresh] at valid
  obtain ⟨counted, stored⟩ := DecRef.store_some (.int (1 : Int32).toUInt32) writable
  have countedValid : counted.validBlock start.nextBlock := by
    unfold Memory.State.validBlock at valid ⊢
    rw [Memory.State.nextBlock_store stored]
    exact valid
  let good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop :=
    fun allocation _ memory => allocation.embedding 0 = start.nextBlock ∧
      memory.validBlock start.nextBlock ∧
      MpzGhost.ofExtent.mpzOf memory start.nextBlock = some ((2 ^ 63 : Nat) : Int) ∧
      Contract.CountReady memory (.pointer start.nextBlock Offset.zero)
  have step : CertiLean.Runtime.Increment (.heap 0) 1 true false mpzState _ :=
    .heap (by rw [single_heap]; rfl)
  have retains := natRemainder_retainsApply (program := divisionProgram .mod)
    (runtime := testRuntime base) (ids := ids) (headerIds := headerIds) (by decide)
    ⟨names_nodup .mod, .head _, by decide⟩
    ⟨names_nodup .mod, .tail _ (.tail _ (.tail _ (.head _))), by decide⟩
    ((IsScalarRuntimeLayer.includes_extend base).lift _)
    (Contract.NatArith.family.includes_ofExtent (IsScalarRuntimeLayer.extend base))
  refine ⟨good, _, _, counted, mpzRelation projectionIds countedValid,
    ⟨rfl, countedValid, ?_, start.nextBlock, 1, rfl,
      DecRef.CountAt.of_store (offset := Offset.zero) stored,
      (Memory.State.validAccess_store stored _ _ _ _).trans writable⟩,
    retained_callRunAt (a := 2 ^ 63) retains ?_ ?_ step trivial⟩
  · rw [MpzGhost.ofExtent_store stored, MpzGhost.ofExtent_allocate]
  · intro reserved allocation memory laterMemory _ holds preserved
    obtain ⟨embed, blockValid, mpz, ready⟩ := holds
    refine ⟨Contract.NatArith.family.ofExtent_admits _, ?_, ?_⟩
    · rw [embed]
      simp only [MpzGhost.natOf, ite_true]
      rw [MpzGhost.ofExtent_preserved preserved blockValid, mpz]
      rfl
    · rw [embed]
      exact countReady_of_preserved blockValid preserved ready
  · intro reserved allocation laterAllocation memory bodyMemory callMemory laterMemory relation
      holds extension images body retained agrees frontier _
    obtain ⟨embed, blockValid, mpz, ready⟩ := holds
    have zero : 0 < allocation.sourceNext := by
      rw [← relation.sourceNext_eq]
      exact Nat.zero_lt_one
    rw [embed] at retained
    obtain ⟨-, ⟨_, same, increment⟩, mpzSame⟩ := retained
    cases same
    have bodyValid : bodyMemory.validBlock start.nextBlock := body.validBlock blockValid
    obtain ⟨_, rc, same, count, countWritable⟩ := ready
    cases same
    have bodyWritable :=
      ((body.agrees _ blockValid).validAccess .int32 0 .writable).symm.trans countWritable
    refine ⟨(images 0 zero).trans embed, ?_, ?_, ?_⟩
    · unfold Memory.State.validBlock at bodyValid ⊢
      rw [frontier, increment.nextBlock_eq]
      exact bodyValid
    · rw [MpzGhost.ofExtent_framed.agrees (agrees _ blockValid), mpzSame,
        MpzGhost.ofExtent_preserved body blockValid, mpz]
    · obtain ⟨counted, bodyCount, stored | ⟨_, rfl⟩⟩ := increment
      · exact ⟨_, _, rfl,
          ((agrees _ blockValid).load _ _).symm.trans
            (DecRef.CountAt.of_store (offset := Offset.zero) stored),
          ((agrees _ blockValid).validAccess .int32 0 .writable).symm.trans
            ((Memory.State.validAccess_store stored _ _ _ _).trans bodyWritable)⟩
      · exact ⟨_, _, rfl, ((agrees _ blockValid).load _ _).symm.trans bodyCount,
          ((agrees _ blockValid).validAccess .int32 0 .writable).symm.trans bodyWritable⟩

/-- **The satisfiability instance of `natMod_clightCallRunAt`.** At `testRuntime base`, for every
projection naming, at the invariant `good` of `retained_callRunAt_holds` (address 0 maps to a valid
block that `MpzGhost.ofExtent` reads as `2 ^ 63`, with a writable count), which holds at
`mpzState` and the memory after the store of the count `1`, every premise of
`natMod_clightCallRunAt` holds for `lean_nat_mod`: `returns` is `natDivision_callReturn .mod`,
`retains` is `natRemainder_retainsApply`, `reads` ties the one MPZ object, and `keeps`, `grows`
and `retainedKeeps` carry `good` to every extended world and preserving memory. The source step
of `Nat.mod` on `[.heap 0, .tagged 0]` is the increment of address 0. -/
theorem natMod_clightCallRunAt_holds (base : Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (start : Memory.State) :
    ∃ (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
      (later : CertiLean.Runtime.State) (allocation : BlockAllocation) (memory : Memory.State),
      AllocationStateRelation projectionIds (fun _ => False) allocation mpzState memory ∧
        good allocation mpzState memory ∧
        ClightCallRunAt good (divisionProgram .mod) (testRuntime base) projectionIds
          (Division.mod.function pointer ids) (fun _ => True) [.heap 0, .tagged 0] mpzState later
          (.heap 0) := by
  have valid := start.allocate_validBlock_new 0 (16 + MpzGhost.code ((2 ^ 63 : Nat) : Int))
  have fresh : (start.allocate 0 (16 + MpzGhost.code ((2 ^ 63 : Nat) : Int))).2 =
      start.nextBlock := rfl
  have writable : (start.allocate 0 (16 + MpzGhost.code ((2 ^ 63 : Nat) : Int))).1.validAccess
      .int32 start.nextBlock 0 .writable = true := by
    rw [← fresh]
    exact Memory.State.allocate_validAccess _ _ _ _ _ _ (Int.le_refl _) (by decide) rfl
  rw [fresh] at valid
  obtain ⟨counted, stored⟩ := DecRef.store_some (.int (1 : Int32).toUInt32) writable
  have countedValid : counted.validBlock start.nextBlock := by
    unfold Memory.State.validBlock at valid ⊢
    rw [Memory.State.nextBlock_store stored]
    exact valid
  let good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop :=
    fun allocation _ memory => allocation.embedding 0 = start.nextBlock ∧
      memory.validBlock start.nextBlock ∧
      MpzGhost.ofExtent.mpzOf memory start.nextBlock = some ((2 ^ 63 : Nat) : Int) ∧
      Contract.CountReady memory (.pointer start.nextBlock Offset.zero)
  have carried : ∀ {reserved : Block → Prop} {allocation laterAllocation : BlockAllocation}
      {state state' : CertiLean.Runtime.State} {memory laterMemory : Memory.State},
      AllocationStateRelation projectionIds reserved allocation mpzState memory →
        good allocation state memory → allocation.Extends laterAllocation →
          memory.PreservesExistingBlocks laterMemory → good laterAllocation state' laterMemory := by
    intro reserved allocation laterAllocation state state' memory laterMemory relation holds
      extension preserved
    obtain ⟨embed, blockValid, mpz, counts⟩ := holds
    have zero : 0 < allocation.sourceNext := by
      rw [← relation.sourceNext_eq]
      exact Nat.zero_lt_one
    exact ⟨(extension.toBlock_eq zero).trans embed, preserved.validBlock blockValid,
      by rw [MpzGhost.ofExtent_preserved preserved blockValid, mpz],
      countReady_of_preserved blockValid preserved counts⟩
  have step : CertiLean.Runtime.Increment (.heap 0) 1 true false mpzState _ :=
    .heap (by rw [single_heap]; rfl)
  have retains := natRemainder_retainsApply (program := divisionProgram .mod)
    (runtime := testRuntime base) (ids := ids) (headerIds := headerIds) (by decide)
    ⟨names_nodup .mod, .head _, by decide⟩
    ⟨names_nodup .mod, .tail _ (.tail _ (.tail _ (.head _))), by decide⟩
    ((IsScalarRuntimeLayer.includes_extend base).lift _)
    (Contract.NatArith.family.includes_ofExtent (IsScalarRuntimeLayer.extend base))
  have large : CertiLean.Source.Model.NatRep mpzState (2 ^ 63) (.heap 0) :=
    .inr ⟨Nat.le_refl _, 0, _, rfl, by rw [single_heap]; rfl, rfl⟩
  have zeroRep : CertiLean.Source.Model.NatRep mpzState 0 (.tagged 0) := .inl ⟨by decide, rfl⟩
  refine ⟨good, _, _, counted, mpzRelation projectionIds countedValid,
    ⟨rfl, countedValid, ?_, start.nextBlock, 1, rfl,
      DecRef.CountAt.of_store (offset := Offset.zero) stored,
      (Memory.State.validAccess_store stored _ _ _ _).trans writable⟩,
    natMod_clightCallRunAt
      (fun _ _ _ _ memory built reads =>
        natDivision_callReturn .mod (program := divisionProgram .mod)
          (runtime := testRuntime base) (ids := ids) (headerIds := headerIds) boxIds (by decide)
          ⟨names_nodup .mod, .head _, by decide⟩
          (.internal rfl ⟨names_nodup .mod, .tail _ (.head _), by decide⟩)
          ⟨names_nodup .mod, .tail _ (.tail _ (.head _)), by decide⟩
          rfl ⟨names_nodup .mod, .tail _ (.tail _ (.tail _ (.head _))), by decide⟩
          ((IsScalarRuntimeLayer.includes_extend base).lift _)
          (Contract.NatArith.family.includes_ofExtent (IsScalarRuntimeLayer.extend base))
          MpzGhost.ofExtent_framed built memory reads)
      retains ?_ (fun _ _ _ _ _ relation holds extension preserved =>
        carried (state := mpzState) (state' := mpzState) relation holds extension preserved)
      (fun _ _ _ _ _ _ _ _ relation holds extension _ preserved _ _ _ =>
        carried (state := mpzState) (state' := mpzState) relation holds extension preserved)
      ?_ ?_ (.natMod large zeroRep ⟨rfl, step⟩) trivial⟩
  · rw [MpzGhost.ofExtent_store stored, MpzGhost.ofExtent_allocate]
  · intro reserved allocation memory laterMemory relation holds preserved
    obtain ⟨embed, blockValid, mpz, -⟩ := holds
    refine ⟨Contract.NatArith.family.ofExtent_admits _, ?_⟩
    intro address object value below found payload
    rw [single_heap] at found
    split at found
    · next isZero =>
        subst isZero
        cases found
        cases payload
        rw [embed, MpzGhost.ofExtent_preserved preserved blockValid, mpz]
        rfl
    · cases found
  · intro address a isHeap rep reserved allocation memory laterMemory _ holds preserved
    cases isHeap
    obtain ⟨embed, blockValid, mpz, counts⟩ := holds
    have value : a = 2 ^ 63 := by
      rcases rep with ⟨-, same⟩ | ⟨-, _, _, same, found, payload⟩
      · cases same
      · cases same
        rw [single_heap] at found
        cases found
        cases payload
        rfl
    subst value
    refine ⟨Contract.NatArith.family.ofExtent_admits _, ?_, ?_⟩
    · rw [embed]
      simp only [MpzGhost.natOf, ite_true]
      rw [MpzGhost.ofExtent_preserved preserved blockValid, mpz]
      rfl
    · rw [embed]
      exact countReady_of_preserved blockValid preserved counts
  · intro address isHeap _ reserved allocation laterAllocation memory bodyMemory callMemory
      laterMemory relation holds extension images body retained agrees frontier _
    cases isHeap
    obtain ⟨embed, blockValid, mpz, counts⟩ := holds
    have zero : 0 < allocation.sourceNext := by
      rw [← relation.sourceNext_eq]
      exact Nat.zero_lt_one
    rw [embed] at retained
    obtain ⟨-, ⟨_, same, increment⟩, mpzSame⟩ := retained
    cases same
    have bodyValid : bodyMemory.validBlock start.nextBlock := body.validBlock blockValid
    obtain ⟨_, rc, same, count, countWritable⟩ := counts
    cases same
    have bodyWritable :=
      ((body.agrees _ blockValid).validAccess .int32 0 .writable).symm.trans countWritable
    refine ⟨(images 0 zero).trans embed, ?_, ?_, ?_⟩
    · unfold Memory.State.validBlock at bodyValid ⊢
      rw [frontier, increment.nextBlock_eq]
      exact bodyValid
    · rw [MpzGhost.ofExtent_framed.agrees (agrees _ blockValid), mpzSame,
        MpzGhost.ofExtent_preserved body blockValid, mpz]
    · obtain ⟨counted, bodyCount, stored | ⟨_, rfl⟩⟩ := increment
      · exact ⟨_, _, rfl,
          ((agrees _ blockValid).load _ _).symm.trans
            (DecRef.CountAt.of_store (offset := Offset.zero) stored),
          ((agrees _ blockValid).validAccess .int32 0 .writable).symm.trans
            ((Memory.State.validAccess_store stored _ _ _ _).trans bodyWritable)⟩
      · exact ⟨_, _, rfl, ((agrees _ blockValid).load _ _).symm.trans bodyCount,
          ((agrees _ blockValid).validAccess .int32 0 .writable).symm.trans bodyWritable⟩

/-- **The satisfiability instance of `MpzCounted`.** For every projection naming, at the source
state of one MPZ object and the memory after the store of the count `1` into its block, in the
world that maps the object to the block, `MpzCounted MpzGhost.ofExtent` holds; so its
`retainedReads` holds at the object (at every memory that preserves the existing blocks it reads
`2 ^ 63` and has a writable count), and its `retainedKeeps` after the source increment of the
object and the `lean_inc` of its block (`Contract.retains_exists`). -/
theorem mpzCounted_holds (projectionIds : ProjectionHeaderClight.Identifiers)
    (start : Memory.State) :
    ∃ (allocation : BlockAllocation) (memory : Memory.State),
      AllocationStateRelation projectionIds (fun _ => False) allocation mpzState memory ∧
        MpzCounted MpzGhost.ofExtent allocation allocation mpzState memory ∧
        (∀ laterMemory : Memory.State, memory.PreservesExistingBlocks laterMemory →
          Contract.NatArith.family.Admits MpzGhost.ofExtent laterMemory ∧
            MpzGhost.ofExtent.natOf laterMemory (.pointer (allocation.embedding 0) Offset.zero) =
              some (2 ^ 63) ∧
            Contract.CountReady laterMemory (.pointer (allocation.embedding 0) Offset.zero)) ∧
        ∃ (finalState : CertiLean.Runtime.State) (callMemory : Memory.State),
          CertiLean.Runtime.Increment (.heap 0) 1 true false mpzState finalState ∧
            MpzCounted MpzGhost.ofExtent allocation allocation finalState callMemory := by
  have valid := start.allocate_validBlock_new 0 (16 + MpzGhost.code ((2 ^ 63 : Nat) : Int))
  have fresh : (start.allocate 0 (16 + MpzGhost.code ((2 ^ 63 : Nat) : Int))).2 =
      start.nextBlock := rfl
  have writable : (start.allocate 0 (16 + MpzGhost.code ((2 ^ 63 : Nat) : Int))).1.validAccess
      .int32 start.nextBlock 0 .writable = true := by
    rw [← fresh]
    exact Memory.State.allocate_validAccess _ _ _ _ _ _ (Int.le_refl _) (by decide) rfl
  rw [fresh] at valid
  obtain ⟨counted, stored⟩ := DecRef.store_some (.int (1 : Int32).toUInt32) writable
  have countedValid : counted.validBlock start.nextBlock := by
    unfold Memory.State.validBlock at valid ⊢
    rw [Memory.State.nextBlock_store stored]
    exact valid
  have relation := mpzRelation projectionIds countedValid
  have holds : MpzCounted MpzGhost.ofExtent (singleWorld counted start.nextBlock countedValid)
      (singleWorld counted start.nextBlock countedValid) mpzState counted := by
    refine ⟨⟨.refl _, ?_⟩, ?_⟩
    · intro address object value _ found payload
      rw [single_heap] at found
      split at found
      · next isZero =>
          subst isZero
          cases found
          cases payload
          show MpzGhost.ofExtent.mpzOf counted start.nextBlock = _
          rw [MpzGhost.ofExtent_store stored, MpzGhost.ofExtent_allocate]
          rfl
      · cases found
    · intro address object found
      rw [single_heap] at found
      split at found
      · next isZero =>
          subst isZero
          exact ⟨start.nextBlock, 1, rfl, DecRef.CountAt.of_store (offset := Offset.zero) stored,
            (Memory.State.validAccess_store stored _ _ _ _).trans writable⟩
      · cases found
  have large : CertiLean.Source.Model.NatRep mpzState (2 ^ 63) (.heap 0) :=
    .inr ⟨Nat.le_refl _, 0, _, rfl, by rw [single_heap]; rfl, rfl⟩
  have step : CertiLean.Runtime.Increment (.heap 0) 1 true false mpzState _ :=
    .heap (by rw [single_heap]; rfl)
  obtain ⟨callMemory, retained⟩ := Contract.retains_exists MpzGhost.ofExtent_framed
    (holds.2 (address := 0) (object := CertiLean.Runtime.HeapObject.initialMPZ (2 ^ 63))
      (by rw [single_heap]; rfl))
  exact ⟨_, counted, relation, holds, fun _ preserved =>
    MpzCounted.retainedReads MpzGhost.ofExtent_framed large relation holds preserved
      (Contract.NatArith.family.ofExtent_admits _),
    _, callMemory, step,
    MpzCounted.retainedKeeps MpzGhost.ofExtent_framed step relation holds (.refl _)
      (Memory.State.PreservesExistingBlocks.refl counted) retained
      (fun block _ => Memory.State.AgreesAt.refl callMemory block)⟩

/-- info: #assert_axioms: checked 11, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms natDivision_computes natDiv_zero_computes natMod_zero_computes
  natDivision_big_returns natDivision_tagged_returns natDivision_heap_returns natMod_retains
  retained_relation_holds retained_callRunAt_holds natMod_clightCallRunAt_holds mpzCounted_holds

end CertiLeanTest.Header.NatDivision
