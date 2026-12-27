/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Data.ReleaseMpz
public import CertiLean.Simulation.Contract.Extent

/-!
# The ghost of the contract route, with new numbers in the layout of the runtime

The headed ghost `MpzGhost.headed ghost` (Simulation/Concrete/Data/ReleaseMpz.lean) reads a big
number only at a block with the header that `lean_del_core` reads (`MpzHeader`: the `m_tag` byte
250 and the size word that `malloc` stores at byte `-8`). The fresh blocks of the model reading
`MpzGhost.ofExtent` are allocated on `[0, 16 + code i)` and have no such header, so the headed
ghost of the route ghost `MpzGhost.withWord` has no fresh MPZ object. The ghost of the claims reads
the numbers that the runtime makes where the runtime puts them:

* `MpzGhost.ofDigits table`: a block of the size and layout of `mpz_object` (object.h:21, mpz.h:32)
  whose pointer at byte 16 points to a place where `table` has the digits of `i` holds `i`. It has
  the frame law (`ofDigits_framed`).
* `DigitTable.ghost digits`: its headed form at a table of digits. One runtime for each table can meet
  the contracts at it, in every memory. It has the frame law (`DigitTable.ghost_framed`).
* `MpzGhost.withMalloc allocation heap`: the ghost of a claim from the entry world `allocation`. It
  is `ofDigits` at the table of this world (`BlockAllocation.digits`), so it reads no block of the
  entry world and no source heap, and its headed form is the ghost of this table. That the numbers of
  the entry heap are laid out like this is a condition on the memory of the caller (`MpzGhost.Ties`, a
  part of `MpzTied`). It has the frame law (`withMalloc_framed`).
* `Contract.digitsHeaded_allocates`: at the headed ghost of `ofDigits table`, for a table in which
  every integer has a place, every memory and every integer `i` have an outcome of
  `Contract.Allocates`: `malloc 24`, the
  pointer to the digits of `i` at byte 16, the header word with `m_tag` 250 at byte 4 and the count
  1 at byte 0. At this ghost every number has the size of `mpz_object` (`DigitTable.ghost_permissions`).
* `Contract.digitsHeaded_satisfiable`: that ghost is satisfiable from every memory
  (`Contract.Satisfiable`).
* `MpzGhost.Route ghost entry`: a framed ghost that is satisfiable from every memory in which the
  blocks of the entry world are valid, the ghost premise of the Nat arithmetic calls on the
  route; instances `MpzGhost.withWord_route` and `MpzGhost.mallocHeaded_route`.

All results hold for every entry world, memory and integer, so for every table of digits with the law
of `DigitTable`. The digits themselves are no part of the memory of the model: the
runtime allocates a second block for them, and `Contract.Allocates` has only the block of the object.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

namespace MpzGhost

/-- The permissions of `malloc 24`, where 24 is the size of `mpz_object`. -/
def objectPermissions : Int → Option Memory.Permission :=
  fun offset => if -8 ≤ offset ∧ offset < 24 then some .freeable else none

/--
**Big numbers in the layout of `mpz_object`** (object.h:21, mpz.h:32, with GMP): a block of
`malloc 24` with the header, `_mp_alloc` at byte 8, `_mp_size` at byte 12 and the pointer to the
digits at byte 16. The digits are no part of the memory of the model: `table` says which number has
its digits at a place.
-/
noncomputable def ofDigits (table : Block → Option Int) : MpzGhost where
  mpzOf memory block :=
    open Classical in
    if memory.maximumPermission block = objectPermissions then
      match memory.load .int64 block 16 with
      | some (.pointer place offset) => if offset = Offset.zero then table place else none
      | _ => none
    else none

/-- A number that `ofDigits` reads is in a block of `malloc 24`. -/
theorem ofDigits_permissions {table : Block → Option Int} {memory : Memory.State} {block : Block}
    {i : Int} (read : (ofDigits table).mpzOf memory block = some i) :
    memory.maximumPermission block = objectPermissions :=
  Decidable.byContradiction (dec := Classical.propDecidable _) fun other => by
    simp only [ofDigits, ite_eq_right other, reduceCtorEq] at read

/-- A store keeps the maximum permissions of every block. -/
theorem maximumPermission_store {memory later : Memory.State}
    {chunk : Clight.MemoryChunk} {block : Block} {offset : Int} {value : Value}
    (stored : memory.store chunk block offset value = some later) :
    later.maximumPermission = memory.maximumPermission := by
  unfold Memory.State.store at stored
  split at stored
  · cases stored
    rfl
  · cases stored

/-- `ofDigits` has the frame law: it reads the permissions and the bytes 16 to 23 of the block
alone, and these are not the count. -/
theorem ofDigits_framed (table : Block → Option Int) : (ofDigits table).Framed where
  agrees := fun _ _ _ agreement => by
    simp only [ofDigits, ← agreement.load]
    rw [agreement.maximumPermission]
  count := fun _ _ _ _ stored => by
    simp only [ofDigits]
    rw [maximumPermission_store stored,
      Memory.State.load_store_other_same_block stored (.inl (by decide))]

/-- The header word of a fresh big number: `m_tag` 250 (`LeanMPZ`) in bits 24 to 31. -/
def mpzHeaderWord : UInt32 :=
  UInt32.ofNat (CertiLean.Runtime.SpecialTag.encode .mpz * 0x1000000)

/-- A block whose 32-bit word at byte 4 is `mpzHeaderWord` has the `m_tag` byte of a big
number. -/
theorem tagRead_of_load {memory : Memory.State} {block : Block}
    (loaded : memory.load .int32 block 4 = some (.int mpzHeaderWord)) :
    Memory.dereference ProjectionHeaderClight.signedIntType memory block
      Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8)
      (.int (UInt32.ofNat (CertiLean.Runtime.SpecialTag.encode .mpz))) := by
  unfold Memory.dereference
  simp only [Memory.dereferenceLocation, Memory.State.loadPointer_eq,
    ProjectionHeaderClight.signedIntType]
  have rangeValid : Memory.bitfieldRangeValid .i32 24 8 = true := by decide
  have valueSignedness : Memory.bitfieldValueSignedness .i32 .unsigned 8 = .signed := by decide
  have packedOffset : Int.ofNat (Offset.ofInt 4).toNat = 4 := by
    apply Offset.intOfNat_toNat_ofInt <;> decide
  simp [rangeValid, valueSignedness, Memory.bitfieldCarrierChunk, Layout.packedHeaderOffset]
  change
    (match memory.load .int32 block (Int.ofNat (Offset.ofInt 4).toNat) with
      | some (Value.int carrier) =>
          some (Value.int (Memory.extractBitfield .i32 .unsigned 24 8 carrier))
      | _ => none) =
      some (Value.int (UInt32.ofNat (CertiLean.Runtime.SpecialTag.encode .mpz)))
  rw [packedOffset, loaded]
  decide

/--
**The ghost of a claim from the entry world `allocation`**: every number is an `mpz_object` whose digits are where the
table of `allocation` has them (`ofDigits`). It does not depend on the entry heap `heap` or on the blocks of
`allocation`. The caller's memory has to have the numbers of `heap` in this layout (`MpzGhost.Ties`).
-/
noncomputable def withMalloc (allocation : BlockAllocation) (_heap : CertiLean.Runtime.Heap) : MpzGhost :=
  ofDigits allocation.digits.number

/-- `withMalloc` is framed (`ofDigits_framed`). -/
theorem withMalloc_framed (allocation : BlockAllocation) (heap : CertiLean.Runtime.Heap) :
    (withMalloc allocation heap).Framed :=
  ofDigits_framed _

end MpzGhost

/-- **The ghost of a table of digits**: a big number is an `mpz_object` with its header whose digits are where
`digits` has them. It depends on nothing else, so one runtime for each table can meet the contracts at it. -/
noncomputable abbrev DigitTable.ghost (digits : DigitTable) : MpzGhost :=
  (MpzGhost.ofDigits digits.number).headed

/-- The ghost of a table of digits has the frame law. -/
theorem DigitTable.ghost_framed (digits : DigitTable) : digits.ghost.Framed :=
  (MpzGhost.ofDigits_framed digits.number).headed

/-- **Every number is an `mpz_object`**: a block that the ghost of a table of digits reads as an integer has the
permissions of `malloc 24`, whatever the integer is. So this holds of the numbers that a call makes, for every contract
and for every choice of outcomes that a runtime makes. -/
theorem DigitTable.ghost_permissions {digits : DigitTable} {memory : Memory.State} {block : Block} {i : Int}
    (read : digits.ghost.mpzOf memory block = some i) :
    memory.maximumPermission block = MpzGhost.objectPermissions := by
  have header := MpzGhost.headed_mpzHeader read
  simp only [DigitTable.ghost, MpzGhost.headed, header, ↓reduceIte] at read
  exact MpzGhost.ofDigits_permissions read

namespace Contract

/--
At the headed ghost of `MpzGhost.ofDigits table`, for a table in which every integer has a place,
every memory and every integer `i` have an outcome of `Allocates`: the block of `malloc 24` with the
pointer to the digits of `i` at byte 16, the header word `MpzGhost.mpzHeaderWord` at byte 4 (so the
block has `MpzHeader`) and the count 1 at byte 0.
-/
theorem digitsHeaded_allocates {table : Block → Option Int}
    (places : ∀ i, ∃ place, table place = some i) (memory : Memory.State) (i : Int) :
    ∃ result finalMemory,
      Allocates (MpzGhost.ofDigits table).headed memory i result finalMemory := by
  obtain ⟨place, held⟩ := places i
  obtain ⟨allocated, mallocEquation⟩ := memory.malloc_exists 24 (by decide)
  have access {chunk : Clight.MemoryChunk} {offset : Int} (low : 0 ≤ offset)
      (high : offset + Int.ofNat (Memory.chunkSize chunk) ≤ 24)
      (alignment : Memory.aligned chunk offset = true) :
      allocated.validAccess chunk memory.nextBlock offset .writable = true := by
    rw [Memory.State.validAccess_malloc mallocEquation]
    exact Memory.State.allocate_validAccess memory (-8) _ chunk offset .writable (by omega)
      high alignment
  obtain ⟨pointed, pointerEq⟩ := Memory.State.store_exists_of_validAccess _ .int64 _ 16
    (.pointer place Offset.zero)
    (access (chunk := .int64) (offset := 16) (by decide) (by decide) rfl)
  have headerAccess : pointed.validAccess .int32 memory.nextBlock 4 .writable = true := by
    rw [Memory.State.validAccess_store pointerEq]
    exact access (by decide) (by decide) rfl
  obtain ⟨headed, headerEq⟩ := Memory.State.store_exists_of_validAccess _ .int32 _ 4
    (.int MpzGhost.mpzHeaderWord) headerAccess
  have countAccess : headed.validAccess .int32 memory.nextBlock 0 .writable = true := by
    rw [Memory.State.validAccess_store headerEq, Memory.State.validAccess_store pointerEq]
    exact access (by decide) (by decide) rfl
  obtain ⟨counted, countEq⟩ := Memory.State.store_exists_of_validAccess _ .int32 _ 0
    (.int (1 : Int32).toUInt32) countAccess
  have fresh : ¬ memory.validBlock memory.nextBlock := by
    unfold Memory.State.validBlock; exact Nat.lt_irrefl _
  have preservation : memory.PreservesExistingBlocks counted :=
    (((Memory.State.malloc_preservesExistingBlocks mallocEquation).store fresh pointerEq).store
      fresh headerEq).store fresh countEq
  have next : counted.nextBlock = FrontendHelpers.positiveSucc memory.nextBlock := by
    rw [Memory.State.nextBlock_store countEq, Memory.State.nextBlock_store headerEq,
      Memory.State.nextBlock_store pointerEq]
    exact Memory.State.nextBlock_malloc mallocEquation
  have header : MpzHeader counted memory.nextBlock := by
    refine (SpecialHeader.iff_of_storeCount countEq).mpr ⟨?_, ?_, trivial⟩
    · apply MpzGhost.tagRead_of_load
      rw [Memory.State.load_store_same headerEq]
      rfl
    · refine ⟨Offset.ofInt 24, ?_, ?_⟩
      · rw [Memory.State.load_store_other_same_block headerEq (.inr (by decide)),
          Memory.State.load_store_other_same_block pointerEq (.inr (by decide))]
        exact Memory.State.load_malloc mallocEquation
      · rw [Memory.State.rangePermission_store headerEq,
          Memory.State.rangePermission_store pointerEq,
          Memory.State.rangePermission_store mallocEquation]
        exact memory.allocate_rangePermission (-8) 24 .freeable
  have permissions : counted.maximumPermission memory.nextBlock = MpzGhost.objectPermissions := by
    rw [MpzGhost.maximumPermission_store countEq, MpzGhost.maximumPermission_store headerEq,
      MpzGhost.maximumPermission_store pointerEq, MpzGhost.maximumPermission_store mallocEquation]
    funext offset
    simp [Memory.State.allocate, Memory.updateBlock, MpzGhost.objectPermissions]
  have framed := (MpzGhost.ofDigits_framed table).headed
  refine ⟨_, counted, rfl, ⟨preservation, ?_, next⟩, ?_,
    fun _ old => framed.agrees (preservation.agrees _ old), DecRef.CountAt.of_store countEq, ?_⟩
  · unfold Memory.State.validBlock; rw [next]
    exact memory.allocate_validBlock_new 0 1
  · simp only [MpzGhost.headed, header, ↓reduceIte, MpzGhost.ofDigits, permissions]
    rw [Memory.State.load_store_other_same_block countEq (.inl (by decide)),
      Memory.State.load_store_other_same_block headerEq (.inl (by decide)),
      Memory.State.load_store_same pointerEq,
      Memory.decode_encode_of_canonical
        (type := RuntimeHeaderClight.objectPointerType LP64ClightContext.context)
        (chunk := .int64) (value := .pointer place Offset.zero) (by rfl) trivial]
    simpa using held
  · rw [Memory.State.validAccess_store countEq]; exact countAccess

/-- The ghost of a table of digits is satisfiable from every memory. -/
theorem digitsHeaded_satisfiable (digits : DigitTable) (memory : Memory.State) :
    Satisfiable digits.ghost memory :=
  ⟨digitsHeaded_allocates digits.places memory, fun _ ready => retains_exists digits.ghost_framed ready,
    fun _ ready =>
      let ⟨middle, releases⟩ := releases_exists digits.ghost_framed ready
      ⟨middle, releases, digitsHeaded_allocates digits.places middle⟩⟩

end Contract

namespace MpzGhost

/--
A ghost of the contract route at the entry world `entry`: it has the frame law and it is
satisfiable (`Contract.Satisfiable`) from every memory in which the blocks of `entry` are valid,
so it admits every call of every family of contracts whose effect is ready there
(`Contract.Family.admits_of_satisfiable`). Instances: `withWord_route` and `mallocHeaded_route`.
-/
class Route (ghost : MpzGhost) (entry : BlockAllocation) : Prop where
  framed : ghost.Framed
  satisfiable : ∀ ⦃memory : Memory.State⦄,
    (∀ ⦃address : SourceAddress⦄, address < entry.sourceNext →
      memory.validBlock (entry.embedding address)) →
    Contract.Satisfiable ghost memory

/-- The ghost `withWord entry entryHeap` is a ghost of the route at `entry`
(`withWord_framed`, `Contract.withWord_satisfiable`). -/
instance withWord_route (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap) :
    (withWord entry entryHeap).Route entry :=
  ⟨withWord_framed entry entryHeap, fun _ valid => Contract.withWord_satisfiable valid⟩

/-- The headed ghost of `withMalloc entry entryHeap` is a ghost of the route at `entry`
(`Framed.headed`, `Contract.digitsHeaded_satisfiable`). -/
instance mallocHeaded_route (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap) :
    (withMalloc entry entryHeap).headed.Route entry :=
  ⟨(withMalloc_framed entry entryHeap).headed,
    fun memory _ => Contract.digitsHeaded_satisfiable entry.digits memory⟩

end MpzGhost

end CertiLean.CompCert.V318.Concrete.Runtime
