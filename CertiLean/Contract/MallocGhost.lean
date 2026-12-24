/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Contract.Extent
import CertiLean.Simulation.Concrete.Data.ReleaseMpz

/-!
# A satisfiable headed ghost for the contract route

The headed ghost `MpzGhost.headed ghost` (Simulation/Concrete/Data/ReleaseMpz.lean) reads a big
number only at a block with the header that `lean_del_core` reads (`MpzHeader`: the `m_tag` byte
250 and the size word that `malloc` stores at byte `-8`). The fresh blocks of the model reading
`MpzGhost.ofExtent` are allocated on `[0, 16 + code i)` and have no such header, so the headed
ghost of the route ghost `MpzGhost.withWord` has no fresh MPZ object. This module gives a model
reading whose fresh objects are blocks of `malloc` with that header:

* `MpzGhost.ofMalloc`: a block whose maximum permissions are those of `malloc (8 + code i)`, the
  permissions of `extent i` moved down by the 8 bytes of the size word, holds `i`. It has the frame
  law (`ofMalloc_framed`) and keeps the reading of every block that a memory change preserves
  (`ofMalloc_preserved`).
* `MpzGhost.withMalloc allocation heap`: the ghost of the entry heap `heap` at the blocks of the
  entry world `allocation` and `ofMalloc` at every other block. It ties the entry heap at every
  memory (`withMalloc_ties`) and has the frame law (`withMalloc_framed`), so its headed ghost has
  it too (`MpzGhost.Framed.headed`).
* `Contract.mallocHeaded_allocates`: at the headed ghost of `withMalloc entry entryHeap`, from
  every memory in which the blocks of the entry world are valid, every integer `i` has an outcome
  of `Contract.Allocates`: `malloc (8 + code i)`, the header word with `m_tag` 250 at byte 4 and
  the count 1 at byte 0.
* `Contract.mallocHeaded_satisfiable`: that ghost is satisfiable from every such memory
  (`Contract.Satisfiable`).
* `MpzGhost.Route ghost entry`: a framed ghost that is satisfiable from every memory in which the
  blocks of the entry world are valid, the ghost premise of the Nat arithmetic calls on the
  route; instances `MpzGhost.withWord_route` and `MpzGhost.mallocHeaded_route`.

All results hold for every entry world, entry heap, memory and integer. `ofMalloc` is a model
reading for the satisfiability of the contracts, not the layout of the runtime's `mpz`.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

namespace MpzGhost

/--
A model reading of MPZ objects allocated by `malloc`: a block whose maximum permissions, moved up
by the 8 bytes of the size word, are those of `extent i` (the permissions of `malloc (8 + code i)`,
freeable on `[-8, 8 + code i)`) holds `i`.
-/
noncomputable def ofMalloc : MpzGhost where
  mpzOf memory block := extentOf fun offset => memory.maximumPermission block (offset - 8)

/-- A change that keeps the maximum permissions of a block keeps its `ofMalloc` reading. -/
theorem ofMalloc_of_permissions {memory later : Memory.State} {block : Block}
    (same : later.maximumPermission block = memory.maximumPermission block) :
    ofMalloc.mpzOf later block = ofMalloc.mpzOf memory block := by
  simp only [ofMalloc, same]

/-- A store keeps the maximum permissions of every block. -/
private theorem maximumPermission_store {memory later : Memory.State}
    {chunk : Clight.MemoryChunk} {block : Block} {offset : Int} {value : Value}
    (stored : memory.store chunk block offset value = some later) :
    later.maximumPermission = memory.maximumPermission := by
  unfold Memory.State.store at stored
  split at stored
  · cases stored
    rfl
  · cases stored

/-- `ofMalloc` reads `i` at the block of `malloc (8 + code i)`. -/
theorem ofMalloc_malloc {memory allocated : Memory.State} {i : Int}
    (mallocEquation : memory.malloc (8 + code i) = some allocated) :
    ofMalloc.mpzOf allocated memory.nextBlock = some i := by
  have permissions :
      (fun offset => allocated.maximumPermission memory.nextBlock (offset - 8)) = extent i := by
    rw [maximumPermission_store mallocEquation]
    funext offset
    simp only [Memory.State.allocate, Memory.updateBlock, extent, ↓reduceIte]
    by_cases inside : 0 ≤ offset ∧ offset < 16 + code i
    · rw [ite_eq_left (by omega), ite_eq_left inside]
    · rw [ite_eq_right (by omega), ite_eq_right inside]
  have found : ∃ j : Int,
      (fun offset => allocated.maximumPermission memory.nextBlock (offset - 8)) = extent j :=
    ⟨i, permissions⟩
  simp only [ofMalloc, extentOf, dite_eq_left found]
  rw [extent_inj (found.choose_spec.symm.trans permissions)]

/-- `ofMalloc` has the frame law: it reads the permissions of the block alone, which a store
keeps. -/
theorem ofMalloc_framed : ofMalloc.Framed where
  agrees := fun _ _ _ agreement => ofMalloc_of_permissions agreement.maximumPermission.symm
  count := fun _ _ _ _ stored =>
    ofMalloc_of_permissions (congrFun (maximumPermission_store stored) _)

/-- `ofMalloc` reads every block that a memory change preserves as before. -/
theorem ofMalloc_preserved {memory later : Memory.State}
    (preservation : memory.PreservesExistingBlocks later) {block : Block}
    (valid : memory.validBlock block) :
    ofMalloc.mpzOf later block = ofMalloc.mpzOf memory block :=
  ofMalloc_of_permissions (preservation.agrees block valid).maximumPermission.symm

/--
The ghost of the entry heap `heap` through the entry world `allocation` with `malloc` objects at
the other blocks: a block that `allocation` maps reads as `ofHeap allocation heap`, every other
block as `ofMalloc`.
-/
noncomputable def withMalloc (allocation : BlockAllocation) (heap : CertiLean.Runtime.Heap) :
    MpzGhost where
  mpzOf memory block :=
    open Classical in
    if ∃ address, address < allocation.sourceNext ∧ allocation.embedding address = block then
      (ofHeap allocation heap).mpzOf memory block
    else ofMalloc.mpzOf memory block

/-- `withMalloc allocation heap` ties `heap` at every memory. -/
theorem withMalloc_ties (allocation : BlockAllocation) (heap : CertiLean.Runtime.Heap)
    (memory : Memory.State) : (withMalloc allocation heap).Ties allocation heap memory := by
  intro address object value below found payload
  have mapped :
      ∃ other, other < allocation.sourceNext ∧
        allocation.embedding other = allocation.embedding address :=
    ⟨address, below, rfl⟩
  simp only [withMalloc, ite_eq_left mapped]
  exact ofHeap_ties allocation heap memory below found payload

/-- `withMalloc` is framed: it reads a block of the entry world without the memory and every
other block through its permissions (`ofMalloc_framed`). -/
theorem withMalloc_framed (allocation : BlockAllocation) (heap : CertiLean.Runtime.Heap) :
    (withMalloc allocation heap).Framed where
  agrees := by
    intro memory later block agreement
    by_cases mapped :
        ∃ address, address < allocation.sourceNext ∧ allocation.embedding address = block
    · simp only [withMalloc, ite_eq_left mapped]
      rfl
    · simp only [withMalloc, ite_eq_right mapped, ofMalloc_framed.agrees agreement]
  count := by
    intro memory later block word stored
    by_cases mapped :
        ∃ address, address < allocation.sourceNext ∧ allocation.embedding address = block
    · simp only [withMalloc, ite_eq_left mapped]
      rfl
    · simp only [withMalloc, ite_eq_right mapped, ofMalloc_framed.count stored]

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

end MpzGhost

namespace Contract

/-- The size word of `malloc size` names a part of the bytes `[-8, size)` that `malloc` makes
freeable. -/
private theorem ofInt_toNat_le {size : Int} (nonnegative : 0 ≤ size) :
    Int.ofNat (Offset.ofInt size).toNat ≤ size := by
  unfold Offset.ofInt
  have fits : (size % 2 ^ 64).toNat < 2 ^ 64 := by omega
  have same : (UInt64.ofNat (size % 2 ^ 64).toNat).toNat = (size % 2 ^ 64).toNat :=
    UInt64.toNat_ofNat_of_lt fits
  rw [same, Int.ofNat_eq_natCast, Int.toNat_of_nonneg (by omega)]
  omega

/--
At the headed ghost of `MpzGhost.withMalloc entry entryHeap`, from every memory in which the
blocks of the entry world are valid, every integer `i` has an outcome of `Allocates`: the block of
`malloc (8 + code i)`, which lies outside the entry world and which `ofMalloc` reads as `i`, with
the header word `mpzHeaderWord` stored at byte 4 (so the block has `MpzHeader`) and the count 1 at
byte 0.
-/
theorem mallocHeaded_allocates {entry : BlockAllocation} {entryHeap : CertiLean.Runtime.Heap}
    {memory : Memory.State}
    (valid : ∀ ⦃address : SourceAddress⦄, address < entry.sourceNext →
      memory.validBlock (entry.embedding address)) (i : Int) :
    ∃ result finalMemory,
      Allocates (MpzGhost.withMalloc entry entryHeap).headed memory i result finalMemory := by
  have nonneg : 0 ≤ MpzGhost.code i := by unfold MpzGhost.code; split <;> omega
  obtain ⟨allocated, mallocEquation⟩ := memory.malloc_exists (8 + MpzGhost.code i) (by omega)
  have access : ∀ offset, 0 ≤ offset → offset + 4 ≤ 8 + MpzGhost.code i →
      Memory.aligned .int32 offset = true →
      allocated.validAccess .int32 memory.nextBlock offset .writable = true := by
    intro offset low high alignment
    rw [Memory.State.validAccess_malloc mallocEquation]
    exact Memory.State.allocate_validAccess memory (-8) _ .int32 offset .writable (by omega)
      high alignment
  obtain ⟨headed, headerEq⟩ := Memory.State.store_exists_of_validAccess _ .int32 _ 4
    (.int MpzGhost.mpzHeaderWord) (access 4 (by decide) (by omega) rfl)
  have countAccess : headed.validAccess .int32 memory.nextBlock 0 .writable = true := by
    rw [Memory.State.validAccess_store headerEq]
    exact access 0 (Int.le_refl _) (by omega) rfl
  obtain ⟨counted, countEq⟩ := Memory.State.store_exists_of_validAccess _ .int32 _ 0
    (.int (1 : Int32).toUInt32) countAccess
  have fresh : ¬ memory.validBlock memory.nextBlock := by
    unfold Memory.State.validBlock; exact Nat.lt_irrefl _
  have preservation : memory.PreservesExistingBlocks counted :=
    ((Memory.State.malloc_preservesExistingBlocks mallocEquation).store fresh headerEq).store
      fresh countEq
  have next : counted.nextBlock = FrontendHelpers.positiveSucc memory.nextBlock := by
    rw [Memory.State.nextBlock_store countEq, Memory.State.nextBlock_store headerEq]
    exact Memory.State.nextBlock_malloc mallocEquation
  have header : MpzHeader counted memory.nextBlock := by
    refine (SpecialHeader.iff_of_storeCount countEq).mpr ⟨?_, ?_, trivial⟩
    · apply MpzGhost.tagRead_of_load
      rw [Memory.State.load_store_same headerEq]
      rfl
    · refine ⟨Offset.ofInt (8 + MpzGhost.code i), ?_, ?_⟩
      · rw [Memory.State.load_store_other_same_block headerEq (.inr (by decide))]
        exact Memory.State.load_malloc mallocEquation
      · rw [Memory.State.rangePermission_store headerEq,
          Memory.State.rangePermission_store mallocEquation]
        exact Memory.State.rangePermission_of_subrange _ _ _ (-8) (8 + MpzGhost.code i) _ _ _
          (memory.allocate_rangePermission (-8) _ .freeable) (by omega) (Int.le_refl _)
          (ofInt_toNat_le (by omega))
          (Int.le_trans (by decide) (Int.natCast_nonneg _))
  have outside :
      ¬ ∃ address, address < entry.sourceNext ∧ entry.embedding address = memory.nextBlock := by
    rintro ⟨address, below, mapped⟩
    have stale := valid below
    rw [mapped] at stale
    exact fresh stale
  have framed := (MpzGhost.withMalloc_framed entry entryHeap).headed
  refine ⟨_, counted, rfl, ⟨preservation, ?_, next⟩, ?_,
    fun _ old => framed.agrees (preservation.agrees _ old), DecRef.CountAt.of_store countEq, ?_⟩
  · unfold Memory.State.validBlock; rw [next]
    exact memory.allocate_validBlock_new 0 1
  · simp only [MpzGhost.headed, header, ↓reduceIte, MpzGhost.withMalloc, ite_eq_right outside]
    rw [MpzGhost.ofMalloc_framed.count countEq,
      MpzGhost.ofMalloc_of_permissions (congrFun (MpzGhost.maximumPermission_store headerEq) _)]
    exact MpzGhost.ofMalloc_malloc mallocEquation
  · rw [Memory.State.validAccess_store countEq]; exact countAccess

/-- The headed ghost of `MpzGhost.withMalloc entry entryHeap` is satisfiable from every memory in
which the blocks of the entry world are valid. -/
theorem mallocHeaded_satisfiable {entry : BlockAllocation}
    {entryHeap : CertiLean.Runtime.Heap} {memory : Memory.State}
    (valid : ∀ ⦃address : SourceAddress⦄, address < entry.sourceNext →
      memory.validBlock (entry.embedding address)) :
    Satisfiable (MpzGhost.withMalloc entry entryHeap).headed memory :=
  have framed := (MpzGhost.withMalloc_framed entry entryHeap).headed
  ⟨mallocHeaded_allocates valid, fun _ ready => retains_exists framed ready,
    fun _ ready =>
      let ⟨middle, releases⟩ := releases_exists framed ready
      ⟨middle, releases, mallocHeaded_allocates fun _ below => by
        have kept := valid below
        unfold Memory.State.validBlock at kept ⊢
        rw [releases.nextBlock_eq]
        exact kept⟩⟩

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
(`Framed.headed`, `Contract.mallocHeaded_satisfiable`). -/
instance mallocHeaded_route (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap) :
    (withMalloc entry entryHeap).headed.Route entry :=
  ⟨(withMalloc_framed entry entryHeap).headed,
    fun _ valid => Contract.mallocHeaded_satisfiable valid⟩

end MpzGhost

end CertiLean.CompCert.V318.Concrete.Runtime
