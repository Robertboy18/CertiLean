/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Layers.RefCountLinked

/-!
# A run of the linked deletion loop for every `ColdRelease` run

`ColdRelease.linked` is the converse of `LinkedColdRelease.coldRelease`: from a memory with a set of
Lean object blocks that contains the released block, every `ColdRelease` run is a run of the linked
loop, with the same relation between the final memories, that leaves every block outside the set as
it was. The conditions on the memory are `LinkReady`:

* every object block whose count can be read has a writable 8-byte header, a size word at byte -8 of
  at least 8 and an address below `2 ^ 48`;
* every object field of an object block (a constructor field, a fixed argument of a closure, an
  element of an array, or the closure or the value of a thunk or a reference) that points to a block
  whose count can be read points to an object block.

Other storage, such as a 4-byte local of a generated function, needs no object header.
`LinkReady.ofReadable` gives `LinkReady` over all blocks whose count can be read from the three
header conditions.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.Runtime

/--
Conditions on the memory where `lean_dec_ref_cold` starts, over a set `objects` of Lean object
blocks, under which every `ColdRelease` run from it on a block of `objects` is a run of the loop
with its links (`ColdRelease.linked`): every object block whose count can be read has its 8
header bytes writable (for the link store), a size word at byte -8 of at least the 8 header
bytes (`mi_free`, CompCert's `free`, releases the bytes from -8 to it), and an address below
`2 ^ 48` (x86-64 user-space addresses are
below `2 ^ 47`); and the frame condition `closed`: an object field of an object block whose count
can be read (one of its first `m_other` 8-byte words after the header) that points to a block
whose count can be read points to an object block, and so do a fixed argument of a closure
(`closedFixed`), an element of an array (`closedElements`) and the closure or the value of a thunk
or a reference (`closedCells`), so the release visits only object blocks.
Blocks outside `objects` are not constrained. With `objects` the blocks whose count can be read
`closed` holds trivially (`LinkReady.ofReadable`).
-/
structure LinkReady (encoding : LinkEncoding) (objects : Block → Prop) (memory : Memory.State) :
    Prop where
  /-- An object block whose count can be read may be written in its 8 header bytes. -/
  writable : ∀ block, objects block → memory.validAccess .int32 block 0 .readable = true →
    memory.rangePermission .current block 0 8 .writable = true
  /-- An object block whose count can be read has a size word at byte -8 of at least 8. -/
  size : ∀ block (size : UInt64), objects block →
    memory.validAccess .int32 block 0 .readable = true →
    memory.load .int64 block (-8) = some (.long size) → 8 ≤ size.toNat
  /-- An object block whose count can be read has an address below `2 ^ 48`. -/
  fits : ∀ block, objects block → memory.validAccess .int32 block 0 .readable = true →
    encoding.address block < 2 ^ 48
  /-- An object field (index below `m_other`, the field count below `UInt32.size` that the
  8-bit `m_other` field reads) of an object block whose count can be read that points to a block
  whose count can be read points to an object block. -/
  closed : ∀ block objectFields index target, objects block →
    memory.validAccess .int32 block 0 .readable = true →
    Memory.dereference ProjectionHeaderClight.signedIntType memory block
      Layout.packedHeaderOffset (.bits .i32 .unsigned 16 8) (.int (UInt32.ofNat objectFields)) →
    objectFields < UInt32.size → index < objectFields →
    memory.load .int64 block (Int.ofNat (8 + 8 * index)) = some (.pointer target Offset.zero) →
    memory.validAccess .int32 target 0 .readable = true → objects target
  /-- A fixed argument (the 8-byte word with index `index`, from 2 to below 2 plus the
  `m_num_fixed` field at byte 18, a count below `UInt32.size`) of a closure block (`m_tag` 245)
  of `objects` whose count can be read that points to a block whose count can be read points to
  an object block. -/
  closedFixed : ∀ block fixed index target, objects block →
    memory.validAccess .int32 block 0 .readable = true →
    Memory.dereference ProjectionHeaderClight.signedIntType memory block
      Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8)
      (.int (UInt32.ofNat (SpecialTag.encode .closure))) →
    memory.load .int16Unsigned block 18 = some (.int (UInt32.ofNat fixed)) →
    fixed < UInt32.size → 2 ≤ index → index < 2 + fixed →
    memory.load .int64 block (Int.ofNat (8 + 8 * index)) = some (.pointer target Offset.zero) →
    memory.validAccess .int32 target 0 .readable = true → objects target
  /-- An element (the 8-byte word with index `index`, from 2 to below 2 plus the `m_size` word at
  byte 8) of an array block (`m_tag` 246) of `objects` whose count can be read that points to a
  block whose count can be read points to an object block. -/
  closedElements : ∀ block (size : UInt64) index target, objects block →
    memory.validAccess .int32 block 0 .readable = true →
    Memory.dereference ProjectionHeaderClight.signedIntType memory block
      Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8)
      (.int (UInt32.ofNat (SpecialTag.encode .array))) →
    memory.load .int64 block 8 = some (.long size) → 2 ≤ index → index < 2 + size.toNat →
    memory.load .int64 block (Int.ofNat (8 + 8 * index)) = some (.pointer target Offset.zero) →
    memory.validAccess .int32 target 0 .readable = true → objects target
  /-- A word that the release of a thunk or a reference drops (`nullableWords`) of a block of
  `objects` whose count can be read, with the `m_tag` of that kind, that points to a block whose
  count can be read points to an object block. -/
  closedCells : ∀ block kind (words : List Nat) index target, objects block →
    memory.validAccess .int32 block 0 .readable = true → nullableWords kind = some words →
    Memory.dereference ProjectionHeaderClight.signedIntType memory block
      Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8)
      (.int (UInt32.ofNat (SpecialTag.encode kind))) →
    index ∈ words →
    memory.load .int64 block (Int.ofNat (8 + 8 * index)) = some (.pointer target Offset.zero) →
    memory.validAccess .int32 target 0 .readable = true → objects target

/-- The worklist links of `todo` in `memory`: the link of each block holds the address of the
block after it, and the link of the last block holds 0. -/
def LinkChain (encoding : LinkEncoding) (memory : Memory.State) : List Block → Prop
  | [] => True
  | head :: rest => LinkLoad encoding memory head rest.head? ∧ LinkChain encoding memory rest

private theorem rangePermission_congr {first second : Memory.State} {block : Block}
    (permission : ∀ offset, first.currentPermission block offset =
      second.currentPermission block offset)
    (low high : Int) (requested : Memory.Permission) :
    first.rangePermission .current block low high requested =
      second.rangePermission .current block low high requested := by
  simp only [Memory.State.rangePermission, Memory.State.hasPermission,
    Memory.State.permissionAt, permission]

private theorem validAccess_congr {first second : Memory.State} {block : Block}
    (permission : ∀ offset, first.currentPermission block offset =
      second.currentPermission block offset)
    (chunk : Clight.MemoryChunk) (offset : Int) (requested : Memory.Permission) :
    first.validAccess chunk block offset requested =
      second.validAccess chunk block offset requested := by
  simp only [Memory.State.validAccess, rangePermission_congr permission]

private theorem validAccess_of_load {memory : Memory.State} {chunk : Clight.MemoryChunk}
    {block : Block} {offset : Int} {value : Value}
    (loaded : memory.load chunk block offset = some value) :
    memory.validAccess chunk block offset .readable = true := by
  unfold Memory.State.load at loaded
  split at loaded
  · assumption
  · cases loaded

private theorem countAt_readable {memory : Memory.State} {block : Block} {rc : Int32}
    (count : DecRef.CountAt memory block Offset.zero rc) :
    memory.validAccess .int32 block 0 .readable = true :=
  validAccess_of_load count

/-- After a free of `[low, high)` with `low ≤ 0 < high` the count of the block cannot be
read. -/
private theorem not_readable_of_free {memory memory' : Memory.State} {block : Block}
    {low high : Int} (lower : low ≤ 0) (positive : 0 < high)
    (freed : memory.free block low high = some memory') :
    memory'.validAccess .int32 block 0 .readable = false := by
  unfold Memory.State.free at freed
  split at freed
  · cases freed
    have cleared : Memory.clearRange memory.currentPermission block low high block 0 = none := by
      simp only [Memory.clearRange, lower, positive, and_self, ↓reduceIte]
    simp only [Memory.State.validAccess, Memory.State.rangePermission,
      Memory.State.hasPermission, Memory.State.permissionAt, Bool.and_eq_false_iff]
    left
    rw [show ((0 : Int) + Int.ofNat (Memory.chunkSize .int32) - 0).toNat = 3 + 1 from rfl]
    simp only [Memory.allOffsets, cleared, Bool.false_and]
  · cases freed

private theorem store_other {memory memory' : Memory.State} {chunk : Clight.MemoryChunk}
    {block : Block} {offset : Int} {value : Value}
    (stored : memory.store chunk block offset value = some memory') {query : Block}
    (different : query ≠ block) :
    ∀ offset', memory'.contents query offset' = memory.contents query offset' := by
  unfold Memory.State.store at stored
  split at stored
  · cases stored
    intro offset'
    simp only [Memory.updateBlock, different, ↓reduceIte]
  · cases stored

private theorem store_high {memory memory' : Memory.State} {block : Block} {value : Value}
    (stored : memory.store .int32 block 0 value = some memory') (query : Block) :
    ∀ offset', 4 ≤ offset' → memory'.contents query offset' = memory.contents query offset' := by
  unfold Memory.State.store at stored
  split at stored
  · cases stored
    intro offset' high
    simp only [Memory.updateBlock]
    split
    · rename_i same
      subst same
      apply Memory.setCells_of_ge
      rw [Memory.encode_length]
      simp only [Memory.chunkSize, Int.ofNat_eq_natCast]
      omega
    · rfl
  · cases stored

private theorem storeBytes_permission {memory memory' : Memory.State} {block : Block}
    {offset : Int} {cells : List Memory.MemValue}
    (stored : memory.storeBytes block offset cells = some memory') :
    memory'.currentPermission = memory.currentPermission := by
  unfold Memory.State.storeBytes at stored
  split at stored
  · cases stored
    rfl
  · cases stored

private theorem storeBytes_other {memory memory' : Memory.State} {block : Block}
    {offset : Int} {cells : List Memory.MemValue}
    (stored : memory.storeBytes block offset cells = some memory') {query : Block}
    (different : query ≠ block) :
    ∀ offset', memory'.contents query offset' = memory.contents query offset' := by
  unfold Memory.State.storeBytes at stored
  split at stored
  · cases stored
    intro offset'
    simp only [Memory.updateBlock, different, ↓reduceIte]
  · cases stored

private theorem free_other {memory memory' : Memory.State} {block : Block} {low high : Int}
    (freed : memory.free block low high = some memory') {query : Block}
    (different : query ≠ block) :
    ∀ offset, memory'.currentPermission query offset = memory.currentPermission query offset := by
  unfold Memory.State.free at freed
  split at freed
  · cases freed
    intro offset
    simp only [Memory.clearRange, different, false_and, ↓reduceIte]
  · cases freed

private theorem free_contents {memory memory' : Memory.State} {block : Block} {low high : Int}
    (freed : memory.free block low high = some memory') :
    memory'.contents = memory.contents := by
  unfold Memory.State.free at freed
  split at freed
  · cases freed
    rfl
  · cases freed

/-- A header field read only depends on the permissions of the block and its bytes 4..7. -/
private theorem header_transfer {source target : Memory.State} {block : Block}
    (permission : ∀ offset, target.currentPermission block offset =
      source.currentPermission block offset)
    (same : ∀ offset, 4 ≤ offset → offset < 8 →
      target.contents block offset = source.contents block offset)
    {position width : Int} {value : UInt32}
    (valid : Memory.bitfieldRangeValid .i32 position width = true)
    (signedness : Memory.bitfieldValueSignedness .i32 .unsigned width = .signed)
    (read :
      Memory.dereference ProjectionHeaderClight.signedIntType source block
        Layout.packedHeaderOffset (.bits .i32 .unsigned position width) (.int value)) :
    Memory.dereference ProjectionHeaderClight.signedIntType target block
      Layout.packedHeaderOffset (.bits .i32 .unsigned position width) (.int value) := by
  obtain ⟨_, loaded, _⟩ := (header_iff valid signedness).mp read
  have access : target.validAccess .int32 block 4 .readable = true := by
    rw [validAccess_congr permission]
    exact (header_bytes loaded).1
  exact headerField_of_kept same access valid signedness read

/-- A 4-byte store at offset 0 of a block keeps every header field. -/
private theorem header_store {memory memory' : Memory.State} {storedBlock : Block} {value : Value}
    (stored : memory.store .int32 storedBlock 0 value = some memory') {block : Block}
    {position width : Int} {field : UInt32}
    (valid : Memory.bitfieldRangeValid .i32 position width = true)
    (signedness : Memory.bitfieldValueSignedness .i32 .unsigned width = .signed)
    (read :
      Memory.dereference ProjectionHeaderClight.signedIntType memory block
        Layout.packedHeaderOffset (.bits .i32 .unsigned position width) (.int field)) :
    Memory.dereference ProjectionHeaderClight.signedIntType memory' block
      Layout.packedHeaderOffset (.bits .i32 .unsigned position width) (.int field) :=
  header_transfer (fun _ => by rw [Memory.State.currentPermission_store stored])
    (fun offset high _ => store_high stored block offset high) valid signedness read

namespace LinkReady

/-- `LinkReady` over the blocks whose count can be read, from the three block conditions on each
of them: `closed`, `closedFixed`, `closedElements` and `closedCells` hold since their conclusion
is their last premise. -/
theorem ofReadable {encoding : LinkEncoding} {memory : Memory.State}
    (writable : ∀ block, memory.validAccess .int32 block 0 .readable = true →
      memory.rangePermission .current block 0 8 .writable = true)
    (size : ∀ block (size : UInt64), memory.validAccess .int32 block 0 .readable = true →
      memory.load .int64 block (-8) = some (.long size) → 8 ≤ size.toNat)
    (fits : ∀ block, memory.validAccess .int32 block 0 .readable = true →
      encoding.address block < 2 ^ 48) :
    LinkReady encoding (fun block => memory.validAccess .int32 block 0 .readable = true)
      memory where
  writable block readable _ := writable block readable
  size block size' readable _ read := size block size' readable read
  fits block readable _ := fits block readable
  closed _ _ _ _ _ _ _ _ _ _ readable := readable
  closedFixed _ _ _ _ _ _ _ _ _ _ _ _ readable := readable
  closedElements _ _ _ _ _ _ _ _ _ _ _ readable := readable
  closedCells _ _ _ _ _ _ _ _ _ _ _ readable := readable

/-- A 4-byte store at offset 0 of a block keeps `LinkReady`. -/
theorem store {encoding : LinkEncoding} {objects : Block → Prop} {memory memory' : Memory.State}
    {block : Block} {value : Value} (ready : LinkReady encoding objects memory)
    (stored : memory.store .int32 block 0 value = some memory') :
    LinkReady encoding objects memory' := by
  have permission := Memory.State.currentPermission_store stored
  have same : ∀ query offset, memory'.currentPermission query offset =
      memory.currentPermission query offset := fun _ _ => by rw [permission]
  refine ⟨fun query member readable => ?_, fun query size member readable read => ?_,
    fun query member readable => ?_,
    fun query objectFields index target member readable other fit below field
      targetReadable => ?_,
    fun query fixed index target member readable tagRead fixedRead fixedFit low below field
      targetReadable => ?_,
    fun query size index target member readable tagRead sizeRead low below field
      targetReadable => ?_,
    fun query kind words index target member readable cell tagRead listed field
      targetReadable => ?_⟩
  · rw [validAccess_congr (same query)] at readable
    rw [rangePermission_congr (same query)]
    exact ready.writable query member readable
  · rw [validAccess_congr (same query)] at readable
    refine ready.size query size member readable (Eq.trans ?_ read)
    by_cases different : query = block
    · subst different
      exact (Memory.State.load_store_other_same_block stored
        (.inr (by have eight : Int.ofNat (Memory.chunkSize .int64) = 8 := rfl; omega))).symm
    · exact (Memory.State.store_agreesAt_of_ne different stored).load .int64 (-8)
  · rw [validAccess_congr (same query)] at readable
    exact ready.fits query member readable
  · rw [validAccess_congr (same query)] at readable
    rw [validAccess_congr (same target)] at targetReadable
    rw [Memory.State.load_store_count stored query .int64 (by simp only [Int.ofNat_eq_natCast]; omega)] at field
    exact ready.closed query objectFields index target member readable
      (header_transfer (fun offset => (same query offset).symm)
        (fun offset high _ => (store_high stored query offset high).symm) (by decide) (by decide)
        other)
      fit below field targetReadable
  · rw [validAccess_congr (same query)] at readable
    rw [validAccess_congr (same target)] at targetReadable
    rw [Memory.State.load_store_count stored query .int64 (by simp only [Int.ofNat_eq_natCast]; omega)] at field
    rw [Memory.State.load_store_count stored query .int16Unsigned (by omega)] at fixedRead
    exact ready.closedFixed query fixed index target member readable
      (header_transfer (fun offset => (same query offset).symm)
        (fun offset high _ => (store_high stored query offset high).symm) (by decide) (by decide)
        tagRead)
      fixedRead fixedFit low below field targetReadable
  · rw [validAccess_congr (same query)] at readable
    rw [validAccess_congr (same target)] at targetReadable
    rw [Memory.State.load_store_count stored query .int64 (by simp only [Int.ofNat_eq_natCast]; omega)] at field
    rw [Memory.State.load_store_count stored query .int64 (by omega)] at sizeRead
    exact ready.closedElements query size index target member readable
      (header_transfer (fun offset => (same query offset).symm)
        (fun offset high _ => (store_high stored query offset high).symm) (by decide) (by decide)
        tagRead)
      sizeRead low below field targetReadable
  · rw [validAccess_congr (same query)] at readable
    rw [validAccess_congr (same target)] at targetReadable
    rw [Memory.State.load_store_count stored query .int64 (by simp only [Int.ofNat_eq_natCast]; omega)] at field
    exact ready.closedCells query kind words index target member readable cell
      (header_transfer (fun offset => (same query offset).symm)
        (fun offset high _ => (store_high stored query offset high).symm) (by decide) (by decide)
        tagRead)
      listed field targetReadable

/-- Freeing a block from an offset `low ≤ 0` to a positive bound keeps `LinkReady`. -/
theorem free {encoding : LinkEncoding} {objects : Block → Prop} {memory memory' : Memory.State}
    {block : Block} {low high : Int} (ready : LinkReady encoding objects memory)
    (lower : low ≤ 0) (positive : 0 < high) (freed : memory.free block low high = some memory') :
    LinkReady encoding objects memory' := by
  have other : ∀ query, memory'.validAccess .int32 query 0 .readable = true → query ≠ block := by
    rintro query readable rfl
    rw [not_readable_of_free lower positive freed] at readable
    cases readable
  refine ⟨fun query member readable => ?_, fun query size member readable read => ?_,
    fun query member readable => ?_,
    fun query objectFields index target member readable otherRead fit below field
      targetReadable => ?_,
    fun query fixed index target member readable tagRead fixedRead fixedFit low below field
      targetReadable => ?_,
    fun query size index target member readable tagRead sizeRead low below field
      targetReadable => ?_,
    fun query kind words index target member readable cell tagRead listed field
      targetReadable => ?_⟩
  · have same := free_other freed (other query readable)
    rw [validAccess_congr same] at readable
    rw [rangePermission_congr same]
    exact ready.writable query member readable
  · have different := other query readable
    rw [validAccess_congr (free_other freed different)] at readable
    rw [← (Memory.State.free_agreesAt_of_ne different freed).load] at read
    exact ready.size query size member readable read
  · have same := free_other freed (other query readable)
    rw [validAccess_congr same] at readable
    exact ready.fits query member readable
  · have different := other query readable
    have same := free_other freed different
    have targetSame := free_other freed (other target targetReadable)
    rw [validAccess_congr same] at readable
    rw [validAccess_congr targetSame] at targetReadable
    rw [← (Memory.State.free_agreesAt_of_ne different freed).load] at field
    exact ready.closed query objectFields index target member readable
      (header_transfer (fun offset => (same offset).symm)
        (fun offset _ _ => by rw [free_contents freed]) (by decide) (by decide) otherRead)
      fit below field targetReadable
  · have different := other query readable
    have same := free_other freed different
    have targetSame := free_other freed (other target targetReadable)
    rw [validAccess_congr same] at readable
    rw [validAccess_congr targetSame] at targetReadable
    rw [← (Memory.State.free_agreesAt_of_ne different freed).load] at field
    rw [← (Memory.State.free_agreesAt_of_ne different freed).load] at fixedRead
    exact ready.closedFixed query fixed index target member readable
      (header_transfer (fun offset => (same offset).symm)
        (fun offset _ _ => by rw [free_contents freed]) (by decide) (by decide) tagRead)
      fixedRead fixedFit low below field targetReadable
  · have different := other query readable
    have same := free_other freed different
    have targetSame := free_other freed (other target targetReadable)
    rw [validAccess_congr same] at readable
    rw [validAccess_congr targetSame] at targetReadable
    rw [← (Memory.State.free_agreesAt_of_ne different freed).load] at field
    rw [← (Memory.State.free_agreesAt_of_ne different freed).load] at sizeRead
    exact ready.closedElements query size index target member readable
      (header_transfer (fun offset => (same offset).symm)
        (fun offset _ _ => by rw [free_contents freed]) (by decide) (by decide) tagRead)
      sizeRead low below field targetReadable
  · have different := other query readable
    have same := free_other freed different
    have targetSame := free_other freed (other target targetReadable)
    rw [validAccess_congr same] at readable
    rw [validAccess_congr targetSame] at targetReadable
    rw [← (Memory.State.free_agreesAt_of_ne different freed).load] at field
    exact ready.closedCells query kind words index target member readable cell
      (header_transfer (fun offset => (same offset).symm)
        (fun offset _ _ => by rw [free_contents freed]) (by decide) (by decide) tagRead)
      listed field targetReadable

end LinkReady

private theorem LinkLoad.frame {encoding : LinkEncoding} {memory later : Memory.State}
    {block : Block} {next : Option Block}
    (permission : ∀ offset, later.currentPermission block offset =
      memory.currentPermission block offset)
    (same : ∀ offset, later.contents block offset = memory.contents block offset)
    (load : LinkLoad encoding memory block next) : LinkLoad encoding later block next := by
  obtain ⟨cells, link, loaded, projected, decoded⟩ := load
  refine ⟨cells, link, ?_, projected, decoded⟩
  unfold Memory.State.loadBytes at loaded ⊢
  rw [rangePermission_congr permission,
    getCells_congr (fun i _ => same _)]
  exact loaded

private theorem LinkChain.frame {encoding : LinkEncoding} {memory later : Memory.State} :
    ∀ {todo : List Block},
      (∀ block ∈ todo, (∀ offset, later.currentPermission block offset =
        memory.currentPermission block offset) ∧
        ∀ offset, later.contents block offset = memory.contents block offset) →
      LinkChain encoding memory todo → LinkChain encoding later todo
  | [], _, _ => trivial
  | head :: _, same, ⟨load, chain⟩ =>
      ⟨LinkLoad.frame (same head (List.mem_cons_self ..)).1 (same head (List.mem_cons_self ..)).2
          load,
        LinkChain.frame (fun block member => same block (List.mem_cons_of_mem _ member)) chain⟩

/-- A count store at a block that is not on the worklist keeps its links. -/
private theorem LinkChain.store {encoding : LinkEncoding} {memory later : Memory.State}
    {todo : List Block} {block : Block} {value : Value} (absent : block ∉ todo)
    (stored : memory.store .int32 block 0 value = some later)
    (chain : LinkChain encoding memory todo) : LinkChain encoding later todo :=
  LinkChain.frame (fun query member => ⟨fun offset => by rw [Memory.State.currentPermission_store stored],
    store_other stored (fun same => absent (same ▸ member))⟩) chain

/-- A link store at a block that is not on the worklist keeps its links. -/
private theorem LinkChain.link {encoding : LinkEncoding} {memory later : Memory.State}
    {todo : List Block} {block : Block} {next : Option Block} (absent : block ∉ todo)
    (stored : LinkStore encoding memory block next later)
    (chain : LinkChain encoding memory todo) : LinkChain encoding later todo :=
  LinkChain.frame (fun query member => ⟨fun offset => by rw [storeBytes_permission stored.2],
    storeBytes_other stored.2 (fun same => absent (same ▸ member))⟩) chain

/-- A free of a block that is not on the worklist keeps its links. -/
private theorem LinkChain.free {encoding : LinkEncoding} {memory later : Memory.State}
    {todo : List Block} {block : Block} {low high : Int} (absent : block ∉ todo)
    (freed : memory.free block low high = some later)
    (chain : LinkChain encoding memory todo) : LinkChain encoding later todo :=
  LinkChain.frame (fun query member => ⟨free_other freed (fun same => absent (same ▸ member)),
    fun offset => by rw [free_contents freed]⟩) chain

/-- A pop after a link store reads the stored link. -/
private theorem LinkStore.load {encoding : LinkEncoding} {memory later : Memory.State}
    {block : Block} {next : Option Block} (stored : LinkStore encoding memory block next later) :
    LinkLoad encoding later block next := by
  obtain ⟨fits, stored⟩ := stored
  unfold Memory.State.storeBytes at stored
  split at stored
  · rename_i writable
    cases stored
    have length :
        (Memory.injectBytes (Memory.bytesOfNat 6 (encoding.headAddress next)) ++
          [memory.contents block 6, memory.contents block 7]).length = 8 := by
      simp only [Memory.injectBytes, List.length_append, List.length_map,
        Memory.bytesOfNat_length, List.length_cons, List.length_nil]
    rw [length] at writable
    let cells := Memory.getCells (Memory.updateBlock memory.contents block
      (Memory.setCells (Memory.injectBytes (Memory.bytesOfNat 6 (encoding.headAddress next)) ++
        [memory.contents block 6, memory.contents block 7]) 0 (memory.contents block)) block) 0 8
    refine ⟨cells, Memory.bytesOfNat 6 (encoding.headAddress next), ?_, ?_, ?_⟩
    · exact ite_eq_left
        (Memory.State.rangePermission_readable_of_writable _ _ _ _ _ writable)
    · simp only [cells, Memory.updateBlock, ↓reduceIte]
      rw [← length,
        Memory.getCells_setCells, List.take_left' (by
          simp only [Memory.injectBytes, List.length_map, Memory.bytesOfNat_length]),
        Memory.projectBytes_injectBytes]
    · exact Memory.natOfBytes_bytesOfNat_of_lt _ _ (Nat.lt_of_lt_of_eq fits (by decide))
  · cases stored

/-- A link that a pop reads is 6 concrete bytes, among them header bytes 4 and 5. -/
private theorem LinkLoad.bytes {encoding : LinkEncoding} {memory : Memory.State} {block : Block}
    {next : Option Block} (load : LinkLoad encoding memory block next) :
    (∃ a, memory.contents block 4 = .byte a) ∧ ∃ b, memory.contents block 5 = .byte b := by
  obtain ⟨cells, link, loaded, projected, -⟩ := load
  unfold Memory.State.loadBytes at loaded
  split at loaded
  · cases loaded
    have explicit :
        (Memory.getCells (memory.contents block) 0 (Int.toNat 8)).take 6 =
          [memory.contents block 0, memory.contents block 1, memory.contents block 2,
            memory.contents block 3, memory.contents block 4, memory.contents block 5] := rfl
    rw [explicit] at projected
    obtain ⟨_, _, -, p1, -⟩ := projectBytes_cons_eq_some projected
    obtain ⟨_, _, -, p2, -⟩ := projectBytes_cons_eq_some p1
    obtain ⟨_, _, -, p3, -⟩ := projectBytes_cons_eq_some p2
    obtain ⟨_, _, -, p4, -⟩ := projectBytes_cons_eq_some p3
    obtain ⟨a, _, e4, p5, -⟩ := projectBytes_cons_eq_some p4
    obtain ⟨b, _, e5, -, -⟩ := projectBytes_cons_eq_some p5
    exact ⟨⟨a, e4⟩, ⟨b, e5⟩⟩
  · cases loaded

/--
The invariant of the construction of a linked run (`real`) from a `Cascade` run (`model`), both
from `initial`, while the blocks `active` (the block being freed and the worklist) are not yet
freed: `LinkInvariant`, the conditions of `LinkReady` on `model`, no block twice in `active`,
readable counts of the active
blocks, active blocks in `objects`, and the frame: `real` keeps the frontier of `initial` and
every block outside `objects`.
-/
private structure LinkTrack (encoding : LinkEncoding) (objects : Block → Prop)
    (initial : Memory.State) (linked active : List Block) (model real : Memory.State) : Prop where
  invariant : LinkInvariant initial linked active model real
  ready : LinkReady encoding objects model
  nodup : active.Nodup
  readable : ∀ block ∈ active, model.validAccess .int32 block 0 .readable = true
  visits : ∀ block ∈ active, objects block
  frame : ∀ block, ¬ objects block → initial.AgreesAt real block
  frontier : real.nextBlock = initial.nextBlock

/-- A count that `model` reads at a block that is not active is the count `real` reads. -/
private theorem LinkInvariant.countAt_real {initial model real : Memory.State}
    {linked active : List Block} (invariant : LinkInvariant initial linked active model real)
    {block : Block} (inactive : block ∉ active) {rc : Int32}
    (count : DecRef.CountAt model block Offset.zero rc) :
    block ∉ linked ∧ DecRef.CountAt real block Offset.zero rc := by
  have notLinked : block ∉ linked := fun member =>
    (invariant.queued block member).elim inactive (fun freed =>
      HeaderFreed.not_countAt (memory := model)
        (fun offset low high => by rw [invariant.agree.currentPermission]; exact freed offset low high)
        count)
  refine ⟨notLinked, ?_⟩
  unfold DecRef.CountAt at count ⊢
  rw [← invariant.agree.load (fun _ _ ⟨member, _, _⟩ => notLinked member)]
  exact count

private theorem LinkTrack.store {encoding : LinkEncoding} {objects : Block → Prop}
    {initial model model' real : Memory.State} {linked active : List Block}
    (track : LinkTrack encoding objects initial linked active model real)
    {block : Block} {value : Value} (object : objects block)
    (stored : model.store .int32 block 0 value = some model') :
    ∃ real', real.store .int32 block 0 value = some real' ∧
      LinkTrack encoding objects initial linked active model' real' := by
  obtain ⟨real', stored', agree'⟩ := track.invariant.agree.symm.store stored
  refine ⟨real', stored', ⟨⟨agree'.symm, fun b member =>
      (track.invariant.queued b member).imp id (·.store stored'),
      kept_store track.invariant.kept stored⟩, track.ready.store stored, track.nodup,
    fun b member => ?_, track.visits, fun b outside => (track.frame b outside).trans
      (Memory.State.store_agreesAt_of_ne (fun same => outside (same ▸ object)) stored'), ?_⟩⟩
  · rw [Memory.State.validAccess_store stored]
    exact track.readable b member
  · rw [Memory.State.nextBlock_store stored']
    exact track.frontier

/-- A FieldDrop keeps every header field: it writes only counts. -/
private theorem FieldDrop.header {model model' : Memory.State} {todo todo' : List Block}
    {field : Value} (drop : FieldDrop model todo field model' todo') {block : Block}
    {position width : Int} {value : UInt32}
    (valid : Memory.bitfieldRangeValid .i32 position width = true)
    (signedness : Memory.bitfieldValueSignedness .i32 .unsigned width = .signed)
    (read :
      Memory.dereference ProjectionHeaderClight.signedIntType model block
        Layout.packedHeaderOffset (.bits .i32 .unsigned position width) (.int value)) :
    Memory.dereference ProjectionHeaderClight.signedIntType model' block
      Layout.packedHeaderOffset (.bits .i32 .unsigned position width) (.int value) := by
  cases drop with
  | scalar => exact read
  | shared _ _ stored => exact header_store stored valid signedness read
  | last => exact read
  | neverFreed => exact read
  | threaded _ _ _ _ stored => exact header_store stored valid signedness read

/-- A FieldDrop keeps every load from offset 4 on: it writes only counts. -/
private theorem FieldDrop.load_high {model model' : Memory.State} {todo todo' : List Block}
    {field : Value} (drop : FieldDrop model todo field model' todo') (block : Block)
    (chunk : Clight.MemoryChunk) {offset : Int} (high : 4 ≤ offset) :
    model'.load chunk block offset = model.load chunk block offset := by
  cases drop with
  | scalar => rfl
  | shared _ _ stored => exact Memory.State.load_store_count stored block chunk high
  | last => rfl
  | neverFreed => rfl
  | threaded _ _ _ _ stored => exact Memory.State.load_store_count stored block chunk high

/-- A FieldDrop keeps every permission. -/
private theorem FieldDrop.validAccess {model model' : Memory.State} {todo todo' : List Block}
    {field : Value} (drop : FieldDrop model todo field model' todo') (block : Block)
    (chunk : Clight.MemoryChunk) (offset : Int) (permission : Memory.Permission) :
    model'.validAccess chunk block offset permission =
      model.validAccess chunk block offset permission := by
  cases drop with
  | scalar => rfl
  | shared _ _ stored => exact Memory.State.validAccess_store stored chunk block offset permission
  | last => rfl
  | neverFreed => rfl
  | threaded _ _ _ _ stored =>
      exact Memory.State.validAccess_store stored chunk block offset permission

private theorem FieldDrop.linked {encoding : LinkEncoding} {objects : Block → Prop}
    {initial model model' real : Memory.State} {linked todo todo' : List Block} {block : Block}
    {field : Value} (track : LinkTrack encoding objects initial linked (block :: todo) model real)
    (chain : LinkChain encoding real todo)
    (fresh : fieldFresh block todo field = true)
    (visit : ∀ {target : Block}, field = .pointer target Offset.zero →
      model.validAccess .int32 target 0 .readable = true → objects target)
    (drop : FieldDrop model todo field model' todo') :
    ∃ real' linked', LinkedFieldDrop encoding real todo field real' todo' ∧
      LinkTrack encoding objects initial linked' (block :: todo') model' real' ∧
      LinkChain encoding real' todo' := by
  have inactive : ∀ {target offset}, field = .pointer target offset →
      target ∉ block :: todo := by
    rintro target offset rfl member
    obtain ⟨different, notQueued⟩ := fieldFresh_pointer.mp fresh
    rcases List.mem_cons.mp member with same | queued
    · exact different same
    · exact notQueued queued
  have notQueued : ∀ {target offset}, field = .pointer target offset → target ∉ todo :=
    fun same member => inactive same (List.mem_cons_of_mem _ member)
  /- A push of `target`: the link store and the invariant after it. -/
  have push : ∀ {target : Block} {offset} {memory : Memory.State} {linked' : List Block},
      field = .pointer target offset →
      LinkTrack encoding objects initial linked' (block :: todo) model' memory →
      LinkChain encoding memory todo →
      model'.validAccess .int32 target 0 .readable = true →
      objects target →
      ∃ later, LinkStore encoding memory target todo.head? later ∧
        LinkTrack encoding objects initial (target :: linked') (block :: target :: todo) model'
          later ∧
        LinkChain encoding later (target :: todo) := by
    intro target offset memory linked' same track' chain' readable object
    have fits : encoding.headAddress todo.head? < 2 ^ 48 := by
      cases todo with
      | nil => exact Nat.two_pow_pos 48
      | cons head _ =>
          exact track'.ready.fits head
            (track'.visits head (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
            (track'.readable head (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have writable :
        memory.rangePermission .current target 0
          (0 + Int.ofNat (Memory.injectBytes (Memory.bytesOfNat 6 (encoding.headAddress todo.head?)) ++
            [memory.contents target 6, memory.contents target 7]).length) .writable = true := by
      rw [show (0 : Int) + Int.ofNat (Memory.injectBytes (Memory.bytesOfNat 6
          (encoding.headAddress todo.head?)) ++
            [memory.contents target 6, memory.contents target 7]).length = 8 by
          simp only [Memory.injectBytes, List.length_append, List.length_map,
            Memory.bytesOfNat_length, List.length_cons, List.length_nil]
          rfl,
        rangePermission_congr (fun offset => by rw [track'.invariant.agree.currentPermission])]
      exact track'.ready.writable target object readable
    obtain ⟨later, stored⟩ : ∃ later, memory.storeBytes target 0
        (Memory.injectBytes (Memory.bytesOfNat 6 (encoding.headAddress todo.head?)) ++
          [memory.contents target 6, memory.contents target 7]) = some later := by
      unfold Memory.State.storeBytes
      rw [ite_eq_left writable]
      exact ⟨_, rfl⟩
    have link : LinkStore encoding memory target todo.head? later := ⟨fits, stored⟩
    have absentBlock : target ≠ block := fun same' => inactive same (same' ▸ List.mem_cons_self ..)
    refine ⟨later, link, ⟨⟨track'.invariant.agree.link link, fun b member => ?_,
        track'.invariant.kept⟩, track'.ready, ?_, fun b member => ?_,
        fun b member => ?_, fun b outside => (track'.frame b outside).trans
          (Memory.State.storeBytes_agreesAt_of_ne (fun same => outside (same ▸ object)) stored),
        by rw [Memory.State.nextBlock_storeBytes stored]; exact track'.frontier⟩,
      link.load, chain'.link (notQueued same) link⟩
    · rcases List.mem_cons.mp member with rfl | member
      · exact .inl (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      · rcases track'.invariant.queued b member with active | freed
        · rcases List.mem_cons.mp active with rfl | queued
          · exact .inl (List.mem_cons_self ..)
          · exact .inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ queued))
        · exact .inr (freed.link link)
    · have nodup := track'.nodup
      simp only [List.nodup_cons, List.mem_cons, not_or] at nodup ⊢
      exact ⟨⟨fun same' => absentBlock same'.symm, nodup.1⟩, notQueued same, nodup.2⟩
    · rcases List.mem_cons.mp member with rfl | member
      · exact track'.readable b (List.mem_cons_self ..)
      · rcases List.mem_cons.mp member with rfl | member
        · exact readable
        · exact track'.readable b (List.mem_cons_of_mem _ member)
    · rcases List.mem_cons.mp member with rfl | member
      · exact track'.visits b (List.mem_cons_self ..)
      · rcases List.mem_cons.mp member with rfl | member
        · exact object
        · exact track'.visits b (List.mem_cons_of_mem _ member)
  cases drop with
  | scalar odd => exact ⟨real, linked, .scalar odd, track, chain⟩
  | shared count above stored =>
      obtain ⟨_, count'⟩ := track.invariant.countAt_real (inactive rfl) count
      obtain ⟨real', stored', track'⟩ := track.store (visit rfl (countAt_readable count)) stored
      exact ⟨real', linked, .shared count' (Int32.not_le.mp above) stored', track',
        chain.store (notQueued rfl) stored'⟩
  | last count =>
      obtain ⟨_, count'⟩ := track.invariant.countAt_real (inactive rfl) count
      obtain ⟨later, link, track', chain'⟩ :=
        push rfl track chain (countAt_readable count) (visit rfl (countAt_readable count))
      exact ⟨later, _, .last count' link, track', chain'⟩
  | neverFreed count notAbove notOne frozen =>
      obtain ⟨_, count'⟩ := track.invariant.countAt_real (inactive rfl) count
      exact ⟨real, linked, .neverFreed count' notAbove notOne frozen, track, chain⟩
  | @threaded target rc _ count notAbove notOne live stored =>
      obtain ⟨_, count'⟩ := track.invariant.countAt_real (inactive rfl) count
      have object := visit rfl (countAt_readable count)
      obtain ⟨real', stored', track'⟩ := track.store object stored
      have chain' := chain.store (notQueued rfl) stored'
      by_cases lastCount : rc = -1
      · subst lastCount
        have zero : ((-1 : Int32) + 1).toUInt32 = 0 := by decide
        rw [zero] at stored'
        have readable : model'.validAccess .int32 target 0 .readable = true := by
          rw [Memory.State.validAccess_store stored]
          exact countAt_readable count
        obtain ⟨later, link, track'', chain''⟩ := push rfl track' chain' readable object
        rw [ite_eq_left rfl]
        exact ⟨later, _, .threadedLast count' stored' link, track'', chain''⟩
      · rw [ite_eq_right lastCount]
        have drop := LinkedFieldDrop.threaded (encoding := encoding) (todo := todo) count'
          notAbove notOne live lastCount stored'
        exact ⟨real', linked, drop, track', chain'⟩

private theorem FieldDrops.linked {encoding : LinkEncoding} {objects : Block → Prop}
    {initial : Memory.State} {block : Block} :
    ∀ {index count : Nat} {model model' real : Memory.State} {linked todo todo' : List Block},
      LinkTrack encoding objects initial linked (block :: todo) model real →
      LinkChain encoding real todo →
      (∀ i target, index ≤ i → i < index + count →
        model.load .int64 block (Int.ofNat (8 + 8 * i)) = some (.pointer target Offset.zero) →
        model.validAccess .int32 target 0 .readable = true → objects target) →
      FieldDrops block index count model todo model' todo' →
      ∃ real' linked', LinkedFieldDrops encoding block index count real todo real' todo' ∧
        LinkTrack encoding objects initial linked' (block :: todo') model' real' ∧
        LinkChain encoding real' todo'
  | _, _, _, _, real, linked, _, _, track, chain, _, .done =>
      ⟨real, linked, .done, track, chain⟩
  | index, _, _, _, _, _, _, _, track, chain, visit, .next read fresh drop rest => by
      have read' := (track.invariant.agree.loadWord block index).symm.trans read
      obtain ⟨middle, middleLinked, drop', middleTrack, middleChain⟩ :=
        FieldDrop.linked track chain fresh
          (fun {target} same targetReadable =>
            visit index target (Nat.le_refl _) (by omega) (same ▸ read) targetReadable)
          drop
      obtain ⟨later, laterLinked, rest', laterTrack, laterChain⟩ :=
        FieldDrops.linked middleTrack middleChain
          (fun i target low below field targetReadable =>
            visit i target (by omega) (by omega)
              ((drop.load_high block .int64
                (by simp only [Int.ofNat_eq_natCast]; omega)).symm.trans field)
              ((drop.validAccess target .int32 0 .readable).symm.trans targetReadable))
          rest
      exact ⟨later, laterLinked, .next read' fresh drop' rest', laterTrack, laterChain⟩

/-- Under `LinkTrack` with active blocks `block :: todo` and the links of `todo` in `real`, drops
of the words `words` of `block` that are not null in `model`, whose targets that can be read are
objects, are linked drops in `real`, after which the track holds with active blocks
`block :: todo'` and the links of `todo'` hold in the new `real`. -/
private theorem NullableDrops.linked {encoding : LinkEncoding} {objects : Block → Prop}
    {initial : Memory.State} {block : Block} :
    ∀ {words : List Nat} {model model' real : Memory.State} {linked todo todo' : List Block},
      LinkTrack encoding objects initial linked (block :: todo) model real →
      LinkChain encoding real todo →
      (∀ index target, index ∈ words →
        model.load .int64 block (Int.ofNat (8 + 8 * index)) = some (.pointer target Offset.zero) →
        model.validAccess .int32 target 0 .readable = true → objects target) →
      NullableDrops block words model todo model' todo' →
      ∃ real' linked', LinkedNullableDrops encoding block words real todo real' todo' ∧
        LinkTrack encoding objects initial linked' (block :: todo') model' real' ∧
        LinkChain encoding real' todo'
  | _, _, _, real, linked, _, _, track, chain, _, .done => ⟨real, linked, .done, track, chain⟩
  | _, _, _, _, _, _, _, track, chain, visit, .null read rest =>
      let ⟨later, laterLinked, rest', laterTrack, laterChain⟩ :=
        NullableDrops.linked track chain
          (fun index target member => visit index target (List.mem_cons_of_mem _ member)) rest
      ⟨later, laterLinked,
        .null ((track.invariant.agree.loadWord block _).symm.trans read) rest', laterTrack,
        laterChain⟩
  | _, _, _, _, _, _, _, track, chain, visit, .drop (.next read fresh step .done) rest => by
      obtain ⟨middle, middleLinked, first', middleTrack, middleChain⟩ :=
        FieldDrops.linked track chain
          (fun i target low below =>
            visit i target (by
              rw [Nat.le_antisymm (Nat.le_of_lt_succ below) low]
              exact List.mem_cons_self ..))
          (.next read fresh step .done)
      obtain ⟨later, laterLinked, rest', laterTrack, laterChain⟩ :=
        NullableDrops.linked middleTrack middleChain
          (fun index target member field targetReadable =>
            visit index target (List.mem_cons_of_mem _ member)
              ((step.load_high block .int64
                (by simp only [Int.ofNat_eq_natCast]; omega)).symm.trans field)
              ((step.validAccess target .int32 0 .readable).symm.trans targetReadable))
          rest
      exact ⟨later, laterLinked, .drop first' rest', laterTrack, laterChain⟩

/-- Under `LinkInvariant`, a block whose `m_tag` `model` reads held bytes at bytes 4 and 5 in
`initial`. -/
private theorem LinkInvariant.initialBytes {initial model real : Memory.State}
    {linked active : List Block} {block : Block} {value : UInt32}
    (invariant : LinkInvariant initial linked active model real)
    (tagRead :
      Memory.dereference ProjectionHeaderClight.signedIntType model block
        Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8) (.int value)) :
    (∃ a, initial.contents block 4 = .byte a) ∧ ∃ b, initial.contents block 5 = .byte b := by
  obtain ⟨⟨a, e4⟩, ⟨b, e5⟩⟩ := tag_bytes tagRead
  exact ⟨⟨a, (invariant.kept block 4 (by decide) (by decide)).symm.trans e4⟩,
    ⟨b, (invariant.kept block 5 (by decide) (by decide)).symm.trans e5⟩⟩

/-- Under `LinkTrack` with active blocks `block :: todo` and the links of `todo` in `real`, the
release of `block` by CompCert's `free` in `model` (`Memory.State.mallocFree`) is one in `real`
with the same size word, of at least 8, after which the track holds with active blocks `todo` and
the links of `todo` hold in the new `real`. -/
private theorem LinkTrack.freeHead {encoding : LinkEncoding} {objects : Block → Prop}
    {initial model model' real : Memory.State} {linked todo : List Block} {block : Block}
    (track : LinkTrack encoding objects initial linked (block :: todo) model real)
    (chain : LinkChain encoding real todo)
    (freed : model.mallocFree block = some model') :
    ∃ (size : UInt64) (real' : Memory.State), real.load .int64 block (-8) = some (.long size) ∧
      8 ≤ size.toNat ∧ real.mallocFree block = some real' ∧
      LinkTrack encoding objects initial linked todo model' real' ∧
        LinkChain encoding real' todo := by
  obtain ⟨size, modelWord, modelFree⟩ := Memory.State.mallocFree_eq_some freed
  have header : 8 ≤ size.toNat :=
    track.ready.size block size (track.visits block (List.mem_cons_self ..))
      (track.readable block (List.mem_cons_self ..)) modelWord
  have sizeWord : real.load .int64 block (-8) = some (.long size) :=
    (track.invariant.agree.load (chunk := .int64) (block := block) (offset := -8)
      (fun i below ⟨_, low, _⟩ => by
        simp only [Memory.chunkSize] at below; omega)).symm.trans modelWord
  obtain ⟨finalReal, freed', finalAgree⟩ := track.invariant.agree.symm.free modelFree
  have absent : block ∉ todo := (List.nodup_cons.mp track.nodup).1
  have eightBytes : (8 : Int) ≤ Int.ofNat size.toNat := by
    simp only [Int.ofNat_eq_natCast]; omega
  refine ⟨size, finalReal, sizeWord, header,
    (Memory.State.mallocFree_eq_free sizeWord).trans freed',
    ⟨⟨finalAgree.symm, fun b member => ?_, kept_free track.invariant.kept modelFree⟩,
      track.ready.free (by decide) (by omega) modelFree,
      (List.nodup_cons.mp track.nodup).2, fun b member => ?_,
      fun b member => track.visits b (List.mem_cons_of_mem _ member),
      fun b outside => (track.frame b outside).trans
        (Memory.State.free_agreesAt_of_ne
          (fun same => outside (same ▸ track.visits block (List.mem_cons_self ..))) freed'),
      by rw [Memory.State.nextBlock_free freed']; exact track.frontier⟩,
    chain.free absent freed'⟩
  · rcases track.invariant.queued b member with active | headerFreed
    · rcases List.mem_cons.mp active with rfl | queued
      · exact .inr (HeaderFreed.of_free (by decide) eightBytes freed')
      · exact .inl queued
    · exact .inr (headerFreed.free freed')
  · have different : b ≠ block := fun same => absent (same ▸ member)
    rw [validAccess_congr (free_other modelFree different)]
    exact track.readable b (List.mem_cons_of_mem _ member)

/-- Under `LinkTrack` with `block` active, an `m_tag` read in `model` is the same read in `real`
when bytes 4 and 5 of `block` hold bytes in `real`. -/
private theorem LinkTrack.tagRead {encoding : LinkEncoding} {objects : Block → Prop}
    {initial model real : Memory.State} {linked todo : List Block} {block : Block} {tag : UInt32}
    (track : LinkTrack encoding objects initial linked (block :: todo) model real)
    (byte4 : ∃ a, real.contents block 4 = .byte a) (byte5 : ∃ b, real.contents block 5 = .byte b)
    (tagRead :
      Memory.dereference ProjectionHeaderClight.signedIntType model block
        Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8) (.int tag)) :
    Memory.dereference ProjectionHeaderClight.signedIntType real block
      Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8) (.int tag) :=
  headerField_of_high track.invariant.agree.currentPermission.symm
    (track.invariant.agree.contents block 6 (fun ⟨_, _, below⟩ => by omega)).symm
    (track.invariant.agree.contents block 7 (fun ⟨_, _, below⟩ => by omega)).symm
    byte4 byte5 (.inr rfl) tagRead

/-- Under `LinkTrack` with active blocks `block :: todo` and the links of `todo` in `real`, drops
of the fields of `block` from index `index` in `model`, whose targets that can be read are
objects, then the release of `block` by CompCert's `free`, are linked drops and a release in
`real` with a size word of at least 8, after which the track holds with active blocks `todo'` and
the links of `todo'` hold in the new `real`. -/
private theorem LinkTrack.dropsFree {encoding : LinkEncoding} {objects : Block → Prop}
    {initial model dropped model' real : Memory.State} {linked todo todo' : List Block}
    {block : Block} {index count : Nat}
    (track : LinkTrack encoding objects initial linked (block :: todo) model real)
    (chain : LinkChain encoding real todo)
    (closed : ∀ i target, index ≤ i → i < index + count →
      model.load .int64 block (Int.ofNat (8 + 8 * i)) = some (.pointer target Offset.zero) →
      model.validAccess .int32 target 0 .readable = true → objects target)
    (drops : FieldDrops block index count model todo dropped todo')
    (freed : dropped.mallocFree block = some model') :
    ∃ (size : UInt64) (droppedReal real' : Memory.State) (linked' : List Block),
      LinkedFieldDrops encoding block index count real todo droppedReal todo' ∧
      (SizedBlock .array dropped block → SizedBlock .array droppedReal block) ∧
      droppedReal.load .int64 block (-8) = some (.long size) ∧ 8 ≤ size.toNat ∧
      droppedReal.mallocFree block = some real' ∧
      LinkTrack encoding objects initial linked' todo' model' real' ∧
        LinkChain encoding real' todo' := by
  obtain ⟨droppedReal, droppedLinked, drops', droppedTrack, droppedChain⟩ :=
    FieldDrops.linked track chain closed drops
  obtain ⟨size, finalReal, sizeWord, header, freed', finalTrack, finalChain⟩ :=
    droppedTrack.freeHead droppedChain freed
  exact ⟨size, droppedReal, finalReal, droppedLinked, drops',
    droppedTrack.invariant.agree.sizedBlock nofun, sizeWord, header, freed', finalTrack,
    finalChain⟩

/-- The links of a worklist give the pop of its head, the links of its tail and bytes 4 and 5 of
its head. -/
private theorem LinkChain.pop {encoding : LinkEncoding} {memory : Memory.State} :
    ∀ {todo : List Block}, LinkChain encoding memory todo →
      LinkPop encoding memory todo ∧ LinkChain encoding memory todo.tail ∧
        ∀ head ∈ todo.head?,
          (∃ a, memory.contents head 4 = .byte a) ∧ ∃ b, memory.contents head 5 = .byte b
  | [], _ => ⟨trivial, trivial, fun _ member => by cases member⟩
  | _ :: _, chain => ⟨chain.1, chain.2, fun _ member => by cases member; exact chain.1.bytes⟩

private theorem ConstructorRelease.linked {encoding : LinkEncoding} {objects : Block → Prop}
    {initial model model' real : Memory.State} {linked todo todo' : List Block} {block : Block}
    (track : LinkTrack encoding objects initial linked (block :: todo) model real)
    (chain : LinkChain encoding real todo)
    (byte4 : ∃ a, real.contents block 4 = .byte a) (byte5 : ∃ b, real.contents block 5 = .byte b)
    (release : ConstructorRelease model block todo model' todo') :
    ∃ real' linked', LinkedConstructorRelease encoding initial real block todo real' todo' ∧
      LinkTrack encoding objects initial linked' todo' model' real' ∧
        LinkChain encoding real' todo' := by
  cases release with
  | @intro tag objectFields dropped _ _ tagRead tagFit otherRead otherFit drops freed =>
  have high : ∀ offset, 6 ≤ offset → real.contents block offset = model.contents block offset :=
    fun offset above =>
      (track.invariant.agree.contents block offset (fun ⟨_, _, below⟩ => by omega)).symm
  have tagRead' := headerField_of_high track.invariant.agree.currentPermission.symm
    (high 6 (by decide)) (high 7 (by decide)) byte4 byte5 (.inr rfl) tagRead
  have otherRead' := headerField_of_high track.invariant.agree.currentPermission.symm
    (high 6 (by decide)) (high 7 (by decide)) byte4 byte5 (.inl rfl) otherRead
  obtain ⟨droppedReal, droppedLinked, drops', droppedTrack, droppedChain⟩ :=
    FieldDrops.linked track chain
      (fun i target _ below field targetReadable => track.ready.closed block objectFields i target
        (track.visits block (List.mem_cons_self ..)) (track.readable block (List.mem_cons_self ..))
        otherRead otherFit (by omega) field targetReadable)
      drops
  obtain ⟨_, finalReal, sizeWord, header, freed', finalTrack, finalChain⟩ :=
    droppedTrack.freeHead droppedChain freed
  exact ⟨finalReal, droppedLinked, .intro tagRead' tagFit otherRead' otherFit
      (track.invariant.initialBytes tagRead) drops' sizeWord header freed',
    finalTrack, finalChain⟩

/-- Under `LinkTrack` with active blocks `block :: todo`, the read of the tag of the special kind
`kind`, the size of the block (`SizedBlock`) and CompCert's `free` of `block` in `model` are a
linked release in `real`, after which the track holds with active blocks `todo` and the links of
`todo` hold in the new `real`. -/
private theorem LinkedSpecialRelease.of_free {encoding : LinkEncoding} {objects : Block → Prop}
    {kind : SpecialTag} {initial model model' real : Memory.State} {linked todo : List Block}
    {block : Block}
    (track : LinkTrack encoding objects initial linked (block :: todo) model real)
    (chain : LinkChain encoding real todo)
    (byte4 : ∃ a, real.contents block 4 = .byte a) (byte5 : ∃ b, real.contents block 5 = .byte b)
    (tagRead : Memory.dereference ProjectionHeaderClight.signedIntType model block
      Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8)
      (.int (UInt32.ofNat (SpecialTag.encode kind))))
    (sized : SizedBlock kind model block)
    (freed : model.mallocFree block = some model') :
    ∃ real', LinkedSpecialRelease kind initial real block real' ∧
      LinkTrack encoding objects initial linked todo model' real' ∧
        LinkChain encoding real' todo := by
  obtain ⟨_, finalReal, sizeWord, header, freed', finalTrack, finalChain⟩ :=
    track.freeHead chain freed
  exact ⟨finalReal, .intro (track.tagRead byte4 byte5 tagRead)
    (track.invariant.initialBytes tagRead)
    (track.invariant.agree.sizedBlock (fun _ => ⟨byte4, byte5⟩) sized) sizeWord header freed',
    finalTrack, finalChain⟩

/-- Under `LinkTrack` with active blocks `block :: todo`, a `ClosureRelease` of the closure `block`
in `model` is a linked release in `real`, after which the track holds with active blocks `todo'`
and the links of `todo'` hold in the new `real`. -/
private theorem ClosureRelease.linked {encoding : LinkEncoding} {objects : Block → Prop}
    {initial model model' real : Memory.State} {linked todo todo' : List Block} {block : Block}
    (track : LinkTrack encoding objects initial linked (block :: todo) model real)
    (chain : LinkChain encoding real todo)
    (byte4 : ∃ a, real.contents block 4 = .byte a) (byte5 : ∃ b, real.contents block 5 = .byte b)
    (release : ClosureRelease model block todo model' todo') :
    ∃ real' linked', LinkedClosureRelease encoding initial real block todo real' todo' ∧
      LinkTrack encoding objects initial linked' todo' model' real' ∧
        LinkChain encoding real' todo' := by
  cases release with
  | @intro fixed dropped _ _ tagRead fixedRead fixedFit drops freed =>
  have fixedRead' := (track.invariant.agree.load (chunk := .int16Unsigned) (block := block)
    (offset := 18) (fun i below ⟨_, low, high⟩ => by omega)).symm.trans fixedRead
  obtain ⟨_, _, finalReal, linked', drops', -, sizeWord, header, freed', finalTrack, finalChain⟩ :=
    track.dropsFree chain
      (fun i target low below field targetReadable => track.ready.closedFixed block fixed i target
        (track.visits block (List.mem_cons_self ..)) (track.readable block (List.mem_cons_self ..))
        tagRead fixedRead fixedFit low below field targetReadable)
      drops freed
  exact ⟨finalReal, linked', .intro (track.tagRead byte4 byte5 tagRead) fixedRead' fixedFit
      (track.invariant.initialBytes tagRead) drops' sizeWord header freed',
    finalTrack, finalChain⟩

/-- Under `LinkTrack` with active blocks `block :: todo`, a `CellRelease` of the thunk or reference
`block` in `model` is a linked release in `real`, after which the track holds with active blocks
`todo'` and the links of `todo'` hold in the new `real`. -/
private theorem CellRelease.linked {encoding : LinkEncoding} {objects : Block → Prop}
    {initial model model' real : Memory.State} {linked todo todo' : List Block} {block : Block}
    (track : LinkTrack encoding objects initial linked (block :: todo) model real)
    (chain : LinkChain encoding real todo)
    (byte4 : ∃ a, real.contents block 4 = .byte a) (byte5 : ∃ b, real.contents block 5 = .byte b)
    (release : CellRelease model block todo model' todo') :
    ∃ real' linked', LinkedCellRelease encoding initial real block todo real' todo' ∧
      LinkTrack encoding objects initial linked' todo' model' real' ∧
        LinkChain encoding real' todo' := by
  cases release with
  | @intro kind words dropped _ _ cell tagRead drops freed =>
  obtain ⟨_, linked', drops', droppedTrack, droppedChain⟩ :=
    NullableDrops.linked track chain
      (fun index target listed field targetReadable => track.ready.closedCells block kind words
        index target (track.visits block (List.mem_cons_self ..))
        (track.readable block (List.mem_cons_self ..)) cell tagRead listed field targetReadable)
      drops
  obtain ⟨_, finalReal, sizeWord, header, freed', finalTrack, finalChain⟩ :=
    droppedTrack.freeHead droppedChain freed
  exact ⟨finalReal, linked', .intro cell (track.tagRead byte4 byte5 tagRead)
      (track.invariant.initialBytes tagRead) drops' sizeWord header freed',
    finalTrack, finalChain⟩

private theorem Cascade.linked {encoding : LinkEncoding} {objects : Block → Prop}
    {initial : Memory.State} :
    ∀ {model : Memory.State} {active : List Block} {model' : Memory.State},
      Cascade model active model' →
      ∀ {real : Memory.State} {linked : List Block},
        LinkTrack encoding objects initial linked active model real →
        LinkChain encoding real active.tail →
        (∀ head ∈ active.head?,
          (∃ a, real.contents head 4 = .byte a) ∧ ∃ b, real.contents head 5 = .byte b) →
        ∃ real' linked', LinkedCascade encoding initial real active real' ∧
          LinkTrack encoding objects initial linked' [] model' real'
  | _, _, _, .done, real, linked, track, _, _ => ⟨real, linked, .done, track⟩
  | _, _, _, @Cascade.next _ _ _ block _ laterTodo release rest, _, _, track, chain, bytes => by
      obtain ⟨byte4, byte5⟩ := bytes block rfl
      obtain ⟨middle, middleLinked, release', middleTrack, middleChain⟩ :=
        ConstructorRelease.linked track chain byte4 byte5 release
      obtain ⟨pop, restChain, restBytes⟩ := middleChain.pop
      obtain ⟨final, finalLinked, rest', finalTrack⟩ :=
        Cascade.linked rest middleTrack restChain restBytes
      exact ⟨final, finalLinked, .next release' pop rest', finalTrack⟩
  | _, _, _, @Cascade.mpz _ _ _ block _ (.intro tagRead freed) rest, _, _, track, chain,
      bytes => by
      obtain ⟨byte4, byte5⟩ := bytes block rfl
      obtain ⟨middle, release', middleTrack, middleChain⟩ :=
        LinkedSpecialRelease.of_free track chain byte4 byte5 tagRead trivial freed
      obtain ⟨pop, restChain, restBytes⟩ := middleChain.pop
      obtain ⟨final, finalLinked, rest', finalTrack⟩ :=
        Cascade.linked rest middleTrack restChain restBytes
      exact ⟨final, finalLinked, .mpz release' pop rest', finalTrack⟩
  | _, _, _, @Cascade.closure _ _ _ block _ _ release rest, _, _, track, chain, bytes => by
      obtain ⟨byte4, byte5⟩ := bytes block rfl
      obtain ⟨middle, middleLinked, release', middleTrack, middleChain⟩ :=
        ClosureRelease.linked track chain byte4 byte5 release
      obtain ⟨pop, restChain, restBytes⟩ := middleChain.pop
      obtain ⟨final, finalLinked, rest', finalTrack⟩ :=
        Cascade.linked rest middleTrack restChain restBytes
      exact ⟨final, finalLinked, .closure release' pop rest', finalTrack⟩
  | _, _, _, @Cascade.scalar _ _ _ block _ (.intro scalarKind tagRead sized freed) rest, _, _,
      track, chain, bytes => by
      obtain ⟨byte4, byte5⟩ := bytes block rfl
      obtain ⟨middle, release', middleTrack, middleChain⟩ :=
        LinkedSpecialRelease.of_free track chain byte4 byte5 tagRead sized freed
      obtain ⟨pop, restChain, restBytes⟩ := middleChain.pop
      obtain ⟨final, finalLinked, rest', finalTrack⟩ :=
        Cascade.linked rest middleTrack restChain restBytes
      exact ⟨final, finalLinked, .scalar scalarKind release' pop rest', finalTrack⟩
  | _, _, _, @Cascade.array _ _ _ block _ _ release rest, _, _, track, chain, bytes => by
      obtain ⟨byte4, byte5⟩ := bytes block rfl
      -- the array release in `real`: `track.dropsFree` over the elements, which name objects
      cases release with
      | @intro size dropped _ _ tagRead sizeRead drops sized freed =>
      have sizeRead' := (track.invariant.agree.load (chunk := .int64) (block := block)
        (offset := 8) (fun i below ⟨_, low, high⟩ => by omega)).symm.trans sizeRead
      obtain ⟨_, _, middle, middleLinked, drops', sizedReal, sizeWord, header, freed', middleTrack,
          middleChain⟩ :=
        track.dropsFree chain
          (fun i target low below field targetReadable => track.ready.closedElements block size i
            target (track.visits block (List.mem_cons_self ..))
            (track.readable block (List.mem_cons_self ..)) tagRead sizeRead low below field
            targetReadable)
          drops freed
      have release' : LinkedArrayRelease encoding initial _ block _ middle _ :=
        .intro (track.tagRead byte4 byte5 tagRead) sizeRead'
          (track.invariant.initialBytes tagRead) drops' (sizedReal sized) sizeWord header freed'
      obtain ⟨pop, restChain, restBytes⟩ := middleChain.pop
      obtain ⟨final, finalLinked, rest', finalTrack⟩ :=
        Cascade.linked rest middleTrack restChain restBytes
      exact ⟨final, finalLinked, .array release' pop rest', finalTrack⟩
  | _, _, _, @Cascade.cell _ _ _ block _ _ release rest, _, _, track, chain, bytes => by
      obtain ⟨byte4, byte5⟩ := bytes block rfl
      obtain ⟨middle, middleLinked, release', middleTrack, middleChain⟩ :=
        CellRelease.linked track chain byte4 byte5 release
      obtain ⟨pop, restChain, restBytes⟩ := middleChain.pop
      obtain ⟨final, finalLinked, rest', finalTrack⟩ :=
        Cascade.linked rest middleTrack restChain restBytes
      exact ⟨final, finalLinked, .cell release' pop rest', finalTrack⟩

/-- The count of the block that `lean_dec_ref_cold` starts on can be read. -/
theorem ColdRelease.count_readable {memory final : Memory.State} {block : Block}
    (run : ColdRelease memory block final) :
    memory.validAccess .int32 block 0 .readable = true := by
  cases run with
  | retained count => exact countAt_readable count
  | counted count => exact countAt_readable count
  | released count => exact countAt_readable count

/--
Every `ColdRelease` run on a block of `objects` from a memory that satisfies `LinkReady` over
`objects` is a run of the loop with its worklist links (`LinkedColdRelease`) from the same memory
whose final memory has the same permissions and frontier as the `ColdRelease` one, and the same
contents except in header bytes 0..5 of blocks `linked` whose 8 header bytes the linked run
leaves without permission; the linked run keeps the frontier of the memory and the contents and
permissions of every block outside `objects`. With `LinkedColdRelease.coldRelease` the two runs
correspond in both directions. Over the blocks whose count can be read
(`LinkReady.ofReadable`, with `ColdRelease.count_readable` for the block) this is the statement
over every block whose count can be read.
-/
theorem ColdRelease.linked {encoding : LinkEncoding} {objects : Block → Prop}
    {memory modelFinal : Memory.State} {block : Block} (ready : LinkReady encoding objects memory)
    (root : objects block) (run : ColdRelease memory block modelFinal) :
    ∃ final linked, LinkedColdRelease encoding memory block final ∧
      LinkAgree linked modelFinal final ∧ (∀ freedBlock ∈ linked, HeaderFreed final freedBlock) ∧
      final.nextBlock = memory.nextBlock ∧
      ∀ other, ¬ objects other → memory.AgreesAt final other := by
  cases run with
  | retained count cold =>
      exact ⟨memory, [], .retained count cold, LinkAgree.refl _ _,
        (fun _ member => nomatch member), rfl,
        fun other _ => Memory.State.AgreesAt.refl memory other⟩
  | counted count cold changed store =>
      exact ⟨modelFinal, [], .counted count cold changed store, LinkAgree.refl _ _,
        (fun _ member => nomatch member), Memory.State.nextBlock_store store,
        fun _ outside =>
          Memory.State.store_agreesAt_of_ne (fun same => outside (same ▸ root)) store⟩
  | @released rc _ count cold cascade =>
      have start : ∀ {real : Memory.State} {linked : List Block},
          LinkAgree linked memory real → (∀ b ∈ linked, b = block) →
          (∃ a, real.contents block 4 = .byte a) → (∃ b, real.contents block 5 = .byte b) →
          (∀ other, ¬ objects other → memory.AgreesAt real other) →
          real.nextBlock = memory.nextBlock →
          ∃ final linked', LinkedCascade encoding memory real [block] final ∧
            LinkAgree linked' modelFinal final ∧
            (∀ freedBlock ∈ linked', HeaderFreed final freedBlock) ∧
            final.nextBlock = memory.nextBlock ∧
            ∀ other, ¬ objects other → memory.AgreesAt final other := by
        intro real linked agree only byte4 byte5 frame frontier
        obtain ⟨final, linked', cascade', track⟩ := Cascade.linked cascade
          (real := real) (linked := linked)
          ⟨⟨agree, fun b member => .inl (by rw [only b member]; exact List.mem_cons_self ..),
              fun _ _ _ _ => rfl⟩,
            ready, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩,
            fun b member => by
              rw [List.mem_singleton.mp member]
              exact countAt_readable count,
            fun b member => by
              rw [List.mem_singleton.mp member]
              exact root,
            frame, frontier⟩
          trivial (fun head member => by
            cases member
            exact ⟨byte4, byte5⟩)
        exact ⟨final, linked', cascade', track.invariant.agree,
          fun b member => (track.invariant.queued b member).resolve_left (fun empty => nomatch empty),
          track.frontier, track.frame⟩
      have modelBytes : (∃ a, memory.contents block 4 = .byte a) ∧
          ∃ b, memory.contents block 5 = .byte b := by
        cases cascade with
        | next release _ => cases release with | intro tagRead => exact tag_bytes tagRead
        | mpz release _ => cases release with | intro tagRead => exact tag_bytes tagRead
        | closure release _ => cases release with | intro tagRead => exact tag_bytes tagRead
        | scalar release _ => cases release with | intro _ tagRead => exact tag_bytes tagRead
        | array release _ => cases release with | intro tagRead => exact tag_bytes tagRead
        | cell release _ => cases release with | intro _ tagRead => exact tag_bytes tagRead
      rw [RcModel.decRefCold_eq] at cold
      by_cases one : rc = 1
      · subst one
        obtain ⟨final, linked, cascade', agree, freed, frontier, frame⟩ :=
          start (LinkAgree.refl [] memory) (fun _ member => nomatch member) modelBytes.1 modelBytes.2
            (fun other _ => Memory.State.AgreesAt.refl memory other) rfl
        exact ⟨final, linked, .released count cascade', agree, freed, frontier, frame⟩
      · have shared : rc = -1 := by
          simp only [bne_iff_ne, ne_eq, one, not_false_eq_true, ↓reduceIte] at cold
          split at cold
          · cases cold
          · split at cold
            · cases cold
            · rename_i notShared
              simpa using notShared
        subst shared
        have writable := ready.writable block root (countAt_readable count)
        obtain ⟨stored, storedEq⟩ : ∃ stored, memory.store .int32 block 0 (.int 0) = some stored := by
          unfold Memory.State.store
          have access : memory.validAccess .int32 block 0 .writable = true := by
            simp only [Memory.State.validAccess, Bool.and_eq_true]
            refine ⟨?_, by decide⟩
            simp only [Memory.State.rangePermission] at writable ⊢
            rw [show ((0 : Int) + Int.ofNat (Memory.chunkSize .int32) - 0).toNat = 4 from rfl]
            rw [show ((8 : Int) - 0).toNat = 4 + 4 from rfl] at writable
            simp only [Memory.allOffsets, Bool.and_eq_true] at writable ⊢
            exact ⟨writable.1, writable.2.1, writable.2.2.1, writable.2.2.2.1, trivial⟩
          rw [ite_eq_left access]
          exact ⟨_, rfl⟩
        have agree := (LinkAgree.refl [] memory).storeCount storedEq
        obtain ⟨final, linked, cascade', agree', freed, frontier, frame⟩ :=
          start agree (fun b member => List.mem_singleton.mp member)
            (by rw [store_high storedEq block 4 (by decide)]; exact modelBytes.1)
            (by rw [store_high storedEq block 5 (by decide)]; exact modelBytes.2)
            (fun _ outside =>
              Memory.State.store_agreesAt_of_ne (fun same => outside (same ▸ root)) storedEq)
            (Memory.State.nextBlock_store storedEq)
        exact ⟨final, linked, .releasedShared count storedEq cascade', agree', freed, frontier,
          frame⟩

end CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer
