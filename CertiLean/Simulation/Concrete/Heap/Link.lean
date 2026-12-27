/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Data.ReleaseFields
public import CertiLean.Simulation.Concrete.Heap.Boundary
public import CertiLean.Simulation.Concrete.Layers.RefCountLinkReady

/-!
# The linked release premise from the heap relation

`ColdRelease.linked` turns a run of the cold release rules into a run of `lean_dec_ref_cold` that
writes its worklist links, under `LinkReady encoding objects memory`. This module derives
`LinkReady` over the blocks of the source objects (`HeapBlocks`) from the source-to-target heap
relation (`AllocationStateRelation.linkReady`, `HeapBoundary.linkReady`) when every source object is a
constructor, every heap field of a constructor names a source object (`FieldsAllocated`), and the
link encoding places every block below the frontier under `2 ^ 48`. The other blocks of the
memory, such as the locals of the generated frame, are not constrained, and the linked run keeps
them (`HeapBoundary.coldRelease_linked`).
-/

@[expose] public section

namespace CertiLean.Simulation.Concrete.Heap

open CertiLean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer

/-- The blocks of the objects of the source state `source` in the world `allocation`. -/
def HeapBlocks (allocation : BlockAllocation) (source : CertiLean.Runtime.State) (block : Block) :
    Prop :=
  ∃ address object, source.heap address = some object ∧ allocation.embedding address = block

/-- Every heap field of every constructor of `source` names an object of `source`. -/
def FieldsAllocated (source : CertiLean.Runtime.State) : Prop :=
  ∀ address object objectFields usizeFields scalarBytes child,
    source.heap address = some object →
    object.payload = .constructor objectFields usizeFields scalarBytes →
    (.heap child : SourceValue) ∈ objectFields →
    ∃ childObject, source.heap child = some childObject

/-- The `m_tag` read at the block of a source object of a related state whose objects are
constructors is the source tag, at most 243: it is no tag `tag` above 243 (below `2 ^ 32`). -/
private theorem not_tag_above
    {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop} {allocation : BlockAllocation}
    {source : CertiLean.Runtime.State} {memory : Memory.State}
    (relation : AllocationStateRelation ids reserved allocation source memory)
    (constructors : ∀ address object, source.heap address = some object →
      ∃ objectFields usizeFields scalarBytes,
        object.payload = .constructor objectFields usizeFields scalarBytes)
    {address : CertiLean.Runtime.Address} {object : CertiLean.Runtime.HeapObject}
    (lookup : source.heap address = some object) {tag : Nat}
    (tagRead : Memory.dereference ProjectionHeaderClight.signedIntType memory
      (allocation.embedding address) Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8)
      (.int (UInt32.ofNat tag)))
    (above : 243 < tag) (small : tag < 4294967296) : False := by
    obtain ⟨fields, usizeFields, scalarBytes, payload⟩ := constructors address object lookup
    have blockRelation :=
      relation.constructors address object fields usizeFields scalarBytes lookup payload
    have valid := relation.sourceWellFormed.validObjects address object lookup
    unfold CertiLean.Runtime.HeapObject.Valid at valid
    rw [payload] at valid
    obtain ⟨_, tagLe, _⟩ := valid
    have tagSmall : object.header.tag ≤ 243 := tagLe
    have constructorTag := blockRelation.layout.tagRead
    unfold Memory.dereference at tagRead constructorTag
    rw [tagRead] at constructorTag
    injection constructorTag with constructorTag
    injection constructorTag with constructorTag
    have same := congrArg UInt32.toNat constructorTag
    simp only [UInt32.toNat_ofNat', Nat.reducePow] at same
    exfalso
    omega

/--
`LinkReady` over the blocks of the source objects holds in every memory related to a source
state whose objects are constructors and whose heap fields name source objects, whose count words
are writable (`CountsReady`), for a link encoding that places the blocks below the frontier
`memory.nextBlock` under `2 ^ 48`: the 8 header bytes of a related constructor block with a
writable `m_rc` word lie in its freeable `constructorBlockBytes …` bytes
(`ConstructorStorage.freeable_of_countWritable`), the word at its byte `-8` is the size word
`constructorBlockBytes …` that `malloc` stored (`ConstructorStorage.sizeWord_of_countWritable`),
which covers the 8 header bytes, and its first `m_other` 8-byte words after the header are its
related object fields, whose pointers name source objects. No related block is a closure, an
array, a thunk or a reference: the `m_tag` of a constructor block is the source tag, at most 243.
-/
theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.AllocationStateRelation.linkReady
    {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop} {allocation : BlockAllocation}
    {source : CertiLean.Runtime.State} {memory : Memory.State} {encoding : LinkEncoding}
    {headroom : Nat}
    (relation : AllocationStateRelation ids reserved allocation source memory)
    (counts : CountsReady headroom allocation source memory)
    (constructors : ∀ address object, source.heap address = some object →
      ∃ objectFields usizeFields scalarBytes,
        object.payload = .constructor objectFields usizeFields scalarBytes)
    (counted : ∀ address object, source.heap address = some object →
      object.header.references ≠ .uncounted)
    (allocated : FieldsAllocated source)
    (fits : ∀ block : Block, block.toNat < memory.nextBlock.toNat →
      encoding.address block < 2 ^ 48) :
    LinkReady encoding (HeapBlocks allocation source) memory where
  writable := by
    rintro _ ⟨address, object, lookup, rfl⟩ _
    obtain ⟨objectFields, usizeFields, scalarBytes, payload⟩ := constructors address object lookup
    have header :=
      (relation.constructors address object objectFields usizeFields scalarBytes lookup
        payload).headerRead
    have lower := constructorAllocationBytes_le_blockBytes objectFields.length
      usizeFields.length scalarBytes.length
    have eight := eight_le_constructorAllocationBytes objectFields.length usizeFields.length
      scalarBytes.length
    exact Memory.State.rangePermission_of_freeable
      (memory.rangePermission_of_subrange .current _ (-8) _ 0 8 .freeable
        (header.storage.freeable_of_countWritable
          ((counts address object lookup).2.2 (counted address object lookup)))
        (by omega) (by decide) (by omega) (by decide)) .writable
  size := by
    rintro _ size ⟨address, object, lookup, rfl⟩ _ read
    obtain ⟨objectFields, usizeFields, scalarBytes, payload⟩ := constructors address object lookup
    have header :=
      (relation.constructors address object objectFields usizeFields scalarBytes lookup
        payload).headerRead
    have valid := relation.sourceWellFormed.validObjects address object lookup
    unfold CertiLean.Runtime.HeapObject.Valid at valid
    rw [payload] at valid
    obtain ⟨_, _, _, fieldsFit, scalarsFit, _⟩ := valid
    have small := constructorBlockBytes_toNat_lt (usizeFields := usizeFields.length)
      (scalarBytes := scalarBytes.length) fieldsFit scalarsFit
    rw [header.storage.sizeWord_of_countWritable
      ((counts address object lookup).2.2 (counted address object lookup))] at read
    injection read with read
    injection read with read
    subst read
    have lower := constructorAllocationBytes_le_blockBytes objectFields.length
      usizeFields.length scalarBytes.length
    have eight := eight_le_constructorAllocationBytes objectFields.length usizeFields.length
      scalarBytes.length
    have cast := Offset.intOfNat_toNat_ofInt (show (0 : Int) ≤
      constructorBlockBytes objectFields.length usizeFields.length scalarBytes.length by omega)
      (by omega)
    simp only [Int.ofNat_eq_natCast] at cast
    omega
  fits := by
    rintro _ ⟨address, object, lookup, rfl⟩ _
    apply fits
    rw [relation.targetNext_eq]
    exact allocation.embedding.maps_below (relation.heapAddressBelow lookup)
  closed := by
    rintro _ objectFields index target ⟨address, object, lookup, rfl⟩ _ other fit below field _
    obtain ⟨fields, usizeFields, scalarBytes, payload⟩ := constructors address object lookup
    have blockRelation :=
      relation.constructors address object fields usizeFields scalarBytes lookup payload
    have valid := relation.sourceWellFormed.validObjects address object lookup
    unfold CertiLean.Runtime.HeapObject.Valid at valid
    rw [payload] at valid
    obtain ⟨_, _, otherEq, fieldsFit, _, _⟩ := valid
    have otherFits : object.header.other < 256 := by rw [otherEq]; exact fieldsFit
    have headerOther := blockRelation.headerRead.otherRead otherFits
    unfold Memory.dereference at other headerOther
    rw [other] at headerOther
    injection headerOther with headerOther
    injection headerOther with headerOther
    have same := congrArg UInt32.toNat headerOther
    simp only [UInt32.toNat_ofNat', Nat.reducePow] at same
    have fit' : objectFields < 4294967296 := fit
    have indexBelow : index < fields.length := by omega
    obtain ⟨value, lookupField⟩ : ∃ value, fields[index]? = some value :=
      ⟨_, List.getElem?_eq_getElem indexBelow⟩
    have member : value ∈ fields := List.mem_iff_getElem?.mpr ⟨index, lookupField⟩
    obtain ⟨targetValue, related, load⟩ := relation.objectFieldLoad lookup payload lookupField
    rw [load] at field
    injection field with field
    subst field
    cases related with
    | heap child =>
        obtain ⟨childObject, childLookup⟩ :=
          allocated address object fields usizeFields scalarBytes child lookup payload member
        exact ⟨child, childObject, childLookup, rfl⟩
  closedFixed := by
    rintro _ fixed index target ⟨address, object, lookup, rfl⟩ _ tagRead _ _ _ _ _ _
    exact (not_tag_above relation constructors lookup tagRead (by decide) (by decide)).elim
  closedElements := by
    rintro _ size index target ⟨address, object, lookup, rfl⟩ _ tagRead _ _ _ _ _
    exact (not_tag_above relation constructors lookup tagRead (by decide) (by decide)).elim
  closedCells := by
    rintro _ kind words index target ⟨address, object, lookup, rfl⟩ _ cell tagRead _ _ _
    cases kind <;> cases cell <;>
      exact (not_tag_above relation constructors lookup tagRead (by decide) (by decide)).elim

namespace HeapBoundary

variable {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
  {shapes : ShapeContext} {headroom : Nat} {allocation : BlockAllocation}
  {source : CertiLean.Runtime.State} {memory : Memory.State} {encoding : LinkEncoding}

/-- `LinkReady` over the blocks of the source objects at a `HeapBoundary` whose objects are
constructors with allocated heap fields (`AllocationStateRelation.linkReady`). -/
theorem linkReady (boundary : HeapBoundary ids reserved shapes headroom allocation source memory)
    (constructors : ∀ address object, source.heap address = some object →
      ∃ objectFields usizeFields scalarBytes,
        object.payload = .constructor objectFields usizeFields scalarBytes)
    (counted : ∀ address object, source.heap address = some object →
      object.header.references ≠ .uncounted)
    (allocated : FieldsAllocated source)
    (fits : ∀ block : Block, block.toNat < memory.nextBlock.toNat →
      encoding.address block < 2 ^ 48) :
    LinkReady encoding (HeapBlocks allocation source) memory :=
  boundary.relation.linkReady boundary.counts constructors counted allocated fits

/--
`ColdRelease.linked` at a `HeapBoundary`: every `ColdRelease` run on the block of a source object
is a run of the loop with its worklist links from the same memory, with the same frontier, and it
keeps the contents and permissions of every block that is not the block of a source object, such
as a local of the generated frame.
-/
theorem coldRelease_linked
    (boundary : HeapBoundary ids reserved shapes headroom allocation source memory)
    (constructors : ∀ address object, source.heap address = some object →
      ∃ objectFields usizeFields scalarBytes,
        object.payload = .constructor objectFields usizeFields scalarBytes)
    (counted : ∀ address object, source.heap address = some object →
      object.header.references ≠ .uncounted)
    (allocated : FieldsAllocated source)
    (fits : ∀ block : Block, block.toNat < memory.nextBlock.toNat →
      encoding.address block < 2 ^ 48)
    {address : SourceAddress} {object : CertiLean.Runtime.HeapObject}
    {modelFinal : Memory.State} (lookup : source.heap address = some object)
    (run : ColdRelease memory (allocation.embedding address) modelFinal) :
    ∃ final linked, LinkedColdRelease encoding memory (allocation.embedding address) final ∧
      LinkAgree linked modelFinal final ∧ (∀ freedBlock ∈ linked, HeaderFreed final freedBlock) ∧
      final.nextBlock = memory.nextBlock ∧
      ∀ other, ¬ HeapBlocks allocation source other → memory.AgreesAt final other :=
  ColdRelease.linked (boundary.linkReady constructors counted allocated fits)
    ⟨address, object, lookup, rfl⟩ run

end HeapBoundary

end CertiLean.Simulation.Concrete.Heap
