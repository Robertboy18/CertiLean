/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Concrete.Ctor

/-!
# Reads of a single-threaded constructor block

`EmbeddedConstructorHeapRelation.singleThreadedReads`: for every heap relation, every source
constructor object at an address with reference count `.singleThreaded 1` and every list of object,
`usize` and scalar fields, the block the address maps to is valid, its `int` at byte 0 (`m_rc`)
reads `1`, its 32-bit word at byte 4 is the packed header of the object's tag, `other` field and
block size, its packed header tag reads the object's tag, and each tagged object field `n` reads
`lean_box(n)`. This holds for all programs: it is a fact of the heap relation alone.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

namespace EmbeddedConstructorHeapRelation

/--
**The reads of a single-threaded constructor block.** For every heap relation `relation` and every
source object `object` at `address` with payload `.constructor objectFields usizeFields
scalarBytes` and reference count `.singleThreaded 1`, the block `embedding address` is valid, its
`int` at byte 0 reads `1`, its word at byte 4 is
`packedConstructorHeader object.header.tag object.header.other (constructorBlockBytes ...)`, its
packed header tag reads `object.header.tag`, and every object field `index` that holds
`.tagged payload` reads `lean_box(payload)` (`taggedWord payload`).
-/
theorem singleThreadedReads
    {sourceNext : SourceAddress}
    {targetNext : Block}
    {ids : ProjectionHeaderClight.Identifiers}
    {embedding : BlockEmbedding sourceNext targetNext}
    {sourceHeap : CertiLean.Runtime.Heap}
    {memory : Memory.State}
    (relation : EmbeddedConstructorHeapRelation ids embedding sourceHeap memory)
    {address : SourceAddress}
    {object : CertiLean.Runtime.HeapObject}
    {objectFields : List SourceValue}
    {usizeFields : List UInt64}
    {scalarBytes : List UInt8}
    (found : sourceHeap address = some object)
    (payload : object.payload = .constructor objectFields usizeFields scalarBytes)
    (single : object.header.references = .singleThreaded 1) :
    memory.validBlock (embedding address) ∧
      memory.load .int32 (embedding address) 0 = some (.int 1) ∧
      memory.load .int32 (embedding address) 4 =
        some
          (.int
            (packedConstructorHeader object.header.tag object.header.other
              (constructorBlockBytes objectFields.length usizeFields.length
                scalarBytes.length))) ∧
      Memory.dereference ProjectionHeaderClight.signedIntType memory (embedding address)
        Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8)
        (.int (UInt32.ofNat object.header.tag)) ∧
      ∀ index fieldPayload, objectFields[index]? = some (.tagged fieldPayload) →
        Memory.dereference ids.objectPointerType memory (embedding address)
          (Layout.constructorObjectFieldOffset index) .full (.long (taggedWord fieldPayload)) := by
  have constructor := relation address object objectFields usizeFields scalarBytes found payload
  obtain ⟨rc, rcRead, encodes⟩ := constructor.headerRead.rcRead
  rw [single] at encodes
  have rc_eq : rc = 1 := Int32.toInt_inj.mp (by simpa using encodes.2)
  subst rc_eq
  have one_eq : (1 : Int32).toUInt32 = 1 := by decide
  rw [one_eq] at rcRead
  refine ⟨constructor.layout.validBlock, rcRead, constructor.headerRead.headerWordRead,
    constructor.layout.tagRead, fun index fieldPayload field => ?_⟩
  obtain ⟨fieldValue, fieldRelated, fieldRead⟩ :=
    constructor.layout.objectFieldRead index (.tagged fieldPayload) field
  cases fieldRelated
  exact fieldRead

end EmbeddedConstructorHeapRelation

end CertiLean.CompCert.V318.Concrete.Runtime
