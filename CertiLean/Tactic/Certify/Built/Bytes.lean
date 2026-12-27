/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Tactic.Certify.Built.ScalarArrays

/-!
# The storage of scalar arrays during heap construction

The relations of a held heap say what a scalar array contains. A write or a read of the header also
needs the storage of its allocation (`ScalarBlock`). `ScalarFact held` says that this storage gives
the fact `held` about a payload at its block, and that no other step of a construction changes it.
Such facts are carried through every graph (`HeapGraph.realize`):

* `scalarBlocks_fact`: the storage itself, at every width of an element;
* `byteSpace_fact`, `byteOwner_fact`: what the writes of bytes ask for (`ByteStorage`).
-/

@[expose] public section

namespace CertiLean.EndToEnd

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime (HeapObject Payload)

/-- Every byte array has room up to its capacity. Counted arrays additionally
have writable storage and the allocation prefix required for release. -/
def ByteStorage (w : BlockAllocation) (s : CertiLean.Runtime.State) (m : Memory.State) : Prop :=
  PayloadPart (BytePart ByteSpace) false w s m ∧ PayloadPart (BytePart ByteOwner) true w s m

/-- A scalar array has the block of its allocation, with its width and its capacity. Nothing is
asked of another payload. -/
def ScalarBlocks (payload : Payload) (m : Memory.State) (b : Block) : Prop :=
  ∀ width n cap xs, payload = .scalarArray width n cap xs → ScalarBlock width m b cap

/-- A fact about the payloads of objects at their blocks that depends on the block alone, apart from
its count, and that the allocation of a scalar array gives. It holds of every other payload. -/
structure ScalarFact (held : Payload → Memory.State → Block → Prop) : Prop where
  reads : PayloadReads held
  allocated : ∀ {payload m b}, ScalarBlocks payload m b → held payload m b

/-- The storage of the scalar arrays is such a fact. -/
theorem scalarBlocks_fact : ScalarFact ScalarBlocks where
  reads :=
    { agrees := fun _ _ _ _ held same _ _ _ _ eq =>
        let ⟨⟨bytes, header⟩, capacity, fits, allocation, free⟩ := held _ _ _ _ eq
        ⟨⟨bytes, (same.load _ _).symm.trans header⟩, (same.load _ _).symm.trans capacity, fits,
          (same.load _ _).symm.trans allocation, (same.rangePermission ..).symm.trans free⟩
      count := fun _ _ _ _ _ held store _ _ _ _ eq =>
        let ⟨⟨bytes, header⟩, capacity, fits, allocation, free⟩ := held _ _ _ _ eq
        ⟨⟨bytes, (Memory.State.load_store_other_same_block store (by decide)).trans header⟩,
          (Memory.State.load_store_other_same_block store (by decide)).trans capacity, fits,
          (Memory.State.load_store_other_same_block store (by decide)).trans allocation,
          (Memory.State.rangePermission_store store ..).trans free⟩
      constructors := fun _ _ _ _ _ => nofun
      closures := fun _ _ _ _ _ => nofun }
  allocated := id

/-- The room of a byte array is such a fact. -/
theorem byteSpace_fact : ScalarFact (BytePart ByteSpace) :=
  ⟨byteSpace_reads, fun blocks _ _ _ eq => (blocks _ _ _ _ eq).bytes.1⟩

/-- The storage that a write or a release of a byte array needs is such a fact. -/
theorem byteOwner_fact : ScalarFact (BytePart ByteOwner) :=
  ⟨byteOwner_reads, fun blocks _ _ _ eq => (blocks _ _ _ _ eq).bytes.2⟩

variable {codes : Lean.Name → Value} {s : CertiLean.Runtime.State} {w : BlockAllocation}
  {m : Memory.State} {reserved : Block → Prop} {layout : RouteNeeds} {strings : Prop}
  {held : Payload → Memory.State → Block → Prop} {counted : Bool}

/-- A new object keeps such a fact when the fact holds of the object at its block: old blocks keep
their contents and permissions. The storage of its allocation gives the fact of a scalar array, and
every other object has it (`ScalarFact.allocated`). -/
theorem ScalarFact.allocate (fact : ScalarFact held) {later : BlockAllocation}
    {memory : Memory.State} {obj : HeapObject} (before : PayloadPart held counted w s m)
    (h : HeapHeld layout codes strings reserved w s m) (ext : w.Extends later)
    (keep : m.PreservesExistingBlocks memory)
    (fresh : held obj.payload memory (later.embedding s.next)) :
    PayloadPart held counted later (s.allocate obj).1 memory :=
  have rel := h.relation dispatcherIds
  PayloadPart.keepsAllocation fact.reads rel rfl ext keep.frontierMonotone
    (fun _ _ found => keep.agrees _ (rel.heapBlockValid found))
    (fun _ => fresh) before

end CertiLean.EndToEnd
