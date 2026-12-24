/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Built.ScalarArrays

/-! # Byte writer permissions during heap construction -/

namespace CertiLean.EndToEnd

open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime (HeapObject)

/-- Every byte array has room up to its capacity. Counted arrays additionally
have writable storage and the allocation prefix required for release. -/
def ByteStorage (w : BlockAllocation) (s : CertiLean.Runtime.State) (m : Memory.State) : Prop :=
  PayloadPart (BytePart ByteSpace) false w s m ∧ PayloadPart (BytePart ByteOwner) true w s m

variable {codes : Lean.Name → Value} {s : CertiLean.Runtime.State} {w : BlockAllocation}
  {m : Memory.State} {reserved : Block → Prop} {layout : RouteNeeds} {strings : Prop}

/-- Old blocks keep their permissions. Only a width-one payload needs a new proof. -/
theorem ByteStorage.allocate {later : BlockAllocation} {memory : Memory.State} {obj : HeapObject}
    (before : ByteStorage w s m) (h : HeapHeld layout codes strings reserved w s m)
    (_after : HeapHeld layout codes strings reserved later (s.allocate obj).1 memory)
    (ext : w.Extends later) (keep : m.PreservesExistingBlocks memory)
    (fresh : ∀ n cap xs, obj.payload = .scalarArray 1 n cap xs →
      ByteSpace memory (later.embedding s.next) cap ∧ ByteOwner memory (later.embedding s.next) cap) :
    ByteStorage later (s.allocate obj).1 memory := by
  have rel := h.relation dispatcherIds
  exact ⟨PayloadPart.keepsAllocation byteSpace_reads rel rfl ext keep.frontierMonotone
      (fun _ _ found => keep.agrees _ (rel.heapBlockValid found))
      (fun _ n c xs eq => (fresh n c xs eq).1) before.1,
    PayloadPart.keepsAllocation byteOwner_reads rel rfl ext keep.frontierMonotone
      (fun _ _ found => keep.agrees _ (rel.heapBlockValid found))
      (fun _ n c xs eq => (fresh n c xs eq).2) before.2⟩

end CertiLean.EndToEnd
