/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.CheckedTable.Persistent
public import CertiLean.Tactic.Certify.Directory.Check

/-!
# Constructing the directory reader's runtime root

Allocate a zero-capacity array and store zero at its reference count.
The fresh block precedes the caller's argument graph. All earlier objects
and reserved blocks keep their representation.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.DirectoryRead

open Lean CertiLean CertiLean.EndToEnd
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.Source.Model (arrayObject)
open CertiLean.Source.Model.DirectoryRead

/-- The runtime root after allocation and the zero count store. -/
def installed (s : CertiLean.Runtime.State) : CertiLean.Runtime.State :=
  (s.allocate (arrayObject 0 [])).1.replaceObject s.next ((arrayObject 0 []).withReferences .uncounted)

/-- The empty array has the persistent header and no children. -/
theorem installed_root (s : CertiLean.Runtime.State) : Root (installed s) s.next := by
  simp only [installed, Root, CertiLean.Runtime.State.replaceObject, CertiLean.Runtime.Heap.insert_self]
  rfl

/-- The image of a placed address stays fixed at every later allocation. -/
theorem Placed.later {root : SourceAddress} {slot : Block} {first next : BlockAllocation}
    (placed : Placed root slot first) (extends_ : first.Extends next) :
    Placed root slot next :=
  ⟨Nat.lt_of_lt_of_le placed.1 extends_.sourceBound, placed.2.trans (extends_.toBlock_eq placed.1).symm⟩

/-- Every held heap admits this installation. The first new block is the
slot and no previous block is written. Storage for byte writes is preserved. -/
theorem installOn {need : RouteNeeds} {strings : Prop}
    {codes : Name → Value} {reserved : Block → Prop} {a : BlockAllocation}
    {s : CertiLean.Runtime.State} {m : Memory.State} (h : HeapHeld need codes strings reserved a s m) :
    ∃ after, m.PreservesExistingBlocks after ∧
      HeapHeld need codes strings reserved a.extend (installed s) after ∧
      Placed s.next m.nextBlock a.extend ∧
      (ByteStorage a s m → ByteStorage a.extend (installed s) after) := by
  obtain ⟨fresh, keeps, array⟩ := h.exists_array (capacity := 0) (elements := [])
    (values := []) (by unfold Source.Model.CapacityFits; decide) (by decide) (fun _ => nofun) .nil
  obtain ⟨later, store, _, held, carry⟩ := array.makePersistent (s.allocate_lookup _) rfl
  have placed := placed_of_root (held.relation dispatcherIds) (installed_root s)
  rw [h.nextBlock] at placed store
  refine ⟨later, keeps.store ?_ store, held, placed, fun bytes => ⟨?_, ?_⟩⟩
  · exact Nat.lt_irrefl _
  · exact carry byteSpace_fact
      (byteSpace_fact.allocate bytes.1 h (BlockAllocation.extend_extends _) keeps
        (byteSpace_fact.allocated fun _ _ _ _ => nofun))
  · exact carry byteOwner_fact
      (byteOwner_fact.allocate bytes.2 h (BlockAllocation.extend_extends _) keeps
        (byteOwner_fact.allocated fun _ _ _ _ => nofun))

/-- The full layout gives this installation independently of the program. -/
theorem install {codes : Name → Value} {reserved : Block → Prop} {a : BlockAllocation}
    {s : CertiLean.Runtime.State} {m : Memory.State} (h : HeapHeld .all codes True reserved a s m) :
    ∃ after, m.PreservesExistingBlocks after ∧
      HeapHeld .all codes True reserved a.extend (installed s) after ∧
      Placed s.next m.nextBlock a.extend ∧
      (ByteStorage a s m → ByteStorage a.extend (installed s) after) :=
  installOn h

end CertiLean.CompCert.V318.Concrete.Runtime.DirectoryRead
