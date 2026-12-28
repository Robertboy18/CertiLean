/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.PersistentRef.Slots
public import CertiLean.Tactic.Certify.Built.Graph

/-! # Persistent reference slots through caller graphs

Every ordinary reference allocated by a caller graph starts counted.
Opaque objects can start persistent but cannot be references. A filled
persistent cell in the final graph therefore came from the initial heap,
and its memory block and write permission have been preserved.
-/

@[expose] public section

namespace CertiLean.Tactic.Certify.PersistentRef

open Lean CertiLean.EndToEnd
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime

variable {start s t : CertiLean.Runtime.State} {o : CertiLean.Runtime.HeapObject}
  {codes : Name → Value} {w later : BlockAllocation} {m out : Memory.State}
  {need : RouteNeeds} {strings : Prop} {reserved : Block → Prop}

/-- A full persistent reference in the later state was already present. -/
def Earlier (start s : CertiLean.Runtime.State) : Prop :=
  ∀ ⦃a o⦄, s.heap a = some o → o.header.references = .uncounted →
    ∀ ⦃v⦄, o.payload = .ref (some v) → start.heap a = some o

/-- A counted object or an opaque payload cannot add a persistent reference. -/
private theorem Earlier.insert {a : SourceAddress} (before : Earlier start s)
    (fresh : o.header.references = .uncounted → ∀ v, o.payload ≠ .ref (some v)) :
    Earlier start (s.replaceObject a o) := by
  intro b x found persistent v filled
  by_cases same : b = a
  · subst b
    have eq := Option.some.inj ((CertiLean.Runtime.Heap.insert_self ..).symm.trans found)
    subst x
    exact False.elim (fresh persistent v filled)
  · exact before ((CertiLean.Runtime.Heap.insert_other _ _ _ _ same).symm.trans found)
      persistent filled

/-- Allocation only inserts at the new address. -/
private theorem Earlier.allocate (before : Earlier start s)
    (fresh : o.header.references = .uncounted → ∀ v, o.payload ≠ .ref (some v)) :
    Earlier start (s.allocate o).1 :=
  before.insert (a := s.next) fresh

/-- Ordinary graph operations can allocate or share counted cells. -/
private theorem ordinary (graph : HeapGraph codes start s) : Earlier start s := by
  induction graph with
  | empty => exact fun _ _ found _ _ _ => found
  | array _ _ _ _ ih => exact ih.allocate (fun h => nomatch h)
  | ctor _ _ _ _ _ _ ih => exact ih.allocate (fun h => nomatch h)
  | closure _ _ _ _ _ ih => exact ih.allocate (fun h => nomatch h)
  | string _ _ _ ih => exact ih.allocate (fun h => nomatch h)
  | number _ _ ih => exact ih.allocate (fun h => nomatch h)
  | scalarArray _ _ _ _ _ ih => exact ih.allocate (fun h => nomatch h)
  | cell _ _ _ single _ _ ih =>
    exact ih.allocate (fun h => nomatch single.symm.trans h)
  | share _ _ _ _ _ ih => exact ih.insert (fun h => nomatch h)

/-- The opaque extensions add no references. -/
theorem earlier (graph : HeapGraph.Extended codes start s) : Earlier start s := by
  induction graph with
  | empty => exact fun _ _ found _ _ _ => found
  | ordinary _ more ih =>
    intro _ _ found persistent _ filled
    exact ih (ordinary more found persistent filled) persistent filled
  | finished _ _ _ ih => exact ih.allocate (fun _ _ h => nomatch h)
  | pending _ _ _ _ _ _ _ _ ih => exact ih.allocate (fun _ _ h => nomatch h)
  | promise _ _ _ ih => exact ih.allocate (fun _ _ h => nomatch h)
  | external _ _ _ _ ih => exact ih.allocate (fun _ _ h => nomatch h)

/-- Transfer the represented slots to the final graph, preserving
both the concrete container and permission to update the payload. -/
theorem Slots.extend (slots : Slots w start m)
    (base : HeapHeld need codes strings reserved w start m)
    (ext : w.Extends later) (kept : PreservesPersistent w start m s out)
    (old : Earlier start s) : Slots later s out := by
  intro a o found persistent v filled
  have was := old found persistent filled
  have same := kept.stable was persistent
  rw [ext.toBlock_eq ((base.relation dispatcherIds).heapAddressBelow was)]
  exact represented.transport ext same (slots _ _ was) persistent v filled

end CertiLean.Tactic.Certify.PersistentRef
