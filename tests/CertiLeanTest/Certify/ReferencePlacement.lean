/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

import CertiLean.Tactic.Certify.PersistentRef.Certify
import CertiLean.Tactic.Certify.Publication.LocalReader
import CertiLean.Tactic.Axioms

open Lean CertiLean.EndToEnd CertiLean.Tactic.Certify.PersistentRef
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Source.Model (CellKind)

namespace CertiLeanTest.Certify.ReferencePlacement

private def object := CellKind.ref.object (.tagged 7)

/-- A counted cell can already be present when placement starts. -/
example : noSlots (CertiLean.Runtime.State.empty.allocate object).1 = true := rfl

/-- The same cell with a zero count cannot be assumed to have a writable payload. -/
example : noSlots (CertiLean.Runtime.State.empty.allocate
    (object.withReferences .uncounted)).1 = false := rfl

/-- A fresh persistent cell is placed with a writable slot even if its
child is an alias to a previously allocated heap object. -/
theorem fresh {w : BlockAllocation} {s : CertiLean.Runtime.State} {m : Memory.State}
    {codes : Name → Value} {reserved : Block → Prop} {v : SourceValue}
    (held : HeapHeld .all codes True reserved w s m) (safe : noSlots s = true)
    (child : GraphValue s v) :
    let o := CellKind.ref.object v
    let state := (s.allocate o).1.replaceObject s.next (o.withReferences .uncounted)
    ∃ later memory, w.Extends later ∧ Memory.State.PreservesReservedBlocks reserved m memory ∧
      HeapHeld .all codes True reserved later state memory ∧ Slot s.next later state memory := by
  have start : LiveRoot.Graph codes s s := .empty
  have graph := (start.uncountedRef child).1
  obtain ⟨_, _, ext, _, kept, ready, slots⟩ :=
    (placement (need := .all) rfl rfl).realize safe held graph
  have objectValue : v.IsObject := by cases child <;> trivial
  exact ⟨_, _, ext, kept, ready, Slots.slot slots
    (o := (CellKind.ref.object v).withReferences .uncounted)
    ⟨CertiLean.Runtime.Heap.insert_self .., rfl, rfl, objectValue⟩⟩

#assert_axioms fresh LiveRoot.Origin.runWith LiveRoot.Origin.checkedWith
#assert_axioms IOPublication.Supplier.Checked.defined IOPublication.Supplier.Checked.definedAfter

end CertiLeanTest.Certify.ReferencePlacement
