/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

import CertiLean.Tactic.Certify.PersistentRef.Generate
import CertiLean.Tactic.Axioms

/-!
# Returning operations at a persistent reference

Exercise the logical step and the concrete entry rules independently, including
the switch to shared counts on the graph placed in the cell.
-/

namespace CertiLeanTest.PersistentRef

section

open CertiLean.Runtime CertiLean.Source.Model.PersistentRef

/-- A full reference and two one-thread objects, one pointing to the other. -/
private def sample (rc : RefCount) (value : Option Value) : State where
  locals := fun _ => none
  heap
    | 0 => some ⟨⟨rc, 253, 0⟩, .ref value⟩
    | 1 => some ⟨⟨.singleThreaded 1, 0, 1⟩, .constructor [.heap 2] [] []⟩
    | 2 => some ⟨⟨.singleThreaded 1, 0, 1⟩, .constructor [.tagged 4] [] []⟩
    | _ => none
  next := 3

private def initial := sample .uncounted (some (.tagged 1))

/-- Exchange visits both objects, then reading the cell retains just the top object. -/
example : (do
    let (t, old) ← run? 3 0 (.swap (.heap 1)) initial
    let (u, val) ← run? 0 0 .get t
    let holder ← u.heap 0
    let top ← u.heap 1
    let child ← u.heap 2
    pure (old, val, holder.header.references, top.header.references, child.header.references)) =
    some (.tagged 1, .heap 1, .uncounted, .multiThreaded 2, .multiThreaded 1) := rfl

/-- A self-reference aliases the existing receiver and remains uncounted after a read. -/
example : (do
    let (t, _) ← run? 1 0 (.swap (.heap 0)) initial
    let (u, val) ← run? 0 0 .get t
    let holder ← u.heap 0
    pure (val, holder.header.references)) = some (.heap 0, .uncounted) := rfl

/-- The table admits the original parameter list even though the state argument is erased. -/
example : ∃ t, table.Step .swap [.erased, .erased, .heap 0, .heap 1, .erased]
    initial t (.tagged 1) ∧ table.Step .get [.erased, .erased, .heap 0, .erased]
    t (t.replaceObject 1 ⟨⟨.multiThreaded 2, 0, 1⟩, .constructor [.heap 2] [] []⟩)
    (.heap 1) := by
  let t := (run? 3 0 (.swap (.heap 1)) initial).get (by rfl) |>.1
  refine ⟨t, ⟨0, .swap (.heap 1), .erased, .erased, .erased, rfl, rfl, ?_⟩,
    ⟨0, .get, .erased, .erased, .erased, rfl, rfl, ?_⟩⟩
  · exact run?_iff.mp ⟨3, rfl⟩
  · exact run?_iff.mp ⟨0, rfl⟩

-- No partial traversal, unboxed argument, empty slot or counted receiver.
example : run? 2 0 (.swap (.heap 1)) initial = none := rfl
example : run? 3 0 (.swap (.scalar (.uint8 0))) initial = none := rfl
example : run? 1 0 .get (sample .uncounted none) = none := rfl
example : run? 1 0 .get (sample (.multiThreaded 1) (some (.tagged 1))) = none := rfl
example : run? 1 0 .get (sample .stuck (some (.tagged 1))) = none := rfl

end

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open Contract Contract.RefCell

/-- In arbitrary memory allocate the real 16-byte reference, publish it by
writing count zero, read, then store the replacement at its original address. -/
theorem readSwap (m : Memory.State) :
    ∃ a t u : Memory.State,
      Make .ref [.long 3] m (.pointer m.nextBlock .zero) a ∧
      a.store .int32 m.nextBlock 0 (.int 0) = some t ∧
      DecRef.CountAt t m.nextBlock .zero 0 ∧
      Get [.pointer m.nextBlock .zero] t (.long 3) t ∧
      Swap [.pointer m.nextBlock .zero, .long 5] t (.long 3) u ∧
      u.load .int64 m.nextBlock 8 = some (.long 5) := by
  obtain ⟨a, made⟩ := make_exists .ref m (v := .long 3) (by trivial)
  obtain ⟨t, publish⟩ := a.store_exists_of_validAccess _ _ _ (.int 0) made.writable
  have rc : DecRef.CountAt t m.nextBlock .zero 0 := DecRef.CountAt.of_store publish
  have held : Holds t m.nextBlock (.long 3) := by
    refine ⟨⟨0, rc⟩, ((SpecialHeader.iff_of_storeCount publish).mpr made.held).tagRead, ?_⟩
    rw [Memory.State.load_store_other_same_block publish (.inl (by decide))]
    exact made.value
  obtain ⟨u, write⟩ := t.store_exists_of_validAccess .int64 m.nextBlock 8 (.long 5)
    (by rw [Memory.State.validAccess_store publish]; exact made.written)
  refine ⟨a, t, u, made.call, publish, rc,
    ⟨_, rfl, held, .inl ⟨3, rfl, rfl, rfl⟩⟩,
    ⟨_, _, t, rfl, by decide, ⟨0, rc, .inr ⟨by decide, .tagged rfl .done⟩⟩, held, write⟩, ?_⟩
  have canonical : Word (.long 5) := by trivial
  rw [Memory.State.load_store_same write, Memory.decode_encode_of_canonical rfl canonical]

end CertiLeanTest.PersistentRef

#assert_axioms prefix CertiLean.Source.Model.PersistentRef
#assert_axioms prefix CertiLean.Tactic.Certify.PersistentRef
#assert_axioms CertiLeanTest.PersistentRef.readSwap
