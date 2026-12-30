/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Rows.Inline.ByteOrder.Source

/-!
# Reading the two represented arguments

The same proof handles any pair of represented strings or byte arrays.
The witness for the ABI and memory conditions uses the same object
twice, so the diagonal case is covered explicitly.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.ByteOrder

open CertiLean.CompCert.V318 Concrete Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC Simulation
open CertiLean.Tactic.Certify
open CertiLean.Tactic.Certify.ByteArrayCall (PayloadTie)
open ByteHash (Buffer)

theorem Reply.pair_refines {α : Type} [Represents α] (q : Reply) (view : α → ByteArray)
    (k : Buffer) (name : _root_.String) {good : BlockAllocation → CertiLean.Runtime.State →
      Memory.State → Prop} (keep : KeepsPreserveTarget good)
    (held : good Sample.allocation Sample.state Sample.memory)
    {x : α} {a : CertiLean.Runtime.Value} (sample : Represents.Is Sample.state x a)
    (passesSample : Sample.Passed (whole k q name) [a, a])
    (placed : (whole k q name).placed = true)
    (read : ∀ {ids : ProjectionHeaderClight.Identifiers} {reserved w s m}
        {x : α} {v : CertiLean.Runtime.Value} {arg : Value},
      AllocationStateRelation ids reserved w s m → good w s m →
        Represents.Is s x v → w.ValueRelation v arg →
        ∃ b, arg = .pointer b Offset.zero ∧ Whole k m b (view x).data.toList) :
    Refines (q.pair view) (fun _ _ => good) (whole k q name) := by
  have sound : (whole k q name).Sound :=
    ⟨by simp [Code.definitions, whole], placed, by simp [whole]⟩
  refine refines_of_reads keep (fun ⟨_, _, _, _, _, _, _, same, _⟩ => same) ?_ sound.foreign
    (Sample.covers sound.names sound.placed held
      ⟨[a, a], _, _, ⟨x, x, a, a, rfl, sample, sample, rfl, rfl⟩, passesSample⟩)
  rintro p rt ids ghost within _ _ _ s t result ⟨x, y, _, _, rfl, hx, hy, rfl, rfl⟩
    reserved w mem vs relation tied related
  cases related with | cons first tail =>
  cases tail with | cons second tail =>
  cases tail
  obtain ⟨_, rfl, left⟩ := read relation tied hx first
  obtain ⟨_, rfl, right⟩ := read relation tied hy second
  rw [← ByteArray.compare_data_data, Array.compare_eq_compare_toList]
  exact ⟨_, left.reads right within, q.typed _ w⟩

theorem Reply.arrays (q : Reply) (name : _root_.String) :
    Refines (q.pair (id : ByteArray → ByteArray)) (Scalars .byte) (whole .bytes q name) := by
  refine q.pair_refines _ .bytes name (good := PayloadTie (ScalarArrayCall.Held .byte))
    (PayloadTie.keepsPreserveTarget (ScalarArrayCall.held_agrees .byte)) (Sample.held .byte)
    (x := ⟨#[0]⟩) (a := .heap 1) ⟨1, _, rfl, rfl, 1, [0], rfl, rfl⟩
    (show Sample.Passed (whole .bytes .order "") [.heap 1, .heap 1] from by passes)
    (show (whole .bytes .order "").placed = true from by decide +kernel) ?_
  rintro ids reserved w s m x _ _ relation tied
    ⟨a, o, rfl, found, c, bytes, payload, same⟩ related
  obtain ⟨_, rfl⟩ := EmbeddedValueRelation.heap_iff.mp related
  change bytes.map id = x.data.toList at same
  rw [List.map_id] at same
  subst bytes
  exact ⟨_, rfl, .array (.of_rep (relation.heapBlockValid found) (tied a o found x.size c _ payload))⟩

theorem Reply.strings (q : Reply) (name : _root_.String) :
    Refines (q.pair String.toByteArray) Objects (whole .text q name) := by
  refine q.pair_refines _ .text name objects_keep Sample.tied (x := "a") (a := .heap 3)
    ⟨3, _, rfl, rfl, _, _, _, rfl⟩ (show Sample.Passed (whole .text .order "") [.heap 3, .heap 3] from by passes)
    (show (whole .text .order "").placed = true from by decide +kernel) ?_
  rintro ids reserved w s m x _ _ relation tied ⟨a, o, rfl, found, _, _, _, payload⟩ related
  obtain ⟨_, rfl⟩ := EmbeddedValueRelation.heap_iff.mp related
  exact ⟨_, rfl, .string (relation.heapBlockValid found) (String.string_holds tied found payload)⟩

end CertiLean.Tactic.Header.Inline.ByteOrder
