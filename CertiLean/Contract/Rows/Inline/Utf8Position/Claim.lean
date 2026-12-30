/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Rows.Inline.Utf8Position.Body

/-!
# Reading a string at a raw position

A shared source step for a represented string and a tagged raw position.
The additional condition is exposed in each claim. Every such step keeps
the source heap and every implementation preserves the caller's blocks.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.Utf8Position

open CertiLean.CompCert.V318 Concrete Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.Source.Claim (stringObjectRep)

def onString (domain : _root_.String → Nat → Prop)
    (out : _root_.String → Nat → CertiLean.Runtime.Value) : Step :=
  fun arguments s t result => ∃ text : _root_.String, ∃ v n,
    arguments = [v, .tagged n] ∧ Represents.Is s text v ∧ n < Source.Model.bound ∧
    domain text n ∧ t = s ∧ result = out text n

/-- A read on any string representation gives a source-to-target step.
The sample is required to be in the domain and to pass the ABI check. -/
theorem onString_refines {code : Code} {domain : _root_.String → Nat → Prop}
    {out : _root_.String → Nat → CertiLean.Runtime.Value} {answer : _root_.String → Nat → Value}
    (sound : code.Sound) (dropped : code.dropped = []) (allowed : domain "a" 0)
    (sample : Sample.Passed code [.heap 3, .tagged 0])
    (run : ∀ {p : CheckedProgram} {rt : Runtime.Interface} {m : Memory.State} {block : Block}
      {text : _root_.String} {n : Nat}, code.In p → m.validBlock block →
      stringObjectRep.holds m text (.pointer block Offset.zero) →
      n < Source.Model.bound → domain text n →
      Reads p rt m code.function (args block n) (answer text n))
    (typed : ∀ (allocation : BlockAllocation) {text n}, n < Source.Model.bound → domain text n →
      allocation.ValueRelation (out text n) (answer text n)) :
    Refines (onString domain out) Objects code := by
  refine refines_of_reads objects_keep (fun ⟨_, _, _, _, _, _, _, same, _⟩ => same) ?_
    sound.foreign (Sample.covers sound.names sound.placed Sample.tied
      ⟨[.heap 3, .tagged 0], _, _,
        ⟨"a", _, 0, rfl, ⟨3, _, rfl, rfl, _, _, _, rfl⟩, by decide, allowed, rfl, rfl⟩, sample⟩)
  rintro p rt ids ghost within _ _ _ s t result
    ⟨text, _, n, rfl, ⟨a, o, rfl, found, _, _, _, payload⟩, fits, ok, rfl, rfl⟩
    reserved w mem vs relation tied related
  rw [dropped] at related
  cases related with | cons head tail =>
  cases tail with | cons arg tail =>
  cases tail
  obtain ⟨_, rfl⟩ := EmbeddedValueRelation.heap_iff.mp head
  obtain ⟨_, rfl⟩ := arg.bound_of_tagged
  exact ⟨_, run within (relation.heapBlockValid found) (String.string_holds tied found payload)
    fits ok, typed w fits ok⟩

end CertiLean.Tactic.Header.Inline.Utf8Position
