/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.PersistentRef.Slot

/-!
# Persistent operations use the existing reference contract

Sharing writes counts only on one-thread objects. In particular the representation
of the persistent receiver survives even if the incoming value reaches it. A get
may visit the receiver itself while retaining its contents. In that case even a
store to the count word leaves the slot untouched.
-/

@[expose] public section

open Lean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Source.Model.PersistentRef

namespace CertiLean.Tactic.Certify.PersistentRef

open CertiLean.EmitC CertiLean.EmitC.Simulation
open Contract.RefCell

variable {a : SourceAddress} {v old : SourceValue} {o : CertiLean.Runtime.HeapObject}
  {w : BlockAllocation} {s t : CertiLean.Runtime.State} {m out : Memory.State}

/-- Marking any graph leaves a block with zero reference count alone. -/
theorem mark_agrees {p : Block} {words : List Value} (zero : DecRef.CountAt m p .zero 0)
    (run : Contract.MarkRun words m out) : m.AgreesAt out p := by
  induction run with
  | done => exact .refl _ _
  | tagged _ _ ih | skip _ _ _ ih => exact ih zero
  | @mark b rc _ _ _ _ _ count positive stored _ _ ih =>
    have different : p ≠ b := by
      intro eq
      subst b
      cases zero.unique count
      exact absurd positive (by unfold Contract.OneThread; decide)
    exact (Memory.State.store_agreesAt_of_ne different stored).trans
      (ih (zero.of_store_ne different stored))

/-- Retention leaves the logical cell and its concrete value intact, even for a self-reference. -/
theorem Slot.retained {word : Value} (slot : Slot a w s m) (cell : Cell s a o old)
    (inc : CertiLean.Runtime.Increment old 1 true false s t)
    (run : Contract.IncrementWord m word out) : Slot a w t out := by
  have later := cell.retain inc
  have same := later.found.trans cell.found.symm
  rcases run with ⟨_, _, _, rfl⟩ | ⟨b, _, _, _, stored | ⟨_, rfl⟩⟩
  · exact slot.agrees (.refl _) rfl same (.refl _ _)
  · by_cases eq : w.embedding a = b
    · subst b
      obtain ⟨held, access⟩ := slot.atCell cell
      exact ⟨o, old, later, store_count held access stored⟩
    · exact slot.agrees (.refl _) rfl same (Memory.State.store_agreesAt_of_ne eq stored)
  · exact slot.agrees (.refl _) rfl same (.refl _ _)

/-- A counted memory tie and a represented persistent receiver. -/
def AtSlot (a : SourceAddress)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) :=
  WithCounts 0 fun w s m => good w s m ∧ Slot a w s m

variable {ids : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}
  {reserved : Block → Prop}
  {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
  {fresh : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop}

/-- Add the slot to a step that preserves the original counted tie. -/
theorem withSlot (steps : StepsTo (WithCounts 0 good) ids reserved w m w t out)
    (slot : Slot a w t out) : StepsTo (AtSlot a good) ids reserved w m w t out :=
  ⟨steps.extension, steps.frame, steps.relation, steps.tied.1, steps.tied.2, slot⟩

/-- The existing `lean_st_ref_get` rule implements each returning persistent read. -/
theorem get (inc : KeepsIncrementZero good)
    (cell : Cell s a o old) (retain : CertiLean.Runtime.Increment old 1 true false s t) :
    RuleRefines (AtSlot a good) ids ((entry .get).rule ghost) [.heap a] s t old := by
  intro _ allocation memory words relation tied _ related
  rcases related with _ | ⟨ptr, _ | _⟩
  obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp ptr
  obtain ⟨counts, held, slot⟩ := tied
  obtain ⟨container, -⟩ := slot.atCell cell
  obtain ⟨word, value, load⟩ := container.2
  obtain ⟨out, steps, incremented⟩ := StepsTo.exists_increment inc relation ⟨counts, held⟩ value retain
  exact ⟨word, _, out, ⟨_, rfl, ⟨⟨0, count_zero counts cell⟩, container.1.tagRead, load⟩,
    incremented.runs⟩, withSlot steps (slot.retained cell retain incremented.runs), value⟩

/-- A persistent exchange marks the incoming graph before storing the new pointer
and returns the old pointer without increasing its count. -/
theorem swap (replace : KeepsReplacement fresh good) (write : RefCall.Writable fresh good)
    (shares : SharesObjects (WithCounts 0 good)) (cell : Cell s a o old)
    (object : v.IsObject) (share : CertiLean.Runtime.Shares v s t) :
    RuleRefines (AtSlot a good) ids ((entry .swap).rule ghost) [.heap a, v] s
      (t.replaceObject a {o with payload := .ref (some v)}) old := by
  intro _ allocation memory words relation tied _ related
  rcases related with _ | ⟨ptr, _ | ⟨value, _ | _⟩⟩
  obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp ptr
  obtain ⟨counts, held, slot⟩ := tied
  have zero := count_zero counts cell
  obtain ⟨mid, marked, first⟩ := shares relation ⟨counts, held⟩ (.cons value .nil) share
  have after := cell.mark share
  have kept := slot.agrees (.refl _) rfl (after.found.trans cell.found.symm) (mark_agrees zero marked)
  obtain ⟨container, access⟩ := kept.atCell after
  obtain ⟨word, out, was, call, contents, writable, steps⟩ :=
    RefCall.exists_write_at (new := some v) replace write after.found container access after.payload
      (fun _ same => Option.some.inj same ▸ object) first.relation first.tied value
  exact ⟨word, _, out, ⟨_, _, mid, rfl, RefCall.ne_null cell.object was,
      ⟨0, zero, .inr ⟨by decide, marked⟩⟩, call⟩,
    withSlot (first.trans steps) ⟨_, v,
      ⟨CertiLean.Runtime.Heap.insert_self .., cell.persistent, rfl, object⟩, contents, writable⟩,
    was⟩

/-- The concrete rule at the original runtime entry refines either returning action.
The proof requires no counted-reference step from the receiver. -/
theorem refines {action : Action} (inc : KeepsIncrementZero good)
    (replace : KeepsReplacement fresh good) (write : RefCall.Writable fresh good)
    (shares : SharesObjects (WithCounts 0 good)) (step : Step a action s t old) :
    RuleRefines (AtSlot a good) ids ((entry action.op).rule ghost) (action.args a) s t old := by
  cases step with
  | get cell retain => exact get inc cell retain
  | swap cell object share => exact swap replace write shares cell object share

end CertiLean.Tactic.Certify.PersistentRef
