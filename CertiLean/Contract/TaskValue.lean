/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.TaskPart
public import CertiLean.Contract.WaitCall
public import CertiLean.Contract.StepsTo
import CertiLean.Contract.Rows.Nat.AbsRoute
import CertiLean.Runtime.RefCount.KeptFields

/-!
# Returning a finished task's value

The caller first increments the value. If this is the last reference to
the task, dropping the task releases that same value before freeing the task.
The value cannot be freed by this drop. Both changes also run in the presence
of the fresh stack blocks of a C wrapper.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract.WaitCall

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Model (PromiseOp WaitOp)
open CertiLean.Runtime (HeapObject Increment SynchronousRelease RefCount)

variable {scalars : Bool} {codes : Lean.Name → Value}
  {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
  {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
  {w : BlockAllocation} {m : Memory.State} {s u t : CertiLean.Runtime.State}
  {a : SourceAddress} {b : Block} {value : SourceValue} {word : Value}

/-- Reading the finished task is stable under allocation of the caller's stack frame. -/
theorem Finished.beside {later : Memory.State} (full : Finished m b word)
    (valid : m.validBlock b) (kept : m.PreservesExistingBlocks later) : Finished later b word :=
  let same := kept.agrees b valid
  ⟨(SpecialHeader.iff_of_agreesAt same).mpr full.header, (same.load _ _).symm.trans full.value,
    full.there⟩

/-- A non-final drop touches only the reference count. This applies to persistent
and saturated objects too, where the count may stay unchanged. -/
private theorem keptDrop (keeps : KeepsDecrement good)
    (relation : AllocationStateRelation ids reserved w s m)
    (tied : WithCounts 0 good w s m)
    (step : CertiLean.Runtime.DecrementNonfinal (.heap a) true false none s t) :
    ∃ out, RunsBeside (DecrementWord · (.pointer (w.embedding a) Offset.zero) ·) m out ∧
      StepsTo (WithCounts 0 good) ids reserved w m w t out := by
  obtain ⟨out, steps, dropped⟩ := StepsTo.exists_drop keeps relation tied step
  exact ⟨out, dropped.mono (fun _ drop => .inr ⟨_, rfl, drop.release⟩), steps⟩

/-- Incrementing a live count once cannot leave a final reference. On overflow
the count becomes stuck and cannot be final either. -/
private theorem notFinal {rc : RefCount} (live : rc.Live) : ¬ (rc.increment 1).Final := by
  cases rc with
  | uncounted | stuck => nofun
  | singleThreaded n | multiThreaded n =>
    cases n with
    | zero => exact (Nat.lt_irrefl _ live).elim
    | succ n => simp only [RefCount.increment]; split <;> intro final <;> cases final

/-- Releasing a value immediately after taking a reference to it cannot start
a cascade, irrespective of what the value itself contains. -/
theorem dropRetained (keeps : KeepsDecrement good)
    (initial : CountsReady 0 w s m) {raised : Memory.State}
    (relation : AllocationStateRelation ids reserved w u raised)
    (tied : WithCounts 0 good w u raised) (related : w.ValueRelation value word)
    (inc : Increment value 1 true false s u) (release : SynchronousRelease [value] u [] t) :
    ∃ out, RunsBeside (DecrementWord · word ·) raised out ∧
      StepsTo (WithCounts 0 good) ids reserved w raised w t out := by
  cases inc with
  | taggedChecked k =>
    obtain rfl := related.representation.eq_long_of_tagged
    cases release with
    | tail first rest =>
      cases first
      cases rest with
      | refl =>
        exact ⟨raised, .refl (fun _ _ => .inl ⟨_, rfl, taggedWord_mod_two k, rfl⟩),
          .refl relation tied⟩
      | tail next _ => cases next
  | @heap object address _ _ _ found =>
    obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp related
    obtain ⟨⟨_, -, encodes⟩, -⟩ := initial _ _ found
    have now := CertiLean.Runtime.Heap.insert_self s.heap address
      (object.withReferences (object.header.references.increment 1))
    exact keptDrop keeps relation tied
      (SynchronousRelease.decrementNonfinal_of_not_final now (notFinal encodes.live)
        release true none)


/-- The result word and the cleared task-manager slot of an evaluated task.
No premise about the scheduling of a pending task occurs here. -/
theorem finished (blocks : TasksHeld w s m) {o : HeapObject}
    (object : value.IsObject) (held : PromiseOp.TaskAt s a o (.finished value)) :
    ∃ word, w.ValueRelation value word ∧ Finished m (w.embedding a) word ∧
      m.load .int64 (w.embedding a) 16 = some (.long 0) := by
  have block := blocks.taskBlock held.found held.counted
  rw [held.payload] at block
  obtain ⟨header, ⟨word, related, load⟩, cleared⟩ := block
  exact ⟨word, related, ⟨header, load, related.representation.ne_null object⟩, cleared⟩

/-- Taking a reference to a result preserves the payload of its enclosing
object even when both addresses coincide. -/
theorem heldAfterIncrement {o : HeapObject} (found : s.heap a = some o)
    (inc : Increment value 1 true false s u) :
    ∃ obj, u.heap a = some obj ∧ obj.payload = o.payload := by
  cases inc with
  | taggedChecked => exact ⟨o, found, rfl⟩
  | @heap obj b _ _ _ there =>
    by_cases h : a = b
    · subst b
      cases Option.some.inj (found.symm.trans there)
      exact ⟨_, CertiLean.Runtime.Heap.insert_self _ _ _, rfl⟩
    · exact ⟨o, by simpa [CertiLean.Runtime.State.replaceObject, CertiLean.Runtime.Heap.insert, h]
        using found, rfl⟩

/-- The ordinary deletion worklist cannot free a task. Its last reference is
handled by the task manager instead. An increment changes no payload. -/
private theorem notLast {o : HeapObject} (held : PromiseOp.TaskAt s a o (.finished value))
    (inc : Increment value 1 true false s u) (release : SynchronousRelease [.heap a] u [] t) :
    CertiLean.Runtime.DecrementNonfinal (.heap a) true false none u t := by
  obtain ⟨obj, found, payload⟩ := heldAfterIncrement held.found inc
  refine SynchronousRelease.decrementNonfinal_of_not_final found ?_ release true none
  intro final
  cases release with
  | tail first _ =>
    cases first with
    | uncounted here count =>
      cases Option.some.inj (found.symm.trans here)
      rw [count] at final
      cases final
    | nonfinal here step =>
      cases Option.some.inj (found.symm.trans here)
      generalize obj.header.references = count at final step
      cases final <;> cases step
    | final here _ children =>
      cases Option.some.inj (found.symm.trans here)
      rw [payload, held.payload] at children
      cases children

/-- Drop the task's last reference. The caller already holds a new reference
to the value, so this frees only the task block. -/
private theorem last {raised : Memory.State}
    (keeps : KeepsRouteStep scalars ids codes good)
    (tasks : ∀ {w s m}, good w s m → TasksHeld w s m)
    (initial : CountsReady 0 w s m)
    (relation : AllocationStateRelation ids reserved w u raised)
    (tied : WithCounts 0 good w u raised)
    (object : value.IsObject) (related : w.ValueRelation value word)
    (inc : Increment value 1 true false s u) (step : WaitOp.LastTask a value u t) :
    ∃ out, RunsBeside (LastTask (w.embedding a) word) raised out ∧
      StepsTo (WithCounts 0 good) ids reserved w raised w t out := by
  obtain ⟨o, _, held, final, drop, found, rfl⟩ := step
  obtain ⟨_, value', full, cleared⟩ := finished (tasks tied.2) object held
  obtain rfl := value'.representation.target_unique related.representation
  obtain ⟨⟨rc, count, encodes⟩, -⟩ := tied.1 a o held.found
  have one : rc.toInt = 1 ∨ rc.toInt = -1 := by
    generalize o.header.references = references at final encodes
    cases final with
    | singleThreaded => exact .inl encodes.2
    | multiThreaded => exact .inr encodes.2.2
  obtain ⟨_, released, steps⟩ := dropRetained keeps.decrement initial relation tied related inc drop
  have there := (tasks steps.tied.2).taskBlock found held.counted
  rw [held.payload] at there
  obtain ⟨out, -, freed, -⟩ := there.1.mallocFree
  obtain ⟨erased, free⟩ := StepsTo.of_erase keeps.release steps.relation steps.tied found freed
  refine ⟨out, (released.trans free).mono ?_, steps.trans erased⟩
  rintro inner stop kept ⟨between, ran, freed⟩
  have valid := relation.heapBlockValid held.found
  exact ⟨rc, between, count.of_preservesExistingBlocks valid kept, one, full.beside valid kept,
    ((kept.agrees _ valid).load _ _).symm.trans cleared, ran, freed⟩

/-- The two reference-count effects of taking a task's result, in C order.
The ordinary drop and the final release run in any memory that preserves the
existing blocks. The final state satisfies the same invariant as the input. -/
theorem takeValue (keeps : KeepsRouteStep scalars ids codes good)
    (tasks : ∀ {w s m}, good w s m → TasksHeld w s m)
    (relation : AllocationStateRelation ids reserved w s m)
    (tied : WithCounts 0 good w s m) {o : HeapObject}
    (held : PromiseOp.TaskAt s a o (.finished value)) (step : WaitOp.Leaves a value s t) :
    ∃ word raised out, w.ValueRelation value word ∧ Finished m (w.embedding a) word ∧
      RunsBeside (IncrementWord · word ·) m raised ∧
      RunsBeside (fun before after =>
        DecrementWord before (.pointer (w.embedding a) Offset.zero) after ∨
          LastTask (w.embedding a) word before after) raised out ∧
      StepsTo (WithCounts 0 good) ids reserved w m w t out := by
  obtain ⟨object, _, inc, drop⟩ := step
  obtain ⟨word, related, full, -⟩ := finished (tasks tied.2) object held
  obtain ⟨raised, taken, retained⟩ := StepsTo.exists_increment keeps.increment relation tied related inc
  rcases drop with ordinary | final
  · obtain ⟨out, dropped, steps⟩ :=
      keptDrop keeps.decrement taken.relation taken.tied (notLast held inc ordinary)
    exact ⟨word, raised, out, related, full, retained,
      dropped.mono (fun _ h => .inl h), taken.trans steps⟩
  · obtain ⟨out, dropped, steps⟩ :=
      last keeps tasks tied.1 taken.relation taken.tied object related inc final
    exact ⟨word, raised, out, related, full, retained,
      dropped.mono (fun _ h => .inr h), taken.trans steps⟩

end CertiLean.CompCert.V318.Concrete.Runtime.Contract.WaitCall
