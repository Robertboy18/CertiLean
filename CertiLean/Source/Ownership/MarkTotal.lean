/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Runtime.Literal
public import CertiLean.Source.Ownership.Invariant

/-! # Termination of the persistence walk

A finite heap can have cycles and several fields can point to the same
object. The first visit clears the reference count before pushing children.
A later visit only pops the address. This gives a lexicographic measure on
the remaining counted addresses and the worklist length.
-/

@[expose] public section

namespace CertiLean.Runtime
open CertiLean.Source.Ownership.Invariant

/-- Counted payloads must have a traversal rule and all their outgoing
references must be live. Already persistent objects need no traversal. -/
def State.MarkClosed (s : State) : Prop :=
  ∀ a o, s.heap a = some o → o.header.references ≠ .uncounted →
    ∃ children, o.payload.persistentChildren? = some children ∧
      ∀ v ∈ children, PresentValue s v

/-- Changing a reference count neither creates dangling references nor
changes the children of any object which remains counted. -/
theorem markClosed_clear {s : State} {a : Address} {o : HeapObject}
    (closed : s.MarkClosed) :
    let t := s.replaceObject a (o.withReferences .uncounted)
    t.MarkClosed ∧ (∀ v, PresentValue s v → PresentValue t v) ∧
      (∀ b p, t.heap b = some p → p.header.references ≠ .uncounted →
        b ≠ a ∧ s.heap b = some p) := by
  let t := s.replaceObject a (o.withReferences .uncounted)
  have live : ∀ v, PresentValue s v → PresentValue t v := by
    intro v h
    apply PresentValue.mono _ h
    intro b present
    by_cases eq : b = a
    · subst b; simp [t, State.replaceObject]
    · simpa [t, State.replaceObject, Heap.insert, eq] using present
  have old : ∀ b p, t.heap b = some p → p.header.references ≠ .uncounted →
      b ≠ a ∧ s.heap b = some p := by
    intro b p lookup counted
    by_cases eq : b = a
    · subst b
      simp [t, State.replaceObject] at lookup
      subst p
      exact (counted rfl).elim
    · exact ⟨eq, by simpa [t, State.replaceObject, Heap.insert, eq] using lookup⟩
  refine ⟨?_, live, old⟩
  intro b p lookup counted
  obtain ⟨children, rule, present⟩ := closed b p (old b p lookup counted).2 counted
  exact ⟨children, rule, fun v m => live _ (present v m)⟩

/-- `remaining` may overestimate the addresses that are still counted.
Removing the address just marked is sound even if it occurs again on the stack. -/
private theorem finishMark (remaining : List Address) (todo : List Value) (s : State)
    (closed : s.MarkClosed)
    (covers : ∀ a o, s.heap a = some o → o.header.references ≠ .uncounted → a ∈ remaining)
    (present : ∀ v ∈ todo, PresentValue s v) :
    ∃ t, MarkPersistentRun todo s [] t := by
  match todo with
  | [] => exact ⟨s, .refl _ _⟩
  | v :: vs =>
    have head := present v List.mem_cons_self
    have rest : ∀ w ∈ vs, PresentValue s w :=
      fun w m => present w (List.mem_cons_of_mem _ m)
    cases v with
    | scalar => exact head.elim
    | tagged n =>
      obtain ⟨t, run⟩ := finishMark remaining vs s closed covers rest
      exact ⟨t, .tail (.tagged n vs s) run⟩
    | heap a =>
      obtain ⟨o, found⟩ := Option.isSome_iff_exists.mp head
      by_cases zero : o.header.references = .uncounted
      · obtain ⟨t, run⟩ := finishMark remaining vs s closed covers rest
        exact ⟨t, .tail (.persistent found zero) run⟩
      · obtain ⟨children, rule, live⟩ := closed a o found zero
        obtain ⟨after, kept, old⟩ := markClosed_clear (a := a) (o := o) closed
        have member := covers a o found zero
        obtain ⟨t, run⟩ := finishMark (remaining.erase a) (children.reverse ++ vs)
          (s.replaceObject a (o.withReferences .uncounted)) after
          (fun b p lookup counted => by
            obtain ⟨ne, original⟩ := old b p lookup counted
            exact (List.mem_erase_of_ne ne).mpr (covers _ _ original counted))
          (fun w m => kept w (by
            rcases List.mem_append.mp m with left | right
            · exact live w (List.mem_reverse.mp left)
            · exact rest w right))
        exact ⟨t, .tail (.mark found zero rule) run⟩
termination_by (remaining.length, todo.length)
decreasing_by
  all_goals simp_wf
  all_goals first
    | apply Prod.Lex.right; simp
    | apply Prod.Lex.left; rw [List.length_erase_of_mem member]; have := List.length_pos_of_mem member; omega

/-- Every live root of a finite closed graph has a complete marking run.
No acyclicity, ownership or reference-count uniqueness is required. -/
theorem State.MarkClosed.exists_mark {s : State} (closed : s.MarkClosed)
    (below : s.HeapBelowNext) {v : Value} (live : PresentValue s v) :
    ∃ t, MarkPersistent v s t :=
  finishMark (List.range s.next) [v] s closed
    (fun a o lookup _ => List.mem_range.mpr (below a o lookup))
    (by simpa using live)

end CertiLean.Runtime
