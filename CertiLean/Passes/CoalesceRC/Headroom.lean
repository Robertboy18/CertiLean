/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Passes.CoalesceRC.Release

/-!
# Reference-count headroom through a block

Only moving an increment across a release can make a count saturate
earlier. Charge preceding increments to every object to allow aliasing.
-/

@[expose] public section

namespace CertiLean.CoalesceRC
open CertiLean.Runtime

/-- Zero demand means there is no count to check, even on an untyped input. -/
def Room (n : Nat) (s : State) : Prop :=
  n ≠ 0 → ∀ a o, s.heap a = some o → o.header.references.IncrementFits n

variable {s t : State} {m n : Nat}

/-- A larger budget covers every smaller one. -/
theorem Room.mono (h : Room n s) (le : m ≤ n) : Room m s :=
  fun pos a o read => (h (by omega) a o read).mono le

/-- Do not charge increments when the suffix makes no demands. -/
def charge (count need : Nat) : Nat := if need = 0 then 0 else count + need

/-- Consume the cost of one increment at the address actually touched. -/
theorem Room.increment {v c p} (h : Room (charge m n) s) (step : Increment v m c p s t) :
    Room n t := by
  intro pos a o read
  rw [charge, ite_eq_right pos] at h
  have enough := h (by omega)
  cases step with
  | persistent | taggedChecked => exact (enough a o read).mono (by omega)
  | @heap obj b _ _ _ lookup =>
    by_cases eq : a = b
    · subst b
      simp [State.replaceObject, Heap.insert] at read
      subst o
      exact (enough a obj lookup).increment
    · simp [State.replaceObject, Heap.insert, eq] at read
      exact (enough a o read).mono (by omega)

/-- Deletion worklists can only decrease a surviving count. -/
private theorem Room.release {xs ys} (h : Room n s) (run : SynchronousRelease xs s ys t) :
    Room n t := by
  exact fun pos a => run.incrementFits (h pos a)

/-- Clearing a released field changes the payload alone. -/
private theorem Room.fields {a i k} (h : Room n s) (run : ConstructorReleaseFields a i k s t) :
    Room n t := by
  induction run with
  | zero => exact h
  | succ field _ ih =>
    apply ih
    cases field with
    | intro _ _ _ release read payload _ =>
      have kept := h.release release
      intro pos b o lookup
      by_cases eq : b = a
      · subst b
        simp [State.replaceObject, Heap.insert] at lookup
        subst o
        simpa [HeapObject.withObjectField, payload] using kept pos a _ read
      · exact kept pos b _ (by simpa [State.replaceObject, Heap.insert, eq] using lookup)

/-- A concrete decrement preserves the budget, including known-layout frees. -/
theorem Room.decrement {v k c p objects} (h : Room n s)
    (step : ReferenceDecrement v k c p objects s t) : Room n t := by
  cases step with
  | persistent | taggedChecked => exact h
  | genericHeap _ run | knownShared _ _ _ run => exact h.release run
  | knownExclusive _ _ _ _ _ fields =>
    intro pos a o read
    simp [State.eraseObject, Heap.erase] at read
    exact (h.fields fields) pos a o (by grind)

end CertiLean.CoalesceRC
