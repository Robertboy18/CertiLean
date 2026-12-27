/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Runtime.Ownership
public import CertiLean.Runtime.RefCount.Headroom

/-!
# Moving an increment before a synchronous release

The incremented address can itself occur in the deletion worklist. Moving
an increment earlier must not trigger saturation at that address, because
a subsequent decrement cannot undo saturation.
-/

@[expose] public section

namespace CertiLean.Runtime

/-- Decrementing a shared object commutes with a nonsaturating increment. -/
private theorem dec_inc {r t : RefCount} {n : Nat} (fit : r.IncrementFits n)
    (dec : r.decrementNonfinal = some t) :
    (r.increment n).decrementNonfinal = some (t.increment n) := by
  cases r with
  | uncounted | stuck => cases dec; rfl
  | singleThreaded k | multiThreaded k =>
    rcases k with _ | _ | k
    · cases dec
    · cases dec
    · simp only [RefCount.decrementNonfinal, Option.some.injEq] at dec
      subst t
      simp only [RefCount.IncrementFits] at fit
      simp only [RefCount.increment, ite_eq_left fit]
      rw [ite_eq_left (by omega), show k + 1 + 1 + n = k + n + 2 by omega,
        show k + 1 + n = k + n + 1 by omega]
      rfl

variable {a : Address} {n : Nat} {s t u : State} {xs ys : List Value}

/-- Headroom at one address is preserved throughout deletion. -/
private theorem fits_step (step : SynchronousReleaseStep xs s ys t)
    (room : ∀ o, s.heap a = some o → o.header.references.IncrementFits n) :
    ∀ o, t.heap a = some o → o.header.references.IncrementFits n := by
  intro o h
  cases step with
  | tagged | uncounted => exact room o h
  | @nonfinal obj refs b rest _ read dec =>
    by_cases eq : a = b
    · subst b
      simp [State.replaceObject, Heap.insert] at h
      subst o
      exact (room _ read).decrementNonfinal dec
    · exact room o (by simpa [State.replaceObject, Heap.insert, eq] using h)
  | final =>
    simp [State.eraseObject, Heap.erase] at h
    exact room o (by grind)

/-- The same headroom is available after the entire worklist finishes. -/
theorem SynchronousRelease.incrementFits (release : SynchronousRelease xs s ys t)
    (room : ∀ o, s.heap a = some o → o.header.references.IncrementFits n) :
    ∀ o, t.heap a = some o → o.header.references.IncrementFits n := by
  induction release with
  | refl => exact room
  | tail step _ ih => exact ih (fits_step step room)

/-- A successful increment after one release step can run before it. A final
release of the target is impossible since the later lookup succeeded. -/
private theorem swap_step {check : Bool} (step : SynchronousReleaseStep xs s ys t)
    (room : ∀ o, s.heap a = some o → o.header.references.IncrementFits n)
    (inc : Increment (.heap a) n check false t u) :
    ∃ m, Increment (.heap a) n check false s m ∧ SynchronousReleaseStep xs m ys u := by
  cases step with
  | tagged => exact ⟨_, inc, .tagged ..⟩
  | @uncounted obj b _ _ read rc =>
    cases inc with
    | heap ha =>
      refine ⟨_, .heap ha, ?_⟩
      by_cases eq : a = b
      · subst b
        rw [ha] at read
        cases read
        exact .uncounted (object := obj.withReferences (obj.header.references.increment n))
          (by simp [State.replaceObject, Heap.insert])
          (by simp [HeapObject.withReferences, rc, RefCount.increment])
      · exact .uncounted (by simpa [State.replaceObject, Heap.insert, Ne.symm eq] using read) rc
  | @nonfinal obj refs b rest _ read dec =>
    cases inc with
    | heap ha =>
      by_cases eq : a = b
      · subst b
        simp [State.replaceObject, Heap.insert] at ha
        cases ha
        refine ⟨_, .heap read, ?_⟩
        have d := dec_inc (room _ read) dec
        simpa [HeapObject.withReferences] using
          (SynchronousReleaseStep.nonfinal (rest := ys) (address := a)
            (object := obj.withReferences (obj.header.references.increment n))
            (state := s.replaceObject a (obj.withReferences (obj.header.references.increment n)))
            (by simp [State.replaceObject, Heap.insert]) d)
      · simp [State.replaceObject, Heap.insert, eq] at ha
        refine ⟨_, .heap ha, ?_⟩
        rw [State.replaceObject_comm _ _ _ _ _ (Ne.symm eq)]
        exact .nonfinal (by simpa [State.replaceObject, Heap.insert, Ne.symm eq] using read) dec
  | @final _ _ b _ _ read final children =>
    cases inc with
    | heap ha =>
      have ne : b ≠ a := by intro eq; subst b; simp [State.eraseObject, Heap.erase] at ha
      simp [State.eraseObject, Heap.erase, Ne.symm ne] at ha
      refine ⟨_, .heap ha, ?_⟩
      rw [← State.eraseObject_replaceObject_comm _ _ _ _ ne]
      exact .final (by simpa [State.replaceObject, Heap.insert, ne] using read) final children

/-- Commute through the entire worklist, including repeated references to the
same child and release of other objects reachable from the parent. -/
theorem SynchronousRelease.beforeIncrement {check : Bool}
    (run : SynchronousRelease xs s ys t)
    (room : ∀ o, s.heap a = some o → o.header.references.IncrementFits n)
    (inc : Increment (.heap a) n check false t u) :
    ∃ m, Increment (.heap a) n check false s m ∧ SynchronousRelease xs m ys u := by
  induction run with
  | refl => exact ⟨_, inc, .refl ..⟩
  | tail step _ ih =>
    obtain ⟨_, later, rest⟩ := ih (fits_step step room) inc
    obtain ⟨_, first, moved⟩ := swap_step step room later
    exact ⟨_, first, .tail moved rest⟩

/-- Generic checked and unchecked decrements use the same release worklist
for heap objects. Tagged and persistent decrements preserve the whole state. -/
theorem ReferenceDecrement.beforeHeapIncrement {check d p : Bool} {v : Value} {m : Nat}
    (dec : ReferenceDecrement v m d p none s t)
    (room : ∀ o, s.heap a = some o → o.header.references.IncrementFits n)
    (inc : Increment (.heap a) n check false t u) :
    ∃ mid, Increment (.heap a) n check false s mid ∧ ReferenceDecrement v m d p none mid u := by
  cases dec with
  | persistent => exact ⟨_, inc, .persistent ..⟩
  | taggedChecked _ _ eq => exact ⟨_, inc, .taggedChecked _ _ eq _⟩
  | genericHeap eq release =>
    obtain ⟨mid, first, rest⟩ := release.beforeIncrement room inc
    exact ⟨mid, first, .genericHeap eq rest⟩

/-- A known-layout release clears one parent slot after releasing its child.
The retained address is distinct from the slot's owner, but may occur below it. -/
private theorem acrossField {parent : Address} {i : Nat} {check : Bool}
    (ne : a ≠ parent) (field : ConstructorReleaseField parent i s t)
    (room : ∀ o, s.heap a = some o → o.header.references.IncrementFits n) :
    (∀ o, t.heap a = some o → o.header.references.IncrementFits n) ∧
    (∀ z, Increment (.heap a) n check false t z →
      ∃ m, Increment (.heap a) n check false s m ∧ ConstructorReleaseField parent i m z) := by
  cases field with
  | intro lookup payload index run after shape index' =>
    constructor
    · intro o h
      simp [State.replaceObject, Heap.insert, ne] at h
      exact run.incrementFits room o h
    · intro z inc
      cases inc with
      | heap read =>
        simp [State.replaceObject, Heap.insert, ne] at read
        obtain ⟨m, earlier, moved⟩ := run.beforeIncrement (check := check) room (.heap read)
        refine ⟨m, earlier, ?_⟩
        cases earlier
        rw [State.replaceObject_comm _ _ _ _ _ ne.symm]
        exact .intro (by simpa [State.replaceObject, Heap.insert, ne.symm] using lookup)
          payload index moved (by simpa [State.replaceObject, Heap.insert, ne.symm] using after)
          shape index'

/-- Iterate the field rule for any prefix of a constructor's object fields. -/
private theorem acrossFields {parent : Address} {i count : Nat} {check : Bool}
    (ne : a ≠ parent) (fields : ConstructorReleaseFields parent i count s t)
    (room : ∀ o, s.heap a = some o → o.header.references.IncrementFits n)
    (inc : Increment (.heap a) n check false t u) :
    ∃ m, Increment (.heap a) n check false s m ∧ ConstructorReleaseFields parent i count m u := by
  induction fields with
  | zero => exact ⟨_, inc, .zero ..⟩
  | succ field _ ih =>
    obtain ⟨fits, swap⟩ := acrossField (check := check) ne field room
    obtain ⟨_, later, moved⟩ := ih fits inc
    obtain ⟨_, first, start⟩ := swap _ later
    exact ⟨_, first, .succ start moved⟩

/-- Move the increment across a release with a known field count. The
parent's header remains unchanged when the retained address is distinct. -/
theorem ReferenceDecrement.knownBeforeIncrement {check d p : Bool} {v : Value} {k m : Nat}
    (dec : ReferenceDecrement v m d p (some k) s t) (ne : v ≠ .heap a)
    (room : ∀ o, s.heap a = some o → o.header.references.IncrementFits n)
    (inc : Increment (.heap a) n check false t u) :
    ∃ mid, Increment (.heap a) n check false s mid ∧ ReferenceDecrement v m d p (some k) mid u := by
  cases dec with
  | persistent => exact ⟨_, inc, .persistent ..⟩
  | knownShared eq read shared release =>
    obtain ⟨_, first, moved⟩ := release.beforeIncrement room inc
    refine ⟨_, first, ?_⟩
    cases first
    simp at ne
    exact .knownShared eq (by simpa [State.replaceObject, Heap.insert, ne] using read) shared moved
  | knownExclusive eq read payload refs count fields =>
    simp at ne
    cases inc with
    | heap lookup =>
      simp [State.eraseObject, Heap.erase, Ne.symm ne] at lookup
      obtain ⟨_, first, moved⟩ := acrossFields (check := check) (Ne.symm ne) fields room (.heap lookup)
      refine ⟨_, first, ?_⟩
      cases first
      rw [← State.eraseObject_replaceObject_comm _ _ _ _ ne]
      exact .knownExclusive eq (by simpa [State.replaceObject, Heap.insert, ne] using read)
        payload refs count moved

end CertiLean.Runtime

namespace CertiLean.CoalesceRC
open Lean Lean.Compiler.LCNF CertiLean.Runtime

/-- Combine two increments across a parent release. Only the retained object's
initial count needs room. A known-layout release additionally requires
distinct heap addresses. This is a forward simulation for terminating input runs. -/
theorem acrossRelease {pr : Primitives} {j : JoinEnv} {s : State}
    {x y : FVarId} {n m k : Nat} {objects : Option Nat} {c d p : Bool} {tail : Code .impure}
    {r : ExecResult (model pr)}
    (concrete : pr.decrement = ReferenceDecrement)
    (separate : objects ≠ none → ∀ a, s.read x = some (.heap a) → s.read y ≠ some (.heap a))
    (room : ∀ a o, s.read x = some (.heap a) → s.heap a = some o →
      o.header.references.IncrementFits (n + m))
    (run : Exec (model pr) j s (.inc x n c false (.dec y k d p objects (.inc x m c false tail))) r) :
    Exec (model pr) j s (.inc x (n + m) c false (.dec y k d p objects tail)) r := by
  obtain ⟨v, t, hx, first, rest⟩ := (Exec.increment_iff ..).mp run
  obtain ⟨w, u, hy, dec, rest⟩ := (Exec.decrement_iff ..).mp rest
  obtain ⟨v', z, hx', last, finish⟩ := (Exec.increment_iff ..).mp rest
  change pr.decrement w k d p objects t u at dec
  rw [concrete] at dec
  have keep := Increment.preserves_read _ _ _ _ _ _ first
  have same : some v' = some v := hx'.symm.trans
    ((dec.preserves_read x).trans ((keep x).trans hx))
  cases same
  have moved : ∃ mid, Increment v m c false t mid ∧ ReferenceDecrement w k d p objects mid z := by
    change Increment v n c false s t at first
    cases first with
    | taggedChecked => cases last; exact ⟨_, .taggedChecked .., dec⟩
    | @heap obj a _ _ _ read =>
      have fits : ∀ o, (s.replaceObject a
          (obj.withReferences (obj.header.references.increment n))).heap a = some o →
          o.header.references.IncrementFits m := by
        intro o h
        simp [State.replaceObject, Heap.insert] at h
        subst o
        exact (room _ _ hx read).increment
      cases objects with
      | none => exact dec.beforeHeapIncrement fits last
      | some count =>
        apply dec.knownBeforeIncrement _ fits last
        intro eq
        exact separate (by simp) _ hx (by rw [← eq]; exact hy)
  obtain ⟨mid, earlier, later⟩ := moved
  refine .increment hx (Increment.combine _ _ _ _ _ _ _ _ first earlier)
    (.decrement (value := w) ?_ ?_ finish)
  · exact (Increment.preserves_read _ _ _ _ _ _ earlier y).trans hy
  · change pr.decrement _ _ _ _ _ _ _
    rw [concrete]
    exact later

end CertiLean.CoalesceRC
