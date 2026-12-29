/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Runtime.RefCount.ReleaseRun

/-! # Releasing all fields of a constructor with a known layout

A final decrement holds the root apart while its fields are decremented.
The remaining fields are a worklist. Each release clears the consumed
slot and leaves the root available for the next field.
-/

public section

namespace CertiLean.Runtime
variable {s t : State} {a : Address} {xs : List Value} {limits : RuntimeLimits}

/-- The object held out of the worklist may change or disappear. -/
private theorem held (ready : ReleaseReadyExcept [a] s xs true)
    (front : t.next = s.next) (same : ∀ b, b ≠ a → t.heap b = s.heap b) :
    ReleaseReadyExcept [a] t xs true := by
  have back {b : Address} (reach : Reaches t xs b) : Reaches s xs b := by
    induction reach with
    | root mem => exact .root mem
    | field _ get one body mem ih =>
      rw [same _ (by simpa using (ready _ ih).1)] at get
      exact .field ih get one body mem
    | closureField _ get one body mem ih =>
      rw [same _ (by simpa using (ready _ ih).1)] at get
      exact .closureField ih get one body mem
    | element _ get one body mem ih =>
      rw [same _ (by simpa using (ready _ ih).1)] at get
      exact .element ih get one body mem
  intro b reach
  have count : t.heapRefsExcept [a] b = s.heapRefsExcept [a] b := by
    unfold State.heapRefsExcept
    rw [front]
    congr 1
    apply List.map_congr_left
    intro i _
    by_cases h : i = a
    · simp [h]
    · simp [same i h, h]
  have prev := ready b (back reach)
  rw [same _ (by simpa using prev.1), count]
  exact prev

private theorem releasePrefix {o : HeapObject} {fields : List Value} {words data}
    {index : Nat} (well : s.WellFormed limits) (get : s.heap a = some o)
    (body : o.payload = .constructor fields words data)
    (remaining : fields.drop index = xs) (ready : ReleaseReadyExcept [a] s xs true) :
    ∃ final, ConstructorReleaseFields a index xs.length s final := by
  induction xs generalizing s o fields index with
  | nil => exact ⟨_, .zero _ _ _⟩
  | cons x xs ih =>
    have lt : index < fields.length := by
      have size := congrArg List.length remaining
      simp only [List.length_drop, List.length_cons] at size
      omega
    rw [List.drop_eq_getElem_cons lt] at remaining
    obtain ⟨item, tail⟩ := List.cons.inj remaining
    have field : fields[index]? = some x := by rw [List.getElem?_eq_getElem lt, item]
    have one : ReleaseReadyExcept [a] s [x] true :=
      ready.sub (fun y => (List.singleton_sublist.mpr List.mem_cons_self).count_le y)
    have objects : allObjectValues [x] := by
      have valid := well.validObjects _ _ get
      simp only [HeapObject.Valid, body] at valid
      intro v mem
      cases List.mem_singleton.mp mem
      exact valid.2.2.2.2.2 _ (item ▸ List.getElem_mem lt)
    obtain ⟨after, run, frame⟩ :=
      ReleaseReadyExcept.exists_release _ (Nat.le_refl _) well one objects
    have untouched : after.heap a = some o :=
      (frame a (fun h => (one _ h).1 List.mem_cons_self)).trans get
    let next := after.replaceObject a (o.withObjectField index Value.erased)
    have step : ConstructorReleaseField a index s next :=
      .intro get body field run untouched body field
    have rest : ReleaseReadyExcept [a] after xs true :=
      ready.release well.heapBelowNext (run.append xs)
    obtain ⟨final, more⟩ := ih (fields := fields.set index Value.erased)
      (o := o.withObjectField index Value.erased) (index := index + 1)
      (step.preserves_wellFormed well)
      (by simp [next, State.replaceObject, Heap.insert])
      (by simp [HeapObject.withObjectField, body])
      ((List.drop_set_of_lt (Nat.lt_succ_self index)).trans tail)
      (held rest rfl (by intro b ne; simp [next, State.replaceObject, Heap.insert, ne]))
    exact ⟨final, .succ step more⟩

/-- A decrement with the actual number of object fields succeeds on
every release-ready constructor, both shared and exclusive. -/
theorem ReleaseReady.knownConstructor {o : HeapObject} {fields : List Value} {words data}
    (ready : ReleaseReady s [.heap a] true) (well : s.WellFormed limits)
    (get : s.heap a = some o) (body : o.payload = .constructor fields words data)
    (check : Bool) :
    ∃ final, ReferenceDecrement (.heap a) 1 check false (some fields.length) s final := by
  by_cases single : o.header.references = .singleThreaded 1
  · have children : ReleaseReady (s.eraseObject a) fields true := by
      have r := ready.final (children := fields) get well.heapBelowNext
        (by rw [single]; exact .singleThreaded) (by rw [body]; rfl)
      simpa using r
    have away : ReleaseReadyExcept [a] (s.eraseObject a) fields true := by
      apply children.except
      intro b reach mem
      cases List.mem_singleton.mp mem
      obtain ⟨_, old, _⟩ := children _ reach
      simp [State.eraseObject, Heap.erase] at old
    obtain ⟨after, run⟩ := releasePrefix well get body (index := 0) (xs := fields) rfl
      (held away rfl (by intro b ne; simp [State.eraseObject, Heap.erase, ne]))
    exact ⟨_, .knownExclusive rfl get body single (Nat.le_refl _) run⟩
  · obtain ⟨final, release, _⟩ := ready.exists_referenceDecrement (check := check) well
    cases release with
    | genericHeap _ run =>
      have shared : o.header.references.isExclusive = false := by
        unfold RefCount.isExclusive
        split <;> first | contradiction | rfl
      exact ⟨final, .knownShared rfl get shared run⟩

end CertiLean.Runtime
