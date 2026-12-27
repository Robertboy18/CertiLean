/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Closing.Route.CellSlice

/-! # Owned array slots in initializer runs

An owned read retains its element. A store releases the replaced element,
including its children, either in place or in a copy of a persistent array.
-/

@[expose] public section

namespace CertiLean.EndToEnd.CellReplay

open Lean CertiLean.Runtime CertiLean.Source CertiLean.Source.Model
open Stored

/-- An exclusive object can only be erased during a release, never
modified in place. An erased address cannot be reallocated by a release. -/
private theorem exclusiveOrGone {todo done : List Value} {s t : State} {a : Address}
    {o : HeapObject} (steps : SynchronousRelease todo s done t)
    (one : o.header.references = .singleThreaded 1) (here : s.heap a = some o ∨ s.heap a = none) :
    t.heap a = some o ∨ t.heap a = none := by
  induction steps with
  | refl => exact here
  | tail first _ ih =>
    apply ih
    cases first with
    | tagged | uncounted => exact here
    | nonfinal found dec =>
      simp only [State.replaceObject, Heap.insert]
      split
      · rename_i same
        subst same
        rcases here with live | gone
        · cases live.symm.trans found
          rw [one] at dec
          contradiction
        · cases gone.symm.trans found
      · exact here
    | final =>
      simp only [State.eraseObject, Heap.erase]
      split
      · exact .inr rfl
      · exact here

variable {σ : Type} [Stored σ]

/-- Read an owned array element, retaining it in the represented heap. -/
private def takeSlot (s : σ) (a : Address) (i : Nat) : Option (σ × Value) := do
  let (_, v) ← borrowSlot (view s) a i
  let t ← retain (view s) 1 true v
  return (adopt s (addresses [v]) t, v)

/-- The allocation and index checks precede the increment, which only
changes the count at the address of the returned element. -/
private theorem takeSlot_sound {s t : σ} {a : Address} {i : Nat} {v : Value}
    (h : takeSlot s a i = some (t, v)) :
    ∃ o n c xs, (view s).heap a = some o ∧ o.payload = .array n c xs ∧
      i < n ∧ xs[i]? = some v ∧ v.IsObject ∧ Increment v 1 true false (view s) (view t) := by
  obtain ⟨⟨_, w⟩, read, step⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, moved, eq⟩ := Option.bind_eq_some_iff.mp step
  cases eq
  obtain ⟨o, n, c, xs, here, data, lt, got, ok, _⟩ := borrowSlot_sound read
  have inc := retain_sound moved
  rw [view_adopt (.increment inc)]
  exact ⟨o, n, c, xs, here, data, lt, got, ok, inc⟩

/-- Release the overwritten element before updating an exclusively
owned array. A release can remove a tree of objects, so use the represented
state directly and check that the array remains in the heap. -/
private def putSlot (s : σ) (a : Address) (i : Nat) (v : Value) : Option (σ × Value) := do
  let o ← (view s).heap a
  let .singleThreaded 1 := o.header.references | none
  let .array n c xs := o.payload | none
  let old ← xs[i]?
  if i < n ∧ objectSlot v = true then
    let t ← release 512 [old] s
    if ((view t).heap a).isSome then
      some (replaceAt t a { o with payload := .array n c (xs.set i v) }, .heap a)
    else none
  else none

/-- An old element may own other objects. The full release step and the
surviving array witness the source model's in-place store. -/
private theorem putSlot_sound {s t : σ} {a : Address} {i : Nat} {v r : Value}
    (h : putSlot s a i v = some (t, r)) :
    StoresElement a i v (view s) (view t) ∧ r = .heap a := by
  obtain ⟨o, read, step⟩ := Option.bind_eq_some_iff.mp h
  split at step <;> try contradiction
  rename_i one
  split at step <;> try contradiction
  rename_i n c xs data
  obtain ⟨old, get, step⟩ := Option.bind_eq_some_iff.mp step
  split at step <;> try contradiction
  rename_i valid
  obtain ⟨middle, released, updated⟩ := Option.bind_eq_some_iff.mp step
  split at updated <;> try contradiction
  rename_i live
  cases updated
  have run := release_sound released
  have here := exclusiveOrGone run one (.inl read)
  have same := here.resolve_right fun gone => by rw [gone] at live; contradiction
  refine ⟨⟨o, n, c, xs, old, view middle, read, one, data, valid.1, get, ?_, run, same,
      view_replaceAt ..⟩, rfl⟩
  have obj := valid.2
  cases v <;> first | trivial | contradiction

/-- Preserve a persistent array and its contents by copying into the
initial capacity. An exclusive source needs no copy. -/
private def setSlot (s : σ) (a : Address) (i : Nat) (v : Value) : Option (σ × Value) := do
  let o ← (view s).heap a
  match o.header.references with
  | .singleThreaded 1 => putSlot s a i v
  | .uncounted =>
    let .array n c xs := o.payload | none
    if n = xs.length ∧ 24 + 8 * c < 2 ^ 64 ∧ xs.all (frozen (view s)) = true then
      let copied := ((view s).allocate (arrayObject c xs)).1
      putSlot (adopt s [] copied) (view s).next i v
    else none
  | _ => none

/-- Each write has the in-place or copy-then-write steps of the array table. -/
private theorem setSlot_sound {s t : σ} {a : Address} {i : Nat} {v r : Value}
    (h : setSlot s a i v = some (t, r)) :
    (StoresElement a i v (view s) (view t) ∧ r = .heap a) ∨
      ∃ m b, CopiesArray .write a (view s) m b ∧ StoresElement b i v m (view t) ∧
        r = .heap b := by
  obtain ⟨o, read, step⟩ := Option.bind_eq_some_iff.mp h
  split at step <;> try contradiction
  · exact .inl (putSlot_sound step)
  · rename_i refs
    split at step <;> try contradiction
    rename_i n c xs data
    split at step <;> try contradiction
    rename_i ok
    obtain ⟨rfl, fits, permanent⟩ := ok
    have made := copyFrozen (rule := .write) read refs data fits permanent
    obtain ⟨put, answer⟩ := putSlot_sound step
    have fresh : Local [] (view s) ((view s).allocate (arrayObject c xs)).1 :=
      (Local.refl ..).allocate _
    rw [view_adopt fresh] at put
    exact .inr ⟨_, _, made, put, answer⟩

/-- Propagation of the clear mark borrows the first array and returns
the second one. Both operands must really denote arrays. -/
private def markSlot (s : State) (a : Address) : Bool :=
  (s.heap a).any fun o => o.payload matches .array ..

/-- A successful mark check supplies the source table's array witness. -/
private theorem markSlot_sound {s : State} {a : Address} (h : markSlot s a = true) :
    ArrayMarkOp.ArrayAt s a := by
  unfold markSlot at h
  cases found : s.heap a with
  | none => rw [found] at h; contradiction
  | some o =>
    rw [found, Option.any_some] at h
    split at h <;> try contradiction
    exact ⟨o, _, _, _, found, by assumption⟩

/-- Operations whose owned elements can change objects outside the
immediate argument list operate on the full state representation. -/
@[no_expose] def arrayAt (f : Name) (vs : List Value) (s : σ) : Option (σ × Value) :=
  match vs with
  | [_, .heap a, .tagged i, _] =>
    if f = ``Array.getInternal then takeSlot s a i else none
  | [_, .heap a, .scalar (.usize i), _] =>
    if f = ``Array.uget then takeSlot s a i.toNat else none
  | [_, .heap a, .tagged i, v, _] =>
    if f = ``Array.set then setSlot s a i v else none
  | [_, .heap a, .scalar (.usize i), v, _] =>
    if f = ``Array.uset then setSlot s a i.toNat v else none
  | [_, _, .heap a, .heap b] =>
    if f = ``Array.propagateMark ∧ markSlot (view s) a = true ∧ markSlot (view s) b = true then
      some (s, .heap b)
    else none
  | [.heap dst, .scalar (.uint8 b)] =>
    if f = ``ByteArray.push then pushByte s dst b else none
  | [.heap src, .tagged i, .heap dst, .tagged j, .tagged n, .scalar (.uint8 flag)] =>
    if f = ``ByteArray.copySlice then copySlice s src i dst j n flag else none
  | _ => none

/-- Each successful owned read, store, mark propagation or byte write is an
ordinary counted array or array-mark call of the checked runtime table. -/
theorem arrayAt_sound {gives : ForeignAnswers} {p : Primitives}
    {f : Name} {vs : List Value} {s t : σ} {v : Value}
    (h : arrayAt f vs s = some (t, v)) : (p.withTables gives).call f vs (view s) (view t) v := by
  unfold arrayAt at h
  split at h
  · rename_i ty a i proof
    split at h <;> try contradiction
    subst f
    obtain ⟨o, n, c, xs, read, data, lt, get, obj, inc⟩ := takeSlot_sound h
    exact .inl (.inl (.inl (.inr ⟨ArrayOp.getInternal, rfl,
      ty, a, o, n, c, xs, i, proof, rfl, read, data, lt, get, obj, inc⟩)))
  · rename_i ty a i proof
    split at h <;> try contradiction
    subst f
    obtain ⟨o, n, c, xs, read, data, lt, get, obj, inc⟩ := takeSlot_sound h
    exact .inl (.inl (.inl (.inr ⟨ArrayOp.uget, rfl,
      ty, a, o, n, c, xs, i, proof, rfl, read, data, lt, get, obj, inc⟩)))
  · rename_i ty a i w proof
    split at h <;> try contradiction
    subst f
    refine .inl (.inl (.inl (.inr ⟨ArrayOp.set, rfl, .inr ?_⟩)))
    rcases setSlot_sound h with ⟨put, ans⟩ | ⟨m, b, copied, put, ans⟩
    · exact .inl ⟨ty, a, i, w, proof, rfl, put, ans⟩
    · exact .inr ⟨ty, a, [.tagged i, w, proof], m, b, rfl, copied, ty, b, i, w, proof,
        rfl, put, ans⟩
  · rename_i ty a i w proof
    split at h <;> try contradiction
    subst f
    refine .inl (.inl (.inl (.inr ⟨ArrayOp.uset, rfl, .inr ?_⟩)))
    rcases setSlot_sound h with ⟨put, ans⟩ | ⟨m, b, copied, put, ans⟩
    · exact .inl ⟨ty, a, i, w, proof, rfl, put, ans⟩
    · exact .inr ⟨ty, a, [.scalar (.usize i), w, proof], m, b, rfl, copied,
        ty, b, i, w, proof, rfl, put, ans⟩
  · rename_i α β a b
    split at h <;> try contradiction
    rename_i checked
    obtain ⟨rfl, left, right⟩ := checked
    cases h
    exact .inr ⟨.fixed .arrayMarks, ArrayHeaderOp.propagate, rfl,
      α, β, a, b, rfl, markSlot_sound left, markSlot_sound right, rfl, rfl⟩
  · split at h <;> try contradiction
    subst f
    exact pushByte_sound h
  · split at h <;> try contradiction
    subst f
    exact copySlice_sound h
  · contradiction

end CertiLean.EndToEnd.CellReplay
