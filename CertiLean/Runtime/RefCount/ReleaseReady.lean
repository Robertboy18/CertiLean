/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Runtime.Ownership
import CertiLean.Runtime.ReleaseOrder
import CertiLean.Runtime.RefCount.Encoding
import CertiLean.Runtime.RefCount.KeptFields

/-!
# Sufficient counts for the deletion worklist

The release cascade of `lean_del_core` frees a field whose count reaches zero after its parent,
so the source run that matches it takes the items of the worklist in another order
(`SynchronousReleaseAny`). This module states the source invariant that makes the two agree.

* `State.heapRefs state address`: the number of times the object fields of the constructors and
  the fixed arguments of the closures of the heap (and, behind the flag `arrays`, the elements of
  its arrays, and behind the flag `thunks`, the values of its thunks and references,
  `Payload.elements?`) name `address`; `State.liveCount`: the number of allocated objects.
* `Reaches state worklist address`: `address` is named by the worklist, by an object field of a
  constructor or by a fixed argument of a closure that it reaches, single-threaded or saturated
  (`RefCount.SingleOrStuck`); `ReachesWith arrays thunks` also follows the elements of such arrays
  when `arrays` holds and the values of such thunks and references when `thunks` holds, and
  `Reaches` is `ReachesWith false false`.
* `ReleaseReady state worklist`: every object that the worklist reaches is uncounted, saturated
  (`stuck`, never freed), or a single-threaded object that the release cascade frees
  (`Payload.Cascades`: a constructor, a closure with fewer than `2 ^ 16` fixed arguments, a big
  number, a string, a scalar array or an external object of a plain class (`Payload.ScalarOf`), an
  array, or a thunk or a reference (`Payload.elements?`), each kind but the constructor behind a
  flag) whose count is at least the number of times the worklist and the heap name it. The lemmas of
  `ReleaseReady` and `ReleaseReadyExcept` from `.nil_iff` to `.release` below hold at every value of
  the flags; the later ones at `scalars = false`, `arrays = false` and `thunks = false`.
* `State.heapRefsExcept`, `ReleaseReadyExcept cells`: the same without the names that the holders
  `cells` give; `ReleaseReadyExcept.nil_iff`: at no cell it is `ReleaseReady`, and `.sub`,
  `.perm`, `.tail`, `.count_le_one`, `.nonfinal`, `.final`, `.step`, `.release` of
  `ReleaseReady` (and `State.refsTo_le_heapRefs`, `State.heapRefs_eraseObject`,
  `State.heapRefs_replaceObject`) are the instances of those of `ReleaseReadyExcept` (and of the
  `heapRefsExcept` lemmas): a reached object is never a cell, so the names that a cell gives are
  never needed; `ReleaseReady.except`: from `ReleaseReady` when the worklist reaches no cell.
* `ReleaseReady.of_allocated`: `ReleaseReady` from a bound on every allocated object, on a heap
  whose constructors, closures and worklist name only allocated objects (`ReachesWith.allocated`).
* `ReleaseReady.perm`, `.tail`, `.nonfinal` and `.final`: the invariant survives a permutation
  of the worklist and every step of `SynchronousReleaseStep` on its head; `.count_le_one`: an
  object of count 1 occurs at most once in the worklist, so no other item names it.
* `LocalsReady state locals`: the values of the locals `locals` form a `ReleaseReady` worklist
  (at the cascade flags `closures`, `bigs` and `scalars`, as `OwnedLocalsReady` and
  `ArgumentsReady`), the heap invariant of a body that releases these locals;
  `LocalsReady.releaseReady`: the release of each of them is `ReleaseReady`.
* `ReleaseReady.step`, `.release`: on a heap below its frontier, the invariant survives every
  step of `SynchronousReleaseStep` and every `SynchronousRelease`, wherever the released item
  sits in the worklist (`SynchronousRelease.append`).
* `ReleaseReady.replaceCount`: the invariant survives replacing the count of a reached
  single-threaded object by `stuck` or by one that covers the new worklist.
* `ReleaseReady.increment`, `.allocateConstructor`, `.append_unnamed`: an increment of a
  reached object by `count` adds `count` copies of it, at every count (one without room
  saturates); a
  new constructor takes over the items of its object fields; values that name no object can
  be added.
* `LocalsReady.release`, `.increment`, `.allocateConstructor`, `.projection`, `.write`,
  `.perm`, `.sublist`: the counted steps on owned locals. The source release of one owned local
  keeps the others `LocalsReady`; `inc x n` adds `n` copies of `x`; `let x := ctor ys` replaces
  the owned `ys` by `x`; `let y := x.i` on a reached single-threaded or saturated object keeps
  the locals and
  leaves `y` reached, ready for `inc y`; a write of a fresh local, a permutation and dropping
  locals keep the invariant.
* `State.SingleOrStuckHeap`: every allocated object is single-threaded or saturated; it
  survives replacing an object by such a one, every release and every increment.
  `State.SingleThreadedHeap`: every allocated object is single-threaded, a stronger condition
  (`State.SingleThreadedHeap.singleOrStuck`).
  `ReachesWith.replaceObject`: a path survives replacing an object by one with the same payload;
  `ReachesWith.allocateConstructor`: a path from the fields of a new constructor survives its
  allocation, from the new object.
* `State.FieldsBelowNext`: every object field of a constructor and every fixed argument of a
  closure names an address below the frontier (`State.heapRefs_next`: nothing names the
  frontier); it survives every release and every increment (`SynchronousRelease.fieldsBelowNext`,
  `Increment.fieldsBelowNext`), and every allocation of an object whose fields name addresses
  below the frontier (`State.FieldsBelowNext.allocate`).
* `OwnedLocalsReady owned borrowed state`: the owned locals are `LocalsReady` on a heap of
  single-threaded or saturated objects below its frontier whose fields name addresses below it,
  and every object of a borrowed local is reached from the owned ones.
  `OwnedLocalsReady.increment`, `.projection`, `.release`, `.allocateConstructor`, `.write`,
  `.perm`: `inc x n` of an owned or borrowed `x` adds `n` owned copies of `x`; `let y := x.i`
  borrows `y`; the release of the head owned local keeps the others owned and borrows nothing;
  `let x := ctor ys` of owned `ys` heading the owned locals replaces them by `x`; a write of a
  value that is not a heap object to a local that is not owned, and a permutation of the owned
  locals, keep the invariant. `.reached`, `.singleOrStuck`: an owned or borrowed object is
  reached, and an owned one is single-threaded or saturated; `.single`: on a heap of
  single-threaded objects only (`State.SingleThreadedHeap`) an owned one is single-threaded.
* `State.parentChild locals`: a constructor of count 1 whose only field is a constructor of
  count 1, where the release of the parent frees the child (`State.parentChild_release`) and
  the local that holds the parent is `LocalsReady` (`State.parentChild_localsReady`).

All results hold for every state and every worklist.
-/

namespace CertiLean.Runtime

/-- The values that an object outside the constructors and closures holds: at `arrays = true` the
elements of an array; at `thunks = true` the value and the closure of a thunk and the value of a
reference, those that it has. `none` for an object of another kind and at a flag that is `false`. -/
def Payload.elements? (payload : Payload) (arrays thunks : Bool) : Option (List Value) :=
  match arrays, thunks, payload with
  | true, _, .array _ _ elements => some elements
  | _, true, .thunk value closureValue => some (value.toList ++ closureValue.toList)
  | _, true, .ref value => some value.toList
  | _, _, _ => none

/-- The number of times the object fields of a constructor, the fixed arguments of a closure, the
elements of an array when `arrays` holds, or the values of a thunk or a reference when `thunks`
holds (`Payload.elements?`) name `address`; zero for every other kind of object. The fixed arguments
of a closure count whether or not a release may free the closure (the flag `closures` of
`ReleaseReady`). `arrays` and `thunks` default to `false`. -/
def Payload.refsTo (address : Address) (payload : Payload) (arrays : Bool := false)
    (thunks : Bool := false) : Nat :=
  match payload, arrays, thunks with
  | .constructor objectFields _ _, _, _ => objectFields.count (.heap address)
  | .closure _ _ fixedArgs, _, _ => fixedArgs.count (.heap address)
  | .array _ _ elements, true, _ => elements.count (.heap address)
  | .thunk value closureValue, _, true =>
      (value.toList ++ closureValue.toList).count (.heap address)
  | .ref value, _, true => value.toList.count (.heap address)
  | _, _, _ => 0

/-- The values that an array, a thunk or a reference holds are the ones that its release drops, and
`Payload.refsTo` counts them at the same flags. -/
theorem Payload.elements?_spec {arrays thunks : Bool} {payload : Payload} {elements : List Value}
    (found : payload.elements? arrays thunks = some elements) :
    payload.synchronousChildren? = some elements ∧
      ∀ address, payload.refsTo address arrays thunks = elements.count (.heap address) := by
  cases arrays <;> cases thunks <;> cases payload <;> cases found <;> exact ⟨rfl, fun _ => rfl⟩

/-- The values that `Payload.elements?` gives at some flags are those that it gives at both. -/
theorem Payload.elements?_true {arrays thunks : Bool} {payload : Payload} {elements : List Value}
    (found : payload.elements? arrays thunks = some elements) :
    payload.elements? true true = some elements := by
  cases arrays <;> cases thunks <;> cases payload <;> cases found <;> rfl

/-- `Payload.elements?` gives values at a flag that holds only. -/
theorem Payload.elements?_flag {arrays thunks : Bool} {payload : Payload} {elements : List Value}
    (found : payload.elements? arrays thunks = some elements) : (arrays || thunks) = true := by
  cases arrays <;> cases thunks <;> first | rfl | cases found

/-- `payload.ScalarOf kind`: `payload` is a string and `kind` is `.string`, or `payload` is a
scalar array and `kind` is `.scalarArray`, or `payload` is an external object of a plain class
(`PlainClass`) and `kind` is `.external`: the objects whose release by `lean_del_core` frees the
block at the header tag `kind` and drops nothing. -/
def Payload.ScalarOf (payload : Payload) (kind : SpecialTag) : Prop :=
  (kind = .string ∧ ∃ size capacity utf8Length bytes,
      payload = .string size capacity utf8Length bytes) ∨
    (kind = .scalarArray ∧ ∃ elementBytes size capacity bytes,
      payload = .scalarArray elementBytes size capacity bytes) ∨
      kind = .external ∧ ∃ cls data, payload = .external cls data ∧ PlainClass cls

/-- An object that drops nothing has no child. -/
theorem Payload.ScalarOf.children {payload : Payload} {kind : SpecialTag}
    (scalar : payload.ScalarOf kind) : payload.synchronousChildren? = some [] := by
  rcases scalar with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl, plain⟩
  · rfl
  · rfl
  · exact ite_eq_left plain

/-- `payload.Cascades closures bigs scalars arrays thunks`: the release cascade of `lean_del_core`
frees an object of this payload, dropping the values that `Payload.refsTo` counts at `arrays` and
`thunks`: a constructor; when `closures` holds, a closure with fewer than `2 ^ 16` fixed arguments
(`m_num_fixed` is 16 bits); when `bigs` holds, a big number; when `scalars` holds, a string, a
scalar array or an external object of a plain class (`Payload.ScalarOf`); when `arrays` holds, an array, and when `thunks` holds, a thunk
or a reference (`Payload.elements?`), that holds fewer than `2 ^ 64` values (`m_size` of an array is
64 bits, and a thunk holds at most two), which it drops. A big number and an object of
`Payload.ScalarOf` drop nothing. Every flag but `closures` defaults to `false`. -/
def Payload.Cascades (closures : Bool) (payload : Payload) (bigs : Bool := false)
    (scalars : Bool := false) (arrays : Bool := false) (thunks : Bool := false) : Prop :=
  (∃ objectFields usizeFields scalarBytes,
      payload = .constructor objectFields usizeFields scalarBytes) ∨
    (closures = true ∧ ∃ function arity fixedArgs,
      payload = .closure function arity fixedArgs ∧ fixedArgs.length < 2 ^ 16) ∨
    (bigs = true ∧ ∃ value, payload = .mpz value) ∨
    (scalars = true ∧ ∃ kind, payload.ScalarOf kind) ∨
    ∃ elements, payload.elements? arrays thunks = some elements ∧ elements.length < 2 ^ 64

/-- A payload that the cascade frees at some values of `arrays` and `thunks` is one that it frees at
both. -/
theorem Payload.Cascades.containers_true {closures bigs scalars arrays thunks : Bool}
    {payload : Payload} (cascades : payload.Cascades closures bigs scalars arrays thunks) :
    payload.Cascades closures bigs scalars true true :=
  cascades.imp_right <| Or.imp_right <| Or.imp_right <| Or.imp_right fun ⟨_, found, fit⟩ =>
    ⟨_, Payload.elements?_true found, fit⟩

/-- A payload that the cascade frees has synchronous children. -/
theorem Payload.Cascades.exists_children {closures bigs scalars arrays thunks : Bool}
    {payload : Payload} (cascades : payload.Cascades closures bigs scalars arrays thunks) :
    ∃ children, payload.synchronousChildren? = some children := by
  rcases cascades with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl, _⟩ | ⟨_, _, rfl⟩ | ⟨_, _, scalar⟩ |
      ⟨_, found, _⟩
  case inr.inr.inr.inl => exact ⟨_, scalar.children⟩
  case inr.inr.inr.inr => exact ⟨_, (Payload.elements?_spec found).1⟩
  all_goals exact ⟨_, rfl⟩

/-- The number of times the object fields of the constructors, the fixed arguments of the
closures, the elements of the arrays when `arrays` holds, and the values of the thunks and
references when `thunks` holds, of the heap name `address`. -/
def State.heapRefs (state : State) (address : Address) (arrays : Bool := false)
    (thunks : Bool := false) : Nat :=
  ((List.range state.next).map fun holder =>
    match state.heap holder with
    | some object => object.payload.refsTo address arrays thunks
    | none => 0).sum

/-- `State.heapRefs` without the holders `cells`: the number of times the object fields of the
constructors and the fixed arguments of the closures (and, at `arrays` and `thunks`, the values that
the arrays, thunks and references hold) of the heap outside `cells` name `address`. -/
def State.heapRefsExcept (state : State) (cells : List Address) (address : Address)
    (arrays : Bool := false) (thunks : Bool := false) : Nat :=
  ((List.range state.next).map fun holder =>
    if holder ∈ cells then 0 else
      match state.heap holder with
      | some object => object.payload.refsTo address arrays thunks
      | none => 0).sum

/-- Without held-out cells, `State.heapRefsExcept` is `State.heapRefs`. -/
theorem State.heapRefsExcept_nil {arrays thunks : Bool} (state : State) (address : Address) :
    state.heapRefsExcept [] address arrays thunks = state.heapRefs address arrays thunks := by
  simp only [State.heapRefsExcept, State.heapRefs, List.not_mem_nil, ↓reduceIte]

/-- `State.heapRefsExcept` counts at most what `State.heapRefs` counts. -/
theorem State.heapRefsExcept_le {arrays thunks : Bool} (state : State) (cells : List Address)
    (address : Address) :
    state.heapRefsExcept cells address arrays thunks ≤ state.heapRefs address arrays thunks := by
  unfold State.heapRefsExcept State.heapRefs
  generalize List.range state.next = holders
  induction holders with
  | nil => simp only [List.map_nil, List.sum_nil, Nat.le_refl]
  | cons holder rest step =>
      simp only [List.map_cons, List.sum_cons]
      refine Nat.add_le_add ?_ step
      by_cases member : holder ∈ cells
      · simp only [ite_eq_left member, Nat.zero_le]
      · simp only [ite_eq_right member, Nat.le_refl]

/-- The number of allocated objects of the heap. -/
def State.liveCount (state : State) : Nat :=
  ((List.range state.next).map fun holder =>
    match state.heap holder with
    | some _ => 1
    | none => 0).sum

/-- Two sums over `List.range n` of terms that differ only at `point < n`. -/
theorem sum_range_update {f g : Nat → Nat} {point : Nat}
    (differ : ∀ index, index ≠ point → f index = g index) :
    ∀ {n : Nat}, point < n →
      ((List.range n).map f).sum + g point = ((List.range n).map g).sum + f point
  | 0, below => absurd below (Nat.not_lt_zero _)
  | n + 1, below => by
      rw [List.range_succ, List.map_append, List.map_append, List.sum_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      by_cases same : n = point
      · subst same
        have equal : (List.range n).map f = (List.range n).map g :=
          List.map_congr_left fun index member =>
            differ index (Nat.ne_of_lt (List.mem_range.mp member))
        rw [equal]
        omega
      · have previous := sum_range_update differ (n := n) (by omega)
        rw [differ n same]
        omega

/-- One term of a sum over `List.range n` is at most the sum. -/
theorem le_sum_range {f : Nat → Nat} {point n : Nat} (below : point < n) :
    f point ≤ ((List.range n).map f).sum := by
  have equation :=
    sum_range_update (f := f) (g := fun index => if index = point then 0 else f index)
      (point := point) (fun index different => by simp [different]) below
  simp only [↓reduceIte] at equation
  omega

/-- An object of the heap outside `cells` names `address` at most `heapRefsExcept` times. -/
theorem State.refsTo_le_heapRefsExcept {arrays thunks : Bool} {state : State} {cells : List Address}
    {holder address : Address} {object : HeapObject} (lookup : state.heap holder = some object)
    (below : holder < state.next) (outside : holder ∉ cells) :
    object.payload.refsTo address arrays thunks ≤
      state.heapRefsExcept cells address arrays thunks := by
  have bound :=
    le_sum_range (f := fun holder =>
      if holder ∈ cells then 0 else
        match state.heap holder with
        | some object => object.payload.refsTo address arrays thunks
        | none => 0) below
  simp only [lookup, outside, ↓reduceIte] at bound
  exact bound

/-- An object of the heap names `address` at most `heapRefs` times. -/
theorem State.refsTo_le_heapRefs {arrays thunks : Bool} {state : State} {holder address : Address}
    {object : HeapObject} (lookup : state.heap holder = some object)
    (below : holder < state.next) :
    object.payload.refsTo address arrays thunks ≤ state.heapRefs address arrays thunks := by
  simpa only [State.heapRefsExcept_nil] using
    State.refsTo_le_heapRefsExcept (cells := []) (address := address) lookup below (by simp)

/-- Erasing an allocated object outside `cells` removes its own references from
`heapRefsExcept`. -/
theorem State.heapRefsExcept_eraseObject {arrays thunks : Bool} {state : State}
    {cells : List Address}
    {erased address : Address} {object : HeapObject} (lookup : state.heap erased = some object)
    (below : erased < state.next) (outside : erased ∉ cells) :
    (state.eraseObject erased).heapRefsExcept cells address arrays thunks +
        object.payload.refsTo address arrays thunks =
      state.heapRefsExcept cells address arrays thunks := by
  have equation :=
    sum_range_update
      (f := fun holder =>
        if holder ∈ cells then 0 else
          match (state.eraseObject erased).heap holder with
          | some object => object.payload.refsTo address arrays thunks
          | none => 0)
      (g := fun holder =>
        if holder ∈ cells then 0 else
          match state.heap holder with
          | some object => object.payload.refsTo address arrays thunks
          | none => 0)
      (point := erased)
      (fun index different => by
        simp [State.eraseObject, Heap.erase, different]) below
  simp only [State.eraseObject, Heap.erase_self, lookup, outside, ↓reduceIte] at equation
  unfold State.heapRefsExcept
  simp only [State.eraseObject] at equation ⊢
  omega

/-- Erasing an allocated object removes its own references from `heapRefs`. -/
theorem State.heapRefs_eraseObject {arrays thunks : Bool} {state : State} {erased address : Address}
    {object : HeapObject} (lookup : state.heap erased = some object)
    (below : erased < state.next) :
    (state.eraseObject erased).heapRefs address arrays thunks +
        object.payload.refsTo address arrays thunks =
      state.heapRefs address arrays thunks := by
  simpa only [State.heapRefsExcept_nil] using
    State.heapRefsExcept_eraseObject (cells := []) (address := address) lookup below (by simp)

/-- Erasing an allocated object lowers `liveCount` by one. -/
theorem State.liveCount_eraseObject {state : State} {erased : Address}
    {object : HeapObject} (lookup : state.heap erased = some object)
    (below : erased < state.next) :
    (state.eraseObject erased).liveCount + 1 = state.liveCount := by
  have equation :=
    sum_range_update
      (f := fun holder =>
        match (state.eraseObject erased).heap holder with
        | some _ => 1
        | none => 0)
      (g := fun holder =>
        match state.heap holder with
        | some _ => 1
        | none => 0)
      (point := erased)
      (fun index different => by
        simp [State.eraseObject, Heap.erase, different]) below
  simp only [State.eraseObject, Heap.erase_self, lookup] at equation
  unfold State.liveCount
  simp only [State.eraseObject] at equation ⊢
  omega

/-- A replacement that keeps the payload keeps `heapRefsExcept`. -/
theorem State.heapRefsExcept_replaceObject {arrays thunks : Bool} {state : State}
    {cells : List Address}
    {replaced address : Address} {object replacement : HeapObject}
    (lookup : state.heap replaced = some object)
    (payload : replacement.payload = object.payload) :
    (state.replaceObject replaced replacement).heapRefsExcept cells address arrays thunks =
      state.heapRefsExcept cells address arrays thunks := by
  unfold State.heapRefsExcept
  simp only [State.replaceObject]
  congr 1
  apply List.map_congr_left
  intro holder _
  by_cases same : holder = replaced
  · subst same
    simp [Heap.insert, lookup, payload]
  · simp [Heap.insert, same]

/-- A replacement that keeps the payload keeps `heapRefs`. -/
theorem State.heapRefs_replaceObject {arrays thunks : Bool} {state : State}
    {replaced address : Address}
    {object replacement : HeapObject} (lookup : state.heap replaced = some object)
    (payload : replacement.payload = object.payload) :
    (state.replaceObject replaced replacement).heapRefs address arrays thunks =
      state.heapRefs address arrays thunks := by
  simpa only [State.heapRefsExcept_nil] using
    State.heapRefsExcept_replaceObject (cells := []) (address := address) lookup payload

/-- A replacement keeps `liveCount`. -/
theorem State.liveCount_replaceObject {state : State} {replaced : Address}
    {object replacement : HeapObject} (lookup : state.heap replaced = some object) :
    (state.replaceObject replaced replacement).liveCount = state.liveCount := by
  unfold State.liveCount
  simp only [State.replaceObject]
  congr 1
  apply List.map_congr_left
  intro holder _
  by_cases same : holder = replaced
  · subst same
    simp [Heap.insert, lookup]
  · simp [Heap.insert, same]

/-- A single-threaded or saturated (`stuck`) count: the counts of objects that hold counted
references to their fields. An increment keeps this kind (`RefCount.SingleOrStuck.increment`). -/
abbrev RefCount.SingleOrStuck (references : RefCount) : Prop :=
  references = .stuck ∨ ∃ count, references = .singleThreaded count

/-- An increment keeps a count single-threaded or saturated: a single-threaded count without room
saturates. -/
theorem RefCount.SingleOrStuck.increment {references : RefCount} (held : references.SingleOrStuck)
    (count : Nat) : (references.increment count).SingleOrStuck := by
  rcases held with rfl | ⟨current, rfl⟩
  · exact .inl rfl
  by_cases room : current + count < 2 ^ 31
  · exact .inr ⟨current + count, by simp only [RefCount.increment, room, ↓reduceIte]⟩
  · exact .inl (by simp only [RefCount.increment, room, ↓reduceIte])

/--
`ReachesWith arrays thunks state worklist address`: the worklist names `address`, or an object that
the worklist reaches, single-threaded or saturated (`RefCount.SingleOrStuck`), names it in an object
field of a constructor, a fixed argument of a closure, an element of an array when `arrays` holds,
or a value of a thunk or a reference when `thunks` holds (`Payload.elements?`). These are the
objects that the release of the worklist may free or decrement, and the objects that a saturated one
keeps.
-/
inductive ReachesWith (arrays thunks : Bool) (state : State) (worklist : List Value) :
    Address → Prop
  | root {address : Address} (member : Value.heap address ∈ worklist) :
      ReachesWith arrays thunks state worklist address
  | field {holder address : Address} {object : HeapObject}
      {objectFields : List Value} {usizeFields : List UInt64} {scalarBytes : List UInt8}
      (reaches : ReachesWith arrays thunks state worklist holder)
      (lookup : state.heap holder = some object)
      (single : object.header.references.SingleOrStuck)
      (payload : object.payload = .constructor objectFields usizeFields scalarBytes)
      (member : Value.heap address ∈ objectFields) :
      ReachesWith arrays thunks state worklist address
  | closureField {holder address : Address} {object : HeapObject}
      {function : Lean.Name} {arity : Nat} {fixedArgs : List Value}
      (reaches : ReachesWith arrays thunks state worklist holder)
      (lookup : state.heap holder = some object)
      (single : object.header.references.SingleOrStuck)
      (payload : object.payload = .closure function arity fixedArgs)
      (member : Value.heap address ∈ fixedArgs) :
      ReachesWith arrays thunks state worklist address
  | element {holder address : Address} {object : HeapObject} {elements : List Value}
      (reaches : ReachesWith arrays thunks state worklist holder)
      (lookup : state.heap holder = some object)
      (single : object.header.references.SingleOrStuck)
      (payload : object.payload.elements? arrays thunks = some elements)
      (member : Value.heap address ∈ elements) :
      ReachesWith arrays thunks state worklist address

/-- When `arrays` holds, the worklist reaches the elements of every array that it reaches,
single-threaded or saturated. -/
theorem ReachesWith.arrayElement {arrays thunks : Bool} {state : State} {worklist : List Value}
    {holder address : Address} {object : HeapObject} {size capacity : Nat} {elements : List Value}
    (flag : arrays = true) (reaches : ReachesWith arrays thunks state worklist holder)
    (lookup : state.heap holder = some object) (single : object.header.references.SingleOrStuck)
    (payload : object.payload = .array size capacity elements)
    (member : Value.heap address ∈ elements) : ReachesWith arrays thunks state worklist address :=
  .element reaches lookup single (by subst flag; rw [payload]; cases thunks <;> rfl) member

/-- `Reaches state worklist`: `ReachesWith` without the values of arrays, thunks and references, the
paths through object fields and fixed arguments only. -/
abbrev Reaches (state : State) (worklist : List Value) : Address → Prop :=
  ReachesWith false false state worklist

/--
`ReleaseReady state worklist closures bigs scalars arrays thunks`: every object that the worklist
reaches (`ReachesWith arrays thunks`) is allocated and is uncounted, or saturated (`stuck`: the
release never frees it), or is a single-threaded object that the release cascade frees
(`Payload.Cascades closures bigs scalars arrays thunks`: a constructor, a closure when `closures`
holds, a big number when `bigs` holds, a string, a scalar array or an external object
of a plain class when `scalars` holds, an array when `arrays` holds, a thunk or a
reference when `thunks` holds; by default all five are `false`) whose count is at
least the number of times the worklist and the heap (`State.heapRefs` at `arrays`
and `thunks`) name it. This is the
premise under which the release cascade of `lean_del_core` frees the same objects as the source
release: a child reaching count 1 is named nowhere else. A thunk or a reference that names an object
counts only at `thunks = true`. The count
`State.heapRefs` takes in the fixed arguments of every closure of the heap at both values of
`closures`, which says only whether a reached object may be a closure. So at `closures = false` this
is stronger than the readiness that counts the object fields of constructors only, when a closure of
the heap names a reached object; on a heap without closures the two agree.
-/
def ReleaseReady (state : State) (worklist : List Value) (closures : Bool := false)
    (bigs : Bool := false) (scalars : Bool := false)
    (arrays : Bool := false) (thunks : Bool := false) : Prop :=
  ∀ address, ReachesWith arrays thunks state worklist address →
    ∃ object, state.heap address = some object ∧
      (object.header.references = .uncounted ∨ object.header.references = .stuck ∨
        ∃ references, object.header.references = .singleThreaded references ∧
          object.payload.Cascades closures bigs scalars arrays thunks ∧
            worklist.count (.heap address) + state.heapRefs address arrays thunks ≤ references)

/--
`ReleaseReadyExcept cells state worklist closures bigs scalars arrays thunks`: `ReleaseReady` for a
worklist whose objects are not in `cells`, where a count needs to cover only the names outside the
holders `cells`. A cell that the source keeps for reuse still names its fields in the heap until it
is freed; this is the invariant of the release of those fields before the cell goes.
-/
def ReleaseReadyExcept (cells : List Address) (state : State) (worklist : List Value)
    (closures : Bool := false) (bigs : Bool := false) (scalars : Bool := false)
    (arrays : Bool := false) (thunks : Bool := false) : Prop :=
  ∀ address, ReachesWith arrays thunks state worklist address → address ∉ cells ∧
    ∃ object, state.heap address = some object ∧
      (object.header.references = .uncounted ∨ object.header.references = .stuck ∨
        ∃ references, object.header.references = .singleThreaded references ∧
          object.payload.Cascades closures bigs scalars arrays thunks ∧
            worklist.count (.heap address) + state.heapRefsExcept cells address arrays thunks ≤
              references)

/-- Without held-out cells, `ReleaseReadyExcept` is `ReleaseReady`. -/
theorem ReleaseReadyExcept.nil_iff {closures bigs scalars arrays thunks : Bool} {state : State}
    {worklist : List Value} :
    ReleaseReadyExcept [] state worklist closures bigs scalars arrays thunks ↔
      ReleaseReady state worklist closures bigs scalars arrays thunks := by
  simp only [ReleaseReadyExcept, ReleaseReady, State.heapRefsExcept_nil, List.not_mem_nil,
    not_false_eq_true, true_and]

/-- A payload that names an address (`Payload.refsTo`) holds it among the children that its
release drops. -/
theorem Payload.refsTo_pos {arrays thunks : Bool} {payload : Payload} {address : Address}
    (named : 0 < payload.refsTo address arrays thunks) :
    ∃ children, payload.synchronousChildren? = some children ∧ Value.heap address ∈ children := by
  cases payload with
  | constructor objectFields _ _ =>
    simp only [Payload.refsTo] at named
    exact ⟨_, rfl, List.count_pos_iff.mp named⟩
  | closure _ _ fixedArgs =>
    simp only [Payload.refsTo] at named
    exact ⟨_, rfl, List.count_pos_iff.mp named⟩
  | array | thunk | ref =>
    cases arrays <;> cases thunks <;>
      first
        | exact ⟨_, rfl, List.count_pos_iff.mp named⟩
        | exact absurd named (Nat.lt_irrefl 0)
  | _ => simp [Payload.refsTo] at named

/-- Every object that a worklist reaches is allocated, when every heap value of the worklist is
allocated and every allocated object names (`Payload.refsTo`) only allocated objects. -/
theorem ReachesWith.allocated {arrays thunks : Bool} {state : State} {worklist : List Value}
    {address : Address}
    (roots : ∀ address, Value.heap address ∈ worklist → (state.heap address).isSome)
    (fields :
      ∀ {holder address : Address} {object : HeapObject}, state.heap holder = some object →
        0 < object.payload.refsTo address arrays thunks → (state.heap address).isSome)
    (reaches : ReachesWith arrays thunks state worklist address) : (state.heap address).isSome := by
  induction reaches with
  | root member => exact roots _ member
  | field _ lookup _ payload member _ | closureField _ lookup _ payload member _ =>
    exact fields lookup (by rw [payload]; exact List.count_pos_iff.mpr member)
  | element _ lookup _ payload member _ =>
    exact fields lookup (by
      rw [(Payload.elements?_spec payload).2]; exact List.count_pos_iff.mpr member)

/--
`ReleaseReady` from the heap alone: a worklist whose heap values are allocated, on a heap whose
objects name (`Payload.refsTo`) only allocated objects, is `ReleaseReady` when every allocated
object is uncounted or a single-threaded object that the cascade frees whose count is at least
the number of times the worklist and the heap name it. It holds for every state and worklist.
-/
theorem ReleaseReady.of_allocated {closures bigs scalars arrays thunks : Bool} {state : State}
    {worklist : List Value}
    (roots : ∀ address, Value.heap address ∈ worklist → (state.heap address).isSome)
    (fields :
      ∀ {holder address : Address} {object : HeapObject}, state.heap holder = some object →
        0 < object.payload.refsTo address arrays thunks → (state.heap address).isSome)
    (bound :
      ∀ address object, state.heap address = some object →
        object.header.references = .uncounted ∨ object.header.references = .stuck ∨
          ∃ references, object.header.references = .singleThreaded references ∧
            object.payload.Cascades closures bigs scalars arrays thunks ∧
              worklist.count (.heap address) + state.heapRefs address arrays thunks ≤ references) :
    ReleaseReady state worklist closures bigs scalars arrays thunks := by
  intro address reaches
  obtain ⟨object, lookup⟩ :=
    Option.isSome_iff_exists.mp (ReachesWith.allocated roots fields reaches)
  exact ⟨object, lookup, bound address object lookup⟩

/-- A worklist reaches what every worklist naming more heap values reaches. -/
theorem ReachesWith.mono {arrays thunks : Bool} {state : State} {worklist worklist' : List Value}
    {address : Address}
    (names : ∀ address, Value.heap address ∈ worklist' → Value.heap address ∈ worklist)
    (reaches : ReachesWith arrays thunks state worklist' address) :
    ReachesWith arrays thunks state worklist address := by
  induction reaches with
  | root member => exact .root (names _ member)
  | field _ lookup single payload member reaches =>
    exact .field reaches lookup single payload member
  | closureField _ lookup single payload member reaches =>
    exact .closureField reaches lookup single payload member
  | element _ lookup single payload member reaches =>
    exact .element reaches lookup single payload member

/-- `ReleaseReadyExcept cells` holds of every worklist that names each value at most as often. -/
theorem ReleaseReadyExcept.sub {closures bigs scalars arrays thunks : Bool} {cells : List Address}
    {state : State}
    {worklist worklist' : List Value}
    (ready : ReleaseReadyExcept cells state worklist closures bigs scalars arrays thunks)
    (fewer : ∀ value, worklist'.count value ≤ worklist.count value) :
    ReleaseReadyExcept cells state worklist' closures bigs scalars arrays thunks := by
  intro address reaches
  obtain ⟨outside, object, lookup, counted⟩ :=
    ready address (ReachesWith.mono (fun address member =>
      List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr member)
        (fewer _))) reaches)
  refine ⟨outside, object, lookup, counted.imp id <| Or.imp id fun ⟨references, single, cascades,
    bound⟩ => ⟨references, single, cascades, ?_⟩⟩
  have := fewer (.heap address)
  omega

/-- `ReleaseReady` holds of every worklist that names each value at most as often. -/
theorem ReleaseReady.sub {closures bigs scalars arrays thunks : Bool} {state : State}
    {worklist worklist' : List Value}
    (ready : ReleaseReady state worklist closures bigs scalars arrays thunks)
    (fewer : ∀ value, worklist'.count value ≤ worklist.count value) :
    ReleaseReady state worklist' closures bigs scalars arrays thunks :=
  ReleaseReadyExcept.nil_iff.mp ((ReleaseReadyExcept.nil_iff.mpr ready).sub fewer)

/-- `ReleaseReady` gives `ReleaseReadyExcept cells` when the worklist reaches no cell. -/
theorem ReleaseReady.except {closures bigs scalars arrays thunks : Bool} {cells : List Address}
    {state : State}
    {worklist : List Value}
    (ready : ReleaseReady state worklist closures bigs scalars arrays thunks)
    (outside : ∀ address, ReachesWith arrays thunks state worklist address → address ∉ cells) :
    ReleaseReadyExcept cells state worklist closures bigs scalars arrays thunks := by
  intro address reaches
  obtain ⟨object, lookup, counted⟩ := ready address reaches
  refine ⟨outside address reaches, object, lookup, counted.imp id <| Or.imp id fun ⟨references,
    single, cascades, bound⟩ => ⟨references, single, cascades, ?_⟩⟩
  have := state.heapRefsExcept_le cells address (arrays := arrays) (thunks := thunks)
  omega

/-- `ReleaseReadyExcept cells` depends on the worklist only up to permutation. -/
theorem ReleaseReadyExcept.perm {closures bigs scalars arrays thunks : Bool} {cells : List Address}
    {state : State}
    {worklist worklist' : List Value}
    (ready : ReleaseReadyExcept cells state worklist closures bigs scalars arrays thunks)
    (perm : worklist.Perm worklist') :
    ReleaseReadyExcept cells state worklist' closures bigs scalars arrays thunks :=
  ready.sub fun value => Nat.le_of_eq (perm.count_eq value).symm

/-- `ReleaseReady` depends on the worklist only up to permutation. -/
theorem ReleaseReady.perm {closures bigs scalars arrays thunks : Bool} {state : State}
    {worklist worklist' : List Value}
    (ready : ReleaseReady state worklist closures bigs scalars arrays thunks)
    (perm : worklist.Perm worklist') :
    ReleaseReady state worklist' closures bigs scalars arrays thunks :=
  ReleaseReadyExcept.nil_iff.mp ((ReleaseReadyExcept.nil_iff.mpr ready).perm perm)

/-- `ReleaseReadyExcept cells` survives dropping the head of the worklist. -/
theorem ReleaseReadyExcept.tail {closures bigs scalars arrays thunks : Bool} {cells : List Address}
    {state : State}
    {item : Value} {rest : List Value}
    (ready : ReleaseReadyExcept cells state (item :: rest) closures bigs scalars arrays thunks) :
    ReleaseReadyExcept cells state rest closures bigs scalars arrays thunks :=
  ready.sub fun value => by
    rw [List.count_cons]
    omega

/-- `ReleaseReady` survives dropping the head of the worklist. -/
theorem ReleaseReady.tail {closures bigs scalars arrays thunks : Bool}
    {state : State} {item : Value}
    {rest : List Value}
    (ready : ReleaseReady state (item :: rest) closures bigs scalars arrays thunks) :
    ReleaseReady state rest closures bigs scalars arrays thunks :=
  ReleaseReadyExcept.nil_iff.mp (ReleaseReadyExcept.nil_iff.mpr ready).tail

/-- An object of count 1 that the worklist names occurs once in it and is named by no object of
the heap outside the cells. -/
theorem ReleaseReadyExcept.count_le_one {closures bigs scalars arrays thunks : Bool}
    {cells : List Address}
    {state : State}
    {worklist : List Value} {address : Address} {object : HeapObject}
    (ready : ReleaseReadyExcept cells state worklist closures bigs scalars arrays thunks)
    (member : Value.heap address ∈ worklist) (lookup : state.heap address = some object)
    (single : object.header.references = .singleThreaded 1) :
    worklist.count (.heap address) + state.heapRefsExcept cells address arrays thunks ≤ 1 := by
  obtain ⟨_, found, foundLookup, counted⟩ := ready address (.root member)
  obtain rfl : found = object := Option.some.inj (foundLookup.symm.trans lookup)
  rcases counted with uncounted | stuck | ⟨references, single', _, bound⟩
  · rw [single] at uncounted
    cases uncounted
  · rw [single] at stuck
    cases stuck
  · rw [single] at single'
    cases single'
    exact bound

/-- An object of count 1 that the worklist names occurs once in it and in no constructor field
of the heap. -/
theorem ReleaseReady.count_le_one {closures bigs scalars arrays thunks : Bool} {state : State}
    {worklist : List Value}
    {address : Address} {object : HeapObject}
    (ready : ReleaseReady state worklist closures bigs scalars arrays thunks)
    (member : Value.heap address ∈ worklist) (lookup : state.heap address = some object)
    (single : object.header.references = .singleThreaded 1) :
    worklist.count (.heap address) + state.heapRefs address arrays thunks ≤ 1 := by
  simpa only [State.heapRefsExcept_nil] using
    (ReleaseReadyExcept.nil_iff.mpr ready).count_le_one member lookup single

/-- `ReleaseReadyExcept cells` after a non-final decrement of the head of the worklist. -/
theorem ReleaseReadyExcept.nonfinal {closures bigs scalars arrays thunks : Bool}
    {cells : List Address}
    {state : State}
    {address : Address} {rest : List Value} {object : HeapObject} {references : RefCount}
    (ready : ReleaseReadyExcept cells state (.heap address :: rest) closures bigs scalars arrays
      thunks)
    (lookup : state.heap address = some object)
    (decrement : object.header.references.decrementNonfinal = some references) :
    ReleaseReadyExcept cells (state.replaceObject address (object.withReferences references))
      rest closures bigs scalars arrays thunks := by
  obtain ⟨_, found, foundLookup, counted⟩ := ready address (.root (List.mem_cons_self ..))
  obtain rfl : object = found := Option.some.inj (lookup.symm.trans foundLookup)
  rcases counted with uncounted | stuck | ⟨count, single, cascades, bound⟩
  · rw [uncounted] at decrement
    simp only [RefCount.decrementNonfinal, Option.some.injEq] at decrement
    subst decrement
    rw [← uncounted, State.replaceObject_withReferences_self lookup]
    exact ready.tail
  · rw [stuck] at decrement
    simp only [RefCount.decrementNonfinal, Option.some.injEq] at decrement
    subst decrement
    rw [← stuck, State.replaceObject_withReferences_self lookup]
    exact ready.tail
  · rw [single] at decrement
    obtain ⟨smaller, rfl, rfl⟩ :
        ∃ smaller, count = smaller + 2 ∧ references = .singleThreaded (smaller + 1) := by
      match count, decrement with
      | smaller + 2, decrement =>
          simp only [RefCount.decrementNonfinal, Option.some.injEq] at decrement
          exact ⟨smaller, rfl, decrement.symm⟩
    have lookupOf :
        ∀ {holder : Address} {holderObject : HeapObject},
          (state.replaceObject address (object.withReferences (.singleThreaded (smaller + 1)))).heap
              holder = some holderObject →
            ∃ original, state.heap holder = some original ∧
              original.payload = holderObject.payload ∧
              (holderObject.header.references.SingleOrStuck →
                original.header.references.SingleOrStuck) ∧
              (holder ≠ address → original = holderObject) := by
      intro holder holderObject holderLookup
      by_cases same : holder = address
      · subst same
        simp only [State.replaceObject, Heap.insert_self, Option.some.injEq] at holderLookup
        subst holderLookup
        exact ⟨object, lookup, rfl, fun _ => .inr ⟨_, single⟩,
          fun different => absurd rfl different⟩
      · simp only [State.replaceObject, Heap.insert, same, ↓reduceIte] at holderLookup
        exact ⟨holderObject, holderLookup, rfl, id, fun _ => rfl⟩
    have reachesOf :
        ∀ {target : Address},
          ReachesWith arrays thunks (state.replaceObject address
              (object.withReferences (.singleThreaded (smaller + 1)))) rest target →
            ReachesWith arrays thunks state (.heap address :: rest) target := by
      intro target reaches
      induction reaches with
      | root member => exact .root (List.mem_cons_of_mem _ member)
      | field _ holderLookup holderSingle holderPayload member reaches =>
          obtain ⟨original, originalLookup, samePayload, singleOf, _⟩ := lookupOf holderLookup
          have originalSingle := singleOf holderSingle
          exact .field reaches originalLookup originalSingle (samePayload.trans holderPayload)
            member
      | closureField _ holderLookup holderSingle holderPayload member reaches =>
          obtain ⟨original, originalLookup, samePayload, singleOf, _⟩ := lookupOf holderLookup
          have originalSingle := singleOf holderSingle
          exact .closureField reaches originalLookup originalSingle
            (samePayload.trans holderPayload) member
      | element _ holderLookup holderSingle holderPayload member reaches =>
          obtain ⟨original, originalLookup, samePayload, singleOf, _⟩ := lookupOf holderLookup
          have originalSingle := singleOf holderSingle
          exact .element reaches originalLookup originalSingle
            (samePayload ▸ holderPayload) member
    intro target reaches
    obtain ⟨targetOutside, targetObject, targetLookup, targetCounted⟩ :=
      ready target (reachesOf reaches)
    have refs :
        (state.replaceObject address
            (object.withReferences (.singleThreaded (smaller + 1)))).heapRefsExcept cells target
              arrays thunks =
          state.heapRefsExcept cells target arrays thunks :=
      State.heapRefsExcept_replaceObject lookup rfl
    by_cases same : target = address
    · subst same
      obtain rfl : object = targetObject := Option.some.inj (lookup.symm.trans targetLookup)
      refine ⟨targetOutside, object.withReferences (.singleThreaded (smaller + 1)), by
        simp [State.replaceObject], .inr (.inr ⟨smaller + 1, rfl, cascades, ?_⟩)⟩
      rw [refs]
      rw [List.count_cons] at bound
      simp only [beq_self_eq_true, ↓reduceIte] at bound
      omega
    · refine ⟨targetOutside, targetObject,
        by simpa [State.replaceObject, Heap.insert, same] using targetLookup,
        targetCounted.imp id <| Or.imp id fun ⟨count', single', cascades', bound'⟩ =>
          ⟨count', single', cascades', ?_⟩⟩
      rw [refs]
      rw [List.count_cons] at bound'
      omega

/-- `ReleaseReady` after a non-final decrement of the head of the worklist. -/
theorem ReleaseReady.nonfinal {closures bigs scalars arrays thunks : Bool} {state : State}
    {address : Address}
    {rest : List Value} {object : HeapObject} {references : RefCount}
    (ready : ReleaseReady state (.heap address :: rest) closures bigs scalars arrays thunks)
    (lookup : state.heap address = some object)
    (decrement : object.header.references.decrementNonfinal = some references) :
    ReleaseReady (state.replaceObject address (object.withReferences references)) rest
      closures bigs scalars arrays thunks :=
  ReleaseReadyExcept.nil_iff.mp ((ReleaseReadyExcept.nil_iff.mpr ready).nonfinal lookup decrement)

/-- The values that `Payload.refsTo` counts in a payload that the cascade frees are its
synchronous children, the values that its release pushes on the worklist. -/
theorem Payload.Cascades.refsTo_eq {closures bigs scalars arrays thunks : Bool} {payload : Payload}
    {children : List Value}
    (cascades : payload.Cascades closures bigs scalars arrays thunks)
    (released : payload.synchronousChildren? = some children)
    (address : Address) :
    payload.refsTo address arrays thunks = children.count (.heap address) := by
  rcases cascades with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl, _⟩ | ⟨_, _, rfl⟩ | ⟨_, _, scalar⟩ |
      ⟨_, found, _⟩
  case inr.inr.inr.inl =>
    cases scalar.children.symm.trans released
    rcases scalar with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl, _⟩ <;> rfl
  case inr.inr.inr.inr =>
    obtain ⟨children', refs⟩ := Payload.elements?_spec found
    cases children'.symm.trans released
    exact refs address
  all_goals
    simp only [Payload.synchronousChildren?, Option.some.injEq] at released
    subst released
    rfl

/-- A synchronous child of a reached single-threaded object that the cascade frees is reached. -/
theorem ReachesWith.child {closures bigs scalars arrays thunks : Bool} {state : State}
    {worklist children : List Value}
    {holder address : Address} {object : HeapObject} {references : Nat}
    (reaches : ReachesWith arrays thunks state worklist holder)
    (lookup : state.heap holder = some object)
    (single : object.header.references = .singleThreaded references)
    (cascades : object.payload.Cascades closures bigs scalars arrays thunks)
    (released : object.payload.synchronousChildren? = some children)
    (member : Value.heap address ∈ children) :
    ReachesWith arrays thunks state worklist address := by
  rcases cascades with ⟨_, _, _, payload⟩ | ⟨_, _, _, _, payload, _⟩ | ⟨_, _, payload⟩ |
      ⟨_, _, scalar⟩ | ⟨_, found, _⟩
  case inr.inr.inr.inl =>
    cases scalar.children.symm.trans released
    exact absurd member List.not_mem_nil
  case inr.inr.inr.inr =>
    cases (Payload.elements?_spec found).1.symm.trans released
    exact .element reaches lookup (.inr ⟨_, single⟩) found member
  all_goals
    rw [payload] at released
    simp only [Payload.synchronousChildren?, Option.some.injEq] at released
    subst released
  · exact .field reaches lookup (.inr ⟨_, single⟩) payload member
  · exact .closureField reaches lookup (.inr ⟨_, single⟩) payload member
  all_goals exact absurd member List.not_mem_nil

/-- `ReleaseReadyExcept cells` after the final release of the head of the worklist, an
allocated object of count 1 that the cascade frees, whose synchronous children (the object fields
of a constructor, the fixed arguments of a closure) join the worklist. -/
theorem ReleaseReadyExcept.final {closures bigs scalars arrays thunks : Bool} {cells : List Address}
    {state : State}
    {address : Address} {rest children : List Value} {object : HeapObject}
    (ready : ReleaseReadyExcept cells state (.heap address :: rest) closures bigs scalars arrays
      thunks)
    (lookup : state.heap address = some object)
    (bounded : ∀ address object, state.heap address = some object → address < state.next)
    (final : object.header.references.Final)
    (released : object.payload.synchronousChildren? = some children) :
    ReleaseReadyExcept cells (state.eraseObject address)
    (children ++ rest) closures bigs scalars arrays thunks := by
  have below := bounded address object lookup
  obtain ⟨outside, found, foundLookup, counted⟩ := ready address (.root (List.mem_cons_self ..))
  obtain rfl : object = found := Option.some.inj (lookup.symm.trans foundLookup)
  rcases counted with uncounted | stuck | ⟨count, single, cascades, bound⟩
  · rw [uncounted] at final
    cases final
  · rw [stuck] at final
    cases final
  · rw [single] at final
    cases final
    have own :=
      State.heapRefsExcept_eraseObject (address := address) (arrays := arrays) (thunks := thunks)
        lookup below outside
    rw [cascades.refsTo_eq released] at own
    rw [List.count_cons] at bound
    simp only [beq_self_eq_true, ↓reduceIte] at bound
    have notNamed : ∀ {holder : Address} {holderObject : HeapObject},
        (state.eraseObject address).heap holder = some holderObject →
          holder ∉ cells → holderObject.payload.refsTo address arrays thunks = 0 := by
      intro holder holderObject holderLookup holderOutside
      obtain ⟨_, original⟩ := State.eraseObject_heap_some holderLookup
      have := State.refsTo_le_heapRefsExcept (address := address) (arrays := arrays)
        (thunks := thunks)
        holderLookup
        (by simpa [State.eraseObject] using bounded holder holderObject original) holderOutside
      omega
    have reachesOf :
        ∀ {target : Address},
          ReachesWith arrays thunks (state.eraseObject address) (children ++ rest) target →
            ReachesWith arrays thunks state (.heap address :: rest) target ∧ target ≠ address := by
      intro target reaches
      induction reaches with
      | root member =>
          rcases List.mem_append.mp member with inFields | inRest
          · refine ⟨ReachesWith.child (ReachesWith.root (List.mem_cons_self ..)) lookup single
              cascades released inFields, ?_⟩
            rintro rfl
            have := List.count_pos_iff.mpr inFields
            omega
          · refine ⟨.root (List.mem_cons_of_mem _ inRest), ?_⟩
            rintro rfl
            have := List.count_pos_iff.mpr inRest
            omega
      | @field holder target holderObject holderFields _ _ _ holderLookup holderSingle
          holderPayload member reaches =>
          obtain ⟨_, original⟩ := State.eraseObject_heap_some holderLookup
          refine ⟨.field reaches.1 original holderSingle holderPayload member, ?_⟩
          rintro rfl
          have zero := notNamed holderLookup (ready _ reaches.1).1
          rw [holderPayload] at zero
          simp only [Payload.refsTo] at zero
          exact absurd (List.count_pos_iff.mpr member) (by omega)
      | closureField _ holderLookup holderSingle holderPayload member reaches =>
          obtain ⟨_, original⟩ := State.eraseObject_heap_some holderLookup
          refine ⟨.closureField reaches.1 original holderSingle holderPayload member, ?_⟩
          rintro rfl
          have zero := notNamed holderLookup (ready _ reaches.1).1
          rw [holderPayload] at zero
          simp only [Payload.refsTo] at zero
          exact absurd (List.count_pos_iff.mpr member) (by omega)
      | element _ holderLookup holderSingle holderPayload member reaches =>
          obtain ⟨_, original⟩ := State.eraseObject_heap_some holderLookup
          refine ⟨.element reaches.1 original holderSingle holderPayload member, ?_⟩
          rintro rfl
          have zero := notNamed holderLookup (ready _ reaches.1).1
          rw [(Payload.elements?_spec holderPayload).2] at zero
          exact absurd (List.count_pos_iff.mpr member) (by omega)
    intro target reaches
    obtain ⟨reachesBefore, different⟩ := reachesOf reaches
    obtain ⟨targetOutside, targetObject, targetLookup, targetCounted⟩ := ready target reachesBefore
    have targetOwn :=
      State.heapRefsExcept_eraseObject (address := target) (arrays := arrays) (thunks := thunks)
        lookup below outside
    rw [cascades.refsTo_eq released] at targetOwn
    refine ⟨targetOutside, targetObject,
      by simpa [State.eraseObject, Heap.erase, different] using targetLookup,
      targetCounted.imp id <| Or.imp id fun ⟨count', single', cascades', bound'⟩ =>
        ⟨count', single', cascades', ?_⟩⟩
    rw [List.count_append]
    have restLe : rest.count (.heap target) ≤ (Value.heap address :: rest).count (.heap target) :=
      (List.sublist_cons_self _ _).count_le _
    omega

/-- `ReleaseReady` after the final release of the head of the worklist, an allocated object of
count 1 that the cascade frees, whose synchronous children (the object fields of a constructor,
the fixed arguments of a closure) join the worklist. -/
theorem ReleaseReady.final {closures bigs scalars arrays thunks : Bool}
    {state : State} {address : Address}
    {rest children : List Value} {object : HeapObject}
    (ready : ReleaseReady state (.heap address :: rest) closures bigs scalars arrays thunks)
    (lookup : state.heap address = some object)
    (bounded : ∀ address object, state.heap address = some object → address < state.next)
    (final : object.header.references.Final)
    (released : object.payload.synchronousChildren? = some children) :
    ReleaseReady (state.eraseObject address) (children ++ rest) closures bigs scalars arrays
      thunks :=
  ReleaseReadyExcept.nil_iff.mp
    ((ReleaseReadyExcept.nil_iff.mpr ready).final lookup bounded final released)

/--
`LocalsReady state locals closures bigs scalars`: the values of the locals `locals` form a
`ReleaseReady` worklist: every object that they reach is uncounted or saturated, or a
single-threaded constructor
(or, when `closures = true`, a closure with fewer than `2 ^ 16` fixed arguments; when `bigs = true`,
a big number; when `scalars = true`, a string, a scalar array or an external object
of a plain class) whose count is at least the number of these locals that read
it plus the number of times the heap's object fields and fixed arguments name it.
This is the heap invariant under which the final release of each of these locals is
`ReleaseReady` (`LocalsReady.releaseReady`). The three flags default to `false`; every lemma below
holds for all their values.
-/
def LocalsReady (state : State) (locals : List Lean.FVarId)
    (closures bigs scalars : Bool := false) : Prop :=
  ReleaseReady state (locals.filterMap state.read) closures bigs scalars

/-- The release of a local of `locals` that reads a heap object is `ReleaseReady`. -/
theorem LocalsReady.releaseReady {closures bigs scalars : Bool} {state : State}
    {locals : List Lean.FVarId}
    {objectId : Lean.FVarId} {address : Address}
    (ready : LocalsReady state locals closures bigs scalars)
    (member : objectId ∈ locals) (read : state.read objectId = some (.heap address)) :
    ReleaseReady state [.heap address] closures bigs scalars :=
  ready.sub fun value => by
    by_cases same : value = .heap address
    · subst same
      rw [List.count_singleton_self]
      exact List.count_pos_iff.mpr (List.mem_filterMap.mpr ⟨objectId, member, read⟩)
    · rw [List.count_eq_zero.mpr (by simpa using same)]
      exact Nat.zero_le _

/-- A worklist reaches what every worklist whose heap values it reaches reaches. -/
theorem ReachesWith.of_roots {arrays thunks : Bool} {state : State}
    {worklist worklist' : List Value}
    {address : Address}
    (roots : ∀ target, Value.heap target ∈ worklist' →
      ReachesWith arrays thunks state worklist target)
    (reaches : ReachesWith arrays thunks state worklist' address) :
    ReachesWith arrays thunks state worklist address := by
  induction reaches with
  | root member => exact roots _ member
  | field _ lookup single payload member reaches =>
    exact .field reaches lookup single payload member
  | closureField _ lookup single payload member reaches =>
    exact .closureField reaches lookup single payload member
  | element _ lookup single payload member reaches =>
    exact .element reaches lookup single payload member

/-- `Reaches` depends on the state only through its heap. -/
theorem ReachesWith.of_heap_eq {arrays thunks : Bool} {state state' : State} {worklist : List Value}
    {address : Address}
    (heap_eq : state'.heap = state.heap)
    (reaches : ReachesWith arrays thunks state' worklist address) :
    ReachesWith arrays thunks state worklist address := by
  induction reaches with
  | root member => exact .root member
  | field _ lookup single payload member reaches =>
    exact .field reaches (by rw [← heap_eq]; exact lookup) single payload member
  | closureField _ lookup single payload member reaches =>
    exact .closureField reaches (by rw [← heap_eq]; exact lookup) single payload member
  | element _ lookup single payload member reaches =>
    exact .element reaches (by rw [← heap_eq]; exact lookup) single payload member

/-- `ReleaseReady` depends on the state only through its heap and its allocation frontier. -/
theorem ReleaseReady.of_heap_eq {closures bigs scalars arrays thunks : Bool} {state state' : State}
    {worklist : List Value}
    (ready : ReleaseReady state worklist closures bigs scalars arrays thunks)
    (heap_eq : state'.heap = state.heap)
    (next_eq : state'.next = state.next) :
    ReleaseReady state' worklist closures bigs scalars arrays thunks := by
  have refs : ∀ address,
      state'.heapRefs address arrays thunks = state.heapRefs address arrays thunks := by
    intro address
    unfold State.heapRefs
    rw [heap_eq, next_eq]
  intro address reaches
  obtain ⟨object, lookup, counted⟩ := ready address (ReachesWith.of_heap_eq heap_eq reaches)
  refine ⟨object, by rw [heap_eq]; exact lookup, ?_⟩
  rw [refs]
  exact counted

/-- `ReleaseReady` survives adding values that name no heap object to the worklist. -/
theorem ReleaseReady.append_unnamed {closures bigs scalars arrays thunks : Bool} {state : State}
    {worklist : List Value}
    (ready : ReleaseReady state worklist closures bigs scalars arrays thunks) {extra : List Value}
    (unnamed : ∀ address, Value.heap address ∉ extra) :
    ReleaseReady state (extra ++ worklist) closures bigs scalars arrays thunks := by
  intro address reaches
  obtain ⟨object, lookup, counted⟩ :=
    ready address (ReachesWith.of_roots (fun target member =>
      .root ((List.mem_append.mp member).resolve_left (unnamed target))) reaches)
  refine ⟨object, lookup, ?_⟩
  rw [List.count_append, List.count_eq_zero.mpr (unnamed address), Nat.zero_add]
  exact counted

/-- `ReleaseReadyExcept cells` survives every step of `SynchronousReleaseStep` on a heap below
the allocation frontier. -/
theorem ReleaseReadyExcept.step {closures bigs scalars arrays thunks : Bool} {cells : List Address}
    {state state' : State}
    {worklist worklist' : List Value}
    (ready : ReleaseReadyExcept cells state worklist closures bigs scalars arrays thunks)
    (bounded : state.HeapBelowNext)
    (step : SynchronousReleaseStep worklist state worklist' state') :
    ReleaseReadyExcept cells state' worklist' closures bigs scalars arrays thunks := by
  cases step with
  | tagged | uncounted => exact ready.tail
  | nonfinal lookup decrement => exact ready.nonfinal lookup decrement
  | final lookup final children => exact ready.final lookup bounded final children

/-- `ReleaseReady` survives every step of `SynchronousReleaseStep` on a heap below the
allocation frontier: the worklist after the step is `ReleaseReady` in the state after it. -/
theorem ReleaseReady.step {closures bigs scalars arrays thunks : Bool} {state state' : State}
    {worklist worklist' : List Value}
    (ready : ReleaseReady state worklist closures bigs scalars arrays thunks)
    (bounded : state.HeapBelowNext)
    (step : SynchronousReleaseStep worklist state worklist' state') :
    ReleaseReady state' worklist' closures bigs scalars arrays thunks :=
  ReleaseReadyExcept.nil_iff.mp ((ReleaseReadyExcept.nil_iff.mpr ready).step bounded step)

/-- `ReleaseReadyExcept cells` survives every run of `SynchronousRelease` from a heap below the
allocation frontier. -/
theorem ReleaseReadyExcept.release {closures bigs scalars arrays thunks : Bool}
    {cells : List Address}
    {state state' : State}
    {worklist worklist' : List Value}
    (ready : ReleaseReadyExcept cells state worklist closures bigs scalars arrays thunks)
    (bounded : state.HeapBelowNext)
    (release : SynchronousRelease worklist state worklist' state') :
    ReleaseReadyExcept cells state' worklist' closures bigs scalars arrays thunks := by
  induction release with
  | refl => exact ready
  | tail step _ next => exact next (ready.step bounded step) (step.preserves_heapBelowNext bounded)

/-- `ReleaseReady` survives every run of `SynchronousRelease` from a heap below the allocation
frontier: the worklist where the run stops is `ReleaseReady` in the state where it stops. -/
theorem ReleaseReady.release {closures bigs scalars arrays thunks : Bool} {state state' : State}
    {worklist worklist' : List Value}
    (ready : ReleaseReady state worklist closures bigs scalars arrays thunks)
    (bounded : state.HeapBelowNext)
    (release : SynchronousRelease worklist state worklist' state') :
    ReleaseReady state' worklist' closures bigs scalars arrays thunks :=
  ReleaseReadyExcept.nil_iff.mp ((ReleaseReadyExcept.nil_iff.mpr ready).release bounded release)

/-- A release step on a worklist is the same step on the worklist followed by `rest`. -/
theorem SynchronousReleaseStep.append {worklist worklist' : List Value} {state state' : State}
    (step : SynchronousReleaseStep worklist state worklist' state') (rest : List Value) :
    SynchronousReleaseStep (worklist ++ rest) state (worklist' ++ rest) state' := by
  cases step with
  | tagged => exact .tagged _ _ _
  | uncounted lookup references => exact .uncounted lookup references
  | nonfinal lookup decrement => exact .nonfinal lookup decrement
  | final lookup final children =>
    rw [List.cons_append, List.append_assoc]
    exact .final lookup final children

/-- A release run of a worklist is the same run of the worklist followed by `rest`, which it
leaves to the end. -/
theorem SynchronousRelease.append {worklist worklist' : List Value} {state state' : State}
    (release : SynchronousRelease worklist state worklist' state') (rest : List Value) :
    SynchronousRelease (worklist ++ rest) state (worklist' ++ rest) state' := by
  induction release with
  | refl => exact .refl _ _
  | tail step _ next => exact .tail (step.append rest) next

/-- `ReleaseReady` after the count of a reached single-threaded object is replaced by the
saturated count or by a single-threaded count `references'`, for a worklist `worklist'` whose heap
values the old worklist reaches and that names every other object at most as often as the old one.
A single-threaded `references'` must cover the occurrences of the object in `worklist'` together
with the references of the heap to it; a saturated object is never released. -/
theorem ReleaseReady.replaceCount {closures bigs scalars : Bool} {state : State}
    {worklist worklist' : List Value}
    {address : Address} {object : HeapObject} {references : Nat} {replacement : RefCount}
    (ready : ReleaseReady state worklist closures bigs scalars)
    (lookup : state.heap address = some object)
    (single : object.header.references = .singleThreaded references)
    (roots : ∀ target, Value.heap target ∈ worklist' → Reaches state worklist target)
    (others : ∀ target, target ≠ address →
      worklist'.count (.heap target) ≤ worklist.count (.heap target))
    (self : replacement = .stuck ∨ ∃ references', replacement = .singleThreaded references' ∧
      worklist'.count (.heap address) + state.heapRefs address ≤ references') :
    ReleaseReady (state.replaceObject address (object.withReferences replacement))
      worklist' closures bigs scalars := by
  have reachesOf :
      ∀ {target : Address},
        Reaches (state.replaceObject address
            (object.withReferences replacement)) worklist' target →
          Reaches state worklist target := by
    intro target reaches
    induction reaches with
    | root member => exact roots _ member
    | @field holder target holderObject holderFields _ _ _ holderLookup holderSingle
        holderPayload member reaches =>
      by_cases same : holder = address
      · subst same
        simp only [State.replaceObject, Heap.insert_self, Option.some.injEq] at holderLookup
        subst holderLookup
        exact .field reaches lookup (.inr ⟨_, single⟩) holderPayload member
      · simp only [State.replaceObject, Heap.insert, same, ↓reduceIte] at holderLookup
        exact .field reaches holderLookup holderSingle holderPayload member
    | @closureField holder target holderObject _ _ _ _ holderLookup holderSingle
        holderPayload member reaches =>
      by_cases same : holder = address
      · subst same
        simp only [State.replaceObject, Heap.insert_self, Option.some.injEq] at holderLookup
        subst holderLookup
        exact .closureField reaches lookup (.inr ⟨_, single⟩) holderPayload member
      · simp only [State.replaceObject, Heap.insert, same, ↓reduceIte] at holderLookup
        exact .closureField reaches holderLookup holderSingle holderPayload member
    | element _ _ _ held => cases held
  intro target reaches
  obtain ⟨targetObject, targetLookup, targetCounted⟩ := ready target (reachesOf reaches)
  have refs :
      (state.replaceObject address
          (object.withReferences replacement)).heapRefs target =
        state.heapRefs target :=
    State.heapRefs_replaceObject lookup rfl
  by_cases same : target = address
  · subst same
    obtain rfl : object = targetObject := Option.some.inj (lookup.symm.trans targetLookup)
    have cascades : object.payload.Cascades closures bigs scalars := by
      rcases targetCounted with uncounted | stuck | ⟨_, _, cascades, _⟩
      · rw [single] at uncounted
        cases uncounted
      · rw [single] at stuck
        cases stuck
      · exact cascades
    rcases self with rfl | ⟨references', rfl, self⟩
    · exact ⟨object.withReferences .stuck, by simp [State.replaceObject], .inr (.inl rfl)⟩
    refine ⟨object.withReferences (.singleThreaded references'), by
      simp [State.replaceObject], .inr (.inr ⟨references', rfl, cascades, ?_⟩)⟩
    rw [refs]
    exact self
  · refine ⟨targetObject, by simpa [State.replaceObject, Heap.insert, same] using targetLookup,
      targetCounted.imp id <| Or.imp id fun ⟨count', single', cascades', bound'⟩ =>
        ⟨count', single', cascades', ?_⟩⟩
    rw [refs]
    have := others target same
    omega

/-- `ReleaseReady` after the count of a reached single-threaded object is replaced by
`references'`, for a worklist `worklist'` whose heap values the old worklist reaches, that names
every other object at most as often as the old one, and whose occurrences of the object together
with the references of the heap to it are at most `references'`. -/
theorem ReleaseReady.replaceReferences {closures bigs scalars : Bool} {state : State}
    {worklist worklist' : List Value}
    {address : Address} {object : HeapObject} {references references' : Nat}
    (ready : ReleaseReady state worklist closures bigs scalars)
    (lookup : state.heap address = some object)
    (single : object.header.references = .singleThreaded references)
    (roots : ∀ target, Value.heap target ∈ worklist' → Reaches state worklist target)
    (others : ∀ target, target ≠ address →
      worklist'.count (.heap target) ≤ worklist.count (.heap target))
    (self : worklist'.count (.heap address) + state.heapRefs address ≤ references') :
    ReleaseReady
      (state.replaceObject address (object.withReferences (.singleThreaded references')))
      worklist' closures bigs scalars :=
  ready.replaceCount lookup single roots others (.inr ⟨references', rfl, self⟩)

/-- `ReleaseReady` after an increment by `count` of an object that the worklist reaches, with
`count` more occurrences of the object in the worklist. A single-threaded count without room
for `count` saturates to `RefCount.stuck`. -/
theorem ReleaseReady.increment {closures bigs scalars : Bool} {state : State}
    {worklist : List Value}
    {address : Address} {object : HeapObject} {count : Nat}
    (ready : ReleaseReady state worklist closures bigs scalars)
    (reached : Reaches state worklist address)
    (lookup : state.heap address = some object) :
    ReleaseReady
      (state.replaceObject address
        (object.withReferences (object.header.references.increment count)))
      (List.replicate count (.heap address) ++ worklist) closures bigs scalars := by
  have roots : ∀ target, Value.heap target ∈ List.replicate count (.heap address) ++ worklist →
      Reaches state worklist target := by
    intro target member
    rcases List.mem_append.mp member with inReplicate | inWorklist
    · obtain rfl : target = address := Value.heap.inj (List.mem_replicate.mp inReplicate).2
      exact reached
    · exact .root inWorklist
  have others : ∀ target, target ≠ address →
      (List.replicate count (Value.heap address) ++ worklist).count (.heap target) =
        worklist.count (.heap target) := by
    intro target different
    rw [List.count_append, List.count_replicate]
    simp [Ne.symm different]
  obtain ⟨found, foundLookup, counted⟩ := ready address reached
  obtain rfl : found = object := Option.some.inj (foundLookup.symm.trans lookup)
  have unchanged : (found.header.references = .uncounted ∨ found.header.references = .stuck) →
      ReleaseReady
        (state.replaceObject address
          (found.withReferences (found.header.references.increment count)))
        (List.replicate count (.heap address) ++ worklist) closures bigs scalars := by
    intro kept
    have same : found.header.references.increment count = found.header.references := by
      rcases kept with kept | kept <;> rw [kept] <;> rfl
    rw [same, State.replaceObject_withReferences_self lookup]
    intro target reaches
    obtain ⟨targetObject, targetLookup, targetCounted⟩ := ready target (reaches.of_roots roots)
    refine ⟨targetObject, targetLookup, ?_⟩
    by_cases equal : target = address
    · subst equal
      obtain rfl : targetObject = found := Option.some.inj (targetLookup.symm.trans lookup)
      exact kept.elim .inl (.inr ∘ .inl)
    · rw [others target equal]
      exact targetCounted
  rcases counted with uncounted | stuck | ⟨references, single, _, bound⟩
  · exact unchanged (.inl uncounted)
  · exact unchanged (.inr stuck)
  refine ready.replaceCount lookup single roots
    (fun target different => Nat.le_of_eq (others target different)) ?_
  rw [single]
  by_cases room : references + count < 2 ^ 31
  · refine .inr ⟨references + count, by simp only [RefCount.increment, room, ↓reduceIte], ?_⟩
    rw [List.count_append, List.count_replicate_self]
    omega
  · exact .inl (by simp only [RefCount.increment, room, ↓reduceIte])

/-- Allocating an object adds the references of its payload to `heapRefs`. -/
theorem State.heapRefs_allocate {state : State} {object : HeapObject} (address : Address) :
    (state.allocate object).1.heapRefs address =
      state.heapRefs address + object.payload.refsTo address := by
  unfold State.heapRefs
  simp only [State.allocate, List.range_succ, List.map_append, List.sum_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Heap.insert_self]
  congr 1
  congr 1
  apply List.map_congr_left
  intro holder member
  have different : holder ≠ state.next := Nat.ne_of_lt (List.mem_range.mp member)
  simp [Heap.insert, different]

/-- Every object field of a constructor and every fixed argument of a closure of the heap (the
values that `Payload.refsTo` counts) names an address below the frontier. -/
def State.FieldsBelowNext (state : State) : Prop :=
  ∀ {holder address : Address} {object : HeapObject},
    state.heap holder = some object → 0 < object.payload.refsTo address → address < state.next

/-- No object of a heap whose fields name only addresses below its frontier names the
frontier. -/
theorem State.heapRefs_next {state : State} (fields : state.FieldsBelowNext) :
    state.heapRefs state.next = 0 := by
  have zero : ∀ terms : List Nat, (∀ term ∈ terms, term = 0) → terms.sum = 0 := by
    intro terms
    induction terms with
    | nil => intro _; rfl
    | cons term terms rest =>
      intro allZero
      rw [List.sum_cons, allZero term (List.mem_cons_self ..),
        rest fun other member => allZero other (List.mem_cons_of_mem _ member)]
  apply zero
  intro term member
  obtain ⟨holder, _, rfl⟩ := List.mem_map.mp member
  split
  · next object lookup =>
    exact Nat.eq_zero_of_not_pos fun named => Nat.lt_irrefl _ (fields lookup named)
  · rfl

/-- `ReleaseReady` after the allocation of a constructor whose object fields leave the
worklist: the fresh object, of count 1, joins the worklist in their place, on a heap below its
frontier whose fields name only addresses below it. -/
theorem ReleaseReady.allocateConstructor {closures bigs scalars : Bool} {state : State}
    {worklist objectFields : List Value} {info : Lean.Compiler.LCNF.CtorInfo}
    (ready : ReleaseReady state (objectFields ++ worklist) closures bigs scalars)
    (bounded : state.HeapBelowNext)
    (fields : state.FieldsBelowNext) :
    ReleaseReady (state.allocateConstructor info objectFields).1
      (.heap state.next :: worklist) closures bigs scalars := by
  have notNamed : ∀ {values : List Value},
      (∀ address, Value.heap address ∈ values → Value.heap address ∈ objectFields ++ worklist) →
        Value.heap state.next ∉ values := by
    intro values names named
    obtain ⟨object, lookup, _⟩ := ready state.next (.root (names _ named))
    exact Nat.lt_irrefl _ (bounded _ object lookup)
  have reachesOf :
      ∀ {target : Address},
        Reaches (state.allocateConstructor info objectFields).1 (.heap state.next :: worklist)
            target →
          target = state.next ∨ Reaches state (objectFields ++ worklist) target := by
    intro target reaches
    induction reaches with
    | root member =>
      rcases List.mem_cons.mp member with same | inWorklist
      · exact .inl (Value.heap.inj same)
      · exact .inr (.root (List.mem_append_right _ inWorklist))
    | @field holder target holderObject holderFields _ _ _ holderLookup holderSingle
        holderPayload member reaches =>
      by_cases same : holder = state.next
      · subst same
        simp only [State.allocateConstructor_lookup, Option.some.injEq] at holderLookup
        subst holderLookup
        simp only [HeapObject.initialConstructor, Payload.constructor.injEq] at holderPayload
        obtain ⟨rfl, -, -⟩ := holderPayload
        exact .inr (.root (List.mem_append_left _ member))
      · have lookup : state.heap holder = some holderObject := by
          simpa [State.allocateConstructor, State.allocate, Heap.insert, same] using holderLookup
        rcases reaches with equal | reached
        · exact absurd equal same
        · exact .inr (.field reached lookup holderSingle holderPayload member)
    | @closureField holder target holderObject _ _ _ _ holderLookup holderSingle
        holderPayload member reaches =>
      by_cases same : holder = state.next
      · subst same
        simp only [State.allocateConstructor_lookup, Option.some.injEq] at holderLookup
        subst holderLookup
        simp [HeapObject.initialConstructor] at holderPayload
      · have lookup : state.heap holder = some holderObject := by
          simpa [State.allocateConstructor, State.allocate, Heap.insert, same] using holderLookup
        rcases reaches with equal | reached
        · exact absurd equal same
        · exact .inr (.closureField reached lookup holderSingle holderPayload member)
    | element _ _ _ held => cases held
  have refs : ∀ target,
      (state.allocateConstructor info objectFields).1.heapRefs target =
        state.heapRefs target + objectFields.count (.heap target) :=
    fun target => State.heapRefs_allocate target
  intro target reaches
  rcases reachesOf reaches with rfl | reached
  · refine ⟨HeapObject.initialConstructor info objectFields,
      State.allocateConstructor_lookup .., .inr (.inr ⟨1, rfl, .inl ⟨_, _, _, rfl⟩, ?_⟩)⟩
    have inWorklist := List.count_eq_zero.mpr
      (notNamed (values := worklist) fun _ member => List.mem_append_right _ member)
    have inFields := List.count_eq_zero.mpr
      (notNamed (values := objectFields) fun _ member => List.mem_append_left _ member)
    have nothing := State.heapRefs_next fields
    rw [refs, List.count_cons_self]
    omega
  · obtain ⟨object, lookup, counted⟩ := ready target reached
    have different : target ≠ state.next := Nat.ne_of_lt (bounded _ _ lookup)
    refine ⟨object, by simp [State.allocateConstructor, State.allocate, Heap.insert, different,
      lookup], counted.imp id <| Or.imp id fun ⟨references, single, cascades, bound⟩ =>
        ⟨references, single, cascades, ?_⟩⟩
    have once : (Value.heap state.next :: worklist).count (.heap target) =
        worklist.count (.heap target) := by
      simp [Ne.symm different]
    rw [List.count_append] at bound
    rw [refs, once]
    omega

/-- `LocalsReady` depends on the order of the locals only up to permutation. -/
theorem LocalsReady.perm {closures bigs scalars : Bool} {state : State}
    {locals locals' : List Lean.FVarId}
    (ready : LocalsReady state locals closures bigs scalars) (perm : locals.Perm locals') :
    LocalsReady state locals' closures bigs scalars :=
  ReleaseReady.perm ready (perm.filterMap _)

/-- `LocalsReady` survives dropping locals. -/
theorem LocalsReady.sublist {closures bigs scalars : Bool} {state : State}
    {locals locals' : List Lean.FVarId}
    (ready : LocalsReady state locals closures bigs scalars) (sublist : locals'.Sublist locals) :
    LocalsReady state locals' closures bigs scalars :=
  ReleaseReady.sub ready fun value => (sublist.filterMap _).count_le value

/-- **The decrement keeps the other locals ready.** For every count of the object: when the
local `objectId` heads the locals and reads `value`, every release run
`SynchronousRelease [value] state rest later` of that value from a heap below its frontier (one
non-final step at a count above 1, the cascade at count 1, nothing for a tagged value), whatever
it leaves on the worklist (`rest`, for example the fields past the count of a known decrement),
leaves the other locals `LocalsReady` in `later`. -/
theorem LocalsReady.release {closures bigs scalars : Bool} {state later : State}
    {locals : List Lean.FVarId}
    {objectId : Lean.FVarId} {value : Value} {rest : List Value}
    (ready : LocalsReady state (objectId :: locals) closures bigs scalars)
    (bounded : state.HeapBelowNext)
    (read : state.read objectId = some value)
    (release : SynchronousRelease [value] state rest later) :
    LocalsReady later locals closures bigs scalars := by
  have values : (objectId :: locals).filterMap state.read =
      [value] ++ locals.filterMap state.read := by
    simp [read]
  unfold LocalsReady at ready ⊢
  rw [values] at ready
  have reads : later.read = state.read := funext release.preserves_read
  rw [reads]
  exact (ready.release bounded (release.append _)).sub fun item =>
    (List.sublist_append_right rest _).count_le item

/-- A write of a local that is not one of `others` keeps the values of `others`. -/
theorem State.filterMap_read_write {state : State} {others : List Lean.FVarId}
    {writtenId : Lean.FVarId} {value : Value}
    (fresh : ∀ other ∈ others, other.name ≠ writtenId.name) :
    others.filterMap (state.write writtenId value).read = others.filterMap state.read := by
  induction others with
  | nil => rfl
  | cons other others rest =>
    rw [List.filterMap_cons, List.filterMap_cons,
      State.read_write_of_name_ne _ _ _ _ (fresh other (List.mem_cons_self ..)),
      rest fun other member => fresh other (List.mem_cons_of_mem _ member)]

/-- A write of a local that is not one of the locals keeps them `LocalsReady`. -/
theorem LocalsReady.write {closures bigs scalars : Bool} {state : State} {locals : List Lean.FVarId}
    {writtenId : Lean.FVarId} {value : Value}
    (ready : LocalsReady state locals closures bigs scalars)
    (fresh : ∀ other ∈ locals, other.name ≠ writtenId.name) :
    LocalsReady (state.write writtenId value) locals closures bigs scalars := by
  unfold LocalsReady
  rw [State.filterMap_read_write fresh]
  exact ReleaseReady.of_heap_eq ready rfl rfl

/-- **A projection keeps the locals ready and its result reached.** `let y := x.i` (`oproj`) on
a value that the locals reach, a single-threaded or saturated object, writes `y` with an object
field of it.
When `y` is not one of the locals, the locals stay `LocalsReady`, and the field, if a heap object,
is reached by them, which is what `LocalsReady.increment` asks for the `inc y` that makes `y`
owned. `x` itself need not be one of the locals: a borrowed `x` whose value they reach is
enough. An uncounted (persistent) object is excluded by `single`. -/
theorem LocalsReady.projection {closures bigs scalars : Bool} {state : State}
    {locals : List Lean.FVarId}
    {resultId : Lean.FVarId} {index : Nat} {object result : Value}
    (ready : LocalsReady state locals closures bigs scalars)
    (reached : ∀ address, object = .heap address →
      Reaches state (locals.filterMap state.read) address)
    (single : ∀ address found, object = .heap address → state.heap address = some found →
      found.header.references.SingleOrStuck)
    (projection : ObjectProjection index object state state result)
    (fresh : ∀ other ∈ locals, other.name ≠ resultId.name) :
    LocalsReady (state.write resultId result) locals closures bigs scalars ∧
      ∀ address, result = .heap address →
        Reaches (state.write resultId result)
          (locals.filterMap (state.write resultId result).read) address := by
  refine ⟨ready.write fresh, fun address same => ?_⟩
  rw [State.filterMap_read_write fresh]
  cases projection with
  | constructor lookup payload field =>
    subst same
    have reachesHolder := reached _ rfl
    refine ReachesWith.of_heap_eq (state := state.write resultId _) (state' := state) rfl ?_
    exact .field reachesHolder lookup (single _ _ rfl lookup) payload (List.mem_of_getElem? field)

/-- **An increment keeps the locals ready**, with `count` more occurrences of the incremented
local: the value of `objectId` is tagged, or an object that the locals reach (an owned local, or
a borrowed field of one). -/
theorem LocalsReady.increment {closures bigs scalars : Bool} {state later : State}
    {locals : List Lean.FVarId}
    {objectId : Lean.FVarId} {value : Value} {count : Nat} {check : Bool}
    (ready : LocalsReady state locals closures bigs scalars)
    (read : state.read objectId = some value)
    (reached : ∀ address, value = .heap address →
      Reaches state (locals.filterMap state.read) address)
    (step : Increment value count check false state later) :
    LocalsReady later (List.replicate count objectId ++ locals) closures bigs scalars := by
  have values : (List.replicate count objectId ++ locals).filterMap state.read =
      List.replicate count value ++ locals.filterMap state.read := by
    rw [List.filterMap_append, List.filterMap_replicate_of_some read]
  unfold LocalsReady at ready ⊢
  cases step with
  | taggedChecked payload =>
    rw [values]
    exact ready.append_unnamed fun address member => by
      cases (List.mem_replicate.mp member).2
  | heap lookup =>
    change ReleaseReady _
      ((List.replicate count objectId ++ locals).filterMap state.read) closures bigs scalars
    rw [values]
    exact ready.increment (reached _ rfl) lookup

/-- **A constructor allocation keeps the locals ready**: when the locals `arguments`, which
read the object fields `objectFields`, precede the other locals, the fresh constructor written
to a local `objectId` that is not one of the other locals takes their place, on a heap below its
frontier whose constructors name only addresses below it. -/
theorem LocalsReady.allocateConstructor {closures bigs scalars : Bool} {state : State}
    {arguments locals : List Lean.FVarId} {objectFields : List Value}
    {info : Lean.Compiler.LCNF.CtorInfo} {objectId : Lean.FVarId}
    (ready : LocalsReady state (arguments ++ locals) closures bigs scalars)
    (bounded : state.HeapBelowNext)
    (fields : state.FieldsBelowNext)
    (values : arguments.filterMap state.read = objectFields)
    (fresh : ∀ other ∈ locals, other.name ≠ objectId.name) :
    LocalsReady
      ((state.allocateConstructor info objectFields).1.write objectId
        (state.allocateConstructor info objectFields).2)
      (objectId :: locals) closures bigs scalars := by
  unfold LocalsReady at ready ⊢
  rw [List.filterMap_append, values] at ready
  have head :
      ((state.allocateConstructor info objectFields).1.write objectId
          (state.allocateConstructor info objectFields).2).read objectId =
        some (.heap state.next) := by
    simp [State.read_write, State.allocateConstructor]
  rw [List.filterMap_cons_some head, State.filterMap_read_write fresh]
  exact ReleaseReady.of_heap_eq (ready.allocateConstructor bounded fields) rfl rfl

/-- A path of object fields and fixed arguments survives replacing an object of the heap by one
with the same payload whose count is single-threaded or saturated when the old one was. -/
theorem ReachesWith.replaceObject {state : State} {worklist : List Value} {target address : Address}
    {object replacement : HeapObject}
    (reaches : Reaches state worklist target) (lookup : state.heap address = some object)
    (payload : replacement.payload = object.payload)
    (single : object.header.references.SingleOrStuck →
      replacement.header.references.SingleOrStuck) :
    Reaches (state.replaceObject address replacement) worklist target := by
  induction reaches with
  | root member => exact .root member
  | @field holder _ holderObject _ _ _ _ holderLookup holderSingle holderPayload member
      reaches =>
    by_cases same : holder = address
    · subst same
      obtain rfl : holderObject = object := Option.some.inj (holderLookup.symm.trans lookup)
      exact .field reaches (by simp [State.replaceObject]) (single holderSingle)
        (payload.trans holderPayload) member
    · exact .field reaches (by simpa [State.replaceObject, Heap.insert, same] using holderLookup)
        holderSingle holderPayload member
  | @closureField holder _ holderObject _ _ _ _ holderLookup holderSingle holderPayload member
      reaches =>
    by_cases same : holder = address
    · subst same
      obtain rfl : holderObject = object := Option.some.inj (holderLookup.symm.trans lookup)
      exact .closureField reaches (by simp [State.replaceObject]) (single holderSingle)
        (payload.trans holderPayload) member
    · exact .closureField reaches
        (by simpa [State.replaceObject, Heap.insert, same] using holderLookup)
        holderSingle holderPayload member
  | element _ _ _ held => cases held

/-- Every object of the heap has a single-threaded or saturated count: none is uncounted
(persistent) or thread-shared. -/
def State.SingleOrStuckHeap (state : State) : Prop :=
  ∀ address object, state.heap address = some object → object.header.references.SingleOrStuck

/-- Every object of the heap has a single-threaded count: none is uncounted (persistent),
thread-shared or saturated. -/
def State.SingleThreadedHeap (state : State) : Prop :=
  ∀ address object, state.heap address = some object →
    ∃ references, object.header.references = .singleThreaded references

/-- A heap of single-threaded objects is a heap of single-threaded or saturated ones. -/
theorem State.SingleThreadedHeap.singleOrStuck {state : State}
    (single : state.SingleThreadedHeap) : state.SingleOrStuckHeap :=
  fun address object lookup => .inr (single address object lookup)

/-- Replacing an object by one whose count meets `counts` keeps every object's count meeting
`counts`. -/
theorem State.replaceObject_counts {counts : RefCount → Prop} {state : State} {address : Address}
    {replacement : HeapObject}
    (all : ∀ address object, state.heap address = some object → counts object.header.references)
    (counted : counts replacement.header.references) :
    ∀ candidate found, (state.replaceObject address replacement).heap candidate = some found →
      counts found.header.references := by
  intro candidate found lookup
  by_cases same : candidate = address
  · subst same
    simp only [State.replaceObject, Heap.insert_self, Option.some.injEq] at lookup
    subst lookup
    exact counted
  · exact all candidate found (by simpa [State.replaceObject, Heap.insert, same] using lookup)

/-- Replacing an object by a saturated or single-threaded one keeps every object single-threaded
or saturated. -/
theorem State.SingleOrStuckHeap.replaceCounted {state : State} {address : Address}
    {replacement : HeapObject} (single : state.SingleOrStuckHeap)
    (counted : replacement.header.references.SingleOrStuck) :
    (state.replaceObject address replacement).SingleOrStuckHeap :=
  State.replaceObject_counts (counts := RefCount.SingleOrStuck) single counted

/-- Replacing an object by a single-threaded one keeps every object single-threaded. -/
theorem State.SingleThreadedHeap.replaceObject {state : State} {address : Address}
    {replacement : HeapObject} (single : state.SingleThreadedHeap) (references : Nat)
    (counted : replacement.header.references = .singleThreaded references) :
    (state.replaceObject address replacement).SingleThreadedHeap :=
  State.replaceObject_counts (counts := (∃ references, · = .singleThreaded references)) single
    ⟨references, counted⟩

/-- Replacing an object by a single-threaded one keeps every object single-threaded or
saturated. -/
theorem State.SingleOrStuckHeap.replaceObject {state : State} {address : Address}
    {replacement : HeapObject} (single : state.SingleOrStuckHeap) (references : Nat)
    (counted : replacement.header.references = .singleThreaded references) :
    (state.replaceObject address replacement).SingleOrStuckHeap :=
  single.replaceCounted (.inr ⟨references, counted⟩)

/-- Every step of `SynchronousReleaseStep` keeps every object single-threaded or saturated: a
non-final decrement lowers a single-threaded count and keeps a saturated one, a final one erases
the object. -/
theorem SynchronousReleaseStep.singleOrStuckHeap {worklist worklist' : List Value}
    {state state' : State} (step : SynchronousReleaseStep worklist state worklist' state')
    (single : state.SingleOrStuckHeap) : state'.SingleOrStuckHeap := by
  cases step with
  | tagged | uncounted => exact single
  | nonfinal lookup decrement =>
    rcases single _ _ lookup with stuck | ⟨current, counted⟩
    · rw [stuck] at decrement
      simp only [RefCount.decrementNonfinal, Option.some.injEq] at decrement
      subst decrement
      exact single.replaceCounted (.inl rfl)
    rw [counted] at decrement
    rcases current with _ | _ | current
    · simp [RefCount.decrementNonfinal] at decrement
    · simp [RefCount.decrementNonfinal] at decrement
    · simp only [RefCount.decrementNonfinal, Option.some.injEq] at decrement
      subst decrement
      exact single.replaceObject (current + 1) rfl
  | final lookup =>
    intro candidate found foundLookup
    exact single candidate found (State.eraseObject_heap_some foundLookup).2

/-- Every `SynchronousRelease` keeps every object single-threaded or saturated. -/
theorem SynchronousRelease.singleOrStuckHeap {worklist worklist' : List Value}
    {state state' : State} (release : SynchronousRelease worklist state worklist' state')
    (single : state.SingleOrStuckHeap) : state'.SingleOrStuckHeap := by
  induction release with
  | refl => exact single
  | tail step _ rest => exact rest (step.singleOrStuckHeap single)

/-- A nonpersistent increment keeps every object single-threaded or saturated: a single-threaded
count without room saturates. -/
theorem Increment.singleOrStuckHeap {value : Value} {count : Nat} {check : Bool}
    {state later : State} (step : Increment value count check false state later)
    (single : state.SingleOrStuckHeap) :
    later.SingleOrStuckHeap := by
  cases step with
  | taggedChecked => exact single
  | heap lookup => exact single.replaceCounted ((single _ _ lookup).increment count)

/-- Replacing an object by one with the same payload keeps every field below the frontier. -/
theorem State.FieldsBelowNext.replaceObject {state : State} {address : Address}
    {object replacement : HeapObject} (fields : state.FieldsBelowNext)
    (lookup : state.heap address = some object) (payload : replacement.payload = object.payload) :
    (state.replaceObject address replacement).FieldsBelowNext := by
  intro holder target found foundLookup named
  by_cases same : holder = address
  · subst same
    simp only [State.replaceObject, Heap.insert_self, Option.some.injEq] at foundLookup
    subst foundLookup
    rw [payload] at named
    exact fields lookup named
  · exact fields (by simpa [State.replaceObject, Heap.insert, same] using foundLookup) named

/-- An allocation of an object whose fields name only addresses below the frontier keeps every
address that an object names below the frontier, which moves past the new object. -/
theorem State.FieldsBelowNext.allocate {state : State} {object : HeapObject}
    (fields : state.FieldsBelowNext)
    (roots : ∀ address, 0 < object.payload.refsTo address → address < state.next) :
    (state.allocate object).1.FieldsBelowNext := by
  intro holder address found lookup named
  have heap_eq : (state.allocate object).1.heap = state.heap.insert state.next object := rfl
  rw [heap_eq] at lookup
  show address < state.next + 1
  by_cases same : holder = state.next
  · subst same
    rw [Heap.insert_self, Option.some.injEq] at lookup
    subst lookup
    exact Nat.lt_succ_of_lt (roots address named)
  · rw [Heap.insert_other _ _ _ _ same] at lookup
    exact Nat.lt_succ_of_lt (fields lookup named)

/-- A constructor allocation whose object fields name addresses below the frontier keeps every
address that an object names below the frontier (`State.FieldsBelowNext.allocate`). -/
theorem State.FieldsBelowNext.allocateConstructor {state : State}
    {info : Lean.Compiler.LCNF.CtorInfo} {objectFields : List Value}
    (fields : state.FieldsBelowNext)
    (roots : ∀ address, Value.heap address ∈ objectFields → address < state.next) :
    (state.allocateConstructor info objectFields).1.FieldsBelowNext :=
  fields.allocate (object := HeapObject.initialConstructor info objectFields) fun address named =>
    roots address (List.count_pos_iff.mp named)

/-- Every step of `SynchronousReleaseStep` keeps every field below the frontier: it changes a
count or erases an object, and keeps the frontier. -/
theorem SynchronousReleaseStep.fieldsBelowNext {worklist worklist' : List Value}
    {state state' : State} (step : SynchronousReleaseStep worklist state worklist' state')
    (fields : state.FieldsBelowNext) : state'.FieldsBelowNext := by
  cases step with
  | tagged | uncounted => exact fields
  | nonfinal lookup => apply fields.replaceObject lookup; rfl
  | final lookup =>
    intro holder target found foundLookup named
    exact fields (State.eraseObject_heap_some foundLookup).2 named

/-- Every `SynchronousRelease` keeps every field below the frontier. -/
theorem SynchronousRelease.fieldsBelowNext {worklist worklist' : List Value}
    {state state' : State} (release : SynchronousRelease worklist state worklist' state')
    (fields : state.FieldsBelowNext) : state'.FieldsBelowNext := by
  induction release with
  | refl => exact fields
  | tail step _ rest => exact rest (step.fieldsBelowNext fields)

/-- A nonpersistent increment keeps every field below the frontier. -/
theorem Increment.fieldsBelowNext {value : Value} {count : Nat} {check : Bool}
    {state later : State} (step : Increment value count check false state later)
    (fields : state.FieldsBelowNext) : later.FieldsBelowNext := by
  cases step with
  | taggedChecked => exact fields
  | heap lookup => apply fields.replaceObject lookup; rfl

/-- A path from the object fields of a new constructor or from the rest of the worklist survives
its allocation on a heap below its frontier, from the new object in place of its fields. -/
theorem ReachesWith.allocateConstructor {state : State} {worklist objectFields : List Value}
    {info : Lean.Compiler.LCNF.CtorInfo} {target : Address} (bounded : state.HeapBelowNext)
    (reaches : Reaches state (objectFields ++ worklist) target) :
    Reaches (state.allocateConstructor info objectFields).1 (.heap state.next :: worklist)
      target := by
  induction reaches with
  | root member =>
    rcases List.mem_append.mp member with inFields | inWorklist
    · exact .field (.root (List.mem_cons_self ..)) (State.allocateConstructor_lookup ..)
        (.inr ⟨1, rfl⟩) rfl inFields
    · exact .root (List.mem_cons_of_mem _ inWorklist)
  | field _ lookup single payload member reaches =>
    exact .field reaches (by simp [State.allocateConstructor, State.allocate, Heap.insert,
      Nat.ne_of_lt (bounded _ _ lookup), lookup]) single payload member
  | closureField _ lookup single payload member reaches =>
    exact .closureField reaches (by simp [State.allocateConstructor, State.allocate, Heap.insert,
      Nat.ne_of_lt (bounded _ _ lookup), lookup]) single payload member
  | element _ _ _ held => cases held

/--
`OwnedLocalsReady owned borrowed state closures bigs scalars`: the owned locals `owned` are
`LocalsReady` (with the same flags, default `false`) on a heap below its frontier whose objects
are all single-threaded or saturated (`State.SingleOrStuckHeap`) and name only addresses below it
(`State.FieldsBelowNext`), and every borrowed local of `borrowed` that holds a heap object holds one
that the owned locals reach. It is the source fact of a counted run on owned locals: an increment of
an owned or borrowed local adds an owned copy, a projection adds a borrowed local, a constructor
replaces its owned arguments, and a decrement of an owned local drops it and forgets the borrowed
ones.
-/
def OwnedLocalsReady (owned borrowed : List Lean.FVarId) (state : State)
    (closures bigs scalars : Bool := false) : Prop :=
  LocalsReady state owned closures bigs scalars ∧ state.HeapBelowNext ∧ state.SingleOrStuckHeap ∧
    state.FieldsBelowNext ∧
      ∀ borrowedId ∈ borrowed, ∀ address, state.read borrowedId = some (.heap address) →
        Reaches state (owned.filterMap state.read) address

/--
`ArgumentsReady arguments state closures bigs scalars`: the values `arguments` form a `ReleaseReady`
worklist of `state` (with the same flags, default `false`), on a heap below its frontier whose
objects are all single-threaded or saturated (`State.SingleOrStuckHeap`) and name only addresses
below it (`State.FieldsBelowNext`). The counts and the frontier condition take in the fixed
arguments of every closure of the heap at both values of `closures` (see `ReleaseReady`). It is
the caller-side entry precondition of a counted run on owned parameters: locals that read
`arguments` are `OwnedLocalsReady` with no borrowed local (`OwnedLocalsReady.of_arguments`). It
depends on the state only through its heap and its frontier (`ArgumentsReady.of_heap_eq`).
-/
def ArgumentsReady (arguments : List Value) (state : State)
    (closures bigs scalars : Bool := false) : Prop :=
  ReleaseReady state arguments closures bigs scalars ∧ state.HeapBelowNext ∧
    state.SingleOrStuckHeap ∧ state.FieldsBelowNext

/-- `ArgumentsReady` depends on the state only through its heap and its allocation frontier. -/
theorem ArgumentsReady.of_heap_eq {closures bigs scalars : Bool} {arguments : List Value}
    {state state' : State} (ready : ArgumentsReady arguments state closures bigs scalars)
    (heap_eq : state'.heap = state.heap) (next_eq : state'.next = state.next) :
    ArgumentsReady arguments state' closures bigs scalars := by
  obtain ⟨release, below, single, fields⟩ := ready
  refine ⟨release.of_heap_eq heap_eq next_eq, fun address object lookup => ?_,
    fun address object lookup => ?_, fun lookup named => ?_⟩
  · rw [heap_eq] at lookup
    rw [next_eq]
    exact below address object lookup
  · rw [heap_eq] at lookup
    exact single address object lookup
  · rw [heap_eq] at lookup
    rw [next_eq]
    exact fields lookup named

/-- Locals whose values are `ArgumentsReady` are `OwnedLocalsReady` with no borrowed local. -/
theorem OwnedLocalsReady.of_arguments {closures bigs scalars : Bool} {owned : List Lean.FVarId}
    {state : State}
    (ready : ArgumentsReady (owned.filterMap state.read) state closures bigs scalars) :
    OwnedLocalsReady owned [] state closures bigs scalars :=
  ⟨ready.1, ready.2.1, ready.2.2.1, ready.2.2.2, fun _ member => nomatch member⟩

/-- An owned or borrowed local that holds a heap object holds one that the owned locals reach. -/
theorem OwnedLocalsReady.reached {closures bigs scalars : Bool} {owned borrowed : List Lean.FVarId}
    {state : State} {objectId : Lean.FVarId} {address : Address}
    (ready : OwnedLocalsReady owned borrowed state closures bigs scalars)
    (source : objectId ∈ owned ∨ objectId ∈ borrowed)
    (read : state.read objectId = some (.heap address)) :
    Reaches state (owned.filterMap state.read) address := by
  rcases source with member | member
  · exact .root (List.mem_filterMap.mpr ⟨objectId, member, read⟩)
  · exact ready.2.2.2.2 objectId member address read

/-- An owned local that holds a heap object holds an allocated single-threaded or saturated
one. -/
theorem OwnedLocalsReady.singleOrStuck {closures bigs scalars : Bool}
    {owned borrowed : List Lean.FVarId} {state : State} {objectId : Lean.FVarId} {address : Address}
    (ready : OwnedLocalsReady owned borrowed state closures bigs scalars)
    (member : objectId ∈ owned) (read : state.read objectId = some (.heap address)) :
    ∃ object, state.heap address = some object ∧ object.header.references.SingleOrStuck := by
  obtain ⟨object, lookup, _⟩ := ready.1 address (ready.reached (.inl member) read)
  exact ⟨object, lookup, ready.2.2.1 address object lookup⟩

/-- On a heap of single-threaded objects, an owned local that holds a heap object holds an
allocated single-threaded one. -/
theorem OwnedLocalsReady.single {closures bigs scalars : Bool} {owned borrowed : List Lean.FVarId}
    {state : State} {objectId : Lean.FVarId} {address : Address}
    (ready : OwnedLocalsReady owned borrowed state closures bigs scalars)
    (strict : state.SingleThreadedHeap) (member : objectId ∈ owned)
    (read : state.read objectId = some (.heap address)) :
    ∃ object references, state.heap address = some object ∧
      object.header.references = .singleThreaded references :=
  (ready.singleOrStuck member read).imp fun object ⟨lookup, _⟩ =>
    (strict address object lookup).imp fun _ counted => ⟨lookup, counted⟩

/-- A permutation of the owned locals keeps `OwnedLocalsReady`. -/
theorem OwnedLocalsReady.perm {closures bigs scalars : Bool}
    {owned owned' borrowed : List Lean.FVarId}
    {state : State} (ready : OwnedLocalsReady owned borrowed state closures bigs scalars)
    (perm : owned.Perm owned') : OwnedLocalsReady owned' borrowed state closures bigs scalars :=
  ⟨ready.1.perm perm, ready.2.1, ready.2.2.1, ready.2.2.2.1, fun borrowedId member address read =>
    (ready.2.2.2.2 borrowedId member address read).mono fun _ inOwned =>
      (perm.filterMap _).subset inOwned⟩

/-- **The increment step on owned locals.** `inc x n` of an owned or borrowed local `x` adds `n`
owned copies of `x` and keeps the borrowed locals reached. -/
theorem OwnedLocalsReady.increment {closures bigs scalars : Bool}
    {owned borrowed : List Lean.FVarId}
    {state later : State} {objectId : Lean.FVarId} {value : Value} {count : Nat} {check : Bool}
    (ready : OwnedLocalsReady owned borrowed state closures bigs scalars)
    (source : objectId ∈ owned ∨ objectId ∈ borrowed)
    (read : state.read objectId = some value)
    (step : Increment value count check false state later) :
    OwnedLocalsReady (List.replicate count objectId ++ owned) borrowed later
      closures bigs scalars := by
  have reached : ∀ address, value = .heap address →
      Reaches state (owned.filterMap state.read) address := by
    intro address same
    subst same
    exact ready.reached source read
  have reads : later.read = state.read :=
    funext (Increment.preserves_read _ _ _ _ _ _ step)
  have more : ∀ address, Value.heap address ∈ owned.filterMap state.read →
      Value.heap address ∈ (List.replicate count objectId ++ owned).filterMap state.read := by
    intro address member
    obtain ⟨local_, inOwned, localRead⟩ := List.mem_filterMap.mp member
    exact List.mem_filterMap.mpr ⟨local_, List.mem_append_right _ inOwned, localRead⟩
  refine ⟨LocalsReady.increment ready.1 read reached step, ?_,
    step.singleOrStuckHeap ready.2.2.1, step.fieldsBelowNext ready.2.2.2.1,
    fun borrowedId member address borrowedRead => ?_⟩
  · cases step with
    | taggedChecked => exact ready.2.1
    | heap lookup => exact State.replaceObject_heapBelowNext _ _ _ _ ready.2.1 lookup
  · rw [reads] at borrowedRead ⊢
    have reachedBefore := (ready.2.2.2.2 borrowedId member address borrowedRead).mono more
    cases step with
    | taggedChecked => exact reachedBefore
    | heap lookup =>
      exact reachedBefore.replaceObject lookup rfl fun held => held.increment count

/-- **The projection step on owned locals.** `let y := x.i` (`oproj`) of an owned or borrowed
local `x`, where `y` is not an owned local, keeps the owned locals and adds `y` to the borrowed
ones (`LocalsReady.projection`). -/
theorem OwnedLocalsReady.projection {closures bigs scalars : Bool}
    {owned borrowed : List Lean.FVarId}
    {state : State} {objectId resultId : Lean.FVarId} {index : Nat} {object result : Value}
    (ready : OwnedLocalsReady owned borrowed state closures bigs scalars)
    (source : objectId ∈ owned ∨ objectId ∈ borrowed)
    (read : state.read objectId = some object)
    (projection : ObjectProjection index object state state result)
    (fresh : ∀ other ∈ owned, other.name ≠ resultId.name) :
    OwnedLocalsReady owned (resultId :: borrowed) (state.write resultId result)
      closures bigs scalars := by
  obtain ⟨localsReady, reachedResult⟩ := LocalsReady.projection ready.1
    (fun address same => ready.reached source (same ▸ read))
    (fun address found _ lookup => ready.2.2.1 address found lookup) projection fresh
  refine ⟨localsReady, ready.2.1, ready.2.2.1, ready.2.2.2.1,
    fun borrowedId member address borrowedRead => ?_⟩
  rw [State.read_write] at borrowedRead
  split at borrowedRead
  · exact reachedResult address (Option.some.inj borrowedRead)
  · rename_i different
    have inBorrowed : borrowedId ∈ borrowed :=
      (List.mem_cons.mp member).resolve_left fun same => different (same ▸ rfl)
    rw [State.filterMap_read_write fresh]
    exact ReachesWith.of_heap_eq (state' := state) rfl
      (ready.2.2.2.2 borrowedId inBorrowed address borrowedRead)

/-- **A scalar write on owned locals.** A write of a value that is not a heap object to a local
that is not an owned local keeps the owned and borrowed locals (`LocalsReady.write`); a borrowed
local that it overwrites holds no heap object afterwards. -/
theorem OwnedLocalsReady.write {closures bigs scalars : Bool} {owned borrowed : List Lean.FVarId}
    {state : State} {writtenId : Lean.FVarId} {value : Value}
    (ready : OwnedLocalsReady owned borrowed state closures bigs scalars)
    (fresh : ∀ other ∈ owned, other.name ≠ writtenId.name)
    (scalar : ∀ address, value ≠ .heap address) :
    OwnedLocalsReady owned borrowed (state.write writtenId value) closures bigs scalars := by
  refine ⟨ready.1.write fresh, ready.2.1, ready.2.2.1, ready.2.2.2.1,
    fun borrowedId member address borrowedRead => ?_⟩
  rw [State.filterMap_read_write fresh]
  rw [State.read_write] at borrowedRead
  split at borrowedRead
  · exact absurd (Option.some.inj borrowedRead) (scalar address)
  · exact ReachesWith.of_heap_eq (state' := state) rfl
      (ready.2.2.2.2 borrowedId member address borrowedRead)

/-- **The decrement step on owned locals.** The source release of the owned local `x` heading the
owned locals leaves the others `OwnedLocalsReady` with no borrowed local, for every count of the
object and whatever the run leaves on the worklist (`LocalsReady.release`). -/
theorem OwnedLocalsReady.release {closures bigs scalars : Bool} {owned borrowed : List Lean.FVarId}
    {state later : State} {objectId : Lean.FVarId} {value : Value} {rest : List Value}
    (ready : OwnedLocalsReady (objectId :: owned) borrowed state closures bigs scalars)
    (read : state.read objectId = some value)
    (release : SynchronousRelease [value] state rest later) :
    OwnedLocalsReady owned [] later closures bigs scalars :=
  ⟨ready.1.release ready.2.1 read release, release.preserves_heapBelowNext ready.2.1,
    release.singleOrStuckHeap ready.2.2.1, release.fieldsBelowNext ready.2.2.2.1,
    fun _ member => nomatch member⟩

/-- The steps of `let x := ctor ys` on owned locals `ys` heading the owned locals, where `x` is
not one of the other owned locals, that do not look at reference counts: the locals stay
`LocalsReady` with `x` for `ys`, the heap stays below its frontier and names only addresses below
it, and the borrowed locals stay reached, through the new object. -/
theorem OwnedLocalsReady.allocateConstructor_frame {closures bigs scalars : Bool}
    {arguments owned borrowed : List Lean.FVarId} {state : State} {objectFields : List Value}
    {info : Lean.Compiler.LCNF.CtorInfo} {objectId : Lean.FVarId}
    (locals : LocalsReady state (arguments ++ owned) closures bigs scalars)
    (bounded : state.HeapBelowNext) (fields : state.FieldsBelowNext)
    (borrowedReached : ∀ borrowedId ∈ borrowed, ∀ address,
      state.read borrowedId = some (.heap address) →
        Reaches state ((arguments ++ owned).filterMap state.read) address)
    (values : arguments.filterMap state.read = objectFields)
    (fresh : ∀ other ∈ owned, other.name ≠ objectId.name) :
    LocalsReady ((state.allocateConstructor info objectFields).1.write objectId
        (state.allocateConstructor info objectFields).2) (objectId :: owned) closures bigs scalars ∧
      ((state.allocateConstructor info objectFields).1.write objectId
        (state.allocateConstructor info objectFields).2).HeapBelowNext ∧
      ((state.allocateConstructor info objectFields).1.write objectId
        (state.allocateConstructor info objectFields).2).FieldsBelowNext ∧
      ∀ borrowedId ∈ borrowed, ∀ address,
        ((state.allocateConstructor info objectFields).1.write objectId
          (state.allocateConstructor info objectFields).2).read borrowedId =
            some (.heap address) →
          Reaches ((state.allocateConstructor info objectFields).1.write objectId
              (state.allocateConstructor info objectFields).2)
            ((objectId :: owned).filterMap
              ((state.allocateConstructor info objectFields).1.write objectId
                (state.allocateConstructor info objectFields).2).read) address := by
  have roots : ∀ address, Value.heap address ∈ objectFields → address < state.next := by
    intro address member
    obtain ⟨object, lookup, _⟩ := locals address (.root (by
      rw [List.filterMap_append, values]
      exact List.mem_append_left _ member))
    exact bounded _ _ lookup
  refine ⟨LocalsReady.allocateConstructor locals bounded fields values fresh,
    State.allocate_heapBelowNext _ _ bounded, fields.allocateConstructor roots,
    fun borrowedId member address borrowedRead => ?_⟩
  · have head :
        ((state.allocateConstructor info objectFields).1.write objectId
            (state.allocateConstructor info objectFields).2).read objectId =
          some (.heap state.next) := by
      simp [State.read_write, State.allocateConstructor]
    rw [List.filterMap_cons_some head, State.filterMap_read_write fresh]
    rw [State.read_write] at borrowedRead
    split at borrowedRead
    · cases Option.some.inj borrowedRead
      exact .root (List.mem_cons_self ..)
    · have reached := borrowedReached borrowedId member address
        (by rw [State.read_allocateConstructor] at borrowedRead; exact borrowedRead)
      rw [List.filterMap_append, values] at reached
      exact ReachesWith.of_heap_eq (state' := (state.allocateConstructor info objectFields).1) rfl
        (reached.allocateConstructor bounded)

/-- **The constructor step on owned locals.** `let x := ctor ys` of owned locals `ys` heading
the owned locals, where `x` is not one of the other owned locals, replaces `ys` by `x` and keeps
the borrowed locals reached, through the new object (`LocalsReady.allocateConstructor`). -/
theorem OwnedLocalsReady.allocateConstructor {closures bigs scalars : Bool}
    {arguments owned borrowed : List Lean.FVarId} {state : State} {objectFields : List Value}
    {info : Lean.Compiler.LCNF.CtorInfo} {objectId : Lean.FVarId}
    (ready : OwnedLocalsReady (arguments ++ owned) borrowed state closures bigs scalars)
    (values : arguments.filterMap state.read = objectFields)
    (fresh : ∀ other ∈ owned, other.name ≠ objectId.name) :
    OwnedLocalsReady (objectId :: owned) borrowed
      ((state.allocateConstructor info objectFields).1.write objectId
        (state.allocateConstructor info objectFields).2) closures bigs scalars := by
  obtain ⟨locals, bounded, fields, borrowedReached⟩ :=
    allocateConstructor_frame ready.1 ready.2.1 ready.2.2.2.1 ready.2.2.2.2 values fresh
  have heap_eq :
      ((state.allocateConstructor info objectFields).1.write objectId
          (state.allocateConstructor info objectFields).2).heap =
        state.heap.insert state.next (HeapObject.initialConstructor info objectFields) :=
    rfl
  refine ⟨locals, bounded, fun address object lookup => ?_, fields, borrowedReached⟩
  · rw [heap_eq] at lookup
    by_cases same : address = state.next
    · subst same
      rw [Heap.insert_self, Option.some.injEq] at lookup
      subst lookup
      exact .inr ⟨1, rfl⟩
    · rw [Heap.insert_other _ _ _ _ same] at lookup
      exact ready.2.2.1 address object lookup

/-- A constructor of count 1 whose only object field is a constructor of count 1, at
addresses 0 and 1, with the locals `locals`. -/
def State.parentChild (locals : Lean.FVarId → Option Value) : State where
  locals := locals
  heap := fun address =>
    if address = 0 then
      some ⟨⟨.singleThreaded 1, 0, 1⟩, .constructor [.heap 1] [] []⟩
    else if address = 1 then
      some ⟨⟨.singleThreaded 1, 0, 0⟩, .constructor [] [] []⟩
    else none
  next := 2

/-- `ReleaseReady` holds of the parent of `State.parentChild`: freeing it frees the child. -/
theorem State.parentChild_releaseReady (locals : Lean.FVarId → Option Value) :
    ReleaseReady (State.parentChild locals) [.heap 0] := by
  have reached : ∀ {address}, Reaches (State.parentChild locals) [.heap 0] address →
      address = 0 ∨ address = 1 := by
    intro address reaches
    induction reaches with
    | root member =>
        simp only [List.mem_singleton, Value.heap.injEq] at member
        exact .inl member
    | field _ lookup _ payload member reaches =>
        rcases reaches with rfl | rfl
        · simp only [State.parentChild, ↓reduceIte, Option.some.injEq] at lookup
          subst lookup
          cases payload
          simp only [List.mem_singleton, Value.heap.injEq] at member
          exact .inr member
        · simp only [State.parentChild, Nat.one_ne_zero, ↓reduceIte, Option.some.injEq] at lookup
          subst lookup
          cases payload
          cases member
    | closureField _ lookup _ payload _ reaches =>
        rcases reaches with rfl | rfl <;>
          simp only [State.parentChild, Nat.one_ne_zero, reduceIte, Option.some.injEq] at lookup <;>
          subst lookup <;> cases payload
    | element _ _ _ held => cases held
  intro address reaches
  rcases reached reaches with rfl | rfl
  · exact ⟨_, rfl, .inr (.inr ⟨1, rfl, .inl ⟨[.heap 1], [], [], rfl⟩,
      show _ + (State.parentChild fun _ => none).heapRefs 0 ≤ 1 by decide⟩)⟩
  · exact ⟨_, rfl, .inr (.inr ⟨1, rfl, .inl ⟨[], [], [], rfl⟩,
      show _ + (State.parentChild fun _ => none).heapRefs 1 ≤ 1 by decide⟩)⟩

/-- The release of the parent of `State.parentChild` frees both objects, the child after the
parent. -/
theorem State.parentChild_release (locals : Lean.FVarId → Option Value) :
    SynchronousRelease [.heap 0] (State.parentChild locals) []
      (((State.parentChild locals).eraseObject 0).eraseObject 1) :=
  .tail (.final (object := ⟨⟨.singleThreaded 1, 0, 1⟩, .constructor [.heap 1] [] []⟩) rfl
      .singleThreaded rfl)
    (.tail (.final (object := ⟨⟨.singleThreaded 1, 0, 0⟩, .constructor [] [] []⟩) rfl
      .singleThreaded rfl) (.refl _ _))

/-- A local `objectId` that holds the parent of `State.parentChild` is `LocalsReady`: its
release frees the parent and the child. -/
theorem State.parentChild_localsReady {locals : Lean.FVarId → Option Value}
    {objectId : Lean.FVarId} (holds : locals objectId = some (.heap 0)) :
    LocalsReady (State.parentChild locals) [objectId] := by
  have values : [objectId].filterMap (State.parentChild locals).read = [.heap 0] := by
    simp [State.read, State.parentChild, holds]
  rw [LocalsReady, values]
  exact State.parentChild_releaseReady _


/-- A worklist that is `ReleaseReady` without closures is `ReleaseReady` with closures, at every
value of `bigs`, `scalars`, `arrays` and `thunks`: allowing closures in the cascade only adds a
case. -/
theorem ReleaseReady.closures_true {closures bigs scalars arrays thunks : Bool} {state : State}
    {worklist : List Value}
    (ready : ReleaseReady state worklist closures bigs scalars arrays thunks) :
    ReleaseReady state worklist true bigs scalars arrays thunks :=
  fun address reaches => (ready address reaches).imp fun _ ⟨lookup, counts⟩ =>
    ⟨lookup, counts.imp_right <| Or.imp_right fun ⟨references, single, cascades, bound⟩ =>
      ⟨references, single, cascades.imp_right (Or.imp_left fun ⟨_, closure⟩ => ⟨rfl, closure⟩),
        bound⟩⟩

/-- `ArgumentsReady` without closures implies `ArgumentsReady` with closures, at every value of
`bigs` and `scalars`. -/
theorem ArgumentsReady.closures_true {closures bigs scalars : Bool} {arguments : List Value}
    {state : State}
    (ready : ArgumentsReady arguments state closures bigs scalars) :
    ArgumentsReady arguments state true bigs scalars :=
  ⟨ready.1.closures_true, ready.2⟩

/-- `OwnedLocalsReady` without closures implies `OwnedLocalsReady` with closures, at every value of
`bigs` and `scalars`. -/
theorem OwnedLocalsReady.closures_true {closures bigs scalars : Bool}
    {owned borrowed : List Lean.FVarId}
    {state : State} (ready : OwnedLocalsReady owned borrowed state closures bigs scalars) :
    OwnedLocalsReady owned borrowed state true bigs scalars :=
  ⟨ReleaseReady.closures_true ready.1, ready.2⟩

end CertiLean.Runtime
