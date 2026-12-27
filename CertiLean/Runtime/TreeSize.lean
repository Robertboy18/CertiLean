/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Release

/-!
# The size of the unfolding of a value

* `Heap.treeSize heap fuel value`: the objects of the unfolding of `value` in `heap` to the depth
  `fuel`, counted with multiplicity: a reference to an object counts one plus the sizes of its
  synchronous children (`Payload.synchronousChildren?`, none for an object without them); every
  other value counts none.
* `Heap.TreeSizeAtMost heap value n`: at every depth the unfolding of `value` has at most `n`
  objects. A value that reaches a cycle of children has no bound.
* `Heap.treeSize_mono`: the size grows with the depth.
* `Heap.TreeSizeAtMost.children`: the synchronous children of an object of size at most `n` have
  bounds whose sum over the children is below `n` (`1 + sum ≤ n`).
* `Heap.TreeSizeAtMost.field`: an object field of a constructor of size at most `n` has a size
  below `n`.
* `Heap.ChildrenWithin heap' heap`: every object of `heap'` has the synchronous children of the
  object at its address in `heap`. It holds for an erased object (`Heap.childrenWithin_erase`), a
  count write (`Heap.childrenWithin_withReferences`), an increment (`Increment.childrenWithin`) and
  a synchronous release (`SynchronousRelease.childrenWithin`), a reference decrement without a
  known object count (`ReferenceDecrement.childrenWithin`, the `lean_dec` of a `dec x 1 c false
  none`) and a deletion (`DeleteObject.childrenWithin`), and it composes
  (`Heap.ChildrenWithin.trans`).
* `Heap.TreeSizeAtMost.of_heap`: a heap within the children of another gives every value at most
  the size it has in the other heap.
* `ObjectProjection.treeSize`: the object field read from a value of size at most `n` has a size
  below `n`.
* `SizeCost step base position arguments state cost`: the argument at `position` has a size bound
  `n` with `step * n + base ≤ cost`, the cost relation of a body that spends `step` increments per
  object of that argument and `base` besides. `SizeCost.field`: a call on a projected field of that
  argument, in a heap within the children of the heap of the projection, has a cost relation at a
  cost at least `step` below. `SizeCost.of_bounded`: a bounded argument has a cost.
* `Heap.Ordered heap`: every child reference of an object names a smaller address (the heap of
  objects allocated in order, each referring to earlier ones); `Heap.Ordered.insert` writes an
  object whose children name smaller addresses. `Heap.Ordered.bounded`: in such a heap every value
  has a size bound.

All statements hold for every heap, value and bound.
-/

@[expose] public section

namespace CertiLean.Runtime

/-- The objects of the unfolding of `value` in `heap` to the depth `fuel`, counted with
multiplicity: a reference to an object counts one plus the sizes of its synchronous children;
every other value counts none. -/
def Heap.treeSize (heap : Heap) : Nat → Value → Nat
  | fuel + 1, .heap address =>
      match heap address with
      | some object =>
          1 + ((object.payload.synchronousChildren?.getD []).map (heap.treeSize fuel)).sum
      | none => 0
  | _, _ => 0

/-- At every depth the unfolding of `value` in `heap` has at most `n` objects. -/
def Heap.TreeSizeAtMost (heap : Heap) (value : Value) (n : Nat) : Prop :=
  ∀ fuel, heap.treeSize fuel value ≤ n

namespace Heap

/-- Pointwise smaller summands have a smaller sum. -/
theorem sum_map_le {α : Type} {f g : α → Nat} :
    ∀ (values : List α), (∀ value ∈ values, f value ≤ g value) →
      (values.map f).sum ≤ (values.map g).sum
  | [], _ => Nat.le_refl 0
  | value :: values, le => by
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (le value (List.mem_cons_self ..))
        (sum_map_le values fun other member => le other (List.mem_cons_of_mem _ member))

/-- A summand is at most the sum. -/
theorem le_sum_map {α : Type} {f : α → Nat} :
    ∀ {values : List α} {value : α}, value ∈ values → f value ≤ (values.map f).sum
  | _ :: _, _, .head _ => by simp only [List.map_cons, List.sum_cons]; omega
  | _ :: values, _, .tail _ member => by
      have := le_sum_map (f := f) member
      simp only [List.map_cons, List.sum_cons]
      omega

/-- The size of the unfolding grows with the depth. -/
theorem treeSize_mono (heap : Heap) :
    ∀ {fuel fuel' : Nat} (value : Value), fuel ≤ fuel' →
      heap.treeSize fuel value ≤ heap.treeSize fuel' value
  | 0, _, _, _ => Nat.zero_le _
  | _ + 1, 0, _, le => absurd le (by omega)
  | fuel + 1, fuel' + 1, value, le => by
      cases value with
      | heap address =>
          simp only [treeSize]
          split
          · exact Nat.add_le_add_left
              (sum_map_le _ fun child _ => treeSize_mono heap child (by omega)) 1
          · exact Nat.le_refl 0
      | tagged _ => exact Nat.le_refl 0
      | scalar _ => exact Nat.le_refl 0

/-- A monotone sequence of naturals below a bound reaches its largest value. -/
theorem exists_max_of_bounded {seq : Nat → Nat} {bound : Nat}
    (mono : ∀ {i j}, i ≤ j → seq i ≤ seq j) (below : ∀ i, seq i ≤ bound) :
    ∃ top, ∀ i, seq i ≤ seq top := by
  suffices climb : ∀ gap start, bound - seq start ≤ gap → ∃ top, ∀ i, seq i ≤ seq top from
    climb _ 0 (Nat.le_refl _)
  intro gap
  induction gap with
  | zero =>
      intro start gap
      refine ⟨start, fun i => ?_⟩
      have := below i
      have := mono (Nat.zero_le start)
      omega
  | succ gap climb =>
      intro start le
      by_cases top : ∀ i, seq i ≤ seq start
      · exact ⟨start, top⟩
      · obtain ⟨i, larger⟩ := Classical.not_forall.mp top
        exact climb i (by have := below i; omega)

/-- A depth at which every value of a list has its largest size. -/
theorem exists_depth (heap : Heap) (bound : Nat) :
    ∀ (values : List Value), (∀ value ∈ values, ∀ fuel, heap.treeSize fuel value ≤ bound) →
      ∃ top, ∀ value ∈ values, ∀ fuel, heap.treeSize fuel value ≤ heap.treeSize top value
  | [], _ => ⟨0, fun _ member => nomatch member⟩
  | value :: values, below => by
      obtain ⟨first, first_top⟩ :=
        exists_max_of_bounded (seq := fun fuel => heap.treeSize fuel value)
          (fun le => treeSize_mono heap value le) (below value (List.mem_cons_self ..))
      obtain ⟨rest, rest_top⟩ :=
        exists_depth heap bound values fun other member =>
          below other (List.mem_cons_of_mem _ member)
      refine ⟨max first rest, fun other member fuel => ?_⟩
      cases member with
      | head =>
          exact Nat.le_trans (first_top fuel) (treeSize_mono heap _ (Nat.le_max_left _ _))
      | tail _ member =>
          exact Nat.le_trans (rest_top other member fuel)
            (treeSize_mono heap _ (Nat.le_max_right _ _))

/-- **The children of an object of bounded size have bounded sizes, for every heap.** If the
unfolding of a reference to an object with synchronous children `children` has at most `n`
objects, each child has a bound, and one plus the sum of the bounds over the children is at most
`n`. -/
theorem TreeSizeAtMost.children {heap : Heap} {address : Address} {object : HeapObject}
    {children : List Value} {n : Nat} (lookup : heap address = some object)
    (children_eq : object.payload.synchronousChildren? = some children)
    (bounded : heap.TreeSizeAtMost (.heap address) n) :
    ∃ bound : Value → Nat, (∀ child ∈ children, heap.TreeSizeAtMost child (bound child)) ∧
      1 + (children.map bound).sum ≤ n := by
  have unfold : ∀ fuel,
      heap.treeSize (fuel + 1) (.heap address) = 1 + (children.map (heap.treeSize fuel)).sum := by
    intro fuel
    simp only [treeSize, lookup, children_eq, Option.getD_some]
  obtain ⟨top, top_eq⟩ := exists_depth heap n children fun child member fuel =>
    Nat.le_trans (le_sum_map member) (by have := bounded (fuel + 1); rw [unfold] at this; omega)
  exact ⟨heap.treeSize top, top_eq, by rw [← unfold]; exact bounded _⟩

/-- An object field of a constructor whose unfolding has at most `n` objects has a size below
`n`. -/
theorem TreeSizeAtMost.field {heap : Heap} {address : Address} {object : HeapObject}
    {objectFields : List Value} {usizeFields : List UInt64} {scalarBytes : List UInt8}
    {field : Value} {n : Nat} (lookup : heap address = some object)
    (payload_eq : object.payload = .constructor objectFields usizeFields scalarBytes)
    (member : field ∈ objectFields) (bounded : heap.TreeSizeAtMost (.heap address) n) :
    ∃ m, heap.TreeSizeAtMost field m ∧ m < n := by
  obtain ⟨bound, bounds, sum_le⟩ :=
    bounded.children lookup (by rw [payload_eq]; rfl)
  exact ⟨bound field, bounds field member, by have := le_sum_map (f := bound) member; omega⟩

/-- Every object of `heap'` has the synchronous children of the object at its address in
`heap`. -/
def ChildrenWithin (heap' heap : Heap) : Prop :=
  ∀ address object', heap' address = some object' →
    ∃ object, heap address = some object ∧
      object'.payload.synchronousChildren? = object.payload.synchronousChildren?

/-- `ChildrenWithin` holds for the heap itself. -/
theorem ChildrenWithin.refl (heap : Heap) : heap.ChildrenWithin heap :=
  fun _ object lookup => ⟨object, lookup, rfl⟩

/-- `ChildrenWithin` composes. -/
theorem ChildrenWithin.trans {heap heap' heap'' : Heap} (first : heap'.ChildrenWithin heap)
    (second : heap''.ChildrenWithin heap') : heap''.ChildrenWithin heap := by
  intro address object'' lookup''
  obtain ⟨object', lookup', children'⟩ := second address object'' lookup''
  obtain ⟨object, lookup, children⟩ := first address object' lookup'
  exact ⟨object, lookup, children'.trans children⟩

/-- An erased object keeps `ChildrenWithin`. -/
theorem childrenWithin_erase (heap : Heap) (address : Address) :
    (heap.erase address).ChildrenWithin heap := by
  intro candidate object lookup
  by_cases same : candidate = address
  · simp [erase, same] at lookup
  · exact ⟨object, by simpa [erase, same] using lookup, rfl⟩

/-- A count write keeps `ChildrenWithin`. -/
theorem childrenWithin_withReferences {heap : Heap} {address : Address} {object : HeapObject}
    (lookup : heap address = some object) (references : RefCount) :
    (heap.insert address (object.withReferences references)).ChildrenWithin heap := by
  intro candidate object' lookup'
  by_cases same : candidate = address
  · subst same
    cases (show some (object.withReferences references) = some object' by
      simpa [insert] using lookup')
    exact ⟨object, lookup, rfl⟩
  · exact ⟨object', by simpa [insert, same] using lookup', rfl⟩

/-- A heap within the children of `heap` gives every value at most its size in `heap`, at every
depth. -/
theorem treeSize_le_of_heap {heap heap' : Heap} (smaller : heap'.ChildrenWithin heap) :
    ∀ (fuel : Nat) (value : Value), heap'.treeSize fuel value ≤ heap.treeSize fuel value
  | 0, _ => Nat.le_refl 0
  | fuel + 1, .heap address => by
      simp only [treeSize]
      split
      · rename_i object' lookup'
        obtain ⟨object, lookup, children_eq⟩ := smaller address object' lookup'
        rw [lookup, children_eq]
        exact Nat.add_le_add_left
          (sum_map_le _ fun child _ => treeSize_le_of_heap smaller fuel child) 1
      · exact Nat.zero_le _
  | _ + 1, .tagged _ => Nat.le_refl 0
  | _ + 1, .scalar _ => Nat.le_refl 0

/-- **A size bound holds in every heap within the children of the first, for every heap.** For
instance after a count write, an increment, an erased object or a synchronous release. -/
theorem TreeSizeAtMost.of_heap {heap heap' : Heap} {value : Value} {n : Nat}
    (bounded : heap.TreeSizeAtMost value n) (smaller : heap'.ChildrenWithin heap) :
    heap'.TreeSizeAtMost value n :=
  fun fuel => Nat.le_trans (treeSize_le_of_heap smaller fuel value) (bounded fuel)

/-- A size bound holds at every larger bound. -/
theorem TreeSizeAtMost.mono {heap : Heap} {value : Value} {n n' : Nat}
    (bounded : heap.TreeSizeAtMost value n) (le : n ≤ n') : heap.TreeSizeAtMost value n' :=
  fun fuel => Nat.le_trans (bounded fuel) le

/-- Every child reference of an object names a smaller address. -/
def Ordered (heap : Heap) : Prop :=
  ∀ address object, heap address = some object →
    ∀ children, object.payload.synchronousChildren? = some children →
      ∀ child ∈ children, ∀ address', child = .heap address' → address' < address

/-- An object whose child references name addresses below `address`, written at `address`, keeps
an ordered heap ordered. -/
theorem Ordered.insert {heap : Heap} {address : Address} {object : HeapObject}
    (ordered : heap.Ordered)
    (below : ∀ children, object.payload.synchronousChildren? = some children →
      ∀ child ∈ children, ∀ address', child = .heap address' → address' < address) :
    (heap.insert address object).Ordered := by
  intro candidate object' lookup
  by_cases same : candidate = address
  · subst same
    cases (show some object = some object' by simpa [Heap.insert] using lookup)
    exact below
  · exact ordered candidate object' (by simpa [Heap.insert, same] using lookup)

/-- **In an ordered heap every value has a size bound, for every heap.** By strong induction on
the address: the children of an object at `address` have bounds by the induction hypothesis, so a
common bound `n` of them gives the bound `1 + children.length * n`. -/
theorem Ordered.bounded {heap : Heap} (ordered : heap.Ordered) :
    ∀ value, ∃ n, heap.TreeSizeAtMost value n := by
  have common : ∀ (values : List Value), (∀ value ∈ values, ∃ n, heap.TreeSizeAtMost value n) →
      ∃ n, ∀ value ∈ values, heap.TreeSizeAtMost value n := by
    intro values
    induction values with
    | nil => exact fun _ => ⟨0, fun _ member => nomatch member⟩
    | cons value values ih =>
        intro bounded
        obtain ⟨first, first_bounded⟩ := bounded value (List.mem_cons_self ..)
        obtain ⟨rest, rest_bounded⟩ :=
          ih fun other member => bounded other (List.mem_cons_of_mem _ member)
        refine ⟨max first rest, fun other member => ?_⟩
        cases member with
        | head => exact first_bounded.mono (Nat.le_max_left _ _)
        | tail _ member => exact (rest_bounded other member).mono (Nat.le_max_right _ _)
  have sum_const : ∀ (values : List Value) (n : Nat),
      (values.map fun _ => n).sum = values.length * n := by
    intro values n
    induction values with
    | nil => simp
    | cons _ values ih =>
        simp only [List.map_cons, List.sum_cons, ih, List.length_cons]
        rw [Nat.succ_mul]
        omega
  have addresses : ∀ address, ∃ n, heap.TreeSizeAtMost (.heap address) n := by
    intro address
    induction address using Nat.strongRecOn with
    | ind address ih =>
        cases lookup : heap address with
        | none => exact ⟨0, fun fuel => by cases fuel <;> simp [treeSize, lookup]⟩
        | some object =>
            let children := object.payload.synchronousChildren?.getD []
            have bounded : ∀ child ∈ children, ∃ n, heap.TreeSizeAtMost child n := by
              intro child member
              cases child_eq : object.payload.synchronousChildren? with
              | none => simp [children, child_eq] at member
              | some list =>
                  have member' : child ∈ list := by simpa [children, child_eq] using member
                  cases child with
                  | heap address' =>
                      exact ih address' (ordered address object lookup list child_eq _ member'
                        address' rfl)
                  | tagged _ => exact ⟨0, fun fuel => by cases fuel <;> exact Nat.le_refl 0⟩
                  | scalar _ => exact ⟨0, fun fuel => by cases fuel <;> exact Nat.le_refl 0⟩
            obtain ⟨n, all⟩ := common children bounded
            refine ⟨1 + children.length * n, fun fuel => ?_⟩
            cases fuel with
            | zero => exact Nat.zero_le _
            | succ fuel =>
                simp only [treeSize, lookup]
                rw [← sum_const children n]
                exact Nat.add_le_add_left
                  (sum_map_le children fun child member => all child member fuel) 1
  intro value
  cases value with
  | heap address => exact addresses address
  | tagged _ => exact ⟨0, fun fuel => by cases fuel <;> exact Nat.le_refl 0⟩
  | scalar _ => exact ⟨0, fun fuel => by cases fuel <;> exact Nat.le_refl 0⟩

end Heap

/-- An increment keeps `Heap.ChildrenWithin`. -/
theorem Increment.childrenWithin {value : Value} {count : Nat} {check persistent : Bool}
    {state state' : State} (step : Increment value count check persistent state state') :
    state'.heap.ChildrenWithin state.heap := by
  cases step with
  | persistent => exact Heap.ChildrenWithin.refl _
  | taggedChecked => exact Heap.ChildrenWithin.refl _
  | heap lookup => exact Heap.childrenWithin_withReferences lookup _

/-- A step of the synchronous release keeps `Heap.ChildrenWithin`. -/
theorem SynchronousReleaseStep.childrenWithin {worklist worklist' : List Value}
    {state state' : State} (step : SynchronousReleaseStep worklist state worklist' state') :
    state'.heap.ChildrenWithin state.heap := by
  cases step with
  | tagged => exact Heap.ChildrenWithin.refl _
  | uncounted => exact Heap.ChildrenWithin.refl _
  | nonfinal lookup => exact Heap.childrenWithin_withReferences lookup _
  | final => exact Heap.childrenWithin_erase _ _

/-- A synchronous release keeps `Heap.ChildrenWithin`. -/
theorem SynchronousRelease.childrenWithin {worklist worklist' : List Value}
    {state state' : State} (release : SynchronousRelease worklist state worklist' state') :
    state'.heap.ChildrenWithin state.heap := by
  induction release with
  | refl => exact Heap.ChildrenWithin.refl _
  | tail step _ within => exact step.childrenWithin.trans within

/-- A reference decrement without a known object count keeps `Heap.ChildrenWithin`. -/
theorem ReferenceDecrement.childrenWithin {value : Value} {count : Nat} {check persistent : Bool}
    {state state' : State}
    (step : ReferenceDecrement value count check persistent none state state') :
    state'.heap.ChildrenWithin state.heap := by
  cases step with
  | persistent => exact Heap.ChildrenWithin.refl _
  | taggedChecked => exact Heap.ChildrenWithin.refl _
  | genericHeap _ release => exact release.childrenWithin

/-- A deletion keeps `Heap.ChildrenWithin`. -/
theorem DeleteObject.childrenWithin {value : Value} {state state' : State}
    (step : DeleteObject value state state') : state'.heap.ChildrenWithin state.heap := by
  cases step with
  | tagged => exact Heap.ChildrenWithin.refl _
  | scalar => exact Heap.ChildrenWithin.refl _
  | heap => exact Heap.childrenWithin_erase _ _

/-- **The object field read from a value of size at most `n` has a size below `n`, for every
value, field and state** (`Heap.TreeSizeAtMost.field`). -/
theorem ObjectProjection.treeSize {index n : Nat} {value result : Value} {state state' : State}
    (projection : ObjectProjection index value state state' result)
    (bounded : state.heap.TreeSizeAtMost value n) :
    ∃ m, state'.heap.TreeSizeAtMost result m ∧ m < n := by
  cases projection with
  | constructor lookup payload_eq field =>
      exact Heap.TreeSizeAtMost.field lookup payload_eq (List.mem_of_getElem? field) bounded

/-- `SizeCost step base position arguments state cost`: the argument at `position` has a size bound
`n` in the heap of `state` with `step * n + base ≤ cost`. It is the cost relation of a body that
spends `step` increments per object of that argument and `base` besides. -/
def SizeCost (step base position : Nat) (arguments : List Value) (state : State) (cost : Nat) :
    Prop :=
  ∃ argument n, arguments[position]? = some argument ∧ state.heap.TreeSizeAtMost argument n ∧
    step * n + base ≤ cost

/-- **The descent of the size cost at a call on a projected field, for every step, base, position,
argument list and state.** If the argument at `position` of `arguments` has the cost relation at
`cost` in `state`, a projection reads its field `field`, and the heap of `later` is within the
children of the heap after the projection (count writes, increments, a `lean_dec`, deletions), then
every argument list with `field` at `position'` has the cost relation in `later` at a cost at least
`step` below `cost` (`ObjectProjection.treeSize`, `Heap.TreeSizeAtMost.of_heap`). -/
theorem SizeCost.field {step base position position' index cost : Nat}
    {arguments arguments' : List Value} {argument field : Value} {state state' later : State}
    (entry : SizeCost step base position arguments state cost)
    (argument_eq : arguments[position]? = some argument)
    (projection : ObjectProjection index argument state state' field)
    (within : later.heap.ChildrenWithin state'.heap)
    (field_eq : arguments'[position']? = some field) :
    ∃ cost', SizeCost step base position' arguments' later cost' ∧ cost' + step ≤ cost := by
  obtain ⟨argument', n, argument_eq', bounded, le⟩ := entry
  rw [argument_eq] at argument_eq'
  cases argument_eq'
  obtain ⟨m, fieldBounded, lt⟩ := projection.treeSize bounded
  refine ⟨step * m + base, ⟨field, m, field_eq, fieldBounded.of_heap within, Nat.le_refl _⟩, ?_⟩
  have := Nat.mul_le_mul_left step lt
  rw [Nat.mul_succ] at this
  omega

/-- A bounded argument has a size cost, for every step and base. -/
theorem SizeCost.of_bounded {step base position : Nat} {arguments : List Value} {state : State}
    {argument : Value} (argument_eq : arguments[position]? = some argument)
    (bounded : ∃ n, state.heap.TreeSizeAtMost argument n) :
    ∃ cost, SizeCost step base position arguments state cost :=
  let ⟨n, bounded⟩ := bounded
  ⟨step * n + base, argument, n, argument_eq, bounded, Nat.le_refl _⟩

end CertiLean.Runtime
