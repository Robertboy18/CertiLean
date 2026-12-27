/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.ReleaseOrder
public import CertiLean.Source.Claim.ArrayCall
public import CertiLean.Source.Ownership.Invariant

import all CertiLean.Source.Extern
import all Init.Meta.Defs
import all Init.Prelude

/-!
# The source step of `Array.toList`

`Array.toList` is `@[extern "lean_array_to_list"]`: generated code passes the owned array to
`lean_array_to_list` (`lean.h:1076`), which runs the compiled `Array.toListImpl`
(`as.foldr List.cons []`, `Init/Data/Array/Basic.lean`). Its fold `Array.foldrMUnsafe` visits the
slots from the last to the first; at each one it reads the element with one more reference
(`Array.uget`, `lean_inc` of a heap element) and allocates a `List.cons` cell (`m_rc = 1`, tag 1,
two object fields) of the element and the list so far, starting from `lean_box(0)`; then it
releases the array (`lean_dec`). This module states that run on the source heap, for every array
object, whatever its count and whatever its elements:

* `consInfo`: the constructor `List.cons` as the compiler lays it out (tag 1, two object fields,
  no scalar fields).
* `ConsCells vs s s' r`: the cells of the fold over the elements `vs` from `s`: `r = .tagged 0` at
  `[]`; at `v :: vs` the cells of `vs` first, then the increment of `v` by one (`Increment`,
  checked, not persistent: no change at a tagged value), then the allocation of the cell
  `consInfo [v, tail]`.
* `Step vs s s' r`: on the impure arguments `[t, .heap a]` (the erased type argument first) where
  `a` holds an array object with the elements `elements`, the cells of `elements` from `s`, then
  the synchronous release of the array (`SynchronousRelease [.heap a]`, the run of `lean_dec`: a
  count above one is lowered, a count of one frees the array and releases its elements, which the
  fold has incremented). `table`: the table of the one operation (`CallTable Unit`), C function
  `lean_array_to_list`, the type argument dropped; `call_prims`: at `Source.Model.prims` with the
  table a call of `Array.toList` is exactly `Step`.
* `ListCells s vs v`: `v` is the list of the values `vs` in `s` (`lean_box(0)` for `[]`, else a
  heap object of tag 1 whose payload is the constructor of the head and the list of the rest;
  any count).
* `ConsCells.unique`, `Step.unique`: both are deterministic.
* `ConsCells.frame`: from a state with the invariant, the cells keep the invariant and the locals,
  move `next` by the length of `vs`, and keep every object of `s` whose address is not an element.
* `increment_keeps`: an increment keeps the locals and `next`.
* `ConsCells.present`, `ConsCells.exists`: the values present in `s` stay present
  (`Invariant.PresentValue`), and the cells exist from every state in which every element of `vs`
  is present.
* `Keeps n s t` (with `trans`, `of_eq`, `replace`, `increment`, `allocate`): every object of `s`
  from the address `n` on is in `t` with its tag and payload; `ConsCells.list`: from a state with
  the invariant, the result of the cells of `vs` is the list of `vs` in every state that keeps the
  end state of the cells from `s.next` on, for every list of values; `ConsCells.cells`, its
  instance at the end state; `ConsCells.back`: the objects of the end state below `s.next` are
  those of `s` with their payloads.
* `Value.Below n v` (`v` names no address from `n` on), `ChildrenOld n s` (the objects below `n` have old
  children), `step_keeps` and `release_keeps`: a synchronous release from a worklist of old
  values, on a heap whose old objects have old children, leaves every address from `n` on as it
  is; `replace_back`: after a change of a count every object is one before it with its payload.
* `Step.list` (**the meaning of the step**): from a state with the invariant whose objects have
  present children (`Invariant.ChildrenPresent`), the result of every step on an array object is
  the list of the elements of the array in the state after the release, at every count of the
  array: the release starts at the array, an old address, so it frees and lowers only old
  objects and never reaches the fresh cells.

Scope: every array object and every list of elements, at every count of the array and of the
elements. Proof scope: none by itself; the source side of a route over `lean_array_to_list`.
-/

@[expose] public section

open Lean CertiLean.Runtime
open CertiLean.Source.Ownership.Invariant (PresentValue ChildrenPresent)

namespace CertiLean.Source.Model.ArrayToList

/-- The constructor `List.cons` as the compiler lays it out: tag 1, two object fields, no scalar
fields. -/
def consInfo : Lean.Compiler.LCNF.CtorInfo :=
  { name := ``List.cons, cidx := 1, size := 2, usize := 0, ssize := 0 }

/-- The cells of `as.foldr List.cons []` over the elements `vs`, from `s` to `s'` with the list
`r`: `lean_box(0)` at `[]`; at `v :: vs` the cells of `vs`, then the increment of `v` by one
(the owned read `Array.uget`), then the allocation of the cell of `v` and the list of `vs`. -/
inductive ConsCells : List Value → State → State → Value → Prop
  | nil (s : State) : ConsCells [] s s (.tagged 0)
  | cons {v : Value} {vs : List Value} {s middle incremented : State} {tail : Value}
      (rest : ConsCells vs s middle tail)
      (increment : Increment v 1 true false middle incremented) :
      ConsCells (v :: vs) s (incremented.allocateConstructor consInfo [v, tail]).1
        (incremented.allocateConstructor consInfo [v, tail]).2

/-- The source step of `Array.toList` from `s` to `s'` with the result `r`: on `[t, .heap a]`
where `a` holds an array object with the elements `elements`, the cells of `elements`
(`ConsCells`), then the synchronous release of the array. -/
def Step (vs : List Value) (s s' : State) (r : Value) : Prop :=
  ∃ t a o n c elements middle, vs = [t, .heap a] ∧ s.heap a = some o ∧
    o.payload = .array n c elements ∧ ConsCells elements s middle r ∧
    SynchronousRelease [.heap a] middle [] s'

/-- The table of `Array.toList`: one operation, C function `lean_array_to_list`, the erased type
argument dropped. -/
def table : CallTable Unit :=
  ⟨fun _ => ``Array.toList, fun _ => "lean_array_to_list", fun _ => [true, false],
    fun _ => Step, fun _ => rfl⟩

attribute [local instance high] CertiLean.EmitC.Utf8.Name.bytesDecEq
  CertiLean.EmitC.Utf8.Name.bytesBEq in
/-- **At the source model a call of `Array.toList` is its step.** At `Source.Model.prims` with
the table, a call of `Array.toList` is exactly a step: the name is not in `Source.primNames`. -/
theorem call_prims {vs : List Value} {s s' : State} {r : Value} :
    (prims.withTable table).call ``Array.toList vs s s' r ↔ Step vs s s' r :=
  CallTable.call_withTable_of_stuck table () fun _ _ _ _ =>
    Prim.not_of_not_mem (by decide +kernel)

/-- `v` is the list of the values `vs` in `s`: `lean_box(0)` for `[]`, else a heap object of tag 1
whose payload is the constructor of the head and the list of the rest, at any count. -/
inductive ListCells (s : State) : List Value → Value → Prop
  | nil : ListCells s [] (.tagged 0)
  | cons {v : Value} {vs : List Value} {a : Address} {o : HeapObject} {tail : Value}
      (found : s.heap a = some o) (tag : o.header.tag = 1)
      (payload : o.payload = .constructor [v, tail] [] [])
      (rest : ListCells s vs tail) :
      ListCells s (v :: vs) (.heap a)

/-- **The cells are deterministic.** -/
theorem ConsCells.unique {vs : List Value} {s s₁ s₂ : State} {r₁ r₂ : Value}
    (first : ConsCells vs s s₁ r₁) (second : ConsCells vs s s₂ r₂) : s₁ = s₂ ∧ r₁ = r₂ := by
  induction first generalizing s₂ r₂ with
  | nil => cases second; exact ⟨rfl, rfl⟩
  | cons _ increment ih =>
    cases second with
    | cons rest' increment' =>
      obtain ⟨rfl, rfl⟩ := ih rest'
      obtain rfl := ArrayOp.increment_unique increment increment'
      exact ⟨rfl, rfl⟩

/-- **The step is deterministic.** -/
theorem Step.unique {vs : List Value} {s s₁ s₂ : State} {r₁ r₂ : Value}
    (first : Step vs s s₁ r₁) (second : Step vs s s₂ r₂) : s₁ = s₂ ∧ r₁ = r₂ := by
  obtain ⟨_, a, o, _, _, elements, middle, rfl, found, payload, cells, release⟩ := first
  obtain ⟨_, a', o', _, _, elements', middle', same, found', payload', cells', release'⟩ := second
  obtain ⟨rfl, rfl⟩ : _ ∧ a = a' := by simpa using same
  obtain rfl : o = o' := Option.some.inj (found.symm.trans found')
  obtain rfl : elements = elements' := by
    rw [payload] at payload'
    cases payload'
    rfl
  obtain ⟨rfl, rfl⟩ := cells.unique cells'
  exact ⟨release.final_unique release', rfl⟩

/-- An increment keeps the locals and `next`. -/
theorem increment_keeps {v : Value} {s s' : State} (increment : Increment v 1 true false s s') :
    s'.locals = s.locals ∧ s'.next = s.next := by
  cases increment <;> exact ⟨rfl, rfl⟩

/-- **The frame of the cells.** From a state with the invariant, the cells of `vs` keep the
invariant and the locals, move `next` by the length of `vs`, and keep every object of `s` whose
address is not an element of `vs`. -/
theorem ConsCells.frame {vs : List Value} {s s' : State} {r : Value} (hs : Inv s)
    (cells : ConsCells vs s s' r) :
    Inv s' ∧ (∀ x, s'.read x = s.read x) ∧ s'.next = s.next + vs.length ∧
      ∀ a o, s.heap a = some o → .heap a ∉ vs → s'.heap a = some o := by
  induction cells with
  | nil => exact ⟨hs, fun _ => rfl, rfl, fun _ _ found _ => found⟩
  | @cons v vs _ middle incremented tail _ increment ih =>
    obtain ⟨inv, reads, next, kept⟩ := ih hs
    obtain ⟨inv', reads', -, kept'⟩ := ArrayOp.increment_frame (vs := []) inv increment
    obtain ⟨-, next'⟩ := increment_keeps increment
    refine ⟨State.allocate_heapBelowNext _ _ inv', fun x => (reads' x).trans (reads x), ?_,
      fun a o found outside => ?_⟩
    · change incremented.next + 1 = _
      rw [next', next]
      rfl
    · have present := kept a o found fun member => outside (List.mem_cons_of_mem _ member)
      have present' := kept' a o present
        (fun same => outside (by rw [same]; exact List.mem_cons_self)) List.not_mem_nil
      exact (State.allocate_preserves_lookup _ _ _
        (Nat.ne_of_lt (inv' a o present'))).trans present'

/-- **The values of `s` stay present** through the cells. -/
theorem ConsCells.present {vs : List Value} {s s' : State} {r : Value}
    (cells : ConsCells vs s s' r) {w : Value} (present : PresentValue s w) : PresentValue s' w := by
  induction cells with
  | nil => exact present
  | @cons v vs _ middle incremented tail rest increment ih =>
    refine PresentValue.mono (fun b found => ?_) (PresentValue.increment increment (ih present))
    by_cases same : b = incremented.next
    · subst same
      simp [State.allocateConstructor]
    · rwa [State.allocateConstructor, State.allocate_preserves_lookup _ _ _ same]

/-- **The cells exist** from every state with the invariant in which every element of `vs` is
present. -/
theorem ConsCells.exists {s : State} :
    ∀ {vs : List Value}, (∀ v ∈ vs, PresentValue s v) → ∃ s' r, ConsCells vs s s' r
  | [], _ => ⟨_, _, .nil s⟩
  | v :: vs, elements => by
    obtain ⟨middle, tail, rest⟩ :=
      ConsCells.exists fun w member => elements w (List.mem_cons_of_mem _ member)
    have present := rest.present (elements v List.mem_cons_self)
    have increment : ∃ incremented, Increment v 1 true false middle incremented := by
      match v, present with
      | .tagged k, _ => exact ⟨_, .taggedChecked k 1 middle⟩
      | .scalar _, present => exact present.elim
      | .heap a, present =>
        obtain ⟨o, found⟩ := Option.isSome_iff_exists.mp present
        exact ⟨_, .heap found⟩
    obtain ⟨incremented, increment⟩ := increment
    exact ⟨_, _, .cons rest increment⟩

/-- `Keeps n s t`: every object of `s` from the address `n` on is an object of `t` at the same
address with the same tag and payload (its count may differ). -/
def Keeps (n : Address) (s t : State) : Prop :=
  ∀ b o, n ≤ b → s.heap b = some o →
    ∃ o', t.heap b = some o' ∧ o'.header.tag = o.header.tag ∧ o'.payload = o.payload

/-- `Keeps n` is transitive. -/
theorem Keeps.trans {n : Address} {s t u : State} (first : Keeps n s t) (second : Keeps n t u) :
    Keeps n s u := fun b o le found => by
  obtain ⟨o', found', tag, payload⟩ := first b o le found
  obtain ⟨o'', found'', tag', payload'⟩ := second b o' le found'
  exact ⟨o'', found'', tag'.trans tag, payload'.trans payload⟩

/-- A state whose heap agrees with `s` from `n` on keeps `s` from `n` on. -/
theorem Keeps.of_eq {n : Address} {s t : State} (same : ∀ b, n ≤ b → t.heap b = s.heap b) :
    Keeps n s t := fun b o le found => ⟨o, (same b le).trans found, rfl, rfl⟩

/-- A change of the count of an object keeps every object up to its count. -/
theorem Keeps.replace {n : Address} {s : State} {c : Address} {object : HeapObject}
    (lookup : s.heap c = some object) (references : RefCount) :
    Keeps n s (s.replaceObject c (object.withReferences references)) := fun b o _ found => by
  by_cases same : b = c
  · subst same
    rw [found] at lookup
    cases lookup
    exact ⟨_, Heap.insert_self _ _ _, rfl, rfl⟩
  · exact ⟨o, (Heap.insert_other _ _ _ _ same).trans found, rfl, rfl⟩

/-- An increment keeps every object up to its count. -/
theorem Keeps.increment {n : Address} {v : Value} {s s' : State}
    (increment : Increment v 1 true false s s') : Keeps n s s' := by
  cases increment with
  | taggedChecked => exact Keeps.of_eq fun _ _ => rfl
  | heap lookup => exact Keeps.replace lookup _

/-- An allocation keeps every object of a state with the invariant. -/
theorem Keeps.allocate {n : Address} {s : State} (hs : Inv s) (object : HeapObject) :
    Keeps n s (s.allocate object).1 := fun _ o _ found =>
  ⟨o, (State.allocate_preserves_lookup _ _ _ (Nat.ne_of_lt (hs _ _ found))).trans found, rfl, rfl⟩

/-- **The result of the cells is the list of the elements in every state that keeps the
cells.** From a state with the invariant, the result of the cells of `vs` is the list of `vs`
in every state that keeps the objects of the end state from `s.next` on, for every list of
values. -/
theorem ConsCells.list {vs : List Value} {s s' : State} {r : Value}
    (cells : ConsCells vs s s' r) :
    Inv s → ∀ {t : State}, Keeps s.next s' t → ListCells t vs r := by
  induction cells with
  | nil => exact fun _ _ _ => .nil
  | @cons v vs start middle incremented tail rest increment ih =>
    intro hs t keeps
    have inv := (ArrayOp.increment_frame (vs := []) (rest.frame hs).1 increment).1
    have next : incremented.next = start.next + vs.length :=
      (increment_keeps increment).2.trans (rest.frame hs).2.2.1
    obtain ⟨o, found, tag, payload⟩ :=
      keeps incremented.next _ (by rw [next]; exact Nat.le_add_right _ _)
        (State.allocate_lookup _ _)
    exact .cons found tag payload
      (ih hs ((Keeps.increment increment).trans ((Keeps.allocate inv _).trans keeps)))

/-- **The result of the cells is the list of the elements.** -/
theorem ConsCells.cells {vs : List Value} {s s' : State} {r : Value} (hs : Inv s)
    (cells : ConsCells vs s s' r) : ListCells s' vs r :=
  cells.list hs (Keeps.of_eq fun _ _ => rfl)

/-- An object after a change of the count of an object is an object before it with the same
payload. -/
theorem replace_back {s : State} {c b : Address} {object o : HeapObject}
    (lookup : s.heap c = some object) (references : RefCount)
    (found : (s.replaceObject c (object.withReferences references)).heap b = some o) :
    ∃ o', s.heap b = some o' ∧ o.payload = o'.payload := by
  by_cases same : b = c
  · subst same
    have self : (s.replaceObject b (object.withReferences references)).heap b =
        some (object.withReferences references) := Heap.insert_self _ _ _
    rw [self] at found
    cases found
    exact ⟨object, lookup, rfl⟩
  · exact ⟨o, (Heap.insert_other _ _ _ _ same).symm.trans found, rfl⟩

/-- The objects of the cells below `s.next` are the objects of `s` with their payloads. -/
theorem ConsCells.back {vs : List Value} {s s' : State} {r : Value}
    (cells : ConsCells vs s s' r) : Inv s → ∀ {b : Address} {o : HeapObject}, b < s.next →
      s'.heap b = some o → ∃ o', s.heap b = some o' ∧ o.payload = o'.payload := by
  induction cells with
  | nil =>
    intro _ _ o _ found
    exact ⟨o, found, rfl⟩
  | @cons v vs start middle incremented tail rest increment ih =>
    intro hs b o lt found
    have next : incremented.next = start.next + vs.length :=
      (increment_keeps increment).2.trans (rest.frame hs).2.2.1
    have before : incremented.heap b = some o :=
      (State.allocate_preserves_lookup _ _ _ (by
        rw [next]
        exact Nat.ne_of_lt (Nat.lt_of_lt_of_le lt (Nat.le_add_right _ _)))).symm.trans found
    cases increment with
    | taggedChecked => exact ih hs lt before
    | heap lookup =>
      obtain ⟨o₁, found₁, same₁⟩ := replace_back lookup _ before
      obtain ⟨o₂, found₂, same₂⟩ := ih hs lt found₁
      exact ⟨o₂, found₂, same₁.trans same₂⟩

/-- `ChildrenOld n s`: every object of `s` below `n` has old children. -/
def ChildrenOld (n : Address) (s : State) : Prop :=
  ∀ b o, b < n → s.heap b = some o → ∀ children,
    o.payload.synchronousChildren? = some children → ∀ c ∈ children, c.Below n

/-- One release step from old values keeps them old and leaves every address from `n` on. -/
theorem step_keeps {n : Address} {w w' : List Value} {s s' : State}
    (step : SynchronousReleaseStep w s w' s') :
    (∀ v ∈ w, v.Below n) → ChildrenOld n s →
      (∀ v ∈ w', v.Below n) ∧ ChildrenOld n s' ∧ ∀ b, n ≤ b → s'.heap b = s.heap b := by
  match step with
  | .tagged _ _ _ =>
    intro old children
    exact ⟨fun v member => old v (List.mem_cons_of_mem _ member), children, fun _ _ => rfl⟩
  | .uncounted _ _ =>
    intro old children
    exact ⟨fun v member => old v (List.mem_cons_of_mem _ member), children, fun _ _ => rfl⟩
  | .nonfinal (address := a) (object := object) lookup _ =>
    intro old children
    have lt : a < n := old _ List.mem_cons_self a rfl
    refine ⟨fun v member => old v (List.mem_cons_of_mem _ member), fun b o lt' found => ?_,
      fun b le => Heap.insert_other _ _ _ _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le lt le)).symm⟩
    obtain ⟨o', found', same⟩ := replace_back lookup _ found
    rw [same]
    exact children b o' lt' found'
  | .final (address := a) (object := object) lookup _ childrenOf =>
    intro old children
    have lt : a < n := old _ List.mem_cons_self a rfl
    refine ⟨fun v member => ?_, fun b o lt' found => ?_,
      fun b le => Heap.erase_other _ _ _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le lt le)).symm⟩
    · rcases List.mem_append.mp member with member | member
      · exact children a object lt lookup _ childrenOf v member
      · exact old v (List.mem_cons_of_mem _ member)
    · by_cases same : b = a
      · subst same
        simp [State.eraseObject, Heap.erase_self] at found
      · exact children b o lt' ((Heap.erase_other _ _ _ same).symm.trans found)

/-- **A release from old values keeps the new objects.** A synchronous release from a worklist of
values below `n`, on a heap whose objects below `n` have children below `n`, leaves every
address from `n` on as it is. -/
theorem release_keeps {n : Address} {w w' : List Value} {s s' : State}
    (release : SynchronousRelease w s w' s') :
    (∀ v ∈ w, v.Below n) → ChildrenOld n s → ∀ b, n ≤ b → s'.heap b = s.heap b := by
  induction release with
  | refl => exact fun _ _ _ _ => rfl
  | tail step _ ih =>
    intro old children b le
    obtain ⟨old', children', same⟩ := step_keeps step old children
    exact (ih old' children' b le).trans (same b le)

/-- **The result of the step is the list of the elements of the array.** From a state with the
invariant whose objects have present children, the result of every step of `Array.toList` on an
array object is the list of the elements of the array in the state after the release, for every
array and every count. -/
theorem Step.list {t : Value} {a : Address} {o : HeapObject} {n c : Nat} {elements : List Value}
    {s s' : State} {r : Value} (hs : Inv s) (present : ChildrenPresent s)
    (step : Step [t, .heap a] s s' r) (found : s.heap a = some o)
    (payload : o.payload = .array n c elements) : ListCells s' elements r := by
  obtain ⟨_, a', o', _, _, elements', middle, same, found', payload', cells, release⟩ := step
  obtain ⟨-, rfl⟩ : _ ∧ a = a' := by simpa using same
  obtain rfl : o = o' := Option.some.inj (found.symm.trans found')
  obtain rfl : elements = elements' := by
    rw [payload] at payload'
    cases payload'
    rfl
  have old : ∀ v, PresentValue s v → v.Below s.next := fun v here b named => by
    subst named
    obtain ⟨object, lookup⟩ := Option.isSome_iff_exists.mp here
    exact hs _ _ lookup
  refine cells.list hs (Keeps.of_eq (release_keeps release ?_ ?_))
  · intro v member
    rw [List.mem_singleton.mp member]
    exact old _ (Option.isSome_iff_exists.mpr ⟨o, found⟩)
  · intro b object lt lookup children childrenOf v member
    obtain ⟨object', lookup', samePayload⟩ := cells.back hs lt lookup
    obtain ⟨children', childrenOf', all⟩ := present b object' lookup'
    rw [samePayload, childrenOf'] at childrenOf
    cases childrenOf
    exact old v (all v member)

end CertiLean.Source.Model.ArrayToList
