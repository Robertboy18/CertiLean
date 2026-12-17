/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Runtime.RefCount.ReleaseReady

/-!
# The known-layout release of an exclusive constructor

`lean_dec_ref_known(o, n)` of `lean.h` releases an exclusive constructor (count 1) by `lean_dec`
on each of its first `n` object fields, while the constructor is still allocated, and then frees
it. The source rule is `ReferenceDecrement.knownExclusive`: `ConstructorReleaseFields` releases
the fields one by one, each with the synchronous worklist of the field
(`ConstructorReleaseField`, which writes `Value.erased` into the released slot), and the
constructor is erased at the end. This module shows that the same run is a synchronous release
of the field prefix from the state where the constructor is already erased, so that the release
of each field takes place on a heap where nothing names the constructor:

* `State.Unnamed state address`: no object of the heap names `address` (`Payload.refsTo`: no
  constructor among its object fields, no closure among its fixed arguments); it holds when
  `heapRefs` of the address is zero (`State.unnamed_of_heapRefs`) and survives every release step
  (`SynchronousReleaseStep.unnamed`, `SynchronousRelease.unnamed`).
* `SynchronousRelease.eraseObject_away`: a release run whose worklist does not name `address`,
  from a state whose erasure at `address` is `ReleaseReady` for the worklist and names `address`
  nowhere, is the same run from the erased state, and keeps the object at `address`.
* `ConstructorReleaseFields.eraseObject`: the field releases of the constructor at `address`
  from field `start` on are the synchronous release of those fields from the erased state.
* `ReferenceDecrement.knownExclusive_release`: the known-layout decrement `dec x 1 c false
  (some n)` of a constructor of count 1 whose worklist is `ReleaseReady` is the synchronous
  release of its first `n` object fields from the state where the constructor is erased.

Every readiness premise is `ReleaseReady ... closures bigs` for all values of `closures` and
`bigs`: the release of a field may reach closures when `closures` holds and big numbers when
`bigs` holds. All results hold for every state (claim level (1)).
-/

namespace CertiLean.Runtime

/-- `Unnamed state address`: no object of the heap of `state` names `address`
(`Payload.refsTo`): no constructor among its object fields, no closure among its fixed
arguments. -/
def State.Unnamed (state : State) (address : Address) : Prop :=
  ∀ {holder : Address} {object : HeapObject},
    state.heap holder = some object → object.payload.refsTo address = 0

/-- On a heap below its frontier, an address that the constructors name zero times
(`heapRefs`) is `Unnamed`. -/
theorem State.unnamed_of_heapRefs {state : State} {address : Address}
    (bounded : state.HeapBelowNext) (zero : state.heapRefs address = 0) :
    state.Unnamed address := by
  intro holder object lookup
  have bound := State.refsTo_le_heapRefs (address := address) lookup (bounded _ _ lookup)
  rw [zero] at bound
  omega

/-- An object that the release cascade frees (`Payload.Cascades`) does not hold an `Unnamed`
address among the children that its release drops. -/
theorem State.Unnamed.not_mem {closures bigs : Bool} {state : State} {address holder : Address}
    {object : HeapObject} {children : List Value} (unnamed : state.Unnamed address)
    (lookup : state.heap holder = some object) (cascades : object.payload.Cascades closures bigs)
    (released : object.payload.synchronousChildren? = some children) :
    Value.heap address ∉ children := fun member =>
  absurd ((cascades.refsTo_eq released address).symm.trans (unnamed lookup))
    (Nat.pos_iff_ne_zero.mp (List.count_pos_iff.mpr member))

/-- A release run is the concatenation of its parts. -/
theorem SynchronousRelease.trans {first second third : List Value}
    {state middle final : State}
    (left : SynchronousRelease first state second middle)
    (right : SynchronousRelease second middle third final) :
    SynchronousRelease first state third final := by
  induction left with
  | refl => exact right
  | tail step _ next => exact .tail step (next right)

/-- `Unnamed` survives the replacement of the count of an object. -/
theorem State.Unnamed.withReferences {state : State} {address replaced : Address}
    {object : HeapObject} (unnamed : state.Unnamed address)
    (lookup : state.heap replaced = some object) (references : RefCount) :
    (state.replaceObject replaced (object.withReferences references)).Unnamed address := by
  intro holder found foundLookup
  by_cases same : holder = replaced
  · subst same
    simp only [State.replaceObject, Heap.insert_self, Option.some.injEq] at foundLookup
    subst foundLookup
    exact unnamed (object := object) lookup
  · simp only [State.replaceObject, Heap.insert_other _ _ _ _ same] at foundLookup
    exact unnamed foundLookup

/-- `Unnamed` survives the erasure of an object. -/
theorem State.Unnamed.eraseObject {state : State} {address : Address}
    (unnamed : state.Unnamed address) (erased : Address) :
    (state.eraseObject erased).Unnamed address := by
  intro holder found foundLookup
  by_cases same : holder = erased
  · subst same
    simp [State.eraseObject] at foundLookup
  · simp only [State.eraseObject, Heap.erase_other _ _ _ same] at foundLookup
    exact unnamed foundLookup

/-- `Unnamed` survives every release step: a step only replaces a count or erases an object. -/
theorem SynchronousReleaseStep.unnamed {worklist worklist' : List Value} {state state' : State}
    {address : Address} (step : SynchronousReleaseStep worklist state worklist' state')
    (unnamed : state.Unnamed address) : state'.Unnamed address := by
  cases step with
  | tagged => exact unnamed
  | uncounted => exact unnamed
  | nonfinal lookup _ => exact unnamed.withReferences lookup _
  | final => exact unnamed.eraseObject _

/-- `Unnamed` survives every release run. -/
theorem SynchronousRelease.unnamed {worklist worklist' : List Value} {state state' : State}
    {address : Address} (release : SynchronousRelease worklist state worklist' state')
    (unnamed : state.Unnamed address) : state'.Unnamed address := by
  induction release with
  | refl => exact unnamed
  | tail step _ next => exact next (step.unnamed unnamed)

/-- Erasing two objects in either order gives the same state. -/
theorem State.eraseObject_comm (state : State) (first second : Address) :
    (state.eraseObject first).eraseObject second =
      (state.eraseObject second).eraseObject first := by
  cases state
  simp only [State.eraseObject, State.mk.injEq, true_and, and_true]
  funext candidate
  by_cases one : candidate = first <;> by_cases two : candidate = second <;>
    simp [Heap.erase, one, two]

/-- Erasing an object after replacing another one is replacing it after the erasure. -/
theorem State.replaceObject_eraseObject {state : State} {replaced erased : Address}
    (object : HeapObject) (different : replaced ≠ erased) :
    (state.replaceObject replaced object).eraseObject erased =
      (state.eraseObject erased).replaceObject replaced object := by
  cases state
  simp only [State.eraseObject, State.replaceObject, State.mk.injEq, true_and, and_true]
  funext candidate
  by_cases one : candidate = replaced
  · subst one
    simp [Heap.erase, Heap.insert, different]
  · by_cases two : candidate = erased <;>
      simp [Heap.erase, Heap.insert, one, two, Ne.symm different]

/-- Erasing an object after replacing it is erasing it. -/
theorem State.replaceObject_eraseObject_self (state : State) (address : Address)
    (object : HeapObject) :
    (state.replaceObject address object).eraseObject address = state.eraseObject address := by
  cases state
  simp only [State.eraseObject, State.replaceObject, State.mk.injEq, true_and, and_true]
  funext candidate
  by_cases same : candidate = address <;> simp [Heap.erase, Heap.insert, same]

/-- A release step whose worklist does not name `address` is the same step from the state with
`address` erased, and keeps the object at `address`. -/
theorem SynchronousReleaseStep.eraseObject_away {worklist worklist' : List Value}
    {state state' : State} {address : Address}
    (step : SynchronousReleaseStep worklist state worklist' state')
    (absent : Value.heap address ∉ worklist) :
    SynchronousReleaseStep worklist (state.eraseObject address) worklist'
        (state'.eraseObject address) ∧
      state'.heap address = state.heap address := by
  have different : ∀ {popped : Address} {rest : List Value},
      worklist = .heap popped :: rest → popped ≠ address := by
    intro popped rest equal same
    subst same
    exact absent (by rw [equal]; exact List.mem_cons_self ..)
  cases step with
  | tagged => exact ⟨.tagged _ _ _, rfl⟩
  | uncounted lookup references =>
      have other := different rfl
      exact ⟨.uncounted (by simpa [State.eraseObject, Heap.erase, other] using lookup)
        references, rfl⟩
  | nonfinal lookup decrement =>
      have other := different rfl
      rw [State.replaceObject_eraseObject _ other]
      exact ⟨.nonfinal (by simpa [State.eraseObject, Heap.erase, other] using lookup)
        decrement, by simp [State.replaceObject, Heap.insert, Ne.symm other]⟩
  | final lookup final children =>
      have other := different rfl
      rw [State.eraseObject_comm]
      exact ⟨.final (by simpa [State.eraseObject, Heap.erase, other] using lookup)
        final children, by simp [State.eraseObject, Heap.erase, Ne.symm other]⟩

/-- A release step from a `ReleaseReady` worklist that does not name `address`, on a heap that
names `address` nowhere, leaves a worklist that does not name it: the children of a final
release are the object fields of a constructor or the fixed arguments of a closure. -/
theorem SynchronousReleaseStep.absent {closures bigs : Bool} {worklist worklist' : List Value}
    {state state' : State} {address : Address}
    (step : SynchronousReleaseStep worklist state worklist' state')
    (ready : ReleaseReady state worklist closures bigs) (unnamed : state.Unnamed address)
    (absent : Value.heap address ∉ worklist) : Value.heap address ∉ worklist' := by
  cases step with
  | tagged => exact fun member => absent (List.mem_cons_of_mem _ member)
  | uncounted => exact fun member => absent (List.mem_cons_of_mem _ member)
  | nonfinal => exact fun member => absent (List.mem_cons_of_mem _ member)
  | final lookup final released =>
      obtain ⟨found, foundLookup, counted⟩ := ready _ (.root (List.mem_cons_self ..))
      have same := Option.some.inj (lookup.symm.trans foundLookup)
      subst same
      rcases counted with uncounted | ⟨_, _, cascades, _⟩
      · rw [uncounted] at final
        cases final
      · intro member
        rcases List.mem_append.mp member with field | later
        · exact unnamed.not_mem lookup cascades released field
        · exact absent (List.mem_cons_of_mem _ later)

/-- A release run whose worklist does not name `address`, from a state whose erasure at
`address` is below its frontier, names `address` nowhere and is `ReleaseReady` for the worklist,
is the same run from the erased state; the object at `address` is kept. -/
theorem SynchronousRelease.eraseObject_away {closures bigs : Bool} {address : Address} :
    ∀ {worklist worklist' : List Value} {state state' : State},
      SynchronousRelease worklist state worklist' state' →
      ReleaseReady (state.eraseObject address) worklist closures bigs →
      (state.eraseObject address).HeapBelowNext →
      (state.eraseObject address).Unnamed address →
      Value.heap address ∉ worklist →
      SynchronousRelease worklist (state.eraseObject address) worklist'
          (state'.eraseObject address) ∧
        state'.heap address = state.heap address := by
  intro worklist worklist' state state' release
  induction release with
  | refl => exact fun _ _ _ _ => ⟨.refl _ _, rfl⟩
  | tail step _ next =>
      intro ready bounded unnamed absent
      obtain ⟨erasedStep, kept⟩ := step.eraseObject_away absent
      obtain ⟨run, laterKept⟩ :=
        next (ready.step bounded erasedStep) (erasedStep.preserves_heapBelowNext bounded)
          (erasedStep.unnamed unnamed) (erasedStep.absent ready unnamed absent)
      exact ⟨.tail erasedStep run, laterKept.trans kept⟩

/-- The field releases `ConstructorReleaseFields address start count` of the constructor at
`address`, whose object fields `objectFields` do not name it, from a state whose erasure at
`address` is below its frontier, names `address` nowhere and is `ReleaseReady` for the released
fields, are the synchronous release of `(objectFields.drop start).take count` from the erased
state to the erasure of the final state. -/
theorem ConstructorReleaseFields.eraseObject {closures bigs : Bool} {address : Address} :
    ∀ {start count : Nat} {state final : State},
      ConstructorReleaseFields address start count state final →
      ∀ {object : HeapObject} {objectFields : List Value} {usizeFields : List UInt64}
        {scalarBytes : List UInt8},
        state.heap address = some object →
        object.payload = .constructor objectFields usizeFields scalarBytes →
        ReleaseReady (state.eraseObject address) ((objectFields.drop start).take count)
          closures bigs →
        (state.eraseObject address).HeapBelowNext →
        (state.eraseObject address).Unnamed address →
        Value.heap address ∉ objectFields →
        SynchronousRelease ((objectFields.drop start).take count) (state.eraseObject address) []
          (final.eraseObject address) := by
  intro start count state final fields
  induction fields with
  | zero => exact fun _ _ _ _ _ _ => by simpa using .refl _ _
  | @succ start state middle count final field _ next =>
      intro object objectFields usizeFields scalarBytes lookup payload ready bounded unnamed
        absent
      cases field with
      | @intro _ _ _ child _ released _ releasedObject _ _ _ _ _ foundLookup foundPayload fieldAt
          release releasedLookup _ _ =>
      have same := Option.some.inj (lookup.symm.trans foundLookup)
      subst same
      rw [payload] at foundPayload
      obtain ⟨sameFields, -, -⟩ := Payload.constructor.inj foundPayload
      subst sameFields
      obtain ⟨below, childEq⟩ := List.getElem?_eq_some_iff.mp fieldAt
      have dropEq : objectFields.drop start = child :: objectFields.drop (start + 1) := by
        rw [List.drop_eq_getElem_cons below, childEq]
      rw [dropEq, List.take_succ_cons] at ready ⊢
      have absentList : Value.heap address ∉ child :: (objectFields.drop (start + 1)).take count :=
        fun member => absent (by
          rcases List.mem_cons.mp member with equal | later
          · rw [equal, ← childEq]
            exact List.getElem_mem below
          · exact List.mem_of_mem_drop (List.mem_of_mem_take later))
      obtain ⟨run, kept⟩ :=
        (by simpa using release.append ((objectFields.drop (start + 1)).take count) :
          SynchronousRelease (child :: (objectFields.drop (start + 1)).take count) state
            ((objectFields.drop (start + 1)).take count) released).eraseObject_away
          ready bounded unnamed absentList
      rw [kept, lookup, Option.some.injEq] at releasedLookup
      subst releasedLookup
      have middleLookup :
          (released.replaceObject address (object.withObjectField start .erased)).heap address =
            some (object.withObjectField start .erased) := by
        simp [State.replaceObject]
      have middlePayload :
          (object.withObjectField start .erased).payload =
            .constructor (objectFields.set start .erased) usizeFields scalarBytes := by
        simp [HeapObject.withObjectField, payload]
      have rest := next middleLookup middlePayload
        (by
          rw [List.drop_set_of_lt (Nat.lt_succ_self start),
            State.replaceObject_eraseObject_self]
          exact ready.release bounded run)
        (by
          rw [State.replaceObject_eraseObject_self]
          exact run.preserves_heapBelowNext bounded)
        (by
          rw [State.replaceObject_eraseObject_self]
          exact run.unnamed unnamed)
        (fun member => by
          rcases List.mem_or_eq_of_mem_set member with original | erased
          · exact absent original
          · cases erased)
      rw [List.drop_set_of_lt (Nat.lt_succ_self start),
        State.replaceObject_eraseObject_self] at rest
      exact run.trans rest

/--
**The known-layout decrement of an exclusive constructor.** A decrement `dec x 1 c false
(some n)` of a constructor at `address` of single-threaded count 1, on a heap below its frontier
where the worklist `[.heap address]` is `ReleaseReady`, takes `ReferenceDecrement.knownExclusive`
(the count is exclusive), and its final state is the one of a synchronous release of the first
`n` object fields from the state where the constructor is erased; `n` is at most the number of
object fields.
-/
theorem ReferenceDecrement.knownExclusive_release {state later : State} {address : Address}
    {object : HeapObject} {objectFields : List Value} {usizeFields : List UInt64}
    {scalarBytes : List UInt8} {objectCount : Nat} {check : Bool} {closures bigs : Bool}
    (ready : ReleaseReady state [.heap address] closures bigs) (bounded : state.HeapBelowNext)
    (lookup : state.heap address = some object)
    (payload : object.payload = .constructor objectFields usizeFields scalarBytes)
    (single : object.header.references = .singleThreaded 1)
    (decrement :
      ReferenceDecrement (.heap address) 1 check false (some objectCount) state later) :
    objectCount ≤ objectFields.length ∧
      SynchronousRelease (objectFields.take objectCount) (state.eraseObject address) [] later := by
  have zero : state.heapRefs address = 0 := by
    have := ready.count_le_one (List.mem_singleton_self _) lookup single
    simp only [List.count_singleton_self] at this
    omega
  have unnamed : state.Unnamed address := State.unnamed_of_heapRefs bounded zero
  cases decrement with
  | knownShared _ foundLookup shared _ =>
      have same := Option.some.inj (lookup.symm.trans foundLookup)
      subst same
      rw [single] at shared
      cases shared
  | knownExclusive _ foundLookup foundPayload _ objects release =>
      have same := Option.some.inj (lookup.symm.trans foundLookup)
      subst same
      rw [payload] at foundPayload
      obtain ⟨sameFields, -, -⟩ := Payload.constructor.inj foundPayload
      subst sameFields
      refine ⟨objects, ?_⟩
      have fieldsReady : ReleaseReady (state.eraseObject address) objectFields closures bigs := by
        have := ready.final lookup bounded (by rw [single]; exact .singleThreaded)
          (by rw [payload]; rfl)
        simpa using this
      simpa using
        release.eraseObject lookup payload
          (by
            rw [List.drop_zero]
            exact fieldsReady.sub fun value =>
              (List.take_sublist _ _).count_le value)
          (State.eraseObject_heapBelowNext _ _ bounded) (unnamed.eraseObject address)
          (unnamed.not_mem lookup (.inl ⟨_, _, _, payload⟩) (by rw [payload]; rfl)
            (closures := false) (bigs := false))

end CertiLean.Runtime
