/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Runtime.RefCount.LastReference

/-!
# The known-layout release of an exclusive constructor

`lean_dec_ref_known(o, n)` of `lean.h` releases an exclusive constructor (count 1) by `lean_dec`
on each of its first `n` object fields, while the constructor is still allocated, and then frees
it. The source rule is `ReferenceDecrement.knownExclusive`: `ConstructorReleaseFields` releases
the fields one by one, each with the synchronous worklist of the field
(`ConstructorReleaseField`, which writes `Value.erased` into the released slot), and the
constructor is erased at the end. This module shows that the same run is a synchronous release
of the field prefix from the state where the constructor is already erased. For a constructor of
final count this needs no premise on the counts or the kinds of the heap. The reason is in the
source rule: `ConstructorReleaseField` looks the constructor up again after the release of the field,
so that release did not free it; and a release step on an object with one reference always frees it,
and no release allocates. So no step of the run touches the constructor. For a constructor of any
count it holds where nothing on the heap names the constructor and the released fields are
`ReleaseReady`.

* `SynchronousReleaseStep.eraseObject_of_ne`: a release step that does not pop `address` is the
  same step from the state with `address` erased; `SynchronousReleaseStep.eraseObject_away` is its
  case of a worklist that does not name `address`.
* `SynchronousRelease.eraseObject_of_kept`: a release run that starts and ends with an object at
  `address`, whose count is final at the start, is the same run from the erased state, and keeps
  the object.
* `State.Unnamed state address`: no object of the heap names `address` (`Payload.refsTo`: no
  constructor among its object fields, no closure among its fixed arguments); it holds when
  `heapRefs` of the address is zero (`State.unnamed_of_heapRefs`) and survives every release step
  (`SynchronousReleaseStep.unnamed`, `SynchronousRelease.unnamed`).
* `SynchronousRelease.eraseObject_away`: a release run whose worklist does not name `address`,
  from a state whose erasure at `address` is `ReleaseReady` for the worklist and names `address`
  nowhere, is the same run from the erased state, and keeps the object at `address`, whatever its
  count is.
* `ConstructorReleaseFields.eraseObject_of`: the field releases of the constructor at `address`
  from field `start` on are the synchronous release of those fields from the erased state, when an
  invariant of the fields to release and the state gives that the release of a field does not touch
  the constructor. `ConstructorReleaseFields.eraseObject_of_final` is its case of a final count, and
  `ConstructorReleaseFields.eraseObject` that of a constructor that nothing names.
* `ReferenceDecrement.knownExclusive_release`: the known-layout decrement `dec x 1 c false
  (some n)` of a constructor of count 1 is the synchronous release of its first `n` object fields
  from the state where the constructor is erased.

Every readiness premise is `ReleaseReady ... closures bigs` for all values of `closures` and
`bigs`: the release of a field may reach closures when `closures` holds and big numbers when
`bigs` holds. All results hold for every state (compiler IR → C refinement).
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
  have bound :=
    State.refsTo_le_heapRefs (arrays := false) (thunks := false) (address := address) lookup
    (bounded _ _ lookup)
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
  | tagged | uncounted => exact unnamed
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

/-- A release step that does not pop `address` is the same step from the state with `address`
erased, and keeps the object at `address`. -/
theorem SynchronousReleaseStep.eraseObject_of_ne {item : Value} {rest worklist' : List Value}
    {state state' : State} {address : Address}
    (step : SynchronousReleaseStep (item :: rest) state worklist' state')
    (other : item ≠ .heap address) :
    SynchronousReleaseStep (item :: rest) (state.eraseObject address) worklist'
        (state'.eraseObject address) ∧
      state'.heap address = state.heap address := by
  cases step with
  | tagged => exact ⟨.tagged _ _ _, rfl⟩
  | uncounted lookup references =>
      have other : _ ≠ address := fun same => other (congrArg Value.heap same)
      exact ⟨.uncounted (by simpa [State.eraseObject, Heap.erase, other] using lookup)
        references, rfl⟩
  | nonfinal lookup decrement =>
      have other : _ ≠ address := fun same => other (congrArg Value.heap same)
      rw [State.replaceObject_eraseObject _ other]
      exact ⟨.nonfinal (by simpa [State.eraseObject, Heap.erase, other] using lookup)
        decrement, by simp [State.replaceObject, Heap.insert, Ne.symm other]⟩
  | final lookup final children =>
      have other : _ ≠ address := fun same => other (congrArg Value.heap same)
      rw [State.eraseObject_comm]
      exact ⟨.final (by simpa [State.eraseObject, Heap.erase, other] using lookup)
        final children, by simp [State.eraseObject, Heap.erase, Ne.symm other]⟩

/-- A release step whose worklist does not name `address` is the same step from the state with
`address` erased, and keeps the object at `address` (`eraseObject_of_ne`). -/
theorem SynchronousReleaseStep.eraseObject_away {worklist worklist' : List Value}
    {state state' : State} {address : Address}
    (step : SynchronousReleaseStep worklist state worklist' state')
    (absent : Value.heap address ∉ worklist) :
    SynchronousReleaseStep worklist (state.eraseObject address) worklist'
        (state'.eraseObject address) ∧
      state'.heap address = state.heap address := by
  cases worklist with
  | nil => cases step
  | cons item rest => exact step.eraseObject_of_ne fun same => absent (same ▸ List.mem_cons_self)

/-- **A release that leaves an object of final count allocated never touches it.** A release run
from a state where the object at `address` has a final count (`RefCount.Final`: one reference) to
a state that still has an object there is the same run from the state with `address` erased, and it
keeps the object: a step that pops `address` erases the object, since its count is final, and a
release never allocates (`SynchronousRelease.heap_none`). It holds for every heap and worklist. -/
theorem SynchronousRelease.eraseObject_of_kept {address : Address} {object : HeapObject}
    {worklist worklist' : List Value} {state state' : State}
    (release : SynchronousRelease worklist state worklist' state')
    (lookup : state.heap address = some object) (last : object.header.references.Final)
    (kept : (state'.heap address).isSome) :
    SynchronousRelease worklist (state.eraseObject address) worklist'
        (state'.eraseObject address) ∧
      state'.heap address = some object := by
  induction release with
  | refl => exact ⟨.refl _ _, lookup⟩
  | @tail worklist _ _ _ _ _ step rest next =>
      cases worklist with
      | nil => cases step
      | cons item later =>
          have other : item ≠ .heap address := by
            rintro rfl
            cases step with
            | uncounted found references =>
                cases lookup.symm.trans found
                rw [references] at last
                cases last
            | nonfinal found decrement =>
                cases lookup.symm.trans found
                rw [last.decrementNonfinal_eq_none] at decrement
                cases decrement
            | final =>
                rw [rest.heap_none (Heap.erase_self _ _)] at kept
                cases kept
          obtain ⟨erased, same⟩ := step.eraseObject_of_ne other
          obtain ⟨run, laterKept⟩ := next (same.trans lookup) kept
          exact ⟨.tail erased run, laterKept⟩

/-- A release step from a `ReleaseReady` worklist that does not name `address`, on a heap that
names `address` nowhere, leaves a worklist that does not name it: the children of a final
release are the object fields of a constructor or the fixed arguments of a closure. -/
theorem SynchronousReleaseStep.absent {closures bigs : Bool} {worklist worklist' : List Value}
    {state state' : State} {address : Address}
    (step : SynchronousReleaseStep worklist state worklist' state')
    (ready : ReleaseReady state worklist closures bigs) (unnamed : state.Unnamed address)
    (absent : Value.heap address ∉ worklist) : Value.heap address ∉ worklist' := by
  cases step with
  | tagged | uncounted | nonfinal => exact fun member => absent (List.mem_cons_of_mem _ member)
  | final lookup final released =>
      obtain ⟨found, foundLookup, counted⟩ := ready _ (.root (List.mem_cons_self ..))
      have same := Option.some.inj (lookup.symm.trans foundLookup)
      subst same
      rcases counted with uncounted | stuck | ⟨_, _, cascades, _⟩
      · rw [uncounted] at final
        cases final
      · rw [stuck] at final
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

/-- **The field releases of a constructor are releases from the heap without it**, for every
`invariant` of the values still to release and the state under which the release of the next one
does not touch the constructor (`next`: it is the same run from the state with `address` erased and
keeps the object) and which holds again after it, with `Value.erased` in the released field. Then the
field releases `ConstructorReleaseFields address start count` of the constructor at `address` are the
synchronous release of `(objectFields.drop start).take count` from the erased state to the erasure of
the final state. -/
theorem ConstructorReleaseFields.eraseObject_of {address : Address}
    {invariant : List Value → State → Prop}
    (next :
      ∀ {child : Value} {rest : List Value} {state released : State} {object : HeapObject}
        {start : Nat},
        invariant (child :: rest) state → state.heap address = some object →
        SynchronousRelease [child] state [] released → (released.heap address).isSome →
        (SynchronousRelease [child] (state.eraseObject address) []
            (released.eraseObject address) ∧
          released.heap address = some object) ∧
        invariant rest (released.replaceObject address (object.withObjectField start .erased))) :
    ∀ {start count : Nat} {state final : State},
      ConstructorReleaseFields address start count state final →
      ∀ {object : HeapObject} {objectFields : List Value} {usizeFields : List UInt64}
        {scalarBytes : List UInt8},
        state.heap address = some object →
        object.payload = .constructor objectFields usizeFields scalarBytes →
        invariant ((objectFields.drop start).take count) state →
        SynchronousRelease ((objectFields.drop start).take count) (state.eraseObject address) []
          (final.eraseObject address) := by
  intro start count state final fields
  induction fields with
  | zero => exact fun _ _ _ => by simpa using .refl _ _
  | @succ start _ _ count _ field _ later =>
      intro object objectFields usizeFields scalarBytes lookup payload holds
      cases field with
      | @intro _ _ _ child _ released _ releasedObject _ _ _ _ _ foundLookup foundPayload fieldAt
          release releasedLookup _ _ =>
      cases lookup.symm.trans foundLookup
      rw [payload] at foundPayload
      obtain ⟨sameFields, -, -⟩ := Payload.constructor.inj foundPayload
      subst sameFields
      obtain ⟨below, childEq⟩ := List.getElem?_eq_some_iff.mp fieldAt
      rw [List.drop_eq_getElem_cons below, childEq, List.take_succ_cons] at holds ⊢
      obtain ⟨⟨run, kept⟩, holds⟩ := next (start := start) holds lookup release
        (by simp [releasedLookup])
      rw [releasedLookup, Option.some.injEq] at kept
      subst kept
      have rest := later
        (by simp [State.replaceObject] :
          (released.replaceObject address (releasedObject.withObjectField start .erased)).heap
            address = some (releasedObject.withObjectField start .erased))
        (by simp [HeapObject.withObjectField, payload] :
          (releasedObject.withObjectField start .erased).payload =
            .constructor (objectFields.set start .erased) usizeFields scalarBytes)
        (by rwa [List.drop_set_of_lt (Nat.lt_succ_self start)])
      rw [List.drop_set_of_lt (Nat.lt_succ_self start),
        State.replaceObject_eraseObject_self] at rest
      exact (by simpa using run.append ((objectFields.drop (start + 1)).take count) :
        SynchronousRelease (child :: (objectFields.drop (start + 1)).take count) _ _ _).trans rest

/-- The field releases `ConstructorReleaseFields address start count` of a constructor at `address`
of final count are the synchronous release of `(objectFields.drop start).take count` from the state
with the constructor erased to the erasure of the final state, for every heap: the constructor is
still allocated after the release of each field, so no step touches it
(`SynchronousRelease.eraseObject_of_kept`). -/
theorem ConstructorReleaseFields.eraseObject_of_final {address : Address} {start count : Nat}
    {state final : State} (fields : ConstructorReleaseFields address start count state final)
    {object : HeapObject} {objectFields : List Value} {usizeFields : List UInt64}
    {scalarBytes : List UInt8} (lookup : state.heap address = some object)
    (payload : object.payload = .constructor objectFields usizeFields scalarBytes)
    (last : object.header.references.Final) :
    SynchronousRelease ((objectFields.drop start).take count) (state.eraseObject address) []
      (final.eraseObject address) :=
  fields.eraseObject_of
    (invariant := fun _ state =>
      ∀ object, state.heap address = some object → object.header.references.Final)
    (fun final lookup release kept =>
      ⟨release.eraseObject_of_kept lookup (final _ lookup) kept, fun changed found => by
        simp only [State.replaceObject, Heap.insert_self, Option.some.injEq] at found
        subst found
        have := final _ lookup
        unfold HeapObject.withObjectField
        split <;> exact this⟩)
    lookup payload fun _ found => by
      cases lookup.symm.trans found
      exact last

/-- The field releases `ConstructorReleaseFields address start count` of the constructor at
`address`, whose object fields `objectFields` do not name it, from a state whose erasure at
`address` is below its frontier, names `address` nowhere and is `ReleaseReady` for the released
fields, are the synchronous release of `(objectFields.drop start).take count` from the erased
state to the erasure of the final state. The count of the constructor is arbitrary. -/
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
          (final.eraseObject address) :=
  fun fields _ _ _ _ lookup payload ready bounded unnamed absent =>
    fields.eraseObject_of
      (invariant := fun worklist state =>
        ReleaseReady (state.eraseObject address) worklist closures bigs ∧
          (state.eraseObject address).HeapBelowNext ∧
          (state.eraseObject address).Unnamed address ∧ Value.heap address ∉ worklist)
      (fun {child rest _ _ _ _} holds lookup release _ => by
        obtain ⟨ready, bounded, unnamed, absent⟩ := holds
        obtain ⟨run, kept⟩ := release.eraseObject_away
          (ready.sub fun value => by simp [List.count_cons]) bounded unnamed fun member =>
            absent (List.mem_cons.mpr (.inl (List.mem_singleton.mp member)))
        refine ⟨⟨run, kept.trans lookup⟩, ?_⟩
        rw [State.replaceObject_eraseObject_self]
        exact ⟨ready.release bounded (by simpa using run.append rest),
          run.preserves_heapBelowNext bounded, run.unnamed unnamed,
          fun member => absent (List.mem_cons_of_mem _ member)⟩)
      lookup payload ⟨ready, bounded, unnamed, fun member =>
        absent (List.mem_of_mem_drop (List.mem_of_mem_take member))⟩

/--
**The known-layout decrement of an exclusive constructor, for every heap.** The final state of a
decrement `dec x 1 c false (some n)` of a constructor at `address` of single-threaded count 1 is
the one of a synchronous release of its first `n` object fields from the state where the
constructor is erased, and `n` is at most the number of object fields: the count is exclusive, so
the step is `ReferenceDecrement.knownExclusive`, and the constructor can be erased before its
fields are released (`ConstructorReleaseFields.eraseObject_of_final`). There is no premise on the counts,
the kinds or the frontier of the heap.
-/
theorem ReferenceDecrement.knownExclusive_release {state later : State} {address : Address}
    {object : HeapObject} {objectFields : List Value} {usizeFields : List UInt64}
    {scalarBytes : List UInt8} {objectCount : Nat} {check : Bool}
    (lookup : state.heap address = some object)
    (payload : object.payload = .constructor objectFields usizeFields scalarBytes)
    (single : object.header.references = .singleThreaded 1)
    (decrement :
      ReferenceDecrement (.heap address) 1 check false (some objectCount) state later) :
    objectCount ≤ objectFields.length ∧
      SynchronousRelease (objectFields.take objectCount) (state.eraseObject address) [] later := by
  cases decrement with
  | knownShared _ foundLookup shared _ =>
      cases lookup.symm.trans foundLookup
      rw [single] at shared
      cases shared
  | knownExclusive _ foundLookup foundPayload _ objects release =>
      cases lookup.symm.trans foundLookup
      rw [payload] at foundPayload
      obtain ⟨sameFields, -, -⟩ := Payload.constructor.inj foundPayload
      subst sameFields
      exact ⟨objects, by
        simpa using release.eraseObject_of_final lookup payload
          (by rw [single]; exact .singleThreaded)⟩

end CertiLean.Runtime
