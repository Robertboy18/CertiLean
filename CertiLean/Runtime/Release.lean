/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Model

/-!
# Release, reset, reuse and deletion

The runtime semantics of freeing objects. `Payload.synchronousChildren?` lists the owned
children that `lean_del_core` releases synchronously, excluding tasks, promises and the
external objects whose finalizer may release Lean objects (`PlainClass`), and `RefCount.Final`, `Heap.erase` and `State.eraseObject` describe
final release. `SynchronousReleaseStep` and `SynchronousRelease` model the deletion
worklist of `lean_dec_ref_cold` and preserve well-formedness and `HeapBelowNext`;
`SynchronousRelease` also preserves the locals and `next`, and one step also preserves the
synchronous-heap fragment.

`ConstructorReleaseField` and `ConstructorReleaseFields` release constructor fields as
`lean_ctor_release` does. `ResetEvaluation` and `ReuseEvaluation` give the concrete
semantics of reset and reuse, installed by `Primitives.withConcreteReset` and
`Primitives.withConcreteReuse`. `PersistentDecrementIdentity` states the source
obligation for an omitted persistent decrement. `DeleteObject` models `lean_del_object`
and `ReferenceDecrement` the decrements selected by the emitter;
`Primitives.withConcreteReferenceEffects` installs both. The only case of `ReferenceDecrement`
with the persistent flag, `ReferenceDecrement.persistent`, keeps the state, which is what that
identity asks; no theorem of this module states the identity for it.
-/

@[expose] public section

namespace CertiLean.Runtime

/--
`PlainClass cls`: the finalizer of the external objects of the class `cls` gives back only what the
class itself allocated, so their final release frees the block and releases no Lean object. In the
Lean 4.37 runtime these are the files (`io_handle_finalizer`, `io.cpp:103`, which calls `fclose`)
and the four kinds of locks (`mutex.cpp:16`, `45`, `76`, `105`, which call `delete`). A finalizer
of another class may release Lean objects, as that of a timer does (`uv/timer.cpp:15`). The number
of a class is a name that the model chooses: it gives the plain classes even numbers.
-/
def PlainClass (cls : Nat) : Prop := cls % 2 = 0

instance (cls : Nat) : Decidable (PlainClass cls) := inferInstanceAs (Decidable (_ = _))

/--
Owned children released synchronously by `lean_del_core`.

Tasks and promises require the task manager, and the finalizer of an external object may release
Lean objects unless its class is plain (`PlainClass`). Their release semantics are separate
trace/concurrency obligations. Invalid ABI-only tags also have no synchronous release rule.
-/
def Payload.synchronousChildren? : Payload → Option (List Value)
  | .constructor objectFields _ _ => some objectFields
  | .closure _ _ fixedArgs => some fixedArgs
  | .array _ _ elements => some elements
  | .scalarArray .. => some []
  | .string .. => some []
  | .mpz _ => some []
  | .thunk value closureValue =>
      some (value.toList ++ closureValue.toList)
  | .ref value => some value.toList
  | .external cls _ => if PlainClass cls then some [] else none
  | .promise _ | .task _ | .structArray | .reserved => none

/-- If every value of `value :: values` is an object value, so is every value of `values`. -/
theorem allObjectValues_of_cons
    (value : Value) (values : List Value)
    (hvalues : allObjectValues (value :: values)) :
    allObjectValues values := by
  intro candidate hcandidate
  exact hvalues candidate <| List.mem_cons_of_mem value hcandidate

/-- A counted object is ready for final release when its logical count is one. -/
inductive RefCount.Final : RefCount → Prop where
  | singleThreaded : Final (.singleThreaded 1)
  | multiThreaded : Final (.multiThreaded 1)

/-- The heap `heap` with no object at `address`; the other addresses keep their objects. -/
def Heap.erase (heap : Heap) (address : Address) : Heap :=
  fun candidate => if candidate = address then none else heap candidate

/-- The erased address holds no object. -/
@[simp]
theorem Heap.erase_self (heap : Heap) (address : Address) :
    heap.erase address address = none := by
  simp [Heap.erase]

/-- Erasing `address` leaves the object at every other address unchanged. -/
theorem Heap.erase_other
    (heap : Heap) (address candidate : Address)
    (haddress : candidate ≠ address) :
    heap.erase address candidate = heap candidate := by
  simp [Heap.erase, haddress]

/-- The state `state` with the object at `address` erased from its heap; the locals and `next`
are unchanged. -/
def State.eraseObject (state : State) (address : Address) : State :=
  { state with heap := state.heap.erase address }

/-- Erasing one object keeps a state well formed under `limits`. -/
theorem State.eraseObject_wellFormed
    (state : State) (address : Address)
    (hstate : state.WellFormed limits) :
    (state.eraseObject address).WellFormed limits := by
  constructor
  · intro candidate object hcandidate
    have haddress : candidate ≠ address := by
      intro heq
      subst candidate
      simp [State.eraseObject] at hcandidate
    apply hstate.heapBelowNext candidate object
    simpa [State.eraseObject, Heap.erase, haddress] using hcandidate
  · intro candidate object hcandidate
    have haddress : candidate ≠ address := by
      intro heq
      subst candidate
      simp [State.eraseObject] at hcandidate
    apply hstate.validObjects candidate object
    simpa [State.eraseObject, Heap.erase, haddress] using hcandidate

/--
One iteration of the synchronous deletion worklist in `lean_dec_ref_cold`.

The worklist contains object values whose owning reference is being consumed.
Final release erases the object and prepends its owned children, matching the
runtime's depth-first TODO list up to worklist order.
-/
inductive SynchronousReleaseStep :
    List Value → State → List Value → State → Prop where
  | tagged
      (payload : Nat) (rest : List Value) (state : State) :
      SynchronousReleaseStep (.tagged payload :: rest) state rest state
  | uncounted
      (hlookup : state.heap address = some object)
      (hreferences : object.header.references = .uncounted) :
      SynchronousReleaseStep (.heap address :: rest) state rest state
  | nonfinal
      (hlookup : state.heap address = some object)
      (hdecrement :
        object.header.references.decrementNonfinal = some references) :
      SynchronousReleaseStep (.heap address :: rest) state rest
        (state.replaceObject address <| object.withReferences references)
  | final
      (hlookup : state.heap address = some object)
      (hfinal : object.header.references.Final)
      (hchildren :
        object.payload.synchronousChildren? = some children) :
      SynchronousReleaseStep (.heap address :: rest) state
        (children ++ rest) (state.eraseObject address)

/-- One synchronous release step keeps a state well formed under `limits`. -/
theorem SynchronousReleaseStep.preserves_wellFormed
    (worklist worklist' : List Value) (state state' : State)
    (hstep : SynchronousReleaseStep worklist state worklist' state')
    (hstate : state.WellFormed limits) :
    state'.WellFormed limits := by
  cases hstep with
  | tagged | uncounted =>
      exact hstate
  | nonfinal hlookup hdecrement =>
      apply State.replaceObject_wellFormed
        (hstate := hstate)
        (hlookup := hlookup)
      apply HeapObject.withReferences_valid
      · exact hstate.validObjects _ _ hlookup
      · exact RefCount.decrementNonfinal_live _ _ hdecrement
  | final =>
      exact State.eraseObject_wellFormed _ _ hstate

/-- Reflexive-transitive execution of the synchronous deletion worklist. -/
inductive SynchronousRelease :
    List Value → State → List Value → State → Prop where
  | refl (worklist : List Value) (state : State) :
      SynchronousRelease worklist state worklist state
  | tail
      (hstep : SynchronousReleaseStep worklist state worklist' state')
      (hrest : SynchronousRelease worklist' state' worklist'' state'') :
      SynchronousRelease worklist state worklist'' state''

/-- A synchronous release, of any number of steps, keeps a state well formed under `limits`. -/
theorem SynchronousRelease.preserves_wellFormed
    (worklist worklist' : List Value) (state state' : State)
    (hrelease : SynchronousRelease worklist state worklist' state')
    (hstate : state.WellFormed limits) :
    state'.WellFormed limits := by
  induction hrelease with
  | refl =>
      exact hstate
  | tail hstep _ ih =>
      exact ih <| hstep.preserves_wellFormed _ _ _ _ hstate

end CertiLean.Runtime

namespace CertiLean.Runtime

open Lean

/--
Every allocated object in a synchronous heap exposes its complete owned-child
list to the release model.
-/
def State.SynchronousHeap (state : State) : Prop :=
  ∀ address object,
    state.heap address = some object →
      ∃ children,
        object.payload.synchronousChildren? = some children

/-- Every synchronous release step preserves the synchronous-heap fragment. -/
theorem SynchronousReleaseStep.preserves_synchronousHeap
    (hstep :
      SynchronousReleaseStep worklist state worklist' state')
    (hsynchronous : state.SynchronousHeap) :
    state'.SynchronousHeap := by
  cases hstep with
  | tagged | uncounted =>
      exact hsynchronous
  | @nonfinal previous references changedAddress _ _
      hlookup hdecrement =>
      intro address object hobject
      by_cases haddress : address = changedAddress
      · subst address
        have heq :
            object = previous.withReferences references := by
          apply Option.some.inj
          simpa [State.replaceObject] using hobject.symm
        subst object
        obtain ⟨children, hchildren⟩ :=
          hsynchronous changedAddress previous hlookup
        exact
          ⟨children,
            by
              simpa [HeapObject.withReferences] using hchildren⟩
      · apply hsynchronous address object
        simpa [State.replaceObject, Heap.insert, haddress] using hobject
  | @final previous children changedAddress _ _
      hlookup hfinal hchildren =>
      intro address object hobject
      have haddress : address ≠ changedAddress := by
        intro heq
        subst address
        simp [State.eraseObject] at hobject
      apply hsynchronous address object
      simpa [State.eraseObject, Heap.erase, haddress] using hobject

/-- Clearing one constructor field preserves the synchronous-heap fragment. -/
theorem State.SynchronousHeap.clearConstructorField
    (state : State) (address : Address) (object : HeapObject)
    (objectFields : List Value)
    (usizeFields : List UInt64)
    (scalarBytes : List UInt8)
    (hsynchronous : state.SynchronousHeap)
    (hpayload :
      object.payload =
        .constructor objectFields usizeFields scalarBytes)
    (index : Nat) :
    (state.replaceObject address <|
      object.withObjectField index Value.erased).SynchronousHeap := by
  intro candidate candidateObject hcandidate
  by_cases haddress : candidate = address
  · subst candidate
    have heq :
        candidateObject =
          object.withObjectField index Value.erased := by
      apply Option.some.inj
      simpa [State.replaceObject] using hcandidate.symm
    subst candidateObject
    exact
      ⟨objectFields.set index Value.erased,
        by
          simp [HeapObject.withObjectField, hpayload,
            Payload.synchronousChildren?]⟩
  · apply hsynchronous candidate candidateObject
    simpa [State.replaceObject, Heap.insert, haddress] using hcandidate

/-- Replacing an allocated object preserves the heap frontier invariant. -/
theorem State.replaceObject_heapBelowNext
    (state : State) (address : Address)
    (previous replacement : HeapObject)
    (hstate : state.HeapBelowNext)
    (hlookup : state.heap address = some previous) :
    (state.replaceObject address replacement).HeapBelowNext := by
  intro candidate object hcandidate
  by_cases haddress : candidate = address
  · subst candidate
    exact hstate address previous hlookup
  · apply hstate candidate object
    simpa [State.replaceObject, Heap.insert, haddress] using hcandidate

/-- Erasing an allocated object preserves the heap frontier invariant. -/
theorem State.eraseObject_heapBelowNext
    (state : State) (address : Address)
    (hstate : state.HeapBelowNext) :
    (state.eraseObject address).HeapBelowNext := by
  intro candidate object hcandidate
  have haddress : candidate ≠ address := by
    intro heq
    subst candidate
    simp [State.eraseObject] at hcandidate
  apply hstate candidate object
  simpa [State.eraseObject, Heap.erase, haddress] using hcandidate

/-- One synchronous release step preserves the heap frontier invariant. -/
theorem SynchronousReleaseStep.preserves_heapBelowNext
    (hstep :
      SynchronousReleaseStep worklist state worklist' state')
    (hstate : state.HeapBelowNext) :
    state'.HeapBelowNext := by
  cases hstep with
  | tagged | uncounted =>
      exact hstate
  | nonfinal hlookup =>
      exact State.replaceObject_heapBelowNext
        _ _ _ _ hstate hlookup
  | final =>
      exact State.eraseObject_heapBelowNext _ _ hstate

/-- A complete synchronous release leaves local-variable bindings unchanged. -/
theorem SynchronousRelease.preserves_read
    (hrelease :
      SynchronousRelease worklist state worklist' state')
    (fvarId : FVarId) :
    state'.read fvarId = state.read fvarId := by
  induction hrelease with
  | refl =>
      rfl
  | tail hstep _ ih =>
      cases hstep <;> exact ih

/-- A complete synchronous release preserves the heap frontier invariant. -/
theorem SynchronousRelease.preserves_heapBelowNext
    (hrelease :
      SynchronousRelease worklist state worklist' state')
    (hstate : state.HeapBelowNext) :
    state'.HeapBelowNext := by
  induction hrelease with
  | refl =>
      exact hstate
  | tail hstep _ ih =>
      exact ih <| hstep.preserves_heapBelowNext hstate

/-- Synchronous release never changes the allocation frontier. -/
theorem SynchronousRelease.preserves_next
    (hrelease :
      SynchronousRelease worklist state worklist' state') :
    state'.next = state.next := by
  induction hrelease with
  | refl =>
      rfl
  | tail hstep _ ih =>
      cases hstep <;> exact ih

/--
Release one owned constructor field and replace the consumed slot by tagged
zero, matching `lean_ctor_release`.

The second lookup records that the constructor being reset survives the child
release. The field equality after release makes the decrement-then-clear order
explicit.
-/
inductive ConstructorReleaseField :
    Address → Nat → State → State → Prop where
  | intro
      (hlookup : state.heap address = some object)
      (hpayload :
        object.payload =
          .constructor objectFields usizeFields scalarBytes)
      (hfield : objectFields[index]? = some child)
      (hrelease :
        SynchronousRelease [child] state [] released)
      (hlookupReleased :
        released.heap address = some releasedObject)
      (hpayloadReleased :
        releasedObject.payload =
          .constructor releasedFields releasedUSize releasedScalar)
      (hfieldReleased : releasedFields[index]? = some child) :
      ConstructorReleaseField address index state
        (released.replaceObject address <|
          releasedObject.withObjectField index Value.erased)

/-- Releasing one constructor field preserves runtime well-formedness. -/
theorem ConstructorReleaseField.preserves_wellFormed
    (hfield :
      ConstructorReleaseField address index state state')
    (hstate : state.WellFormed limits) :
    state'.WellFormed limits := by
  cases hfield with
  | intro _ _ _ hrelease hlookupReleased hpayloadReleased _ =>
      have hreleased :=
        hrelease.preserves_wellFormed _ _ _ _ hstate
      exact State.replaceObject_wellFormed
        _ _ _ _ hreleased hlookupReleased
        (HeapObject.withObjectField_valid
          _ _ _ (hreleased.validObjects _ _ hlookupReleased)
          hpayloadReleased (by trivial))

/-- Releasing one constructor field leaves every local unchanged. -/
theorem ConstructorReleaseField.preserves_read
    (hfield :
      ConstructorReleaseField address index state state')
    (fvarId : FVarId) :
    state'.read fvarId = state.read fvarId := by
  cases hfield with
  | intro _ _ _ hrelease _ _ _ =>
      exact hrelease.preserves_read fvarId

/-- Releasing one constructor field preserves the heap frontier invariant. -/
theorem ConstructorReleaseField.preserves_heapBelowNext
    (hfield :
      ConstructorReleaseField address index state state')
    (hstate : state.HeapBelowNext) :
    state'.HeapBelowNext := by
  cases hfield with
  | intro _ _ _ hrelease hlookupReleased _ _ =>
      exact State.replaceObject_heapBelowNext _ _ _ _
        (hrelease.preserves_heapBelowNext hstate)
        hlookupReleased

/-- Releasing one constructor field never changes the allocation frontier. -/
theorem ConstructorReleaseField.preserves_next
    (hfield :
      ConstructorReleaseField address index state state') :
    state'.next = state.next := by
  cases hfield with
  | intro _ _ _ hrelease _ _ _ =>
      exact hrelease.preserves_next

/--
Release a consecutive prefix of constructor object fields.

The emitter starts this relation at index zero and uses the reset
field count as `count`.
-/
inductive ConstructorReleaseFields :
    Address → Nat → Nat → State → State → Prop where
  | zero (address start : Nat) (state : State) :
      ConstructorReleaseFields address start 0 state state
  | succ
      (hfield :
        ConstructorReleaseField address start state middle)
      (hrest :
        ConstructorReleaseFields address (start + 1) count
          middle final) :
      ConstructorReleaseFields address start (count + 1) state final

/-- Releasing a constructor-field prefix preserves well-formedness. -/
theorem ConstructorReleaseFields.preserves_wellFormed
    (hfields :
      ConstructorReleaseFields address start count state state')
    (hstate : state.WellFormed limits) :
    state'.WellFormed limits := by
  induction hfields with
  | zero =>
      exact hstate
  | succ hfield _ ih =>
      exact ih <| hfield.preserves_wellFormed hstate

/-- Releasing a constructor-field prefix leaves every local unchanged. -/
theorem ConstructorReleaseFields.preserves_read
    (hfields :
      ConstructorReleaseFields address start count state state')
    (fvarId : FVarId) :
    state'.read fvarId = state.read fvarId := by
  induction hfields with
  | zero =>
      rfl
  | succ hfield _ ih =>
      exact ih.trans <| hfield.preserves_read fvarId

/-- Releasing a field prefix never changes the allocation frontier. -/
theorem ConstructorReleaseFields.preserves_next
    (hfields :
      ConstructorReleaseFields address start count state state') :
    state'.next = state.next := by
  induction hfields with
  | zero =>
      rfl
  | succ hfield _ ih =>
      exact ih.trans hfield.preserves_next

/--
Concrete synchronous semantics of the reset primitive emitted for impure LCNF.

An exclusive constructor releases and clears its first `fieldCount` object
fields, retaining the constructor pointer. A non-exclusive object consumes one
reference and returns tagged zero.
-/
inductive ResetEvaluation :
    Nat → Value → State → State → Value → Prop where
  | exclusive
      (hlookup : state.heap address = some object)
      (hpayload :
        object.payload =
          .constructor objectFields usizeFields scalarBytes)
      (hreferences :
        object.header.references = .singleThreaded 1)
      (hcount : fieldCount ≤ objectFields.length)
      (hrelease :
        ConstructorReleaseFields address 0 fieldCount state final) :
      ResetEvaluation fieldCount (.heap address)
        state final (.heap address)
  | shared
      (hlookup : state.heap address = some object)
      (hshared : object.header.references.isExclusive = false)
      (hrelease :
        SynchronousRelease [.heap address] state [] final) :
      ResetEvaluation fieldCount (.heap address)
        state final Value.erased

/-- Concrete reset execution preserves runtime well-formedness. -/
theorem ResetEvaluation.preserves_wellFormed
    (hevaluation :
      ResetEvaluation fieldCount value state state' result)
    (hstate : state.WellFormed limits) :
    state'.WellFormed limits := by
  cases hevaluation with
  | exclusive _ _ _ _ hrelease =>
      exact hrelease.preserves_wellFormed hstate
  | shared _ _ hrelease =>
      exact hrelease.preserves_wellFormed _ _ _ _ hstate

/-- Concrete reset execution leaves every local unchanged. -/
theorem ResetEvaluation.preserves_read
    (hevaluation :
      ResetEvaluation fieldCount value state state' result)
    (fvarId : FVarId) :
    state'.read fvarId = state.read fvarId := by
  cases hevaluation with
  | exclusive _ _ _ _ hrelease =>
      exact hrelease.preserves_read fvarId
  | shared _ _ hrelease =>
      exact hrelease.preserves_read fvarId

/-- Concrete reset never allocates. -/
theorem ResetEvaluation.preserves_next
    (hevaluation :
      ResetEvaluation fieldCount value state state' result) :
    state'.next = state.next := by
  cases hevaluation with
  | exclusive _ _ _ _ hrelease =>
      exact hrelease.preserves_next
  | shared _ _ hrelease =>
      exact hrelease.preserves_next

/-- Replace only reset by the concrete synchronous runtime relation. -/
def Primitives.withConcreteReset
    (primitives : Primitives) : Primitives :=
  { primitives with reset := ResetEvaluation }

end CertiLean.Runtime

namespace CertiLean.Runtime

open Lean
open Lean.Compiler.LCNF

/--
Replace the object-field region of a constructor allocation.

The `USize` and scalar-byte regions remain unchanged. When `updateHeader` is
true, the constructor tag is replaced as well; the reference count and
`m_other` fields are always preserved.
-/
def HeapObject.withReuse
    (object : HeapObject) (info : CtorInfo) (updateHeader : Bool)
    (objectFields : List Value) : HeapObject :=
  match object.payload with
  | .constructor _ usizeFields scalarBytes =>
      {
        header :=
          if updateHeader then
            { object.header with tag := info.cidx }
          else
            object.header
        payload := .constructor objectFields usizeFields scalarBytes
      }
  | _ => object

/--
Concrete state transition emitted for `.reuse`.

A tagged reset result allocates a fresh constructor. A heap reset result keeps
the allocation and its scalar regions, optionally updates the tag, and
replaces exactly the object-field region.
-/
inductive ReuseEvaluation :
    Value → CtorInfo → Bool → List Value →
      State → State → Value → Prop where
  | allocate
      (hsize : objectFields.length = info.size) :
      ReuseEvaluation (.tagged payload) info updateHeader objectFields
        state
        (state.allocateConstructor info objectFields).1
        (state.allocateConstructor info objectFields).2
  | inplace
      (hlookup : state.heap address = some object)
      (hpayload :
        object.payload =
          .constructor previousFields usizeFields scalarBytes)
      (hpreviousSize : previousFields.length = info.size)
      (hsize : objectFields.length = info.size)
      (husize : usizeFields.length = info.usize)
      (hscalar : scalarBytes.length = info.ssize) :
      ReuseEvaluation (.heap address) info updateHeader objectFields
        state
        (state.replaceObject address <|
          object.withReuse info updateHeader objectFields)
        (.heap address)

/-- In-place reuse of a valid constructor object stays valid under `limits` when the previous
object fields, the new object fields, the `USize` fields and the scalar bytes have the sizes that
`info` declares, `CtorReady limits info` holds, and every new object field is an object value. -/
theorem HeapObject.withReuse_valid
    (object : HeapObject) (info : CtorInfo) (updateHeader : Bool)
    (objectFields previousFields : List Value)
    (usizeFields : List UInt64) (scalarBytes : List UInt8)
    (hobject : object.Valid limits)
    (hpayload :
      object.payload =
        .constructor previousFields usizeFields scalarBytes)
    (hpreviousSize : previousFields.length = info.size)
    (hsize : objectFields.length = info.size)
    (husize : usizeFields.length = info.usize)
    (hscalar : scalarBytes.length = info.ssize)
    (hready : CtorReady limits info)
    (hobjects : allObjectValues objectFields) :
    (object.withReuse info updateHeader objectFields).Valid limits := by
  unfold HeapObject.Valid at hobject ⊢
  rw [hpayload] at hobject
  rcases hready with ⟨htag, hfields, hscalars⟩
  cases updateHeader <;> simp only [HeapObject.withReuse, hpayload, ↓reduceIte]
  · exact
      ⟨hobject.1, hobject.2.1,
        hobject.2.2.1.trans (hpreviousSize.trans hsize.symm),
        by simpa [hsize] using hfields,
        by simpa [husize, hscalar] using hscalars,
        hobjects⟩
  · exact
      ⟨hobject.1, htag,
        hobject.2.2.1.trans (hpreviousSize.trans hsize.symm),
        by simpa [hsize] using hfields,
        by simpa [husize, hscalar] using hscalars,
        hobjects⟩

/-- Concrete reuse execution leaves every local unchanged. -/
theorem ReuseEvaluation.preserves_read
    (hevaluation :
      ReuseEvaluation resetValue info updateHeader objectFields
        state state' result)
    (fvarId : FVarId) :
    state'.read fvarId = state.read fvarId := by
  cases hevaluation with
  | allocate | inplace =>
      rfl

/-- Concrete reuse execution preserves the heap frontier invariant. -/
theorem ReuseEvaluation.preserves_heapBelowNext
    (hevaluation :
      ReuseEvaluation resetValue info updateHeader objectFields
        state state' result)
    (hstate : state.HeapBelowNext) :
    state'.HeapBelowNext := by
  cases hevaluation with
  | allocate =>
      exact
        State.allocate_heapBelowNext state
          (HeapObject.initialConstructor info objectFields) hstate
  | inplace hlookup =>
      exact
        State.replaceObject_heapBelowNext state _ _ _ hstate hlookup

/-- Concrete reuse execution keeps a state well formed under `limits` when `CtorReady limits info`
holds and every new object field is an object value. -/
theorem ReuseEvaluation.preserves_wellFormed
    (hevaluation :
      ReuseEvaluation resetValue info updateHeader objectFields
        state state' result)
    (hstate : state.WellFormed limits)
    (hready : CtorReady limits info)
    (hobjects : allObjectValues objectFields) :
    state'.WellFormed limits := by
  cases hevaluation with
  | allocate hsize =>
      exact
        State.allocateConstructor_wellFormed
          state limits info objectFields hstate hready hsize hobjects
  | inplace hlookup hpayload hpreviousSize hsize husize hscalar =>
      apply State.replaceObject_wellFormed
        state _ _ _ hstate hlookup
      exact
        HeapObject.withReuse_valid
          _ _ _ _ _ _ _ (hstate.validObjects _ _ hlookup)
          hpayload hpreviousSize hsize husize hscalar hready hobjects

/-- Replace only reuse by the concrete runtime relation `ReuseEvaluation`. -/
def Primitives.withConcreteReuse (primitives : Primitives) : Primitives :=
  { primitives with reuse := ReuseEvaluation }

end CertiLean.Runtime

namespace CertiLean

open Lean.Compiler.LCNF

namespace Runtime

/--
The explicit source-runtime obligation for a decrement suppressed by the
emitter's persistent flag.
-/
structure PersistentDecrementIdentity
    (primitives : Primitives) : Prop where
  state_eq :
    ∀ {value : Value} {count : Nat} {check : Bool}
        {knownObjects : Option Nat} {state state' : State},
      primitives.decrement value count check true knownObjects state state' →
        state' = state

/--
A persistent increment in the concrete runtime leaves the complete
source state unchanged.
-/
theorem model_persistent_increment_state_eq
    (primitives : Primitives)
    {value : Value}
    {count : Nat}
    {check : Bool}
    {state state' : State}
    (step :
      (model primitives).increment value count check true state state') :
    state' = state := by
  cases step
  rfl

end Runtime

end CertiLean

namespace CertiLean.Runtime

open Lean

/--
Concrete effect of `lean_del_object`.

Tagged and unboxed scalar values are ignored. A heap value is deallocated
directly without traversing its payload.
-/
inductive DeleteObject : Value → State → State → Prop where
  | tagged (payload : Nat) (state : State) :
      DeleteObject (.tagged payload) state state
  | scalar (value : Scalar) (state : State) :
      DeleteObject (.scalar value) state state
  | heap
      (hlookup : state.heap address = some object) :
      DeleteObject (.heap address) state (state.eraseObject address)

/-- Direct deletion preserves heap well-formedness. -/
theorem DeleteObject.preserves_wellFormed
    (hdelete : DeleteObject value state state')
    (hstate : state.WellFormed limits) :
    state'.WellFormed limits := by
  cases hdelete with
  | tagged | scalar =>
      exact hstate
  | heap =>
      exact State.eraseObject_wellFormed _ _ hstate

end CertiLean.Runtime

namespace CertiLean.Runtime

/--
Concrete reference-decrement behavior selected by `LCNF.EmitC`.

Persistent decrements emit no runtime call. Generic checked decrements ignore
tagged values, while heap values run the synchronous release worklist. The
known-layout path mirrors `lean_dec_ref_known`: shared objects use ordinary
reference decrement, and exclusive constructors release the declared object
field prefix before freeing the constructor itself.
-/
inductive ReferenceDecrement :
    Value → Nat → Bool → Bool → Option Nat → State → State → Prop where
  | persistent
      (value : Value) (count : Nat) (check : Bool)
      (knownObjects : Option Nat) (state : State) :
      ReferenceDecrement value count check true knownObjects state state
  | taggedChecked
      (payload count : Nat) (hcount : count = 1) (state : State) :
      ReferenceDecrement (.tagged payload) count true false none state state
  | genericHeap
      (hcount : count = 1)
      (hrelease :
        SynchronousRelease [.heap address] state [] final) :
      ReferenceDecrement (.heap address) count check false none state final
  | knownShared
      (hcount : count = 1)
      (hlookup : state.heap address = some object)
      (hshared : object.header.references.isExclusive = false)
      (hrelease :
        SynchronousRelease [.heap address] state [] final) :
      ReferenceDecrement (.heap address) count check false
        (some objectCount) state final
  | knownExclusive
      (hcount : count = 1)
      (hlookup : state.heap address = some object)
      (hpayload :
        object.payload =
          .constructor objectFields usizeFields scalarBytes)
      (hreferences :
        object.header.references = .singleThreaded 1)
      (hobjects : objectCount ≤ objectFields.length)
      (hrelease :
        ConstructorReleaseFields address 0 objectCount state released) :
      ReferenceDecrement (.heap address) count check false
        (some objectCount) state (released.eraseObject address)

/-- Concrete reference decrement leaves every local unchanged. -/
theorem ReferenceDecrement.preserves_read
    (hdecrement :
      ReferenceDecrement value count check isPersistent knownObjects
        state state')
    (fvarId : Lean.FVarId) :
    state'.read fvarId = state.read fvarId := by
  cases hdecrement with
  | persistent | taggedChecked =>
      rfl
  | genericHeap _ hrelease | knownShared _ _ _ hrelease =>
      exact hrelease.preserves_read fvarId
  | knownExclusive _ _ _ _ _ hrelease =>
      simpa [State.eraseObject, State.read] using
        hrelease.preserves_read fvarId

/--
A generic decrement (`lean_dec` or `lean_dec_ref`) of a heap object whose count stays live
(`RefCount.decrementNonfinal`: a count of at least two goes down by one, and an `uncounted` or
`stuck` count stays as it is) replaces the count of the object and frees nothing: the release
worklist takes one non-final step.
-/
theorem ReferenceDecrement.nonfinal
    (hlookup : state.heap address = some object)
    (hdecrement : object.header.references.decrementNonfinal = some references) :
    ReferenceDecrement (.heap address) 1 check false none state
      (state.replaceObject address <| object.withReferences references) :=
  .genericHeap rfl (.tail (.nonfinal hlookup hdecrement) (.refl [] _))

/--
Replace the abstract decrement and direct-deletion fields by the concrete
runtime relations. The result reads every case tag (`smallTags` is off), whatever `primitives`
does: it is the counted side of the lifts from a logical run, which may read any tag.
-/
def Primitives.withConcreteReferenceEffects
    (primitives : Primitives) : Primitives :=
  { primitives with
    decrement := ReferenceDecrement
    delete := DeleteObject
    smallTags := false }

/-- The model with the concrete reference effects reads every case tag. -/
theorem Primitives.withConcreteReferenceEffects_smallTags (primitives : Primitives) :
    primitives.withConcreteReferenceEffects.smallTags = false :=
  rfl

/-- The model with the concrete reference effects reads the case tag of every value that has one. -/
theorem Primitives.withConcreteReferenceEffects_tag {primitives : Primitives} {value : Value}
    {state : State} {tag : Nat} (found : value.caseTag? state = some tag) :
    (model primitives.withConcreteReferenceEffects).tag value state = some tag :=
  Value.readTag?_of_caseTag? found fun on =>
    nomatch primitives.withConcreteReferenceEffects_smallTags.symm.trans on

end CertiLean.Runtime
