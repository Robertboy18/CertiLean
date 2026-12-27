/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Heap.Call.Frame
public import CertiLean.Simulation.Ownership.ResetDelete

import all CertiLean.Runtime.Box

/-!
# The frame laws of the source primitives

The premises of `closedCall_frameKeep` hold at the primitives of the source models,
`Source.Model.prims.withPartialApply globals`, for every `globals`: an object at an address that
no other object reaches (`State.CellOut`) is left alone by every literal, partial application,
box, unbox, `dec`, `del` and modeled extern, which run the same way from the state without the
object. Every result below is for every state, cell and object.

* `StepFrameKeep.of_erase`, `StepFrameKeep.erase` and the same for `EffectFrameKeep`: the frame
  law as a run from the state without the cell to the outcome without the cell.
* `State.CellOut.allocate`, `State.CellOut.child_ne`, `State.CellOut.eraseObject`: an allocation
  keeps `CellOut`, no child of another object is `.heap cell`, and erasing another object keeps
  `CellOut`.
* `SynchronousRelease.frameKeep`, `ConstructorReleaseFields.frameKeep`: the release worklist and
  the release of constructor fields run the same way without the cell.
* `referenceDecrement_frameKeep`, `deleteObject_frameKeep`, `Primitives.ReferenceEffectFrame.of_concrete`:
  the frame laws of the concrete `dec` and `del`.
* `literalEvaluation_frameKeep`, `closurePartialApply_frameKeep`, `boxEvaluation_frameKeep`,
  `unboxEvaluation_frameKeep`: the frame laws of the concrete let primitives.
* `Source.Model.prim_frameKeep`: the modeled externs keep the frame law.
* `Source.Model.prims_letFrame`, `Source.Model.prims_referenceEffectFrame`: the laws at
  `prims.withPartialApply globals`.
* `Source.Model.prims_closeCallsAt_frameOut`: the closed calls of every program over the modeled
  externs, the calls of `prims.closeCallsAt globals P`, have the frame law `CallFrameOut`.
-/

@[expose] public section

namespace CertiLean.Runtime

open Lean Lean.Compiler.LCNF

/-- The frame law of a step with a result from its run without the cell: a run from the state
without the cell to the outcome without the cell, with the outcome keeping `CellOut`. -/
theorem StepFrameKeep.of_erase {inputs : List Value} {step step' : State → State → Value → Prop}
    (erase : ∀ (state state' : State) (result : Value) (cell : Address) (object : HeapObject),
      state.CellOut cell object → (∀ value ∈ inputs, value ≠ .heap cell) →
      step state state' result →
      step' (state.eraseObject cell) (state'.eraseObject cell) result ∧ state.next ≤ state'.next ∧
        (∀ fvarId, state'.read fvarId = state.read fvarId) ∧ result ≠ .heap cell ∧
        state'.CellOut cell object) :
    StepFrameKeep inputs step step' := by
  intro state state' result cell object out away run
  obtain ⟨run', below, reads, notCell, out'⟩ := erase state state' result cell object out away run
  exact ⟨state'.eraseObject cell, run', Heap.erase_self _ _, below,
    State.eraseObject_restore out'.lookup, reads, notCell, out'⟩

/-- The frame law of a step with no result from its run without the cell. -/
theorem EffectFrameKeep.of_erase {inputs : List Value} {step step' : State → State → Prop}
    (erase : ∀ (state state' : State) (cell : Address) (object : HeapObject),
      state.CellOut cell object → (∀ value ∈ inputs, value ≠ .heap cell) → step state state' →
      step' (state.eraseObject cell) (state'.eraseObject cell) ∧ state.next ≤ state'.next ∧
        (∀ fvarId, state'.read fvarId = state.read fvarId) ∧ state'.CellOut cell object) :
    EffectFrameKeep inputs step step' := by
  intro state state' cell object out away run
  obtain ⟨run', below, reads, out'⟩ := erase state state' cell object out away run
  exact ⟨state'.eraseObject cell, run', Heap.erase_self _ _, below,
    State.eraseObject_restore out'.lookup, reads, out'⟩

/-- A step with the frame law runs from the state without the cell to the outcome without the
cell, for every run beside a cell that no input names. -/
theorem StepFrameKeep.erase {inputs : List Value} {step step' : State → State → Value → Prop}
    (keep : StepFrameKeep inputs step step') {state state' : State} {result : Value}
    {cell : Address} {object : HeapObject} (out : state.CellOut cell object)
    (away : ∀ value ∈ inputs, value ≠ .heap cell) (run : step state state' result) :
    step' (state.eraseObject cell) (state'.eraseObject cell) result ∧ state.next ≤ state'.next ∧
      (∀ fvarId, state'.read fvarId = state.read fvarId) ∧ result ≠ .heap cell ∧
      state'.CellOut cell object := by
  obtain ⟨erased', run', gone, below, restored, reads, notCell, out'⟩ :=
    keep state state' result cell object out away run
  subst restored
  rw [State.eraseObject_insert_of_none gone]
  exact ⟨run', below, reads, notCell, out'⟩

/-- An effect with the frame law runs from the state without the cell to the outcome without
the cell, for every run beside a cell that no input names. -/
theorem EffectFrameKeep.erase {inputs : List Value} {step step' : State → State → Prop}
    (keep : EffectFrameKeep inputs step step') {state state' : State} {cell : Address}
    {object : HeapObject} (out : state.CellOut cell object)
    (away : ∀ value ∈ inputs, value ≠ .heap cell) (run : step state state') :
    step' (state.eraseObject cell) (state'.eraseObject cell) ∧ state.next ≤ state'.next ∧
      (∀ fvarId, state'.read fvarId = state.read fvarId) ∧ state'.CellOut cell object := by
  obtain ⟨erased', run', gone, below, restored, reads, out'⟩ :=
    keep state state' cell object out away run
  subst restored
  rw [State.eraseObject_insert_of_none gone]
  exact ⟨run', below, reads, out'⟩

/-- Allocating an object whose synchronous children are not `.heap cell` commutes with erasing
the cell and keeps `CellOut`, for every state and object. -/
theorem State.CellOut.allocate {state : State} {cell : Address} {object target : HeapObject}
    {fields : List Value} (out : state.CellOut cell object)
    (children : target.payload.synchronousChildren? = some fields)
    (away : ∀ value ∈ fields, value ≠ .heap cell) :
    (state.allocate target).1.eraseObject cell = ((state.eraseObject cell).allocate target).1 ∧
      state.next ≤ (state.allocate target).1.next ∧
      (∀ fvarId, (state.allocate target).1.read fvarId = state.read fvarId) ∧
      (state.allocate target).2 ≠ .heap cell ∧ (state.allocate target).1.CellOut cell object := by
  obtain ⟨run', rest⟩ := (allocate_frameKeep children).erase (state' := (state.allocate target).1)
    (result := (state.allocate target).2) out away rfl
  exact ⟨(congrArg Prod.fst run').symm, rest⟩

/-- The address of a heap value in front of a list with no `.heap cell` is not the cell. -/
theorem address_ne_of_away {cell address : Address} {rest : List Value}
    (away : ∀ value ∈ Value.heap address :: rest, value ≠ .heap cell) : address ≠ cell :=
  fun same => away _ (List.mem_cons_self ..) (congrArg Value.heap same)

/-- No synchronous child of an object other than the cell is `.heap cell`, for every state at
`CellOut`: such a child would be an edge to the cell. -/
theorem State.CellOut.child_ne {state : State} {cell address : Address}
    {object found : HeapObject} {children : List Value} {child : Value}
    (out : state.CellOut cell object) (other : address ≠ cell)
    (lookupA : state.heap address = some found)
    (childrenA : found.payload.synchronousChildren? = some children) (member : child ∈ children) :
    child ≠ .heap cell := by
  intro equal
  subst equal
  have positive := Source.Ownership.Invariant.heapOwnedCountExcept_pos_of_mem (cells := [cell])
    out.belowNext (fun inCells => other (List.mem_singleton.mp inCells)) lookupA childrenA member
  rw [out.edges] at positive
  exact Nat.lt_irrefl _ positive

/-- Erasing an object other than the cell keeps `CellOut`, for every state: it removes edges
and adds none. -/
theorem State.CellOut.eraseObject {state : State} {cell address : Address} {object : HeapObject}
    (out : state.CellOut cell object) (other : address ≠ cell) :
    (state.eraseObject address).CellOut cell object := by
  have lookupOf : ∀ holder found, (state.eraseObject address).heap holder = some found →
      state.heap holder = some found := by
    intro holder found lookupH
    by_cases same : holder = address
    · subst same
      change state.heap.erase holder holder = some found at lookupH
      rw [Heap.erase_self] at lookupH
      exact nomatch lookupH
    · rwa [State.eraseObject_heap_other same] at lookupH
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [State.eraseObject_heap_other (Ne.symm other)]
    exact out.lookup
  · intro holder found lookupH
    exact out.belowNext holder found (lookupOf holder found lookupH)
  · show (state.heap.erase address).ownedCountUpToExcept [cell] state.next cell = 0
    rw [Heap.ownedCountUpToExcept_erase]
    have edges : state.heap.ownedCountUpToExcept [cell] state.next cell = 0 := out.edges
    by_cases below : address < state.next
    · have split := Heap.ownedCountUpToExcept_cons state.heap [cell] address state.next cell below
        (fun inCells => other (List.mem_singleton.mp inCells))
      omega
    · rw [Heap.ownedCountUpToExcept_cons_of_le _ _ _ _ _ (Nat.le_of_not_lt below)]
      exact edges
  · intro holder found holderOther lookupH
    exact out.synchronous holder found holderOther (lookupOf holder found lookupH)

/-- One release step from a worklist with no `.heap cell` runs the same way without the cell,
leaves a worklist with no `.heap cell` and keeps `CellOut`, for every worklist and state. -/
theorem SynchronousReleaseStep.frameKeep {worklist worklist' : List Value} {state state' : State}
    {cell : Address} {object : HeapObject}
    (step : SynchronousReleaseStep worklist state worklist' state')
    (out : state.CellOut cell object) (away : ∀ value ∈ worklist, value ≠ .heap cell) :
    SynchronousReleaseStep worklist (state.eraseObject cell) worklist' (state'.eraseObject cell) ∧
      (∀ value ∈ worklist', value ≠ .heap cell) ∧ state'.CellOut cell object := by
  refine ⟨(step.eraseObject_away (fun member => away _ member rfl)).1, ?_⟩
  cases step with
  | tagged => exact ⟨fun value member => away value (List.mem_cons_of_mem _ member), out⟩
  | uncounted => exact ⟨fun value member => away value (List.mem_cons_of_mem _ member), out⟩
  | nonfinal hlookup hdecrement =>
      have other := address_ne_of_away away
      obtain ⟨children, synchronous⟩ := out.synchronous _ _ other hlookup
      exact ⟨fun value member => away value (List.mem_cons_of_mem _ member),
        out.replaceObject other hlookup ⟨children, synchronous⟩ (Nat.le_refl _)⟩
  | final hlookup hfinal hchildren =>
      have other := address_ne_of_away away
      refine ⟨?_, out.eraseObject other⟩
      intro value member
      rcases List.mem_append.mp member with inChildren | inRest
      · exact out.child_ne other hlookup hchildren inChildren
      · exact away value (List.mem_cons_of_mem _ inRest)

/-- The release worklist from a worklist with no `.heap cell` runs the same way without the
cell and keeps `CellOut`, for every worklist and state. -/
theorem SynchronousRelease.frameKeep {worklist worklist' : List Value} {state state' : State}
    {cell : Address} {object : HeapObject}
    (release : SynchronousRelease worklist state worklist' state') :
    state.CellOut cell object → (∀ value ∈ worklist, value ≠ .heap cell) →
    SynchronousRelease worklist (state.eraseObject cell) worklist' (state'.eraseObject cell) ∧
      state'.CellOut cell object := by
  induction release with
  | refl => exact fun out _ => ⟨.refl _ _, out⟩
  | tail step _ ih =>
      intro out away
      obtain ⟨step', away', out'⟩ := step.frameKeep out away
      obtain ⟨rest', out''⟩ := ih out' away'
      exact ⟨.tail step' rest', out''⟩

/-- Releasing one field of a constructor other than the cell runs the same way without the cell
and keeps `CellOut`, for every constructor, index and state. -/
theorem ConstructorReleaseField.frameKeep {address index : Nat} {state state' : State}
    {cell : Address} {object : HeapObject}
    (field : ConstructorReleaseField address index state state')
    (out : state.CellOut cell object) (other : address ≠ cell) :
    ConstructorReleaseField address index (state.eraseObject cell) (state'.eraseObject cell) ∧
      state'.CellOut cell object := by
  cases field with
  | intro hlookup hpayload hfield hrelease hlookupReleased hpayloadReleased hfieldReleased =>
      have childAway := out.child_ne other hlookup (by rw [hpayload]; rfl)
        (List.mem_of_getElem? hfield)
      obtain ⟨release', outReleased⟩ := hrelease.frameKeep out (away_one childAway)
      refine ⟨?_, outReleased.replaceObject other hlookupReleased
        (by simp [HeapObject.withObjectField, hpayloadReleased, Payload.synchronousChildren?]) ?_⟩
      · rw [State.eraseObject_replaceObject_comm _ _ _ _ (Ne.symm other)]
        exact .intro (by rw [State.eraseObject_heap_other other]; exact hlookup) hpayload hfield
          release' (by rw [State.eraseObject_heap_other other]; exact hlookupReleased)
          hpayloadReleased hfieldReleased
      · have split := HeapObject.synchronousOwnedCount_withObjectField_erased _ _ _ _ index _ cell
          hpayloadReleased hfieldReleased
        omega

/-- Releasing a prefix of the fields of a constructor other than the cell runs the same way
without the cell and keeps `CellOut`, for every constructor, prefix and state. -/
theorem ConstructorReleaseFields.frameKeep {address start count : Nat} {state state' : State}
    {cell : Address} {object : HeapObject}
    (fields : ConstructorReleaseFields address start count state state') :
    state.CellOut cell object → address ≠ cell →
    ConstructorReleaseFields address start count (state.eraseObject cell)
        (state'.eraseObject cell) ∧ state'.CellOut cell object := by
  induction fields with
  | zero => exact fun out _ => ⟨.zero _ _ _, out⟩
  | succ field _ ih =>
      intro out other
      obtain ⟨field', out'⟩ := field.frameKeep out other
      obtain ⟨rest', out''⟩ := ih out' other
      exact ⟨.succ field' rest', out''⟩

/-- Non-final decrements keep the frame law, for every value and flags: a heap decrement
rewrites the header of an object other than the cell. -/
theorem decrementNonfinal_frameKeep (value : Value) (check persistent : Bool)
    (objects : Option Nat) :
    EffectFrameKeep [value] (DecrementNonfinal value check persistent objects)
      (DecrementNonfinal value check persistent objects) := by
  refine EffectFrameKeep.of_erase fun state state' cell object out away run => ?_
  cases run with
  | persistent => exact ⟨.persistent _ _ _ _, Nat.le_refl _, fun _ => rfl, out⟩
  | taggedChecked => exact ⟨.taggedChecked _ _ _, Nat.le_refl _, fun _ => rfl, out⟩
  | heap hlookup hdecrement =>
      have other := address_ne_of_away away
      obtain ⟨children, synchronous⟩ := out.synchronous _ _ other hlookup
      refine ⟨?_, Nat.le_refl _, fun _ => rfl,
        out.replaceObject other hlookup ⟨children, synchronous⟩ (Nat.le_refl _)⟩
      rw [State.eraseObject_replaceObject_comm _ _ _ _ (Ne.symm other)]
      exact .heap (by rw [State.eraseObject_heap_other other]; exact hlookup) hdecrement

/-- The concrete `dec` keeps the frame law, for every value, count and flags: the release
worklist and the release of the fields of a known constructor never reach the cell. -/
theorem referenceDecrement_frameKeep (value : Value) (count : Nat) (check persistent : Bool)
    (objects : Option Nat) :
    EffectFrameKeep [value] (ReferenceDecrement value count check persistent objects)
      (ReferenceDecrement value count check persistent objects) := by
  refine EffectFrameKeep.of_erase fun state state' cell object out away run => ?_
  cases run with
  | persistent => exact ⟨.persistent _ _ _ _ _, Nat.le_refl _, fun _ => rfl, out⟩
  | taggedChecked _ _ hcount => exact ⟨.taggedChecked _ _ hcount _, Nat.le_refl _, fun _ => rfl, out⟩
  | genericHeap hcount hrelease =>
      obtain ⟨release', out'⟩ := hrelease.frameKeep out away
      exact ⟨.genericHeap hcount release', Nat.le_of_eq hrelease.preserves_next.symm,
        hrelease.preserves_read, out'⟩
  | knownShared hcount hlookup hshared hrelease =>
      have other := address_ne_of_away away
      obtain ⟨release', out'⟩ := hrelease.frameKeep out away
      exact ⟨.knownShared hcount (by rw [State.eraseObject_heap_other other]; exact hlookup)
        hshared release', Nat.le_of_eq hrelease.preserves_next.symm, hrelease.preserves_read, out'⟩
  | knownExclusive hcount hlookup hpayload hreferences hobjects hrelease =>
      have other := address_ne_of_away away
      obtain ⟨release', out'⟩ := hrelease.frameKeep out other
      refine ⟨?_, Nat.le_of_eq hrelease.preserves_next.symm, hrelease.preserves_read,
        out'.eraseObject other⟩
      rw [State.eraseObject_comm _ _ cell]
      exact .knownExclusive hcount (by rw [State.eraseObject_heap_other other]; exact hlookup)
        hpayload hreferences hobjects release'

/-- The concrete `del` keeps the frame law, for every value: it frees an object other than the
cell. -/
theorem deleteObject_frameKeep (value : Value) :
    EffectFrameKeep [value] (DeleteObject value) (DeleteObject value) := by
  refine EffectFrameKeep.of_erase fun state state' cell object out away run => ?_
  cases run with
  | tagged => exact ⟨.tagged _ _, Nat.le_refl _, fun _ => rfl, out⟩
  | scalar => exact ⟨.scalar _ _, Nat.le_refl _, fun _ => rfl, out⟩
  | heap hlookup =>
      have other := address_ne_of_away away
      refine ⟨?_, Nat.le_refl _, fun _ => rfl, out.eraseObject other⟩
      rw [State.eraseObject_comm _ _ cell]
      exact .heap (by rw [State.eraseObject_heap_other other]; exact hlookup)

/-- The frame laws of `dec` and `del` hold at every primitives whose `dec` and `del` are the
concrete `ReferenceDecrement` and `DeleteObject`. -/
theorem Primitives.ReferenceEffectFrame.of_concrete {primitives : Primitives}
    (decrement : primitives.decrement = ReferenceDecrement)
    (delete : primitives.delete = DeleteObject) : primitives.ReferenceEffectFrame := by
  refine ⟨fun value count check persistent objects => ?_, fun value => ?_⟩
  · rw [decrement]
    exact referenceDecrement_frameKeep value count check persistent objects
  · rw [delete]
    exact deleteObject_frameKeep value

/-- The concrete literals keep the frame law, for every runtime limits and literal: a large
natural or a string allocates an object with no children. -/
theorem literalEvaluation_frameKeep (limits : RuntimeLimits) (literal : LitValue) :
    StepFrameKeep [] (LiteralEvaluation limits literal) (LiteralEvaluation limits literal) := by
  refine StepFrameKeep.of_erase fun state state' result cell object out _ run => ?_
  cases run with
  | natImmediate hsmall => exact ⟨.natImmediate hsmall, Nat.le_refl _, fun _ => rfl, nofun, out⟩
  | @natMPZ value _ hlarge =>
      obtain ⟨erased, rest⟩ := out.allocate (target := HeapObject.initialMPZ value) rfl
        (fun _ member => nomatch member)
      exact ⟨by rw [erased]; exact .natMPZ hlarge, rest⟩
  | @string text _ =>
      obtain ⟨erased, rest⟩ := out.allocate (target := HeapObject.initialString text) rfl
        (fun _ member => nomatch member)
      exact ⟨by rw [erased]; exact .string, rest⟩
  | uint8 => exact ⟨.uint8, Nat.le_refl _, fun _ => rfl, nofun, out⟩
  | uint16 => exact ⟨.uint16, Nat.le_refl _, fun _ => rfl, nofun, out⟩
  | uint32 => exact ⟨.uint32, Nat.le_refl _, fun _ => rfl, nofun, out⟩
  | uint64 => exact ⟨.uint64, Nat.le_refl _, fun _ => rfl, nofun, out⟩
  | usize => exact ⟨.usize, Nat.le_refl _, fun _ => rfl, nofun, out⟩

/-- The concrete partial applications keep the frame law, for every arities, function and fixed
arguments: the closure holds the fixed arguments, none of which is `.heap cell`. -/
theorem closurePartialApply_frameKeep (globals : GlobalInfo) (name : Name) (values : List Value) :
    StepFrameKeep values (closurePartialApply globals name values)
      (closurePartialApply globals name values) := by
  refine StepFrameKeep.of_erase fun state state' result cell object out away run => ?_
  obtain ⟨arity, known, fewer, application⟩ := run
  obtain ⟨rfl, rfl⟩ : state' = (state.allocateClosure name arity values).1 ∧
      result = (state.allocateClosure name arity values).2 :=
    ⟨congrArg Prod.fst application.allocation.symm, congrArg Prod.snd application.allocation.symm⟩
  obtain ⟨erased, rest⟩ :=
    out.allocate (target := HeapObject.initialClosure name arity values) rfl away
  exact ⟨⟨arity, known, fewer, ⟨Prod.ext erased.symm rfl, application.argumentsObjectValues⟩⟩,
    rest⟩

/-- The concrete boxing keeps the frame law, for every byte order, type and value: a boxed
scalar has no children. -/
theorem boxEvaluation_frameKeep (byteOrder : ByteOrder) (type : Expr) (value : Value) :
    StepFrameKeep [value] (BoxEvaluation byteOrder type value)
      (BoxEvaluation byteOrder type value) := by
  refine StepFrameKeep.of_erase fun state state' result cell object out _ run => ?_
  cases run with
  | uint8 => exact ⟨.uint8, Nat.le_refl _, fun _ => rfl, nofun, out⟩
  | uint16 => exact ⟨.uint16, Nat.le_refl _, fun _ => rfl, nofun, out⟩
  | uint32 => exact ⟨.uint32, Nat.le_refl _, fun _ => rfl, nofun, out⟩
  | @uint64 scalar _ =>
      obtain ⟨erased, rest⟩ := out.allocate
        (target := HeapObject.initialBoxedScalar byteOrder (.uint64 scalar)) rfl
        (fun _ member => nomatch member)
      exact ⟨by rw [erased]; exact .uint64, rest⟩
  | @usize scalar _ =>
      obtain ⟨erased, rest⟩ := out.allocate
        (target := HeapObject.initialBoxedScalar byteOrder (.usize scalar)) rfl
        (fun _ member => nomatch member)
      exact ⟨by rw [erased]; exact .usize, rest⟩
  | @float bits _ =>
      obtain ⟨erased, rest⟩ := out.allocate
        (target := HeapObject.initialBoxedScalar byteOrder (.floatBits bits)) rfl
        (fun _ member => nomatch member)
      exact ⟨by rw [erased]; exact .float, rest⟩
  | @float32 bits _ =>
      obtain ⟨erased, rest⟩ := out.allocate
        (target := HeapObject.initialBoxedScalar byteOrder (.float32Bits bits)) rfl
        (fun _ member => nomatch member)
      exact ⟨by rw [erased]; exact .float32, rest⟩

/-- The concrete unboxing keeps the frame law, for every byte order, type and value: it reads an
object other than the cell and returns a scalar. -/
theorem unboxEvaluation_frameKeep (byteOrder : ByteOrder) (type : Expr) (value : Value) :
    StepFrameKeep [value] (UnboxEvaluation byteOrder type value)
      (UnboxEvaluation byteOrder type value) := by
  refine StepFrameKeep.of_erase fun state state' result cell object out away run => ?_
  cases run with
  | uint8 => exact ⟨.uint8, Nat.le_refl _, fun _ => rfl, nofun, out⟩
  | uint16 => exact ⟨.uint16, Nat.le_refl _, fun _ => rfl, nofun, out⟩
  | uint32 => exact ⟨.uint32, Nat.le_refl _, fun _ => rfl, nofun, out⟩
  | uint64 hlookup htag hpayload hbytes =>
      exact ⟨.uint64 (by rw [State.eraseObject_heap_other (address_ne_of_away away)]; exact hlookup)
        htag hpayload hbytes, Nat.le_refl _, fun _ => rfl, nofun, out⟩
  | usize hlookup htag hpayload =>
      exact ⟨.usize (by rw [State.eraseObject_heap_other (address_ne_of_away away)]; exact hlookup)
        htag hpayload, Nat.le_refl _, fun _ => rfl, nofun, out⟩
  | float hlookup htag hpayload hbytes =>
      exact ⟨.float (by rw [State.eraseObject_heap_other (address_ne_of_away away)]; exact hlookup)
        htag hpayload hbytes, Nat.le_refl _, fun _ => rfl, nofun, out⟩
  | float32 hlookup htag hpayload hbytes =>
      have lookup' := hlookup
      rw [← State.eraseObject_heap_other (address_ne_of_away away)] at lookup'
      exact ⟨.float32 lookup' htag hpayload hbytes, Nat.le_refl _, fun _ => rfl, nofun, out⟩

/-- Both values of a pair with no `.heap cell` are not `.heap cell`. -/
theorem away_of_pair {cell : Address} {first second : Value}
    (away : ∀ value ∈ [first, second], value ≠ Value.heap cell) :
    first ≠ .heap cell ∧ second ≠ .heap cell :=
  ⟨away _ (List.mem_cons_self ..), away _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))⟩

end CertiLean.Runtime

namespace CertiLean.Source.Model

open Lean Lean.Compiler.LCNF CertiLean.Runtime

/-- A `Nat` representation by a value other than `.heap cell` holds without the cell. -/
theorem NatRep.eraseObject {s : State} {n : Nat} {v : Value} {cell : Address}
    (rep : NatRep s n v) (away : v ≠ .heap cell) : NatRep (s.eraseObject cell) n v := by
  rcases rep with small | ⟨large, a, o, rfl, lookup, payload⟩
  · exact .inl small
  · refine .inr ⟨large, a, o, rfl, ?_, payload⟩
    rw [State.eraseObject_heap_other (fun same => away (congrArg Value.heap same))]
    exact lookup

/-- An `Int` representation by a value other than `.heap cell` holds without the cell. -/
theorem IntRep.eraseObject {s : State} {i : Int} {v : Value} {cell : Address}
    (rep : IntRep s i v) (away : v ≠ .heap cell) : IntRep (s.eraseObject cell) i v := by
  rcases rep with small | ⟨large, a, o, rfl, lookup, payload⟩
  · exact .inl small
  · refine .inr ⟨large, a, o, rfl, ?_, payload⟩
    rw [State.eraseObject_heap_other (fun same => away (congrArg Value.heap same))]
    exact lookup

/-- The `Int` representations of values none of which is `.heap cell` hold without the cell. -/
theorem IntReps.eraseObject {s : State} {is : List Int} {vs : List Value} {cell : Address}
    (reps : IntReps s is vs) :
    (∀ value ∈ vs, value ≠ .heap cell) → IntReps (s.eraseObject cell) is vs := by
  induction reps with
  | nil => exact fun _ => .nil
  | cons head _ ih =>
      intro away
      exact .cons (head.eraseObject (away _ (List.mem_cons_self ..)))
        (ih fun value member => away value (List.mem_cons_of_mem _ member))

/-- The result of `Int.ofNat` keeps the frame law, for every `n` and argument: it is the argument
or one fresh object with no children. -/
theorem intOfNatResult_frameKeep (n : Nat) (v : Value) :
    StepFrameKeep [v] (fun s s' r => IntOfNatResult s n v s' r)
      (fun s s' r => IntOfNatResult s n v s' r) := by
  refine StepFrameKeep.of_erase fun state state' result cell object out away run => ?_
  rcases run with ⟨range, rfl, rfl⟩ | ⟨low, high, rfl, rfl⟩
  · exact ⟨.inl ⟨range, rfl, rfl⟩, Nat.le_refl _, fun _ => rfl,
      away _ (List.mem_singleton.mpr rfl), out⟩
  · obtain ⟨erased, rest⟩ := out.allocate (target := HeapObject.initialMPZ n) rfl
      (fun _ member => nomatch member)
    exact ⟨.inr ⟨low, high, erased, rfl⟩, rest⟩

/-- A built `Int` result keeps the frame law, for every `Int`: it is tagged or one fresh object
with no children. -/
theorem intResult_frameKeep (i : Int) :
    StepFrameKeep [] (fun s s' r => IntResult s i s' r) (fun s s' r => IntResult s i s' r) := by
  refine StepFrameKeep.of_erase fun state state' result cell object out _ run => ?_
  rcases run with ⟨small, rfl, rfl⟩ | ⟨big, rfl, rfl⟩
  · exact ⟨.inl ⟨small, rfl, rfl⟩, Nat.le_refl _, fun _ => rfl, nofun, out⟩
  · obtain ⟨erased, rest⟩ := out.allocate (target := intObject i) rfl
      (fun _ member => nomatch member)
    exact ⟨.inr ⟨big, erased, rfl⟩, rest⟩

/-- The result of an `Int` step keeps the frame law, for every operation, arguments and value: a
retained argument gets one more reference, any other result is built. -/
theorem intOpResult_frameKeep (op : IntOp) (vs : List Value) (i : Int) :
    StepFrameKeep vs (fun s s' r => op.Result vs s i s' r)
      (fun s s' r => op.Result vs s i s' r) := by
  refine StepFrameKeep.of_erase fun state state' result cell object out away run => ?_
  unfold IntOp.Result at run ⊢
  split at run
  · rename_i a retained
    obtain ⟨rfl, step⟩ := run
    have heapAway : Value.heap a ≠ .heap cell := away _ (by
      rw [(IntOp.retained?_some retained).2]
      exact List.mem_cons_self ..)
    obtain ⟨step', below, reads, out'⟩ :=
      (increment_frameKeep (.heap a) 1 true false).erase out (away_one heapAway) step
    exact ⟨⟨rfl, step'⟩, below, reads, heapAway, out'⟩
  · exact (intResult_frameKeep i).erase out nofun run

/-- The result of a `Nat.mod` step keeps the frame law, for every arguments and value: a
retained dividend gets one more reference, any other result is a literal. -/
theorem natModResult_frameKeep (va vb : Value) (n : Nat) :
    StepFrameKeep [va, vb] (fun s s' r => NatModResult va vb s n s' r)
      (fun s s' r => NatModResult va vb s n s' r) := by
  refine StepFrameKeep.of_erase fun state state' result cell object out away run => ?_
  unfold NatModResult at run ⊢
  split at run
  · rename_i a retained
    obtain ⟨rfl, step⟩ := run
    have dividend : va = .heap a := by
      unfold natModRetained? at retained
      split at retained <;> first | (cases retained; rfl) | cases retained
    have heapAway : Value.heap a ≠ .heap cell := by
      rw [← dividend]
      exact (away_of_pair away).1
    obtain ⟨step', below, reads, out'⟩ :=
      (increment_frameKeep (.heap a) 1 true false).erase out (away_one heapAway) step
    exact ⟨⟨rfl, step'⟩, below, reads, heapAway, out'⟩
  · exact (literalEvaluation_frameKeep _ _).erase out nofun run

/-- The reference of `lean_nat_abs` keeps the frame law, for every `Int` and argument: one
increment and one non-final decrement of an argument other than the cell. -/
theorem natAbsKept_frameKeep (i : Int) (va : Value) :
    EffectFrameKeep [va] (NatAbsKept i va) (NatAbsKept i va) := by
  refine EffectFrameKeep.of_erase fun state kept cell object out away run => ?_
  cases va with
  | heap a =>
      change (if 0 ≤ i then ∃ s₁, Increment (.heap a) 1 true false state s₁ ∧
        DecrementNonfinal (.heap a) true false none s₁ kept else kept = state) at run
      show (if 0 ≤ i then ∃ s₁, Increment (.heap a) 1 true false (state.eraseObject cell) s₁ ∧
        DecrementNonfinal (.heap a) true false none s₁ (kept.eraseObject cell)
        else kept.eraseObject cell = state.eraseObject cell) ∧ _
      split at run
      · rename_i hi
        obtain ⟨s₁, increment, drop⟩ := run
        obtain ⟨increment', below₁, reads₁, out₁⟩ :=
          (increment_frameKeep _ 1 true false).erase out away increment
        obtain ⟨drop', below₂, reads₂, out₂⟩ :=
          (decrementNonfinal_frameKeep _ true false none).erase out₁ away drop
        exact ⟨by simp only [hi, ↓reduceIte]; exact ⟨_, increment', drop'⟩,
          Nat.le_trans below₁ below₂, fun fvarId => (reads₂ fvarId).trans (reads₁ fvarId), out₂⟩
      · rename_i hi
        subst run
        exact ⟨by simp only [hi, ↓reduceIte], Nat.le_refl _, fun _ => rfl, out⟩
  | tagged _ | scalar _ =>
      change kept = state at run
      subst run
      exact ⟨rfl, Nat.le_refl _, fun _ => rfl, out⟩

/-- **The modeled externs run the same way without a cell that no argument names**, for every
extern, arguments, state and run beside a cell at `CellOut`: the arguments read objects other
than the cell, and the result is tagged, unboxed, an argument, or a fresh object. -/
theorem Prim.eraseObject {name : Name} {values : List Value} {state state' : State}
    {result : Value} {cell : Address} {object : HeapObject}
    (run : Prim name values state state' result) :
    state.CellOut cell object → (∀ value ∈ values, value ≠ .heap cell) →
    Prim name values (state.eraseObject cell) (state'.eraseObject cell) result ∧
      state.next ≤ state'.next ∧ (∀ fvarId, state'.read fvarId = state.read fvarId) ∧
      result ≠ .heap cell ∧ state'.CellOut cell object := by
  induction run with
  | natAdd ha hb hr =>
      intro out away
      obtain ⟨left, right⟩ := away_of_pair away
      obtain ⟨hr', rest⟩ := (literalEvaluation_frameKeep _ _).erase out nofun hr
      exact ⟨.natAdd (ha.eraseObject left) (hb.eraseObject right) hr', rest⟩
  | natSub ha hb hr =>
      intro out away
      obtain ⟨left, right⟩ := away_of_pair away
      obtain ⟨hr', rest⟩ := (literalEvaluation_frameKeep _ _).erase out nofun hr
      exact ⟨.natSub (ha.eraseObject left) (hb.eraseObject right) hr', rest⟩
  | natMul ha hb hr =>
      intro out away
      obtain ⟨left, right⟩ := away_of_pair away
      obtain ⟨hr', rest⟩ := (literalEvaluation_frameKeep _ _).erase out nofun hr
      exact ⟨.natMul (ha.eraseObject left) (hb.eraseObject right) hr', rest⟩
  | natDecEq ha hb =>
      intro out away
      obtain ⟨left, right⟩ := away_of_pair away
      exact ⟨.natDecEq (ha.eraseObject left) (hb.eraseObject right), Nat.le_refl _,
        fun _ => rfl, nofun, out⟩
  | natDecLt ha hb =>
      intro out away
      obtain ⟨left, right⟩ := away_of_pair away
      exact ⟨.natDecLt (ha.eraseObject left) (hb.eraseObject right), Nat.le_refl _,
        fun _ => rfl, nofun, out⟩
  | natDecLe ha hb =>
      intro out away
      obtain ⟨left, right⟩ := away_of_pair away
      exact ⟨.natDecLe (ha.eraseObject left) (hb.eraseObject right), Nat.le_refl _,
        fun _ => rfl, nofun, out⟩
  | intDecEq ha hb =>
      intro out away
      obtain ⟨left, right⟩ := away_of_pair away
      exact ⟨.intDecEq (ha.eraseObject left) (hb.eraseObject right), Nat.le_refl _,
        fun _ => rfl, nofun, out⟩
  | intDecLt ha hb =>
      intro out away
      obtain ⟨left, right⟩ := away_of_pair away
      exact ⟨.intDecLt (ha.eraseObject left) (hb.eraseObject right), Nat.le_refl _,
        fun _ => rfl, nofun, out⟩
  | intDecLe ha hb =>
      intro out away
      obtain ⟨left, right⟩ := away_of_pair away
      exact ⟨.intDecLe (ha.eraseObject left) (hb.eraseObject right), Nat.le_refl _,
        fun _ => rfl, nofun, out⟩
  | intOfNat ha hr =>
      intro out away
      obtain ⟨hr', rest⟩ := (intOfNatResult_frameKeep _ _).erase out away hr
      exact ⟨.intOfNat (ha.eraseObject (away _ (List.mem_singleton.mpr rfl))) hr', rest⟩
  | intArith reps eval hr =>
      intro out away
      obtain ⟨hr', rest⟩ := (intOpResult_frameKeep _ _ _).erase out away hr
      exact ⟨.intArith (reps.eraseObject away) eval hr', rest⟩
  | usizeToNat small => exact fun out _ => ⟨.usizeToNat small, Nat.le_refl _, fun _ => rfl, nofun, out⟩
  | uint64ToNat small =>
      exact fun out _ => ⟨.uint64ToNat small, Nat.le_refl _, fun _ => rfl, nofun, out⟩
  | uintToNat named word =>
      exact fun out _ => ⟨.uintToNat named word, Nat.le_refl _, fun _ => rfl, nofun, out⟩
  | uintOfNat named small =>
      exact fun out _ => ⟨.uintOfNat named small, Nat.le_refl _, fun _ => rfl, nofun, out⟩
  | intOfInt named small =>
      exact fun out _ => ⟨.intOfInt named small, Nat.le_refl _, fun _ => rfl, nofun, out⟩
  | uintOfBitVec named small =>
      exact fun out _ => ⟨.uintOfBitVec named small, Nat.le_refl _, fun _ => rfl, nofun, out⟩
  | @objTagNat state _ value tag read =>
      intro out away
      obtain ⟨_, other⟩ := away_of_pair away
      refine ⟨.objTagNat ?_, Nat.le_refl _, fun _ => rfl, nofun, out⟩
      cases value with
      | tagged | scalar => exact read
      | heap address =>
          have distinct : address ≠ cell := fun same => other (congrArg Value.heap same)
          simpa only [objectTag?, State.eraseObject_heap_other distinct] using read
  | row hrow =>
      intro out _
      obtain ⟨_, _, _, _, _, _, shape⟩ := rowCall?_eq_some hrow
      exact ⟨.row hrow, Nat.le_refl _, fun _ => rfl, by rw [shape]; exact nofun, out⟩
  | cAlias named ne _ ih =>
      intro out away
      obtain ⟨h', rest⟩ := ih out away
      exact ⟨.cAlias named ne h', rest⟩
  | natDiv ha hb hr =>
      intro out away
      obtain ⟨left, right⟩ := away_of_pair away
      obtain ⟨hr', rest⟩ := (literalEvaluation_frameKeep _ _).erase out nofun hr
      exact ⟨.natDiv (ha.eraseObject left) (hb.eraseObject right) hr', rest⟩
  | natLand ha hb hr =>
      intro out away
      obtain ⟨left, right⟩ := away_of_pair away
      obtain ⟨hr', rest⟩ := (literalEvaluation_frameKeep _ _).erase out nofun hr
      exact ⟨.natLand (ha.eraseObject left) (hb.eraseObject right) hr', rest⟩
  | natLor ha hb hr =>
      intro out away
      obtain ⟨left, right⟩ := away_of_pair away
      obtain ⟨hr', rest⟩ := (literalEvaluation_frameKeep _ _).erase out nofun hr
      exact ⟨.natLor (ha.eraseObject left) (hb.eraseObject right) hr', rest⟩
  | natXor ha hb hr =>
      intro out away
      obtain ⟨left, right⟩ := away_of_pair away
      obtain ⟨hr', rest⟩ := (literalEvaluation_frameKeep _ _).erase out nofun hr
      exact ⟨.natXor (ha.eraseObject left) (hb.eraseObject right) hr', rest⟩
  | natShiftRight ha hb guard hr =>
      intro out away
      obtain ⟨left, right⟩ := away_of_pair away
      obtain ⟨hr', rest⟩ := (literalEvaluation_frameKeep _ _).erase out nofun hr
      exact ⟨.natShiftRight (ha.eraseObject left) (hb.eraseObject right) guard hr', rest⟩
  | natMod ha hb hr =>
      intro out away
      obtain ⟨left, right⟩ := away_of_pair away
      obtain ⟨hr', rest⟩ := (natModResult_frameKeep _ _ _).erase out away hr
      exact ⟨.natMod (ha.eraseObject left) (hb.eraseObject right) hr', rest⟩
  | intNatAbs ha hk hr =>
      intro out away
      obtain ⟨hk', below₁, reads₁, out₁⟩ := (natAbsKept_frameKeep _ _).erase out away hk
      obtain ⟨hr', below₂, reads₂, notCell, out₂⟩ :=
        (literalEvaluation_frameKeep _ _).erase out₁ nofun hr
      exact ⟨.intNatAbs (ha.eraseObject (away _ (List.mem_singleton.mpr rfl))) hk' hr',
        Nat.le_trans below₁ below₂, fun fvarId => (reads₂ fvarId).trans (reads₁ fvarId), notCell,
        out₂⟩

/-- **The modeled externs keep the frame law**, for every extern and arguments. -/
theorem prim_frameKeep : CallFrameKeep Prim Prim := fun _ _ =>
  StepFrameKeep.of_erase fun _ _ _ _ _ out away run => run.eraseObject out away

/-- **The let primitives of `prims` keep the frame law**, at every arities of the partial
applications: the literals, partial applications, boxing and unboxing are the concrete ones, and
the closure applications, `reset` and `reuse` are empty. -/
theorem prims_letFrame (globals : GlobalInfo) : (prims.withPartialApply globals).LetFrame where
  literal := literalEvaluation_frameKeep RuntimeLimits.lean64
  partialApply := closurePartialApply_frameKeep globals
  applyClosure _ _ _ _ _ _ _ _ _ run := False.elim run
  reset _ _ _ _ _ _ _ _ _ run := False.elim run
  reuse _ _ _ _ _ _ _ _ _ _ _ run := False.elim run
  box := boxEvaluation_frameKeep .little
  unbox := unboxEvaluation_frameKeep .little

/-- **The reference effects of `prims` keep the frame law**, at every arities of the partial
applications: they are the concrete `ReferenceDecrement` and `DeleteObject`. -/
theorem prims_referenceEffectFrame (globals : GlobalInfo) :
    (prims.withPartialApply globals).ReferenceEffectFrame :=
  .of_concrete rfl rfl

/-- **The closed calls over the modeled externs have the frame law**, for every program and
every arities of the partial applications: a call of `prims.closeCallsAt globals P` beside an
object that no other object and no argument reaches leaves it alone and runs the same way without
it. With `globals := GlobalInfo.ofDecls P` these are the calls of `prims.closeCalls P`. -/
theorem prims_closeCallsAt_frameOut (globals : GlobalInfo) (P : List (Decl .impure)) :
    CallFrameOut (prims.closeCallsAt globals P).call :=
  (closedCall_frameKeep (P := P) (prims_letFrame globals) (prims_referenceEffectFrame globals)
    prim_frameKeep).frameOut

end CertiLean.Source.Model
