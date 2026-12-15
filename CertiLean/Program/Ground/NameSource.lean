/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Program.Ground.Source

/-!
# The calls that build a `Name` return their ground values

`NameStepsIn functions call` (`Program.Ground.Source`) says that every call of a function that
builds a `Name`, on values that are ground values in a heap whose objects the state has, returns
the ground value that `nameCall?` reads in the objects of that heap and the allocated ones;
`NameSteps` says it at the heap of the state, in the final heap. This module proves both for the
model of these calls (`Primitives.withNameCalls`, `NameCall`):

* `nameHashAt_of_ground`: the hash that a name stores in the heap is the one that its ground value
  stores (`groundNameHash?`).
* `nameStrStep_ground`, `nameStrs_ground`: a `Name.str` step, and the steps of a list of strings,
  return the ground value of `nameStr?` and `nameStrs?`; `nameStrStep_ground_withAllocated` and
  `nameStrs_ground_withAllocated` from values that are ground in a heap whose objects the state
  has, in the objects of that heap and the allocated ones.
* `nameStepsIn_withNameCalls`: for every primitives `p` that have no call of a name of
  `nameOpNames`, the calls of `p.withNameCalls` have `NameStepsIn`; `nameStepsIn_prims` at the
  modeled externs with the `Array` calls, whose `Array` calls stay their steps
  (`arraySteps_withNameCalls`). `nameSteps_withNameCalls` and `nameSteps_prims` give `NameSteps`
  (`NameStepsIn.nameSteps`).

They hold for every heap, state and argument.
-/

namespace CertiLean.EmitC.ToClight

open Lean
open CertiLean.Runtime (Value HeapObject Heap Primitives)

variable {functions : Name → Option (String × Nat)}

/-- The hash that the value of a name stores in the heap is the hash that its ground value
stores. -/
theorem nameHashAt_of_ground {heap : Heap} {value : Value} {ground : GroundValue} {hash : UInt64}
    (source : SourceGround functions heap value ground)
    (found : groundNameHash? ground = some hash) : nameHashAt heap value = some hash := by
  cases source with
  | boxed number => exact found
  | string => simp [groundNameHash?] at found
  | constructor lookup tag_eq payload_eq _ =>
      simp only [nameHashAt, lookup, payload_eq, tag_eq]
      exact found
  | array => simp [groundNameHash?] at found
  | closure => simp [groundNameHash?] at found
  | byteArray => simp [groundNameHash?] at found

/-- The allocation of a name object with the tag `tag`, fields that are ground in a heap `heap`
whose objects the state has, and the hash `hash` keeps the locals and every object of the heap,
keeps the heap below the next address and returns the constructor `tag` of the ground fields and
the words of `hash`, in the objects of `heap` and the allocated object. -/
theorem allocate_nameObject_withAllocated {heap : Heap} {state state' : CertiLean.Runtime.State}
    {result : Value}
    (sub : ∀ address object, heap address = some object → state.heap address = some object)
    (below : state.HeapBelowNext) {tag : Nat} {fields : List Value} {objects : List GroundValue}
    (fieldsGround : SourceFields functions heap fields objects) {hash : UInt64}
    (step : (state', result) = state.allocate (nameObject tag fields hash)) :
    state'.locals = state.locals ∧
      (∀ address object, state.heap address = some object →
        state'.heap address = some object) ∧
      state'.HeapBelowNext ∧
      SourceGround functions (withAllocated heap state.heap state'.heap) result
        (.constructor tag objects (hashWords hash)) := by
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp step
  refine ⟨rfl, allocate_grows below _,
    CertiLean.Runtime.State.allocate_heapBelowNext _ _ below, ?_⟩
  rw [CertiLean.Runtime.State.allocate_value]
  exact .constructor (usizes := []) (bytes := hashBytes hash)
    ((withAllocated_next below heap _).trans (CertiLean.Runtime.State.allocate_lookup _ _))
    rfl rfl (SourceFields.mono (sub_withAllocated sub _) fieldsGround)

/-- The allocation of a name object with the tag `tag`, ground fields and the hash `hash` keeps the
locals and every object of the heap, keeps the heap below the next address and returns the
constructor `tag` of the ground fields and the words of `hash`. -/
theorem allocate_nameObject {state state' : CertiLean.Runtime.State} {result : Value}
    (below : state.HeapBelowNext) {tag : Nat} {fields : List Value} {objects : List GroundValue}
    (fieldsGround : SourceFields functions state.heap fields objects) {hash : UInt64}
    (step : (state', result) = state.allocate (nameObject tag fields hash)) :
    state'.locals = state.locals ∧
      (∀ address object, state.heap address = some object →
        state'.heap address = some object) ∧
      state'.HeapBelowNext ∧
      SourceGround functions state'.heap result (.constructor tag objects (hashWords hash)) := by
  obtain ⟨locals_eq, grows, below', source⟩ :=
    allocate_nameObject_withAllocated (fun _ _ lookup => lookup) below fieldsGround step
  exact ⟨locals_eq, grows, below', source.mono (withAllocated_le (fun _ _ lookup => lookup) grows)⟩

/-- **A `Name.str` step.** A `NameStrStep` on a prefix that is the ground value `preGround` and a
string that is `.string text` in a heap `heap` whose objects the state has, from a state whose heap
lies below its next address, keeps the locals and every object of the heap, keeps the heap below
the next address and returns the ground value `nameStr? preGround text` in the objects of `heap`
and the allocated object. -/
theorem nameStrStep_ground_withAllocated {heap : Heap} {pre str result : Value}
    {state state' : CertiLean.Runtime.State} {preGround ground : GroundValue} {text : String}
    (sub : ∀ address object, heap address = some object → state.heap address = some object)
    (below : state.HeapBelowNext)
    (preSource : SourceGround functions heap pre preGround)
    (strSource : SourceGround functions heap str (.string text))
    (found : nameStr? preGround text = some ground)
    (step : NameStrStep pre str state state' result) :
    state'.locals = state.locals ∧
      (∀ address object, state.heap address = some object →
        state'.heap address = some object) ∧
      state'.HeapBelowNext ∧
      SourceGround functions (withAllocated heap state.heap state'.heap) result ground := by
  obtain ⟨hash, text', address, object, hashAt, rfl, lookup, payload_eq, step⟩ := step
  have strSource' := strSource
  cases strSource with
  | string _ lookup' payload_eq' =>
      obtain rfl := Option.some.inj (lookup.symm.trans (sub _ _ lookup'))
      have same := payload_eq.symm.trans payload_eq'
      injection same with _ _ _ bytes
      obtain rfl := CertiLean.Runtime.stringRuntimeBytes_inj.mp bytes
      obtain ⟨preHash, preFound, rfl⟩ := Option.map_eq_some_iff.mp found
      obtain rfl :=
        Option.some.inj (hashAt.symm.trans (nameHashAt_of_ground (preSource.mono sub) preFound))
      exact allocate_nameObject_withAllocated sub below (.cons preSource (.cons strSource' .nil))
        step

/-- **A `Name.str` step.** A `NameStrStep` on a prefix that is the ground value `preGround` and a
string that is `.string text`, from a state whose heap lies below its next address, keeps the locals
and every object of the heap, keeps the heap below the next address and returns the ground value
`nameStr? preGround text`. -/
theorem nameStrStep_ground {pre str result : Value} {state state' : CertiLean.Runtime.State}
    {preGround ground : GroundValue} {text : String} (below : state.HeapBelowNext)
    (preSource : SourceGround functions state.heap pre preGround)
    (strSource : SourceGround functions state.heap str (.string text))
    (found : nameStr? preGround text = some ground)
    (step : NameStrStep pre str state state' result) :
    state'.locals = state.locals ∧
      (∀ address object, state.heap address = some object →
        state'.heap address = some object) ∧
      state'.HeapBelowNext ∧ SourceGround functions state'.heap result ground := by
  obtain ⟨locals_eq, grows, below', source⟩ :=
    nameStrStep_ground_withAllocated (fun _ _ lookup => lookup) below preSource strSource found step
  exact ⟨locals_eq, grows, below', source.mono (withAllocated_le (fun _ _ lookup => lookup) grows)⟩

/-- **The `Name.str` steps of a list of strings.** A run of `NameStrs` from a prefix that is the
ground value `preGround` on values that are the ground values `grounds`, both in a heap `heap` whose
objects the state has, from a state whose heap lies below its next address, keeps the locals and
every object of the heap, keeps the heap below the next address and returns the ground value
`nameStrs? preGround grounds` in the objects of `heap` and those that the run allocated. -/
theorem nameStrs_ground_withAllocated {pre result : Value} {strs : List Value}
    {state state' : CertiLean.Runtime.State} (run : NameStrs pre strs state state' result) :
    ∀ {heap : Heap} {preGround ground : GroundValue} {grounds : List GroundValue},
      (∀ address object, heap address = some object → state.heap address = some object) →
      state.HeapBelowNext →
      SourceGround functions heap pre preGround →
      SourceFields functions heap strs grounds →
      nameStrs? preGround grounds = some ground →
      state'.locals = state.locals ∧
        (∀ address object, state.heap address = some object →
          state'.heap address = some object) ∧
        state'.HeapBelowNext ∧
        SourceGround functions (withAllocated heap state.heap state'.heap) result ground := by
  induction run with
  | nil =>
      intro heap preGround ground grounds sub below preSource fields found
      cases fields
      cases found
      exact ⟨rfl, fun _ _ lookup => lookup, below, preSource.mono (sub_withAllocated sub _)⟩
  | cons step _ induction =>
      intro heap preGround ground grounds sub below preSource fields found
      cases fields with
      | @cons _ head _ rest strSource restSource =>
          cases head with
          | string text =>
              simp only [nameStrs?] at found
              obtain ⟨name, nameFound, restFound⟩ := Option.bind_eq_some_iff.mp found
              obtain ⟨locals_eq, grows, below', nameSource⟩ :=
                nameStrStep_ground_withAllocated sub below preSource strSource nameFound step
              obtain ⟨locals_eq', grows', below'', source⟩ :=
                induction (withAllocated_le sub grows) below' nameSource
                  (SourceFields.mono (sub_withAllocated sub _) restSource) restFound
              exact ⟨locals_eq'.trans locals_eq,
                fun address object lookup => grows' address object (grows address object lookup),
                below'', source.mono (withAllocated_sub (fun _ _ lookup => lookup) grows grows')⟩
          | _ => simp [nameStrs?] at found

/-- **The `Name.str` steps of a list of strings.** A run of `NameStrs` from a prefix that is the
ground value `preGround` on values that are the ground values `grounds`, from a state whose heap
lies below its next address, keeps the locals and every object of the heap, keeps the heap below
the next address and returns the ground value `nameStrs? preGround grounds`. -/
theorem nameStrs_ground {pre result : Value} {strs : List Value}
    {state state' : CertiLean.Runtime.State} (run : NameStrs pre strs state state' result) :
    ∀ {preGround ground : GroundValue} {grounds : List GroundValue}, state.HeapBelowNext →
      SourceGround functions state.heap pre preGround →
      SourceFields functions state.heap strs grounds →
      nameStrs? preGround grounds = some ground →
      state'.locals = state.locals ∧
        (∀ address object, state.heap address = some object →
          state'.heap address = some object) ∧
        state'.HeapBelowNext ∧ SourceGround functions state'.heap result ground := by
  intro preGround ground grounds below preSource fields found
  obtain ⟨locals_eq, grows, below', source⟩ :=
    nameStrs_ground_withAllocated run (fun _ _ lookup => lookup) below preSource fields found
  exact ⟨locals_eq, grows, below', source.mono (withAllocated_le (fun _ _ lookup => lookup) grows)⟩

/-- **The calls that build a `Name`.** For all primitives `p` with no call of a name of
`nameOpNames`, the calls of `p.withNameCalls` have `NameStepsIn`: a call of `strOverride` on a
prefix and a string is a `NameStrStep` (`nameStrStep_ground_withAllocated`), one of
`numOverride` on a prefix and a boxed number allocates its name object, and one of the function of
`mkStrNames` for `k` strings is `NameStrs` from the anonymous name
(`nameStrs_ground_withAllocated`). -/
theorem nameStepsIn_withNameCalls {p : Primitives}
    (absent : ∀ name ∈ nameOpNames, ∀ values state state' result,
      ¬ p.call name values state state' result) :
    NameStepsIn functions p.withNameCalls.call := by
  intro name grounds ground found heap state sub values state' result fields call below
  rcases call with call | call
  · exact absurd call (absent _ (nameCall?_mem found) _ _ _ _)
  unfold nameCall? at found
  split at found
  · rename_i isStr
    split at found
    · rcases call with ⟨-, pre, str, rfl, step⟩ | ⟨isNum, -⟩ | ⟨-, index, -⟩
      · cases fields with
        | cons preSource tail =>
            cases tail with
            | cons strSource _ =>
                exact nameStrStep_ground_withAllocated sub below preSource strSource found step
      · exact absurd (isStr.symm.trans isNum) nameOpNames_facts.2.2.2
      · exact (nameOpNames_facts.2.1 (isStr ▸ List.mem_of_getElem? index)).elim
    · cases found
  · rename_i notStr
    split at found
    · rename_i isNum
      split at found
      · rcases call with ⟨isStr, -⟩ | ⟨-, pre, number, hash, rfl, hashAt, step⟩ | ⟨-, index, -⟩
        · exact absurd isStr notStr
        · cases fields with
          | cons preSource tail =>
              cases tail with
              | cons numSource _ =>
                  cases numSource
                  obtain ⟨preHash, preFound, rfl⟩ := Option.map_eq_some_iff.mp found
                  obtain rfl := Option.some.inj
                    (hashAt.symm.trans (nameHashAt_of_ground (preSource.mono sub) preFound))
                  exact allocate_nameObject_withAllocated sub below
                    (.cons preSource (.cons (.boxed _) .nil)) step
        · exact (nameOpNames_facts.2.2.1 (isNum ▸ List.mem_of_getElem? index)).elim
      · cases found
    · rename_i notNum
      split at found
      · rcases call with ⟨isStr, -⟩ | ⟨isNum, -⟩ | ⟨-, -, strs⟩
        · exact absurd isStr notStr
        · exact absurd isNum notNum
        · exact nameStrs_ground_withAllocated strs sub below (.boxed 0) fields found
      · cases found

/-- For all primitives `p` with no call of a name of `nameOpNames`, the calls of `p.withNameCalls`
have `NameSteps`. -/
theorem nameSteps_withNameCalls {p : Primitives}
    (absent : ∀ name ∈ nameOpNames, ∀ values state state' result,
      ¬ p.call name values state state' result) :
    NameSteps functions p.withNameCalls.call :=
  NameStepsIn.nameSteps (nameStepsIn_withNameCalls absent)

/-- `ByteArray.mk` is no function that builds a `Name`. -/
theorem byteArrayMk_not_mem_nameOpNames : ``ByteArray.mk ∉ nameOpNames := by
  decide +kernel

/-- With the calls that build a `Name` added, the `Array` calls of the modeled externs are still
their source steps: no name of `nameOpNames` is the name of an `Array` call. -/
theorem arraySteps_withNameCalls :
    ArraySteps Source.Model.prims.withArrayCalls.withNameCalls.call := by
  intro op member values state state' result call
  rcases call with call | call
  · exact arraySteps_withArrayCalls op member call
  · exact absurd (List.mem_map_of_mem (Source.Model.ArrayOp.mem_all op))
      (nameOpNames_facts.1 _ call.mem).2

/-- The modeled externs with the `Array` calls and the calls that build a `Name` have
`NameStepsIn`. -/
theorem nameStepsIn_prims :
    NameStepsIn functions Source.Model.prims.withArrayCalls.withNameCalls.call :=
  nameStepsIn_withNameCalls fun _ member _ _ _ _ => not_call_withArrayCalls_name member

/-- The modeled externs with the `Array` calls and the calls that build a `Name` have
`NameSteps`. -/
theorem nameSteps_prims :
    NameSteps functions Source.Model.prims.withArrayCalls.withNameCalls.call :=
  NameStepsIn.nameSteps nameStepsIn_prims

/-- A call of `p.withByteArrayCalls` of a function that builds a `Name` is a call of `p`:
`ByteArray.mk` builds no `Name`. -/
theorem withByteArrayCalls_nameCall {p : Primitives} {name : Name} (member : name ∈ nameOpNames)
    {values : List Value} {state state' : CertiLean.Runtime.State} {result : Value}
    (call : p.withByteArrayCalls.call name values state state' result) :
    p.call name values state state' result := by
  rcases call with call | ⟨named, -⟩
  · exact call
  · exact (byteArrayMk_not_mem_nameOpNames (named ▸ member)).elim

/-- The step of `ByteArray.mk` added to calls with `NameStepsIn` keeps `NameStepsIn`. -/
theorem nameStepsIn_withByteArrayCalls {p : Primitives} (names : NameStepsIn functions p.call) :
    NameStepsIn functions p.withByteArrayCalls.call := by
  intro name grounds ground found heap state sub values state' result fields call below
  exact names found sub fields (withByteArrayCalls_nameCall (nameCall?_mem found) call) below

/-- The step of `ByteArray.mk` added to calls with `NameSteps` keeps `NameSteps`: `ByteArray.mk`
builds no `Name`. -/
theorem nameSteps_withByteArrayCalls {p : Primitives} (names : NameSteps functions p.call) :
    NameSteps functions p.withByteArrayCalls.call := by
  intro name grounds ground found values state state' result fields call below
  exact names found fields (withByteArrayCalls_nameCall (nameCall?_mem found) call) below

/-- The modeled externs with the `Array` calls, the calls that build a `Name` and the step of
`ByteArray.mk` have `ArraySteps`. -/
theorem arraySteps_withByteArrayCalls_prims :
    ArraySteps Source.Model.prims.withArrayCalls.withNameCalls.withByteArrayCalls.call :=
  arraySteps_withByteArrayCalls arraySteps_withNameCalls

/-- The modeled externs with the `Array` calls, the calls that build a `Name` and the step of
`ByteArray.mk` have `ByteArrayMkSteps`: `ByteArray.mk` has no call in the first two. -/
theorem byteArrayMkSteps_withByteArrayCalls_prims :
    ByteArrayMkSteps Source.Model.prims.withArrayCalls.withNameCalls.withByteArrayCalls.call :=
  byteArrayMkSteps_withByteArrayCalls fun _ _ _ _ call => by
    rcases call with call | call
    · exact Source.Model.not_call_withArrayCalls_prims Source.Model.byteArrayMk_not_mem.1
        Source.Model.byteArrayMk_not_mem.2 call
    · exact byteArrayMk_not_mem_nameOpNames call.mem

/-- The modeled externs with the `Array` calls, the calls that build a `Name` and the step of
`ByteArray.mk` have `NameStepsIn`. -/
theorem nameStepsIn_withByteArrayCalls_prims :
    NameStepsIn functions
      Source.Model.prims.withArrayCalls.withNameCalls.withByteArrayCalls.call :=
  nameStepsIn_withByteArrayCalls nameStepsIn_prims

/-- The modeled externs with the `Array` calls, the calls that build a `Name` and the step of
`ByteArray.mk` have `NameSteps`. -/
theorem nameSteps_withByteArrayCalls_prims :
    NameSteps functions Source.Model.prims.withArrayCalls.withNameCalls.withByteArrayCalls.call :=
  NameStepsIn.nameSteps nameStepsIn_withByteArrayCalls_prims

end CertiLean.EmitC.ToClight
