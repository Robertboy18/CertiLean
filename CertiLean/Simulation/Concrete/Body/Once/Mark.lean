/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Heap.Boundary

/-!
# The memory walk of `lean_mark_persistent`

`lean_obj_once_cold` marks the value of a closed term persistent with `lean_mark_persistent`
(`object.cpp` of Lean 4.37). The function keeps a worklist that starts as its
argument. It pops the top word and skips it when it is a tagged scalar (low bit 1) or an object
whose `m_rc` is 0; otherwise it stores `m_rc = 0`, reads the header word at byte 4 and pushes the
object fields of the object in field order, so that the last field is on top: for a constructor
(`m_tag < 244`) the `m_other` fields from byte 8, for a closure (`LeanClosure`, 245) the
`m_num_fixed` fixed arguments from byte 24, for an array (`LeanArray`, 246) the `m_size` elements
from byte 24, for a finished task (`LeanTask`, 252) its value at byte 8, and nothing for a scalar
array, a string or a big number (`LeanScalarArray`, `LeanString`, `LeanMPZ`, 248 to 250). The source
model's walk is `MarkPersistentRun` (`Runtime/Literal.lean`).

* `pushTrailingFields`, `pushClosureChildren` and `pushArrayChildren`: the pushes of the closure
  and array cases; `AtomTag word`: `word` has one of the tags 248 to 250.
* `MarkPersistentMemoryStep input` and `MarkPersistentMemoryRun input`: one step and a finite run
  of this walk on a memory, where the store rules apply only to blocks that are not blocks of a
  global symbol of `input`. No rule covers a word that is neither a tagged scalar nor a pointer to
  offset 0 of a block, or a counted object of another kind (a thunk, a task without a value, a
  promise, a reference, an external object or an array of structures).
* `ObjectWorklistRelation blocks`: source and target worklists related pointwise by
  `ValueRelation blocks`, with `append`, `reverse`, `length_eq` and `exists_of_getElem?`.
* `ConstructorReach heap value`: every object reachable from `value` through object fields in
  `heap` is a constructor; `ConstructorReach.insert_withReferences`: a change of the count of an
  object keeps it.
* `RefCount.Encodes.toUInt32_ne_zero`: the count word of an object whose count is not `uncounted`
  is not 0.
* `MarkPersistentMemoryStep.deterministic` and `MarkPersistentMemoryRun.deterministic`: the walk
  has at most one final memory; `MarkPersistentRun.next_eq`: the source walk keeps the allocation
  frontier; `EmbeddedConstructorHeapRelation.ofAgreesAt`: the heap relation passes to a memory with
  the same frontier that agrees at every image block.
* `MarkPersistentRun.memoryRun`: **the memory walk follows the source walk.** Every source run of
  `MarkPersistentRun` from a state whose heap is related to `memory`
  (`EmbeddedConstructorHeapRelation`, every heap address below the source frontier) and whose
  worklist reaches only constructors has, from a related target worklist, a memory walk to a memory
  related to the final source heap, with related final worklists, the same `nextBlock`, and the
  contents and permissions of every block outside the image of the embedding unchanged.
* `AllocationStateRelation.coldWalk`: after the store of the initializer's word into the slot of a
  once cell, the walk of `lean_mark_persistent` runs to the empty worklist for every source
  `MarkPersistent`, to a memory related to the marked source heap.
* `AllocationStateRelation.coldStores`: **the memory effect of the cold path of a once cell relates
  the source state after `MarkPersistent`.** After the store of the initializer's word into the
  slot, the walk and the store of 1 into the state of the cell, both blocks reserved like every
  global block, the memory is related to the source state after `MarkPersistent value` in the
  allocation that related the source state before it, for a value that reaches only constructors.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

/-- The worklist `rest` with the `count` words that the 8-byte loads at bytes `24 + 8 * index` of
`block` give pushed in index order, so that the last one is on top, or `none` when a load fails:
the loop of `lean_mark_persistent` over the trailing pointer array of a closure (`m_objs`) or an
array (`m_data`), both at byte 24 in `lean.h`. -/
def pushTrailingFields (memory : Memory.State) (block : Block) (count : Nat)
    (rest : List Value) : Option (List Value) :=
  (List.range count).foldlM (fun stack index => do
    let child ← memory.load .int64 block ((24 + 8 * index : Nat) : Int)
    return child :: stack) rest

/-- The `LeanClosure` case of `lean_mark_persistent`: `pushTrailingFields` of the `m_num_fixed`
fixed arguments, the count the 16-bit load at byte 18 of the closure gives. -/
def pushClosureChildren (memory : Memory.State) (block : Block) (rest : List Value) :
    Option (List Value) := do
  let .int count ← memory.load .int16Unsigned block 18 | none
  pushTrailingFields memory block count.toNat rest

/-- The `LeanArray` case of `lean_mark_persistent`: `pushTrailingFields` of the `m_size`
elements, the count the 8-byte load at byte 8 of the array gives (the capacity is not read). -/
def pushArrayChildren (memory : Memory.State) (block : Block) (rest : List Value) :
    Option (List Value) := do
  let .long size ← memory.load .int64 block 8 | none
  pushTrailingFields memory block size.toNat rest

/-- The tag of the header word `word` (bits 24-31) is that of an object without object fields:
`LeanScalarArray`, `LeanString` or `LeanMPZ` (248 to 250). -/
abbrev AtomTag (word : UInt32) : Prop :=
  248 ≤ (Memory.extractBitfield .i32 .unsigned 24 8 word).toNat ∧
    (Memory.extractBitfield .i32 .unsigned 24 8 word).toNat ≤ 250

/--
One step of the walk of `lean_mark_persistent` on the worklist (top first) and the memory:

* `scalar`: a tagged scalar word (low bit 1) is popped;
* `persistent`: a pointer to an object whose `m_rc` word loads 0 is popped;
* `mark`: a pointer to offset 0 of a block that is not a block of a global symbol of `input`, whose
  `m_rc` word loads a word other than 0 and whose header word at byte 4 has a constructor tag
  (`m_tag < 244`, bits 24-31) and `m_other` (bits 16-23) equal to the number of `children`, the
  words the fields at byte `8 + 8 * index` load, is popped, `m_rc = 0` is stored, and the
  children are pushed in field order (`children.reverse` on top). The header word and the fields
  are read before the store, which does not change them;
* `closure`, `array` and `atom`: the same for a block whose header word has the tag `LeanClosure`
  (245), `LeanArray` (246) or one of `AtomTag` (248 to 250), where the pushed worklist is
  `pushClosureChildren`, `pushArrayChildren` or the worklist itself, read after the store;
* `task`: the same for a block whose header word has the tag `LeanTask` (252). The walk pushes the
  result of `lean_task_get`, which is the word `m_value` at byte 8 when it is not null. When it is
  null, `lean_task_get` waits for another thread, and there is no step.
-/
inductive MarkPersistentMemoryStep (input : Clight.ProgramInput) :
    List Value → Memory.State → List Value → Memory.State → Prop where
  | scalar {word : UInt64} {rest : List Value} {memory : Memory.State}
      (tagged : word.toNat % 2 = 1) :
      MarkPersistentMemoryStep input (.long word :: rest) memory rest memory
  | persistent {block : Block} {rest : List Value} {memory : Memory.State}
      (uncounted : memory.load .int32 block 0 = some (.int 0)) :
      MarkPersistentMemoryStep input (.pointer block Offset.zero :: rest) memory rest memory
  | mark {block : Block} {rest children : List Value} {memory marked : Memory.State}
      {count word : UInt32}
      (counted : memory.load .int32 block 0 = some (.int count)) (nonzero : count ≠ 0)
      (heap : ∀ identifier, (Global.ofProgram input).findSymbol identifier ≠ some block)
      (header : memory.load .int32 block 4 = some (.int word))
      (constructorTag : (Memory.extractBitfield .i32 .unsigned 24 8 word).toNat < 244)
      (fieldCount :
        children.length = (Memory.extractBitfield .i32 .unsigned 16 8 word).toNat)
      (fieldReads :
        ∀ index child, children[index]? = some child →
          memory.loadPointer .int64 block (Layout.constructorObjectFieldOffset index) =
            some child)
      (store : memory.store .int32 block 0 (.int 0) = some marked) :
      MarkPersistentMemoryStep input (.pointer block Offset.zero :: rest) memory
        (children.reverse ++ rest) marked
  | closure {block : Block} {rest next : List Value} {memory marked : Memory.State}
      {count word : UInt32}
      (counted : memory.load .int32 block 0 = some (.int count)) (nonzero : count ≠ 0)
      (heap : ∀ identifier, (Global.ofProgram input).findSymbol identifier ≠ some block)
      (header : memory.load .int32 block 4 = some (.int word))
      (closureTag : (Memory.extractBitfield .i32 .unsigned 24 8 word).toNat = 245)
      (store : memory.store .int32 block 0 (.int 0) = some marked)
      (push : pushClosureChildren marked block rest = some next) :
      MarkPersistentMemoryStep input (.pointer block Offset.zero :: rest) memory next marked
  | array {block : Block} {rest next : List Value} {memory marked : Memory.State}
      {count word : UInt32}
      (counted : memory.load .int32 block 0 = some (.int count)) (nonzero : count ≠ 0)
      (heap : ∀ identifier, (Global.ofProgram input).findSymbol identifier ≠ some block)
      (header : memory.load .int32 block 4 = some (.int word))
      (arrayTag : (Memory.extractBitfield .i32 .unsigned 24 8 word).toNat = 246)
      (store : memory.store .int32 block 0 (.int 0) = some marked)
      (push : pushArrayChildren marked block rest = some next) :
      MarkPersistentMemoryStep input (.pointer block Offset.zero :: rest) memory next marked
  | atom {block : Block} {rest : List Value} {memory marked : Memory.State}
      {count word : UInt32}
      (counted : memory.load .int32 block 0 = some (.int count)) (nonzero : count ≠ 0)
      (heap : ∀ identifier, (Global.ofProgram input).findSymbol identifier ≠ some block)
      (header : memory.load .int32 block 4 = some (.int word))
      (atomTag : AtomTag word)
      (store : memory.store .int32 block 0 (.int 0) = some marked) :
      MarkPersistentMemoryStep input (.pointer block Offset.zero :: rest) memory rest marked
  | task {block : Block} {rest : List Value} {child : Value} {memory marked : Memory.State}
      {count word : UInt32}
      (counted : memory.load .int32 block 0 = some (.int count)) (nonzero : count ≠ 0)
      (heap : ∀ identifier, (Global.ofProgram input).findSymbol identifier ≠ some block)
      (header : memory.load .int32 block 4 = some (.int word))
      (taskTag : (Memory.extractBitfield .i32 .unsigned 24 8 word).toNat = 252)
      (store : memory.store .int32 block 0 (.int 0) = some marked)
      (value : marked.load .int64 block 8 = some child) (finished : child ≠ .long 0) :
      MarkPersistentMemoryStep input (.pointer block Offset.zero :: rest) memory (child :: rest)
        marked

/-- A finite run of steps of the walk of `lean_mark_persistent` (`MarkPersistentMemoryStep`).
`lean_mark_persistent(value)` from `memory` returns in `marked` when
`MarkPersistentMemoryRun input [value] memory [] marked`. -/
inductive MarkPersistentMemoryRun (input : Clight.ProgramInput) :
    List Value → Memory.State → List Value → Memory.State → Prop where
  | refl (worklist : List Value) (memory : Memory.State) :
      MarkPersistentMemoryRun input worklist memory worklist memory
  | tail {worklist worklist' worklist'' : List Value} {memory memory' memory'' : Memory.State}
      (step : MarkPersistentMemoryStep input worklist memory worklist' memory')
      (rest : MarkPersistentMemoryRun input worklist' memory' worklist'' memory'') :
      MarkPersistentMemoryRun input worklist memory worklist'' memory''

/-- The source worklist `sources` and the target worklist `targets` are related pointwise by
`ValueRelation blocks`. -/
inductive ObjectWorklistRelation (blocks : SourceAddress → Block) :
    List SourceValue → List Value → Prop where
  | nil : ObjectWorklistRelation blocks [] []
  | cons {source : SourceValue} {target : Value} {sources : List SourceValue}
      {targets : List Value}
      (head : ValueRelation blocks source target)
      (tail : ObjectWorklistRelation blocks sources targets) :
      ObjectWorklistRelation blocks (source :: sources) (target :: targets)

namespace ObjectWorklistRelation

/-- Related worklists append to related worklists. -/
theorem append {blocks : SourceAddress → Block} {left right : List SourceValue}
    {leftTargets rightTargets : List Value}
    (leftRelation : ObjectWorklistRelation blocks left leftTargets)
    (rightRelation : ObjectWorklistRelation blocks right rightTargets) :
    ObjectWorklistRelation blocks (left ++ right) (leftTargets ++ rightTargets) := by
  induction leftRelation with
  | nil => exact rightRelation
  | cons head _ tail => exact .cons head tail

/-- The reverses of related worklists are related. -/
theorem reverse {blocks : SourceAddress → Block} {sources : List SourceValue}
    {targets : List Value} (relation : ObjectWorklistRelation blocks sources targets) :
    ObjectWorklistRelation blocks sources.reverse targets.reverse := by
  induction relation with
  | nil => exact .nil
  | cons head _ tail =>
      rw [List.reverse_cons, List.reverse_cons]
      exact tail.append (.cons head .nil)

/-- Related worklists have the same length. -/
theorem length_eq {blocks : SourceAddress → Block} {sources : List SourceValue}
    {targets : List Value} (relation : ObjectWorklistRelation blocks sources targets) :
    targets.length = sources.length := by
  induction relation with
  | nil => rfl
  | cons _ _ tail => simp [tail]

/-- If every element of `sources` is related to a value that `reads` at its index accepts, then
`sources` is related to a worklist whose every element `reads` at its index accepts. -/
theorem exists_of_getElem? {blocks : SourceAddress → Block} :
    ∀ {reads : Nat → Value → Prop} (sources : List SourceValue),
      (∀ index source, sources[index]? = some source →
        ∃ target, ValueRelation blocks source target ∧ reads index target) →
      ∃ targets, ObjectWorklistRelation blocks sources targets ∧
        ∀ index target, targets[index]? = some target → reads index target
  | _, [], _ => ⟨[], .nil, fun _ _ found => by simp at found⟩
  | reads, source :: sources, related => by
      obtain ⟨target, relation, read⟩ := related 0 source rfl
      obtain ⟨targets, rest, restReads⟩ :=
        exists_of_getElem? (reads := fun index => reads (index + 1)) sources
          (fun index source found => related (index + 1) source (by simpa using found))
      refine ⟨target :: targets, .cons relation rest, ?_⟩
      intro index found
      cases index with
      | zero => intro equal; simp at equal; subst equal; exact read
      | succ index => intro equal; exact restReads index found (by simpa using equal)

end ObjectWorklistRelation

/-- Every object reachable from the value through object fields in `heap` is a constructor: the
value is a tagged scalar, or the address of a constructor whose object fields satisfy this. -/
inductive ConstructorReach (heap : CertiLean.Runtime.Heap) : SourceValue → Prop where
  | tagged (payload : Nat) : ConstructorReach heap (.tagged payload)
  | constructor {address : SourceAddress} {object : CertiLean.Runtime.HeapObject}
      {objectFields : List SourceValue} {usizeFields : List UInt64} {scalarBytes : List UInt8}
      (lookup : heap address = some object)
      (payload : object.payload = .constructor objectFields usizeFields scalarBytes)
      (fields : ∀ field ∈ objectFields, ConstructorReach heap field) :
      ConstructorReach heap (.heap address)

/-- Replacing an object of the heap by the same object with another count keeps
`ConstructorReach`. -/
theorem ConstructorReach.insert_withReferences {heap : CertiLean.Runtime.Heap}
    {address : SourceAddress} {object : CertiLean.Runtime.HeapObject}
    (lookup : heap address = some object) (references : CertiLean.Runtime.RefCount)
    {value : SourceValue} (reach : ConstructorReach heap value) :
    ConstructorReach (heap.insert address (object.withReferences references)) value := by
  induction reach with
  | tagged payload => exact .tagged payload
  | @constructor other otherObject objectFields usizeFields scalarBytes otherLookup payload _
      fields =>
      by_cases same : other = address
      · subst same
        rw [lookup] at otherLookup
        cases otherLookup
        exact .constructor (CertiLean.Runtime.Heap.insert_self _ _ _) payload fields
      · exact .constructor
          ((CertiLean.Runtime.Heap.insert_other _ _ _ _ same).trans otherLookup) payload fields

/-- The encoding of a count other than `uncounted` is not 0. -/
theorem _root_.CertiLean.Runtime.RefCount.Encodes.toUInt32_ne_zero
    {references : CertiLean.Runtime.RefCount} {rc : Int32}
    (encodes : references.Encodes rc) (counted : references ≠ .uncounted) :
    rc.toUInt32 ≠ 0 := by
  have nonzero : rc.toInt ≠ 0 := by
    cases references with
    | uncounted => exact absurd rfl counted
    | singleThreaded references =>
        obtain ⟨positive, equal⟩ := encodes
        omega
    | multiThreaded references =>
        obtain ⟨positive, _, equal⟩ := encodes
        omega
    | stuck =>
        have stopped := (CertiLean.Runtime.RcModel.isDropStopped_iff rc).mp encodes
        omega
  intro zero
  apply nonzero
  have same := congrArg UInt32.toInt32 zero
  simp at same
  rw [same]
  rfl

/--
**The memory walk of `lean_mark_persistent` follows the source walk.** Let `run` be a run of the
source walk `MarkPersistentRun` from `worklist` and `state` to `worklist'` and `state'`, and let no
block of a global symbol of `input` be the image of an address below `sourceNext`. Then for every
memory `memory` and target worklist `targets` such that every heap address of `state` is below
`sourceNext`, `memory` is related to the heap of `state` (`EmbeddedConstructorHeapRelation`),
`state` is well formed, every value of `worklist` reaches only constructors and `targets` is
related to `worklist`, there are a target worklist `targets'` related to `worklist'` and a memory
`marked` such that the memory walk (`MarkPersistentMemoryRun input`) runs from `targets` and
`memory` to `targets'` and `marked`, `marked` is related to the heap of `state'`, every value of
`worklist'` reaches only constructors in it, `marked` has the `nextBlock` of `memory`, and every
block that is not the image of an address below `sourceNext` has the same contents and
permissions in `memory` and `marked`.
-/
theorem _root_.CertiLean.Runtime.MarkPersistentRun.memoryRun
    {ids : ProjectionHeaderClight.Identifiers} {sourceNext : SourceAddress} {targetNext : Block}
    {embedding : BlockEmbedding sourceNext targetNext} {input : Clight.ProgramInput}
    {worklist worklist' : List SourceValue} {state state' : CertiLean.Runtime.State}
    (run : CertiLean.Runtime.MarkPersistentRun worklist state worklist' state')
    (heapImage :
      ∀ address, address < sourceNext → ∀ identifier,
        (Global.ofProgram input).findSymbol identifier ≠ some (embedding address)) :
    ∀ {memory : Memory.State} {targets : List Value},
      (∀ address object, state.heap address = some object → address < sourceNext) →
      EmbeddedConstructorHeapRelation ids embedding state.heap memory →
      state.WellFormed RuntimeLimits.lean64 →
      (∀ value ∈ worklist, ConstructorReach state.heap value) →
      ObjectWorklistRelation embedding.toBlock worklist targets →
      ∃ targets' marked,
        MarkPersistentMemoryRun input targets memory targets' marked ∧
          ObjectWorklistRelation embedding.toBlock worklist' targets' ∧
          EmbeddedConstructorHeapRelation ids embedding state'.heap marked ∧
          (∀ value ∈ worklist', ConstructorReach state'.heap value) ∧
          marked.nextBlock = memory.nextBlock ∧
          ∀ block, (∀ address, address < sourceNext → embedding address ≠ block) →
            memory.AgreesAt marked block := by
  induction run with
  | refl worklist state =>
      intro memory targets _ relation _ reach related
      exact ⟨targets, memory, .refl _ _, related, relation, reach, rfl,
        fun block _ => Memory.State.AgreesAt.refl memory block⟩
  | @tail worklist worklist' worklist'' state state' state'' step _ ih =>
      intro memory targets heapBelow relation wellFormed reach related
      have wellFormed' := step.preserves_wellFormed wellFormed
      cases step with
      | tagged payload rest =>
          cases related with
          | cons head tail =>
              cases head with
              | tagged _ fits =>
                  obtain ⟨targets', marked, walk, related', relation', reach', next, agrees⟩ :=
                    ih heapBelow relation wellFormed'
                      (fun value member => reach value (List.mem_cons_of_mem _ member)) tail
                  refine ⟨targets', marked, .tail (.scalar ?_) walk, related', relation', reach',
                    next, agrees⟩
                  unfold taggedWord
                  simp only [UInt64.toNat_ofNat']
                  omega
      | @persistent address rest _ object lookup uncounted =>
          cases related with
          | cons head tail =>
              cases head with
              | heap _ =>
                  obtain ⟨targets', marked, walk, related', relation', reach', next, agrees⟩ :=
                    ih heapBelow relation wellFormed'
                      (fun value member => reach value (List.mem_cons_of_mem _ member)) tail
                  have reachHead := reach _ List.mem_cons_self
                  cases reachHead with
                  | @constructor _ found objectFields usizeFields scalarBytes foundLookup payload
                      _ =>
                      rw [lookup] at foundLookup
                      cases foundLookup
                      obtain ⟨rc, read, encodes⟩ :=
                        (relation address object objectFields usizeFields scalarBytes lookup
                          payload).headerRead.rcRead
                      rw [uncounted] at encodes
                      change rc = 0 at encodes
                      subst encodes
                      exact ⟨targets', marked, .tail (.persistent read) walk, related', relation',
                        reach', next, agrees⟩
      | @mark address rest children _ object lookup counted pushed =>
          cases related with
          | @cons _ target _ restTargets head tail =>
              cases head with
              | heap _ =>
                  have reachHead := reach _ List.mem_cons_self
                  cases reachHead with
                  | @constructor _ found objectFields usizeFields scalarBytes foundLookup payload
                      fieldsReach =>
                      rw [lookup] at foundLookup
                      cases foundLookup
                      rw [payload] at pushed
                      simp only [CertiLean.Runtime.Payload.persistentChildren?,
                        Option.some.injEq] at pushed
                      subst pushed
                      have block := relation address object objectFields usizeFields scalarBytes
                        lookup payload
                      have fieldsBound :=
                        objectFields_length_lt_of_wellFormed wellFormed
                      have valid := wellFormed.validObjects address object lookup
                      unfold CertiLean.Runtime.HeapObject.Valid at valid
                      rw [payload] at valid
                      obtain ⟨_, tagBound, otherEq, _, _, _⟩ := valid
                      have tagSmall : object.header.tag ≤ 243 := by
                        have limit : RuntimeLimits.lean64.maxCtorTag = 243 := rfl
                        omega
                      have otherSmall : object.header.other < 256 := by
                        rw [otherEq]
                        exact fieldsBound address object objectFields usizeFields scalarBytes
                          lookup payload
                      obtain ⟨rc, read, encodes⟩ := block.headerRead.rcRead
                      have nonzero := encodes.toUInt32_ne_zero counted
                      have writable := block.headerRead.countWritable counted
                      obtain ⟨stored, storeEquation⟩ :=
                        memory.store_exists_of_validAccess .int32 (embedding address) 0 (.int 0)
                          writable
                      obtain ⟨fieldTargets, fieldsRelated, fieldReads⟩ :=
                        ObjectWorklistRelation.exists_of_getElem?
                          (blocks := embedding.toBlock)
                          (reads := fun index child =>
                            memory.loadPointer .int64 (embedding address)
                              (Layout.constructorObjectFieldOffset index) = some child)
                          objectFields
                          (fun index source found => by
                            obtain ⟨target, related, dereference⟩ :=
                              block.layout.objectFieldRead index source found
                            exact ⟨target, related, dereference⟩)
                      have heapBelow' :
                          ∀ candidate candidateObject,
                            (state.replaceObject address
                                (object.withReferences .uncounted)).heap candidate =
                              some candidateObject → candidate < sourceNext := by
                        intro candidate candidateObject candidateLookup
                        by_cases same : candidate = address
                        · subst same
                          exact heapBelow candidate object lookup
                        · simp only [CertiLean.Runtime.State.replaceObject] at candidateLookup
                          rw [CertiLean.Runtime.Heap.insert_other _ _ _ _ same] at candidateLookup
                          exact heapBelow candidate candidateObject candidateLookup
                      have relation' :
                          EmbeddedConstructorHeapRelation ids embedding
                            (state.replaceObject address
                              (object.withReferences .uncounted)).heap stored := by
                        intro candidate candidateObject candidateFields candidateUsize
                          candidateScalars candidateLookup candidatePayload
                        simp only [CertiLean.Runtime.State.replaceObject] at candidateLookup
                        by_cases same : candidate = address
                        · subst same
                          rw [CertiLean.Runtime.Heap.insert_self] at candidateLookup
                          cases candidateLookup
                          change object.payload = _ at candidatePayload
                          rw [payload] at candidatePayload
                          cases candidatePayload
                          exact block.storeCount
                            (fieldsBound candidate object objectFields usizeFields scalarBytes
                              lookup payload)
                            (rc := 0) storeEquation rfl
                        · rw [CertiLean.Runtime.Heap.insert_other _ _ _ _ same]
                            at candidateLookup
                          have different : embedding address ≠ embedding candidate := by
                            intro equal
                            exact same
                              (embedding.injective_below
                                (heapBelow candidate candidateObject candidateLookup)
                                (heapBelow address object lookup) equal.symm)
                          exact
                            (relation candidate candidateObject candidateFields candidateUsize
                              candidateScalars candidateLookup
                              candidatePayload).store_int32_zero_of_ne
                              (fieldsBound candidate candidateObject candidateFields candidateUsize
                                candidateScalars candidateLookup candidatePayload)
                              different storeEquation
                      have reach' :
                          ∀ value ∈ objectFields.reverse ++ rest,
                            ConstructorReach
                              (state.replaceObject address
                                (object.withReferences .uncounted)).heap value := by
                        intro value member
                        apply ConstructorReach.insert_withReferences lookup
                        rcases List.mem_append.mp member with field | other
                        · exact fieldsReach value (List.mem_reverse.mp field)
                        · exact reach value (List.mem_cons_of_mem _ other)
                      obtain ⟨targets', marked, walk, related', relation'', reach'', next,
                        agrees⟩ :=
                        ih heapBelow' relation' wellFormed' reach'
                          (fieldsRelated.reverse.append tail)
                      refine ⟨targets', marked, .tail (.mark read nonzero
                        (heapImage address (heapBelow address object lookup))
                        block.headerRead.headerWordRead ?_ ?_ fieldReads storeEquation) walk,
                        related', relation'', reach'', ?_, ?_⟩
                      · rw [extractBitfield_packedConstructorHeader _ _ _ (by omega)]
                        simp only [UInt32.toNat_ofNat']
                        omega
                      · rw [extractBitfield_otherByte_packedConstructorHeader _ _ _ otherSmall,
                          fieldsRelated.length_eq, ← otherEq]
                        simp only [UInt32.toNat_ofNat']
                        omega
                      · rw [next, Memory.State.nextBlock_store storeEquation]
                      · intro observed outside
                        exact (Memory.State.store_agreesAt_of_ne
                          (outside address (heapBelow address object lookup)).symm
                          storeEquation).trans (agrees observed outside)

/-- One step of the memory walk is determined by the worklist and the memory: the rules that apply
to a counted object read one header word, whose tags they require are disjoint. -/
theorem MarkPersistentMemoryStep.deterministic {input : Clight.ProgramInput}
    {worklist leftList rightList : List Value} {memory leftMemory rightMemory : Memory.State}
    (left : MarkPersistentMemoryStep input worklist memory leftList leftMemory)
    (right : MarkPersistentMemoryStep input worklist memory rightList rightMemory) :
    leftList = rightList ∧ leftMemory = rightMemory := by
  have counted_ne {block : Block} {count : UInt32}
      (uncounted : memory.load .int32 block 0 = some (.int 0))
      (counted : memory.load .int32 block 0 = some (.int count)) (nonzero : count ≠ 0) : False :=
    nonzero (Value.int.inj (Option.some.inj (counted.symm.trans uncounted)))
  have sameWord {block : Block} {word word' : UInt32}
      (header : memory.load .int32 block 4 = some (.int word))
      (header' : memory.load .int32 block 4 = some (.int word')) : word = word' :=
    Value.int.inj (Option.some.inj (header.symm.trans header'))
  cases left with
  | scalar => cases right; exact ⟨rfl, rfl⟩
  | persistent uncounted =>
      cases right with
      | persistent => exact ⟨rfl, rfl⟩
      | mark counted nonzero | closure counted nonzero | array counted nonzero
      | atom counted nonzero | task counted nonzero =>
          exact (counted_ne uncounted counted nonzero).elim
  | mark counted nonzero _ header tag fieldCount fieldReads store =>
      cases right with
      | persistent uncounted => exact (counted_ne uncounted counted nonzero).elim
      | mark _ _ _ header' _ fieldCount' fieldReads' store' =>
          cases sameWord header header'
          have children :=
            List.ext_getElem (fieldCount.trans fieldCount'.symm) fun index left right =>
              Option.some.inj
                ((fieldReads index _ (List.getElem?_eq_getElem left)).symm.trans
                  (fieldReads' index _ (List.getElem?_eq_getElem right)))
          subst children
          exact ⟨rfl, Option.some.inj (store.symm.trans store')⟩
      | closure _ _ _ header' tag' | array _ _ _ header' tag' | atom _ _ _ header' tag'
      | task _ _ _ header' tag' =>
          cases sameWord header header'
          omega
  | closure counted nonzero _ header tag store push =>
      cases right with
      | persistent uncounted => exact (counted_ne uncounted counted nonzero).elim
      | closure _ _ _ _ _ store' push' =>
          cases Option.some.inj (store.symm.trans store')
          exact ⟨Option.some.inj (push.symm.trans push'), rfl⟩
      | mark _ _ _ header' tag' | array _ _ _ header' tag' | atom _ _ _ header' tag'
      | task _ _ _ header' tag' =>
          cases sameWord header header'
          omega
  | array counted nonzero _ header tag store push =>
      cases right with
      | persistent uncounted => exact (counted_ne uncounted counted nonzero).elim
      | array _ _ _ _ _ store' push' =>
          cases Option.some.inj (store.symm.trans store')
          exact ⟨Option.some.inj (push.symm.trans push'), rfl⟩
      | mark _ _ _ header' tag' | closure _ _ _ header' tag' | atom _ _ _ header' tag'
      | task _ _ _ header' tag' =>
          cases sameWord header header'
          omega
  | atom counted nonzero _ header tag store =>
      cases right with
      | persistent uncounted => exact (counted_ne uncounted counted nonzero).elim
      | atom _ _ _ _ _ store' => exact ⟨rfl, Option.some.inj (store.symm.trans store')⟩
      | mark _ _ _ header' tag' | closure _ _ _ header' tag' | array _ _ _ header' tag'
      | task _ _ _ header' tag' =>
          cases sameWord header header'
          omega
  | task counted nonzero _ header tag store value =>
      cases right with
      | persistent uncounted => exact (counted_ne uncounted counted nonzero).elim
      | task _ _ _ _ _ store' value' =>
          cases Option.some.inj (store.symm.trans store')
          cases Option.some.inj (value.symm.trans value')
          exact ⟨rfl, rfl⟩
      | mark _ _ _ header' tag' | closure _ _ _ header' tag' | array _ _ _ header' tag'
      | atom _ _ _ header' tag' =>
          cases sameWord header header'
          omega

/-- A run of the memory walk that empties the worklist has one final memory. -/
theorem MarkPersistentMemoryRun.deterministic {input : Clight.ProgramInput}
    {worklist : List Value} {memory left right : Memory.State}
    (leftRun : MarkPersistentMemoryRun input worklist memory [] left)
    (rightRun : MarkPersistentMemoryRun input worklist memory [] right) :
    left = right := by
  generalize nil : ([] : List Value) = final at leftRun
  induction leftRun generalizing right with
  | refl =>
      subst nil
      cases rightRun with
      | refl => rfl
      | tail step _ => cases step
  | tail step _ ih =>
      subst nil
      cases rightRun with
      | refl => cases step
      | tail step' rest' =>
          obtain ⟨rfl, rfl⟩ := step.deterministic step'
          exact ih rest' rfl

/-- A run of the source walk keeps the allocation frontier. -/
theorem _root_.CertiLean.Runtime.MarkPersistentRun.next_eq
    {worklist worklist' : List SourceValue} {state state' : CertiLean.Runtime.State}
    (run : CertiLean.Runtime.MarkPersistentRun worklist state worklist' state') :
    state'.next = state.next := by
  induction run with
  | refl => rfl
  | tail step _ ih => cases step <;> exact ih

/-- The heap relation passes to a memory with the same frontier that agrees with `earlier` at the
image of every address below the source frontier. -/
theorem EmbeddedConstructorHeapRelation.ofAgreesAt {ids : ProjectionHeaderClight.Identifiers}
    {sourceNext : SourceAddress} {targetNext : Block}
    {embedding : BlockEmbedding sourceNext targetNext} {heap : CertiLean.Runtime.Heap}
    {earlier later : Memory.State}
    (relation : EmbeddedConstructorHeapRelation ids embedding heap earlier)
    (heapBelow : ∀ address object, heap address = some object → address < sourceNext)
    (frontier : later.nextBlock = earlier.nextBlock)
    (agreement : ∀ address, address < sourceNext → earlier.AgreesAt later (embedding address)) :
    EmbeddedConstructorHeapRelation ids embedding heap later :=
  fun address object objectFields usizeFields scalarBytes lookup payload =>
    (relation address object objectFields usizeFields scalarBytes lookup payload).ofAgreesAt
      frontier (agreement address (heapBelow address object lookup))

/--
**The walk of the cold path follows the source mark.** Let `allocation` relate `state` to
`initialized` with `target` representing the source value `value`, let every block of a global
symbol of `input` and the block `slot` be in `reserved`, and let `value` reach only constructors in
the heap of `state`. Then after the store of `target` into the slot, for every source state
`marked` that `MarkPersistent value` reaches from `state`, the walk of `lean_mark_persistent` runs
from the worklist `[target]` to the empty one, ending in a memory related to the heap of `marked`
with the frontier of `initialized` that keeps every `reserved` block of the memory after the store.
-/
theorem AllocationStateRelation.coldWalk {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {allocation : BlockAllocation} {input : Clight.ProgramInput}
    {state marked : CertiLean.Runtime.State} {value : SourceValue} {target : Value}
    {slot : Block} {initialized stored : Memory.State}
    (relation : AllocationStateRelation ids reserved allocation state initialized)
    (related : allocation.ValueRelation value target)
    (globalsReserved :
      ∀ identifier block, (Global.ofProgram input).findSymbol identifier = some block →
        reserved block)
    (slotReserved : reserved slot)
    (reach : ConstructorReach state.heap value)
    (storeSlot : initialized.store .int64 slot 0 target = some stored)
    (sourceMark : CertiLean.Runtime.MarkPersistent value state marked) :
    ∃ memoryMarked,
      MarkPersistentMemoryRun input [target] stored [] memoryMarked ∧
        EmbeddedConstructorHeapRelation ids allocation.embedding marked.heap memoryMarked ∧
        memoryMarked.nextBlock = initialized.nextBlock ∧
        stored.PreservesReservedBlocks reserved memoryMarked := by
  have heapBelow :
      ∀ address object, state.heap address = some object → address < allocation.sourceNext :=
    fun _ _ lookup => relation.heapAddressBelow lookup
  have storedRelation :=
    relation.constructors.ofAgreesAt heapBelow (Memory.State.nextBlock_store storeSlot)
      (fun address below =>
        Memory.State.store_agreesAt_of_ne
          (fun same => relation.avoidsReserved address below (same ▸ slotReserved)) storeSlot)
  obtain ⟨targets', walked, walk, related', heapRelation, -, next, agreement⟩ :=
    CertiLean.Runtime.MarkPersistentRun.memoryRun (input := input) sourceMark
      (fun address below identifier symbol =>
        relation.avoidsReserved address below (globalsReserved identifier _ symbol))
      heapBelow storedRelation relation.sourceWellFormed
      (by
        intro member found
        simp only [List.mem_singleton] at found
        subst found
        exact reach)
      (.cons related.representation .nil)
  cases related'
  exact ⟨walked, walk, heapRelation, next.trans (Memory.State.nextBlock_store storeSlot),
    ⟨by rw [next]; exact Nat.le_refl _, fun block member =>
      agreement block fun address below same =>
        relation.avoidsReserved address below (same ▸ member)⟩⟩

/--
**The memory effect of the cold path relates the source state after `lean_mark_persistent`.** Let
`allocation` relate `state` to `initialized` with `target` representing the source value `value`,
let every block of a global symbol of `input` and the blocks `slot` and `cell` be in `reserved`,
and let `value` reach only constructors in the heap of `state`. Then after the store of `target`
into the slot, a run of the walk of `lean_mark_persistent` from the worklist `[target]` and the
store of 1 into the cell, the final memory `final` is related in `allocation` to every source state
`marked` that `MarkPersistent value` reaches from `state`.
-/
theorem AllocationStateRelation.coldStores {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {allocation : BlockAllocation} {input : Clight.ProgramInput}
    {state marked : CertiLean.Runtime.State} {value : SourceValue} {target : Value}
    {slot cell : Block} {initialized stored memoryMarked final : Memory.State}
    (relation : AllocationStateRelation ids reserved allocation state initialized)
    (related : allocation.ValueRelation value target)
    (globalsReserved :
      ∀ identifier block, (Global.ofProgram input).findSymbol identifier = some block →
        reserved block)
    (slotReserved : reserved slot) (cellReserved : reserved cell)
    (reach : ConstructorReach state.heap value)
    (storeSlot : initialized.store .int64 slot 0 target = some stored)
    (walk : MarkPersistentMemoryRun input [target] stored [] memoryMarked)
    (storeState : memoryMarked.store .int32 cell 0 (.int 1) = some final)
    (sourceMark : CertiLean.Runtime.MarkPersistent value state marked) :
    AllocationStateRelation ids reserved allocation marked final := by
  obtain ⟨walked, walk', heapRelation, next, -⟩ :=
    relation.coldWalk related globalsReserved slotReserved reach storeSlot sourceMark
  obtain rfl := walk.deterministic walk'
  have wellFormed :=
    CertiLean.Runtime.MarkPersistentRun.preserves_wellFormed sourceMark relation.sourceWellFormed
  have nextEq := CertiLean.Runtime.MarkPersistentRun.next_eq sourceMark
  exact {
    sourceNext_eq := nextEq.trans relation.sourceNext_eq
    targetNext_eq := by
      rw [Memory.State.nextBlock_store storeState, next]
      exact relation.targetNext_eq
    sourceWellFormed := wellFormed
    avoidsReserved := relation.avoidsReserved
    constructors :=
      heapRelation.ofAgreesAt
        (fun address object lookup => by
          rw [← relation.sourceNext_eq, ← nextEq]
          exact wellFormed.heapBelowNext address object lookup)
        (Memory.State.nextBlock_store storeState)
        (fun address below =>
          Memory.State.store_agreesAt_of_ne
            (fun same => relation.avoidsReserved address below (same ▸ cellReserved))
            storeState) }

end CertiLean.CompCert.V318.Concrete.Runtime
