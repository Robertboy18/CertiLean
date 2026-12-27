/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Array.SwapIfInBounds
public import CertiLean.Contract.Array.Written
public import CertiLean.Source.Claim.ArrayCopy
public import CertiLean.Tactic.Certify.InPlaceCall

/-!
# The writes of arrays with any number of references

`lean_array_push`, `lean_array_fset`, `lean_array_uset`, `lean_array_pop`, `lean_array_fswap` and
`lean_array_swap` write an array with one reference in place. They copy every other array first and
write the copy. This file proves that these calls refine the source steps of the `Array` table on
arrays with any number of references (`ArrayOp.CountedStep`), at every tie that has the laws of
arrays.

* `BlockAllocation.ArgumentsRelation.getElem`, `append`, `set`, `dropLast`: lists that are related
  value by value.
* `ArrayWriteLaws fresh good`: **the laws of the writes in place at the tie `good`**: it survives
  them, says what the blocks of the arrays hold, and accepts the arrays that they leave.
* `ArrayWriteLaws.write`: **a rule that writes in place refines the replacement of the array**, when
  it leaves the array of the new elements.
* `ArrayWriteLaws.push`, `swap`, `setInPlace`, `popInPlace`: the operations in place, on an array
  whose old element is a tagged value. `ArrayWriteLaws.store`, `pop`: the store and the pop with the
  release of any old element.
* `ArrayWriteLaws.set`, `uset`, `popStep`, `swapInBounds`, `swapIfInBounds`: the same for the steps
  of the operations of the `Array` table (`ArrayOp.WriteStep`, `ArrayOp.Step`).
* `ArrayLaws fresh good`: the laws of the copies too, at the tie `good` beside the counts.
* `NewArrayLaws.allocate`: a new array refines its allocation in the source.
* `ArrayLaws.exists_takesElements`: the changes of the old objects at a copy.
* `ArrayLaws.exists_copy`: the copy.
* `ArrayLaws.afterCopy`: **a rule that writes in place refines a step on a copy, so the rule that
  copies first refines the copy with the step.**

All results hold for every world, state, memory, tie, capacity and list of elements.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime.Contract (CopyRule AfterCopy NewArray ArrayWritten
  TakesElementsBeside)
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Source.Claim (ArrayFields ArraySlots ArrayWritable)
open CertiLean.Source.Model (ArrayOp CopiesArray TakesElements StoresElement PopsElement)

/-! ## Lists that are related value by value -/

namespace BlockAllocation.ArgumentsRelation

variable {allocation : BlockAllocation} {sources others : List CertiLean.Runtime.Value}
  {targets further : List Value}

theorem getElem (related : allocation.ArgumentsRelation sources targets) {i : Nat}
    (below : i < sources.length) (inside : i < targets.length) :
    allocation.ValueRelation sources[i] targets[i] := by
  induction related generalizing i with
  | nil => exact absurd below (Nat.not_lt_zero _)
  | cons head _ ih =>
    cases i with
    | zero => exact head
    | succ i => exact ih _ _

theorem of_getElem (length : sources.length = targets.length)
    (related : ∀ i (below : i < sources.length) (inside : i < targets.length),
      allocation.ValueRelation sources[i] targets[i]) :
    allocation.ArgumentsRelation sources targets := by
  induction sources generalizing targets with
  | nil =>
    cases targets with
    | nil => exact .nil
    | cons => cases length
  | cons source sources ih =>
    cases targets with
    | nil => cases length
    | cons target targets =>
      exact .cons (related 0 (Nat.succ_pos _) (Nat.succ_pos _))
        (ih (Nat.succ.inj length) fun i below inside =>
          related (i + 1) (Nat.succ_lt_succ below) (Nat.succ_lt_succ inside))

theorem append (related : allocation.ArgumentsRelation sources targets)
    (second : allocation.ArgumentsRelation others further) :
    allocation.ArgumentsRelation (sources ++ others) (targets ++ further) := by
  induction related with
  | nil => exact second
  | cons head _ ih => exact .cons head ih

theorem set (related : allocation.ArgumentsRelation sources targets)
    {source : CertiLean.Runtime.Value} {target : Value}
    (value : allocation.ValueRelation source target) (index : Nat) :
    allocation.ArgumentsRelation (sources.set index source) (targets.set index target) := by
  induction related generalizing index with
  | nil => exact .nil
  | cons head rest ih =>
    cases index with
    | zero => exact .cons value rest
    | succ index => exact .cons head (ih index)

theorem dropLast (related : allocation.ArgumentsRelation sources targets) :
    allocation.ArgumentsRelation sources.dropLast targets.dropLast := by
  induction related with
  | nil => exact .nil
  | cons head rest ih =>
    cases rest with
    | nil => exact .nil
    | cons => exact .cons head ih

/-- The target values that are related to object values are values of type `lean_object *`. -/
theorem canonical (related : allocation.ArgumentsRelation sources targets)
    (objects : CertiLean.Runtime.allObjectValues sources) :
    ∀ target ∈ targets, Scalar.CanonicalFor
      (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) target := by
  induction related with
  | nil => exact fun _ member => nomatch member
  | cons head _ ih =>
    intro target member
    rcases List.mem_cons.mp member with rfl | member
    · exact EmbeddedValueRelation.canonicalFor_objectPointer head (objects _ List.mem_cons_self) _ _
    · exact ih (fun value rest => objects value (List.mem_cons_of_mem _ rest)) target member

end BlockAllocation.ArgumentsRelation

/-- **The count word is 1 exactly at one reference**, under the counts. -/
theorem CountsReady.countAt_one_iff {headroom : Nat} {allocation : BlockAllocation}
    {state : CertiLean.Runtime.State} {memory : Memory.State} {address : SourceAddress}
    {object : CertiLean.Runtime.HeapObject} (counts : CountsReady headroom allocation state memory)
    (lookup : state.heap address = some object) :
    DecRef.CountAt memory (allocation.embedding address) Offset.zero 1 ↔
      object.header.references = .singleThreaded 1 := by
  obtain ⟨⟨rc, count, encodes⟩, -, -⟩ := counts _ _ lookup
  constructor
  · intro one
    obtain rfl := count.unique one
    have exclusive := encodes.isExclusive
    unfold CertiLean.Runtime.RefCount.isExclusive at exclusive
    split at exclusive
    · assumption
    · cases exclusive
  · intro exclusive
    rw [exclusive] at encodes
    obtain rfl : rc = 1 := by
      rw [CertiLean.Runtime.RcModel.toInt_eq_iff, Int32.toInt_one]
      exact encodes.2
    exact count

/-- The word of a related tagged value is that of its payload, which is below `2 ^ 63`. -/
theorem BlockAllocation.ValueRelation.bound_of_tagged {allocation : BlockAllocation} {payload : Nat}
    {word : Value} (related : allocation.ValueRelation (.tagged payload) word) :
    payload < CertiLean.Source.Model.bound ∧ word = .long (taggedWord payload) := by
  obtain ⟨representation, -⟩ := related
  cases representation with
  | tagged _ below => exact ⟨below, rfl⟩

/-- The word of a related `USize` value is that of its number. -/
theorem BlockAllocation.ValueRelation.eq_long_of_usize {allocation : BlockAllocation} {index : UInt64}
    {word : Value} (related : allocation.ValueRelation (.scalar (.usize index)) word) :
    word = .long (UInt64.ofNat index.toNat) := by
  obtain ⟨representation, -⟩ := related
  cases representation
  simp

/-- **`lean_dec` on the word of a value**, at a tie at which the runtime releases every object,
against the source release: a tagged word has no count, and an object loses one reference, or is
freed with everything that only it held. -/
theorem ReleasesObjects.exists_decrementWord
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (releases : ReleasesObjects good) {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {allocation : BlockAllocation} {state later : CertiLean.Runtime.State}
    {memory : Memory.State} {value : CertiLean.Runtime.Value} {word : Value}
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (held : good allocation state memory) (related : allocation.ValueRelation value word)
    (isObject : value.IsObject)
    (release : CertiLean.Runtime.SynchronousRelease [value] state [] later) :
    ∃ laterMemory, Contract.DecrementWord memory word laterMemory ∧
      StepsTo good ids reserved allocation memory allocation later laterMemory := by
  cases value with
  | tagged payload =>
    obtain rfl := related.representation.eq_long_of_tagged
    cases release with
    | tail first rest =>
      cases first
      cases rest with
      | refl => exact ⟨memory, .tagged _ _, .refl relation held⟩
      | tail first => cases first
  | heap address =>
    obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp related
    obtain ⟨laterMemory, run, steps⟩ := releases relation held release
    exact ⟨laterMemory, .inr ⟨_, rfl, run⟩, steps⟩
  | _ => cases isObject

/-! ## The laws -/

/-- **The laws of the writes of arrays in place at the tie `good`**, whose condition on a new object
at its block is `fresh`.

* `keeps`: the tie survives a write in place.
* `block`: the block of every array of the heap holds an array of its size and capacity, whose slots
  are related to its elements. In a valid state an array has as many elements as its size says.
  `writable`: an array that has a count can be written. `one`: the count word of an array with one
  reference is 1.
* `written`: the array that a write in place leaves at the block of an array with one reference has
  the condition, in a valid state. -/
structure ArrayWriteLaws
    (fresh : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) : Prop where
  keeps : KeepsWrite fresh good
  block : ∀ {allocation : BlockAllocation} {state : CertiLean.Runtime.State} {memory : Memory.State}
    {address : SourceAddress} {object : CertiLean.Runtime.HeapObject} {size capacity : Nat}
    {elements : List CertiLean.Runtime.Value},
    good allocation state memory → state.heap address = some object →
      object.payload = .array size capacity elements → elements.length = size →
        ∃ values, ArrayFields memory (allocation.embedding address) size capacity ∧
          ArraySlots memory (allocation.embedding address) values ∧
            allocation.ArgumentsRelation elements values
  writable : ∀ {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory : Memory.State} {address : SourceAddress} {object : CertiLean.Runtime.HeapObject}
    {size capacity : Nat} {elements : List CertiLean.Runtime.Value},
    good allocation state memory → state.heap address = some object →
      object.payload = .array size capacity elements → object.header.references ≠ .uncounted →
        ArrayWritable memory (allocation.embedding address) capacity
  one : ∀ {allocation : BlockAllocation} {state : CertiLean.Runtime.State} {memory : Memory.State}
    {address : SourceAddress} {object : CertiLean.Runtime.HeapObject} {size capacity : Nat}
    {elements : List CertiLean.Runtime.Value},
    good allocation state memory → state.heap address = some object →
      object.payload = .array size capacity elements →
        object.header.references = .singleThreaded 1 →
          memory.load .int32 (allocation.embedding address) 0 = some (.int Word32.one)
  written : ∀ {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory later : Memory.State} {address : SourceAddress} {object : CertiLean.Runtime.HeapObject}
    {size capacity : Nat} {elements newElements : List CertiLean.Runtime.Value}
    {values : List Value},
    good allocation state memory → state.heap address = some object →
      object.payload = .array size capacity elements →
        object.header.references = .singleThreaded 1 →
        object.header.tag = CertiLean.Runtime.SpecialTag.array.encode →
        ArrayWritten (allocation.embedding address) capacity values memory later →
          allocation.ArgumentsRelation newElements values →
            fresh allocation
              { object with payload := .array newElements.length capacity newElements } later
              (allocation.embedding address)

/-- **The laws of a new array at the tie `good`**, whose condition on a new object at its block is
`fresh`: `good` survives an allocation, and a new array with related slots has the condition
(`new`). -/
structure NewArrayLaws
    (fresh : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) : Prop where
  allocation : KeepsAllocation fresh good
  new : ∀ {allocation : BlockAllocation} {memory later : Memory.State} {capacity : Nat}
    {elements : List CertiLean.Runtime.Value} {values : List Value},
    NewArray memory later capacity elements.length → ArraySlots later memory.nextBlock values →
      allocation.ArgumentsRelation elements values →
        fresh allocation (CertiLean.Source.Model.arrayObject capacity elements) later
          memory.nextBlock

/-- **The laws of arrays at the tie `good` beside the counts**: the laws of the writes in place,
those of a new array and those of a copy.

* `good` survives an increment, a decrement and a release.
* `freeable`: the block of an array with one reference can be freed. -/
structure ArrayLaws
    (fresh : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) : Prop
    extends ArrayWriteLaws fresh (WithCounts 0 good), NewArrayLaws fresh good where
  increment : KeepsIncrementZero good
  decrement : KeepsDecrement good
  release : KeepsRelease good
  freeable : ∀ {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory : Memory.State} {address : SourceAddress} {object : CertiLean.Runtime.HeapObject}
    {size capacity : Nat} {elements : List CertiLean.Runtime.Value},
    good allocation state memory → state.heap address = some object →
      object.payload = .array size capacity elements →
        object.header.references = .singleThreaded 1 →
          ∃ freed, memory.mallocFree (allocation.embedding address) = some freed

variable
  {fresh : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop}
  {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
  {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
  {allocation : BlockAllocation} {state middle later : CertiLean.Runtime.State}
  {memory : Memory.State} {address copy : SourceAddress} {rule : CopyRule}
  {inPlace : List Value → Memory.State → Value → Memory.State → Prop}
  {rest : List CertiLean.Runtime.Value} {result : CertiLean.Runtime.Value}

namespace ArrayWriteLaws

/-! ## The write in place -/

/-- **What a write in place leaves is a part of a call.** The array at `address` has one reference.
If the write leaves the array of the same capacity whose slots are related to the new elements
(`ArrayWritten`), it leads to the state in which the array has the new elements. -/
theorem steps (laws : ArrayWriteLaws fresh good) {object : CertiLean.Runtime.HeapObject}
    {size newSize capacity : Nat} {elements newElements : List CertiLean.Runtime.Value}
    {values : List Value} {laterMemory : Memory.State}
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (held : good allocation state memory) (lookup : state.heap address = some object)
    (one : object.header.references = .singleThreaded 1)
    (payload : object.payload = .array size capacity elements)
    (sized : newSize = newElements.length)
    (objects : CertiLean.Runtime.allObjectValues newElements)
    (written : ArrayWritten (allocation.embedding address) capacity values memory laterMemory)
    (related : allocation.ArgumentsRelation newElements values) :
    StepsTo good ids reserved allocation memory allocation
      (state.replaceObject address
        { object with payload := .array newSize capacity newElements }) laterMemory := by
  subst sized
  have array := relation.sourceWellFormed.validObjects _ _ lookup
  simp only [CertiLean.Runtime.HeapObject.Valid, payload] at array
  obtain ⟨live, tag, other, -, -, -⟩ := array
  have kept := written.stores.kept
  exact .replaceInPlace laws.keeps relation held lookup rfl (fun _ _ _ => nofun)
    ⟨live, tag, other, related.length_eq ▸ written.fields.2.2.2.1, rfl, objects⟩
    ⟨written.stores.frontier, fun _ => written.stores.agrees, kept.load .int32 (.inl (by decide)),
      kept.validAccess ..⟩
    (laws.written held lookup payload one tag written related)

/-- **A write in place refines the replacement of the array.** The array at `address` has one
reference. From every memory with a writable array at a block whose slots are related to its
elements, the rule has a call that returns the array and leaves the array of the same capacity with
slots related to the new elements (`ArrayWritten`). Then the rule refines the step that gives the
array the new elements. -/
theorem write (laws : ArrayWriteLaws fresh good) {object : CertiLean.Runtime.HeapObject}
    {size newSize capacity : Nat} {elements newElements : List CertiLean.Runtime.Value}
    (lookup : state.heap address = some object)
    (one : object.header.references = .singleThreaded 1)
    (payload : object.payload = .array size capacity elements)
    (sized : size = elements.length → newSize = newElements.length)
    (objects : CertiLean.Runtime.allObjectValues elements →
      CertiLean.Runtime.allObjectValues newElements)
    (run : ∀ {allocation : BlockAllocation} {memory : Memory.State} {block : Block}
        {values words : List Value}, values.length = size →
      ArrayFields memory block values.length capacity → ArraySlots memory block values →
      ArrayWritable memory block capacity →
      memory.load .int32 block 0 = some (.int Word32.one) →
      allocation.ArgumentsRelation elements values →
      (∀ value ∈ values, Scalar.CanonicalFor
        (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) value) →
      allocation.ArgumentsRelation rest words →
      ∃ later newValues, inPlace (.pointer block Offset.zero :: words) memory
          (.pointer block Offset.zero) later ∧
        ArrayWritten block capacity newValues memory later ∧
          allocation.ArgumentsRelation newElements newValues) :
    RuleRefines good ids inPlace (.heap address :: rest) state
      (state.replaceObject address
        { object with payload := .array newSize capacity newElements }) (.heap address) := by
  intro reserved allocation memory words relation held reservedValid related
  cases related with
  | cons head tail =>
    obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp head
    have counted : object.header.references ≠ .uncounted := by rw [one]; exact nofun
    have array := relation.sourceWellFormed.validObjects _ _ lookup
    simp only [CertiLean.Runtime.HeapObject.Valid, payload] at array
    obtain ⟨-, -, -, -, length, valid⟩ := array
    obtain ⟨values, fields, slots, elementsRelated⟩ := laws.block held lookup payload length
    have same : values.length = size := elementsRelated.length_eq.symm.trans length
    obtain ⟨laterMemory, newValues, call, written, newRelated⟩ := run same (same ▸ fields) slots
      (laws.writable held lookup payload counted) (laws.one held lookup payload one)
      elementsRelated (elementsRelated.canonical valid) tail
    exact ⟨_, allocation, laterMemory, call, laws.steps relation held lookup one payload
      (sized length.symm) (objects valid) written newRelated, head⟩

/-! ## The operations -/

/-- **`Array.push` in place.** -/
theorem push (laws : ArrayWriteLaws fresh good) {arguments : List CertiLean.Runtime.Value}
    (step : ArrayOp.Step .push arguments state later result) :
    RuleRefines good ids Contract.ArrayPushInPlace (presentBy (ArrayOp.dropped .push) arguments)
      state later result := by
  obtain ⟨_, _, object, value, size, capacity, elements, rfl, found, one, payload, room, isObject,
    rfl, rfl⟩ := step
  refine laws.write (rest := [value]) found one payload (fun same => by simp [same])
    (fun objects member inside => ?_) ?_
  · rcases List.mem_append.mp inside with old | new
    · exact objects member old
    · rw [List.mem_singleton.mp new]
      exact isObject
  · intro allocation memory block values words length fields slots writable one related _ rest
    cases rest with
    | cons pushed last =>
      cases last
      obtain ⟨later, call, written⟩ := Contract.ArrayPushInPlace.exists_written fields slots
        writable one (length ▸ room)
        (EmbeddedValueRelation.canonicalFor_objectPointer pushed isObject _ _)
      exact ⟨later, _, call, written, related.append (.cons pushed .nil)⟩

/-- **`Array.swap` in place.** -/
theorem swap (laws : ArrayWriteLaws fresh good) {arguments : List CertiLean.Runtime.Value}
    (step : ArrayOp.Step .swap arguments state later result) :
    RuleRefines good ids Contract.ArraySwapInPlace (presentBy (ArrayOp.dropped .swap) arguments)
      state later result := by
  obtain ⟨_, _, object, i, j, _, _, size, capacity, elements, _, _, rfl, found, one, payload, gotI,
    gotJ, rfl, rfl⟩ := step
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp gotI
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp gotJ
  refine laws.write (rest := [.tagged i, .tagged j]) found one payload
    (fun same => by simp [same]) (fun objects member inside => ?_) ?_
  · rcases List.mem_or_eq_of_mem_set inside with inside | rfl
    · rcases List.mem_or_eq_of_mem_set inside with inside | rfl
      · exact objects _ inside
      · exact objects _ (List.getElem_mem hj)
    · exact objects _ (List.getElem_mem hi)
  · intro allocation memory block values words length fields slots writable one related canonical
      rest
    cases rest with
    | cons first rest =>
      cases rest with
      | cons second last =>
        cases last
        obtain rfl := first.representation.eq_long_of_tagged
        obtain rfl := second.representation.eq_long_of_tagged
        have inI : i < values.length := related.length_eq ▸ hi
        have inJ : j < values.length := related.length_eq ▸ hj
        obtain ⟨later, call, written⟩ := Contract.ArraySwapInPlace.exists_written fields slots
          writable one inI inJ canonical
        exact ⟨later, _, call, written,
          (related.set (related.getElem hj inJ) i).set (related.getElem hi inI) j⟩

/-- **The store over a tagged element in place** (`Array.set`, `Array.uset`), which has no count to
give up. `position` is the source value of the index, whose word is `word index`. -/
theorem setInPlace (laws : ArrayWriteLaws fresh good) {object : CertiLean.Runtime.HeapObject}
    {size capacity index old : Nat} {elements : List CertiLean.Runtime.Value}
    {value position : CertiLean.Runtime.Value} {word : Nat → UInt64}
    (indexWord : ∀ {allocation : BlockAllocation} {target : Value},
      allocation.ValueRelation position target → target = .long (word index))
    (lookup : state.heap address = some object)
    (one : object.header.references = .singleThreaded 1)
    (payload : object.payload = .array size capacity elements)
    (got : elements[index]? = some (.tagged old)) (isObject : value.IsObject) :
    RuleRefines good ids (Contract.ArraySetInPlace word) [.heap address, position, value] state
      (state.replaceObject address
        { object with payload := .array size capacity (elements.set index value) })
      (.heap address) := by
  obtain ⟨inside, scalar⟩ := List.getElem?_eq_some_iff.mp got
  refine laws.write lookup one payload (fun same => by simp [same])
    (fun objects member inside => ?_) ?_
  · rcases List.mem_or_eq_of_mem_set inside with old | rfl
    · exact objects _ old
    · exact isObject
  · intro allocation memory block values words length fields slots writable one related _ rest
    cases rest with
    | cons first rest =>
      cases rest with
      | cons stored last =>
        cases last
        obtain rfl := indexWord first
        have inSlots : index < values.length := related.length_eq ▸ inside
        have held := related.getElem inside inSlots
        rw [scalar] at held
        obtain ⟨later, call, written⟩ := Contract.ArraySetInPlace.exists_written (word := word)
          fields slots writable one inSlots held.representation.eq_long_of_tagged
          (EmbeddedValueRelation.canonicalFor_objectPointer stored isObject _ _)
        exact ⟨later, _, call, written, related.set stored index⟩

/-- **`Array.pop` in place**, on an array that is empty or whose last element is tagged. -/
theorem popInPlace (laws : ArrayWriteLaws fresh good) {arguments : List CertiLean.Runtime.Value}
    (step : ArrayOp.Step .pop arguments state later result) :
    RuleRefines good ids Contract.ArrayPopInPlace (presentBy (ArrayOp.dropped .pop) arguments)
      state later result := by
  obtain ⟨_, _, object, size, capacity, elements, rfl, found, one, payload, last, rfl, rfl⟩ := step
  refine laws.write (rest := []) found one payload (fun same => by simp [same])
    (fun objects member inside => objects _ (List.dropLast_subset _ inside)) ?_
  intro allocation memory block values words length fields slots writable one related _ rest
  cases rest
  obtain ⟨later, call, written⟩ := Contract.ArrayPopInPlace.exists_written fields slots writable one
    fun positive => by
      rcases last with empty | ⟨old, last⟩
      · omega
      · obtain ⟨inside, scalar⟩ := List.getElem?_eq_some_iff.mp last
        have held := related.getElem inside (by omega)
        rw [scalar] at held
        exact ⟨old, by simpa only [length] using held.representation.eq_long_of_tagged⟩
  exact ⟨later, _, call, written, related.dropLast⟩

/-- **The store of a value** (`Array.set`, `Array.uset`), whatever the old element is: the runtime
gives it up and then stores the value. `position` is the source value of the index, whose word is
`word index`. -/
theorem store (laws : ArrayWriteLaws fresh good) (releases : ReleasesObjects good) {index : Nat}
    {value position : CertiLean.Runtime.Value} {word : Nat → UInt64}
    (indexWord : ∀ {allocation : BlockAllocation} {target : Value},
      allocation.ValueRelation position target → target = .long (word index))
    (stores : StoresElement address index value state later) :
    RuleRefines good ids (Contract.ArraySetReleases word) [.heap address, position, value] state
      later (.heap address) := by
  obtain ⟨object, size, capacity, elements, _, middle, lookup, one, payload, below, got, isObject,
    release, found, rfl⟩ := stores
  obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp got
  intro reserved allocation memory words relation held _ related
  cases related with
  | cons head rest =>
  cases rest with
  | cons second rest =>
  cases rest with
  | cons stored last =>
  cases last
  obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp head
  obtain rfl := indexWord second
  have counted : object.header.references ≠ .uncounted := by rw [one]; exact nofun
  have array := relation.sourceWellFormed.validObjects _ _ lookup
  simp only [CertiLean.Runtime.HeapObject.Valid, payload] at array
  obtain ⟨-, -, -, -, length, objects⟩ := array
  obtain ⟨values, fields, slots, elementsRelated⟩ := laws.block held lookup payload length
  have inSlots : index < values.length := elementsRelated.length_eq ▸ inside
  obtain ⟨released, dropped, first⟩ := releases.exists_decrementWord relation held
    (elementsRelated.getElem inside inSlots) (objects _ (List.getElem_mem inside)) release
  obtain ⟨newValues, newFields, newSlots, newRelated⟩ := laws.block first.tied found payload length
  have newLength : newValues.length = size := newRelated.length_eq.symm.trans length
  have canonical : Scalar.CanonicalFor
      (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) _ :=
    EmbeddedValueRelation.canonicalFor_objectPointer stored isObject _ _
  obtain ⟨laterMemory, storage, written⟩ := ArrayWritten.exists_set (newLength ▸ newFields) newSlots
    (laws.writable first.tied found payload counted) (newLength ▸ below) canonical
  exact ⟨_, allocation, laterMemory,
    ⟨_, size, capacity, index, _, _, released, rfl, fields, below, laws.one held lookup payload one,
      slots index inSlots, canonical, dropped, storage, rfl⟩,
    first.trans (laws.steps first.relation first.tied found one payload (by simp [length])
      (fun member inside => by
        rcases List.mem_or_eq_of_mem_set inside with old | rfl
        · exact objects _ old
        · exact isObject) written (newRelated.set stored index)), head⟩

/-- **`Array.pop`**, whatever the last element is: the runtime lowers the size and then gives it
up. -/
theorem pop (laws : ArrayWriteLaws fresh good) (releases : ReleasesObjects good)
    (pops : PopsElement address state later) :
    RuleRefines good ids Contract.ArrayPopReleases [.heap address] state later
      (.heap address) := by
  obtain ⟨object, size, capacity, elements, lookup, one, payload, release⟩ := pops
  intro reserved allocation memory words relation held _ related
  cases related with
  | cons head rest =>
  cases rest
  obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp head
  have counted : object.header.references ≠ .uncounted := by rw [one]; exact nofun
  have array := relation.sourceWellFormed.validObjects _ _ lookup
  simp only [CertiLean.Runtime.HeapObject.Valid, payload] at array
  obtain ⟨-, -, -, le, length, objects⟩ := array
  obtain ⟨values, fields, slots, elementsRelated⟩ := laws.block held lookup payload length
  have oneWord := laws.one held lookup payload one
  rcases Nat.eq_zero_or_pos size with rfl | positive
  · obtain rfl := List.eq_nil_of_length_eq_zero length
    have unchanged : ({ object with payload := .array (0 - 1) capacity [].dropLast } :
        CertiLean.Runtime.HeapObject) = object := by
      obtain ⟨header, _⟩ := object
      subst payload
      rfl
    rw [unchanged, show state.replaceObject address object = state from
      CertiLean.Runtime.State.replaceObject_withReferences_self lookup] at release
    cases release with
    | refl => exact ⟨_, allocation, memory, ⟨_, 0, capacity, rfl, fields, oneWord, .inl ⟨rfl, rfl⟩,
        rfl⟩, .refl relation held, head⟩
    | tail first => cases first
  · have inside : size - 1 < elements.length := by omega
    have inSlots : size - 1 < values.length := elementsRelated.length_eq ▸ inside
    have valuesLength : values.length = size := elementsRelated.length_eq.symm.trans length
    have last : elements.getLast?.toList = [elements[size - 1]] := by
      rw [List.getLast?_eq_getElem?, length, List.getElem?_eq_getElem inside]
      rfl
    rw [last] at release
    obtain ⟨stored, storage, written⟩ := ArrayWritten.exists_resize (values := values.dropLast)
      fields (laws.writable held lookup payload counted) (fun i below => by
        rw [List.getElem_dropLast]
        exact slots i (by simp at below; omega))
      (by simp; omega)
    have first := laws.steps (newSize := size - 1) relation held lookup one payload
      (by simp [length]) (fun member inside => objects _ (List.dropLast_subset _ inside)) written
      elementsRelated.dropLast
    obtain ⟨final, dropped, second⟩ := releases.exists_decrementWord first.relation first.tied
      (elementsRelated.getElem inside inSlots) (objects _ (List.getElem_mem inside)) release
    exact ⟨_, allocation, final, ⟨_, size, capacity, rfl, fields, oneWord,
      .inr ⟨_, stored, positive, slots _ inSlots, by simpa [valuesLength] using storage, dropped⟩,
      rfl⟩, first.trans second, head⟩

/-! ## The writes in place of the source -/

variable {arguments : List CertiLean.Runtime.Value}

/-- The write in place of `Array.set`. -/
theorem set (laws : ArrayWriteLaws fresh good) (releases : ReleasesObjects good)
    (write : ArrayOp.WriteStep .set arguments state later result) :
    RuleRefines good ids (Contract.ArraySetReleases taggedWord)
      (presentBy (ArrayOp.dropped .set) arguments) state later result := by
  obtain ⟨_, _, index, _, _, rfl, stores, rfl⟩ := write
  exact laws.store releases (position := .tagged index)
    (fun related => related.representation.eq_long_of_tagged) stores

/-- The write in place of `Array.uset`. -/
theorem uset (laws : ArrayWriteLaws fresh good) (releases : ReleasesObjects good)
    (write : ArrayOp.WriteStep .uset arguments state later result) :
    RuleRefines good ids (Contract.ArraySetReleases UInt64.ofNat)
      (presentBy (ArrayOp.dropped .uset) arguments) state later result := by
  obtain ⟨_, _, index, _, _, rfl, stores, rfl⟩ := write
  exact laws.store releases (index := index.toNat) (position := .scalar (.usize index))
    (word := UInt64.ofNat) (fun related => related.eq_long_of_usize) stores

/-- The write in place of `Array.pop`. -/
theorem popStep (laws : ArrayWriteLaws fresh good) (releases : ReleasesObjects good)
    (write : ArrayOp.WriteStep .pop arguments state later result) :
    RuleRefines good ids Contract.ArrayPopReleases (presentBy (ArrayOp.dropped .pop) arguments)
      state later result := by
  obtain ⟨_, _, rfl, pops, rfl⟩ := write
  exact laws.pop releases pops

/-- The write in place of `Array.swapIfInBounds`, at two indices in bounds. -/
theorem swapInBounds (laws : ArrayWriteLaws fresh good)
    (write : ArrayOp.WriteStep .swapIfInBounds arguments state later result) :
    RuleRefines good ids Contract.ArraySwapInPlace
      (presentBy (ArrayOp.dropped .swapIfInBounds) arguments) state later result := by
  have refines := laws.swap (ids := ids) write
  obtain ⟨type, address, _, i, j, p, q, _, _, _, _, _, same, -⟩ := write
  obtain rfl : arguments = [type, .heap address, .tagged i, .tagged j] :=
    List.append_inj_left' (s₂ := [type, .heap address, .tagged i, .tagged j]) (t₂ := [p, q]) same
      rfl
  exact refines

/-- **`Array.swapIfInBounds` in place**: the swap, or, at an index at or above the size, the array
itself, which may have any number of references. -/
theorem swapIfInBounds (laws : ArrayWriteLaws fresh good)
    (step : ArrayOp.Step .swapIfInBounds arguments state later result) :
    RuleRefines good ids Contract.ArraySwapIfInBounds
      (presentBy (ArrayOp.dropped .swapIfInBounds) arguments) state later result := by
  obtain ⟨type, address, object, i, j, size, capacity, elements, rfl, found, payload, rfl,
    ⟨x, y, one, gotI, gotJ, rfl⟩ | ⟨outside, rfl⟩⟩ := step
  · exact (laws.swapInBounds (ids := ids) ⟨type, address, object, i, j, .tagged 0, .tagged 0, size,
      capacity, elements, x, y, rfl, found, one, payload, gotI, gotJ, rfl, rfl⟩).mono Or.inl
  · intro reserved allocation memory words relation held _ related
    cases related with
    | cons head rest =>
    cases rest with
    | cons first rest =>
    cases rest with
    | cons second last =>
    cases last
    obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp head
    obtain ⟨boundI, rfl⟩ := first.bound_of_tagged
    obtain ⟨boundJ, rfl⟩ := second.bound_of_tagged
    have array := relation.sourceWellFormed.validObjects _ _ found
    simp only [CertiLean.Runtime.HeapObject.Valid, payload] at array
    obtain ⟨-, -, -, -, length, -⟩ := array
    obtain ⟨values, fields, -, -⟩ := laws.block held found payload length
    have above : size ≤ i ∨ size ≤ j := by
      simpa only [List.getElem?_eq_none_iff, length] using outside
    exact ⟨_, allocation, memory, .inr ⟨_, size, capacity, i, j, rfl, fields, boundI, boundJ, above,
      rfl, rfl⟩, .refl relation held, head⟩

end ArrayWriteLaws

/-! ## A new array -/

namespace NewArrayLaws

/-- A tie with the laws of a new array has them beside the counts too: a new array has one
reference, and its count can be written. -/
theorem withCounts (laws : NewArrayLaws fresh good) :
    NewArrayLaws
      (fun allocation object memory block =>
        CountsReady.Fresh 0 allocation object memory block ∧ fresh allocation object memory block)
      (WithCounts 0 good) where
  allocation := (CountsReady.keepsAllocation 0).and laws.allocation
  new := fun array slots related =>
    ⟨.one rfl array.one array.countWritable, laws.new array slots related⟩

/-- **A new array refines its allocation in the source.** `laterMemory` is `memory` with a new array
(`NewArray`) whose slots are related to `elements`. So the step from `memory` to `laterMemory` is
the allocation of the array with these elements. -/
theorem allocate (laws : NewArrayLaws fresh good) {capacity : Nat}
    {elements : List CertiLean.Runtime.Value} {values : List Value} {laterMemory : Memory.State}
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (held : good allocation state memory)
    (reservedValid : ∀ block, reserved block → memory.validBlock block)
    (room : elements.length ≤ capacity) (objects : CertiLean.Runtime.allObjectValues elements)
    (array : NewArray memory laterMemory capacity elements.length)
    (slots : ArraySlots laterMemory memory.nextBlock values)
    (related : allocation.ArgumentsRelation elements values) :
    StepsTo good ids reserved allocation memory allocation.extend
        (state.allocate (CertiLean.Source.Model.arrayObject capacity elements)).1 laterMemory ∧
      allocation.extend.ValueRelation (.heap state.next)
        (.pointer memory.nextBlock Offset.zero) :=
  StepsTo.allocate laws.allocation relation held reservedValid
    (ArrayOp.arrayObject_valid room objects) (fun _ _ _ => nofun) array.transition
    (laws.new array slots (related.transport (BlockAllocation.extend_extends allocation)))

end NewArrayLaws

namespace ArrayLaws

/-! ## The copy -/

/-- **The changes of the old objects at a copy**, against the source (`TakesElements`): an array
with one reference is freed, and every other array loses one reference after its elements got one
more. The changes also run beside the copy (`TakesElementsBeside`). -/
theorem exists_takesElements (laws : ArrayLaws fresh good) {size old : Nat}
    {elements : List CertiLean.Runtime.Value} {words : List Value}
    {object : CertiLean.Runtime.HeapObject}
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (held : WithCounts 0 good allocation state memory) (lookup : state.heap address = some object)
    (payload : object.payload = .array size old elements)
    (related : allocation.ArgumentsRelation elements words)
    (takes : TakesElements address elements state later) :
    ∃ laterMemory,
      StepsTo (WithCounts 0 good) ids reserved allocation memory allocation later laterMemory ∧
        TakesElementsBeside (allocation.embedding address) words memory laterMemory := by
  cases takes with
  | moved found exclusive =>
    obtain rfl := Option.some.inj (lookup.symm.trans found)
    obtain ⟨freed, free⟩ := laws.freeable held.2 lookup payload exclusive
    obtain ⟨step, beside⟩ := StepsTo.of_erase laws.release relation held lookup free
    exact ⟨freed, step, .inl ⟨(held.1.countAt_one_iff lookup).mpr exclusive, beside⟩⟩
  | shared found shared increments drop =>
    obtain ⟨counted, steps, besides⟩ :=
      StepsTo.exists_increments laws.increment increments relation held related
    obtain ⟨laterMemory, step, beside⟩ :=
      StepsTo.exists_drop laws.decrement steps.relation steps.tied drop
    exact ⟨laterMemory, steps.trans step,
      .inr ⟨fun one => shared ((held.1.countAt_one_iff found).mp one), counted, besides, beside⟩⟩

/-- **The copy of an array** (`CopiesArray`) is a part of a call that leads to a world with one block
more. The new block is the one of the copy, and every write in place on it completes a call of the
rule that copies first (`AfterCopy`). -/
theorem exists_copy (laws : ArrayLaws fresh good)
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (held : WithCounts 0 good allocation state memory)
    (reservedValid : ∀ block, reserved block → memory.validBlock block)
    (copies : CopiesArray rule address state later copy) :
    ∃ copyMemory,
      StepsTo (WithCounts 0 good) ids reserved allocation memory allocation.extend later
          copyMemory ∧
        allocation.extend.ValueRelation (.heap copy) (.pointer memory.nextBlock Offset.zero) ∧
          ∀ words word finalMemory,
            inPlace (.pointer memory.nextBlock Offset.zero :: words) copyMemory word finalMemory →
              AfterCopy rule inPlace
                (.pointer (allocation.embedding address) Offset.zero :: words) memory word
                finalMemory := by
  obtain ⟨object, old, elements, middle, lookup, payload, exclusive, fits, takes, allocated⟩ :=
    copies
  obtain ⟨rfl, same⟩ := Prod.mk.inj allocated
  obtain rfl := CertiLean.Runtime.Value.heap.inj same
  have array := relation.sourceWellFormed.validObjects _ _ lookup
  simp only [CertiLean.Runtime.HeapObject.Valid, payload] at array
  obtain ⟨-, -, -, le, -, objects⟩ := array
  obtain ⟨words, fields, slots, related⟩ := laws.block held lookup payload rfl
  obtain ⟨middleMemory, steps, takes⟩ :=
    laws.exists_takesElements relation held lookup payload related takes
  have length := related.length_eq
  rw [length] at fields fits exclusive
  obtain ⟨copyMemory, frontier, array, copySlots, completes⟩ :=
    AfterCopy.exists_beside (rule := rule) (inPlace := inPlace) (relation.heapBlockValid lookup)
      fields slots fits (fun one => exclusive ((held.1.countAt_one_iff lookup).mp one)) takes
  rw [← length] at array
  rw [← frontier] at copySlots completes ⊢
  obtain ⟨step, pointer⟩ := laws.withCounts.allocate steps.relation steps.tied
    (fun block isReserved => Nat.lt_of_lt_of_le (reservedValid block isReserved) steps.frame.1)
    (rule.room (length ▸ le)) objects array (copySlots (related.canonical objects)) related
  exact ⟨copyMemory, steps.trans step, pointer, completes⟩

/-- **A write after a copy.** If the rule `inPlace` refines a step on the copy of an array, then the
rule that copies the array first refines the copy with the step. -/
theorem afterCopy (laws : ArrayLaws fresh good)
    (copies : CopiesArray rule address state middle copy)
    (write : RuleRefines (WithCounts 0 good) ids inPlace (.heap copy :: rest) middle later
      result) :
    RuleRefines (WithCounts 0 good) ids (AfterCopy rule inPlace) (.heap address :: rest) state
      later result := by
  intro reserved allocation memory words relation held reservedValid related
  cases related with
  | cons head tail =>
    obtain ⟨_, rfl⟩ := EmbeddedValueRelation.heap_iff.mp head
    obtain ⟨copyMemory, copied, pointer, completes⟩ :=
      laws.exists_copy (inPlace := inPlace) relation held reservedValid copies
    obtain ⟨word, laterAllocation, laterMemory, call, steps, returned⟩ :=
      write copied.relation copied.tied
        (fun block isReserved => Nat.lt_of_lt_of_le (reservedValid block isReserved) copied.frame.1)
        (.cons pointer (tail.transport copied.extension))
    exact ⟨word, laterAllocation, laterMemory, completes _ _ _ call, copied.trans steps, returned⟩

end ArrayLaws

end CertiLean.CompCert.V318.Concrete.Runtime
