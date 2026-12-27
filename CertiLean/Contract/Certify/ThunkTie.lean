/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Certify.StringCall
public import CertiLean.Simulation.Concrete.Body.Ground

/-!
# The thunk tie

`Thunk.get` is `lean_thunk_get_own`, whose forced branch returns the field `m_value` of the thunk
object, at offset 8 (`Contract.ThunkGetForced`). `ThunkTie` is the tie of the source heap to the
memory at these fields: every forced thunk object of the source heap holds, at offset 8 of the
block of its address, a word related to its value.

* `ThunkTie.preserveTarget`, `ThunkTie.write`, `ThunkTie.heap`, `ThunkTie.freeList`,
  `ThunkTie.allocateConstructor`: the tie survives every memory that preserves the existing
  blocks, the write of a source local, a change of the source state that keeps the heap, the
  release of the local blocks of a generated function, and the allocation of a constructor
  object, as `StringCall.StringTie` does; `ThunkTie.keeps`: these are the laws of `TieKeeps`.
* `ThunkTie.replace`: the tie survives the replacement of an object by one that, if it is a
  forced thunk, holds a related word at offset 8 of its block; `ThunkTie.replaceObject`,
  `ThunkTie.allocate`: the replacement of an object by one that is no forced thunk and the
  allocation of an object that is no forced thunk.
* `ThunkTie.initialSourceOf`, `ThunkTie.initialSource`: the source states of static objects with
  no forced thunk satisfy the tie in every world and memory.
-/

@[expose] public section

namespace CertiLean.Tactic.Certify.ThunkCall

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/-- **The thunk tie.** Every forced thunk object of the source heap of `state`, of value `value`,
holds at offset 8 of the block of its address in the world `allocation` a word related to `value`
in that world. -/
def ThunkTie (allocation : BlockAllocation) (state : CertiLean.Runtime.State)
    (memory : Memory.State) : Prop :=
  ∀ address object value closure, state.heap address = some object →
    object.payload = .thunk (some value) closure →
    ∃ word, memory.load .int64 (allocation.embedding address) 8 = some word ∧
      allocation.ValueRelation value word

/-- The thunk tie survives every memory `later` that preserves the existing blocks of `memory`, in
every world that extends `allocation`. -/
theorem ThunkTie.preserveTarget {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {allocation laterAllocation : BlockAllocation}
    {state : CertiLean.Runtime.State} {memory later : Memory.State}
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (tie : ThunkTie allocation state memory)
    (preservation : memory.PreservesExistingBlocks later)
    (extension : allocation.Extends laterAllocation) :
    ThunkTie laterAllocation state later := by
  intro address object value closure found payload
  obtain ⟨word, loaded, related⟩ := tie address object value closure found payload
  have block : laterAllocation.embedding address = allocation.embedding address :=
    extension.toBlock_eq (relation.heapAddressBelow found)
  refine ⟨word, ?_, related.transport extension⟩
  rw [block, ← (preservation.agrees _ (relation.heapBlockValid found)).load]
  exact loaded

/-- The thunk tie survives the write of a source local with the assignment of a local block of the
generated function. -/
theorem ThunkTie.write {ids : ProjectionHeaderClight.Identifiers}
    {composites assignedComposites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block} {allocation : BlockAllocation}
    {state : CertiLean.Runtime.State} {memory laterMemory : Memory.State}
    {fvarId : Lean.FVarId} {value : CertiLean.Runtime.Value} {identifier : Clight.Ident}
    {block : Block} {localType assignedType : Clight.CType} {offset : Offset}
    {bitfield : Bitfield} {assigned : Value}
    (tie : ThunkTie allocation state memory)
    (laterRelation :
      GeneratedFunctionStateRelation ids composites locals allocation (state.write fvarId value)
        laterMemory)
    (lookup : locals identifier = some (block, localType))
    (assignment :
      Memory.assignLocation assignedComposites assignedType memory block offset bitfield assigned =
        some laterMemory) :
    ThunkTie allocation (state.write fvarId value) laterMemory := by
  intro address object forced closure finalLookup payload
  have found := finalLookup
  rw [CertiLean.Runtime.State.write_heap] at found
  obtain ⟨word, loaded, related⟩ := tie address object forced closure found payload
  have different : allocation.embedding address ≠ block := fun equal =>
    laterRelation.runtime.heapBlock_not_reserved finalLookup
      (by rw [equal]; exact laterRelation.localBlock lookup)
  refine ⟨word, ?_, related⟩
  rw [← (Memory.assignLocation_agreesAt_of_ne different assignment).load]
  exact loaded

/-- The thunk tie reads the source state only through its heap. -/
theorem ThunkTie.heap {allocation : BlockAllocation} {state later : CertiLean.Runtime.State}
    {memory : Memory.State} (tie : ThunkTie allocation state memory)
    (same : later.heap = state.heap) : ThunkTie allocation later memory :=
  fun address object value closure found =>
    tie address object value closure (same ▸ found)

/-- The thunk tie survives the release of blocks of `reserved` at a source heap related to the
released memory, whose world avoids `reserved`. -/
theorem ThunkTie.freeList {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory freed : Memory.State} {ranges : List (Block × Int × Int)}
    (tie : ThunkTie allocation state memory)
    (relation : AllocationStateRelation ids reserved allocation state freed)
    (freedReserved : ∀ range ∈ ranges, reserved range.1)
    (freedEquation : memory.freeList ranges = some freed) :
    ThunkTie allocation state freed := by
  intro address object value closure found payload
  obtain ⟨word, loaded, related⟩ := tie address object value closure found payload
  refine ⟨word, ?_, related⟩
  rw [← (memory.freeList_agreesAt_of_blocks_ne
    (fun range member equal => relation.avoidsReserved address (relation.heapAddressBelow found)
      (by rw [equal]; exact freedReserved range member)) freedEquation).load]
  exact loaded

/-- The thunk tie survives the allocation of a constructor object and the write of a source local,
at every later world and every memory that keeps the block of each allocated source address: the
new object is no thunk, and every older thunk keeps its block and its related word. -/
theorem ThunkTie.allocateConstructor {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {allocation laterAllocation : BlockAllocation}
    {state : CertiLean.Runtime.State} {memory laterMemory : Memory.State}
    {info : Lean.Compiler.LCNF.CtorInfo} {fields : List CertiLean.Runtime.Value}
    {fvarId : Lean.FVarId} {value : CertiLean.Runtime.Value}
    (tie : ThunkTie allocation state memory)
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (extension : allocation.Extends laterAllocation)
    (agrees :
      ∀ ⦃address : SourceAddress⦄ ⦃object : CertiLean.Runtime.HeapObject⦄,
        state.heap address = some object →
          memory.AgreesAt laterMemory (allocation.embedding address)) :
    ThunkTie laterAllocation ((state.allocateConstructor info fields).1.write fvarId value)
      laterMemory := by
  intro address object forced closure found payload
  by_cases fresh : address = state.next
  · subst fresh
    have allocated :
        (state.allocateConstructor info fields).1.heap state.next = some object := found
    rw [CertiLean.Runtime.State.allocateConstructor_lookup] at allocated
    cases allocated
    simp [CertiLean.Runtime.HeapObject.initialConstructor] at payload
  · have old : state.heap address = some object :=
      (CertiLean.Runtime.State.allocate_preserves_lookup state
        (CertiLean.Runtime.HeapObject.initialConstructor info fields) address
        fresh).symm.trans found
    obtain ⟨word, loaded, related⟩ := tie address object forced closure old payload
    refine ⟨word, ?_, related.transport extension⟩
    rw [extension.toBlock_eq (relation.heapAddressBelow old), ← (agrees old).load]
    exact loaded

/-- **The thunk tie survives the replacement of a heap object.** At a source heap related to
`memory`, the replacement of the object `o` at `a` by `replacement` keeps the thunk tie in every
memory `later` that agrees with `memory` at every block other than that of `a` (`agree`), when
`replacement`, if it is a forced thunk, holds at offset 8 of the block of `a` in `later` a word
related to its value (`held`): every other object keeps its block, apart from that of `a` by the
injectivity of the world below `next`. -/
theorem ThunkTie.replace {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory later : Memory.State} {a : CertiLean.Runtime.Address}
    {o replacement : CertiLean.Runtime.HeapObject}
    (tie : ThunkTie allocation state memory)
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (found : state.heap a = some o)
    (agree : ∀ block, block ≠ allocation.embedding a → memory.AgreesAt later block)
    (held :
      ∀ value closure, replacement.payload = .thunk (some value) closure →
        ∃ word, later.load .int64 (allocation.embedding a) 8 = some word ∧
          allocation.ValueRelation value word) :
    ThunkTie allocation (state.replaceObject a replacement) later := by
  intro address object forced closure found' payload'
  by_cases here : address = a
  · subst here
    dsimp only [CertiLean.Runtime.State.replaceObject] at found'
    rw [CertiLean.Runtime.Heap.insert_self] at found'
    cases found'
    exact held forced closure payload'
  · have old : state.heap address = some object := by
      dsimp only [CertiLean.Runtime.State.replaceObject] at found'
      rwa [CertiLean.Runtime.Heap.insert_other _ _ _ _ here] at found'
    obtain ⟨word, loaded, related⟩ := tie address object forced closure old payload'
    refine ⟨word, ?_, related⟩
    rw [← (agree _ fun same => here
      (allocation.embedding.injective_below (relation.heapAddressBelow old)
        (relation.heapAddressBelow found) same)).load]
    exact loaded

/-- The thunk tie survives the replacement of the object at a source address `a` by one with a
payload that is no forced thunk, in every memory that agrees with `memory` at every block other than
that of `a` (`ThunkTie.replace`). -/
theorem ThunkTie.replaceObject {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory later : Memory.State} {a : CertiLean.Runtime.Address}
    {o : CertiLean.Runtime.HeapObject} {payload : CertiLean.Runtime.Payload}
    (tie : ThunkTie allocation state memory)
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (found : state.heap a = some o)
    (notThunk : ∀ value closure, payload ≠ .thunk (some value) closure)
    (agree : ∀ block, block ≠ allocation.embedding a → memory.AgreesAt later block) :
    ThunkTie allocation (state.replaceObject a { o with payload := payload }) later :=
  tie.replace relation found agree fun value closure same => absurd same (notThunk value closure)

/-- The thunk tie survives the allocation of an object whose payload is no forced thunk, in every
memory that preserves the existing blocks of `memory` and every world that extends `allocation`. -/
theorem ThunkTie.allocate {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {allocation laterAllocation : BlockAllocation}
    {state : CertiLean.Runtime.State} {memory later : Memory.State}
    {object : CertiLean.Runtime.HeapObject}
    (tie : ThunkTie allocation state memory)
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (preservation : memory.PreservesExistingBlocks later)
    (extension : allocation.Extends laterAllocation)
    (notThunk : ∀ value closure, object.payload ≠ .thunk (some value) closure) :
    ThunkTie laterAllocation (state.allocate object).1 later := by
  intro address object' forced closure found payload
  by_cases fresh : address = state.next
  · subst fresh
    rw [CertiLean.Runtime.State.allocate_lookup] at found
    cases found
    exact absurd payload (notThunk forced closure)
  · rw [CertiLean.Runtime.State.allocate_preserves_lookup state _ address fresh] at found
    exact tie.preserveTarget relation preservation extension address object' forced closure found
      payload

/-- The thunk tie has the laws of `TieKeeps`, so it goes beside the array and string ties
(`TieKeeps.and`). -/
theorem ThunkTie.keeps (projectionIds : ProjectionHeaderClight.Identifiers) :
    TieKeeps projectionIds ThunkTie where
  preserve := fun _ _ _ _ _ _ tie relation extension preserved =>
    tie.preserveTarget relation preserved extension
  write := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tie laterRelation lookup assignment =>
    tie.write laterRelation lookup assignment
  freeList := fun _ _ _ _ _ _ tie relation freedReserved freedEquation =>
    tie.freeList relation freedReserved freedEquation
  heap := fun _ _ _ _ tie same => tie.heap same
  allocateConstructor := fun _ _ _ _ _ _ _ _ _ _ tie relation extension agrees =>
    tie.allocateConstructor relation extension fun _ _ found => (agrees found).agrees _ rfl

/-- **The thunk tie at a source state of static objects.** The source state
`GroundStatics.initialSourceOf sourceNext objects` satisfies the thunk tie in every world and memory
when no object `objects address` below `sourceNext` is a forced thunk. -/
theorem ThunkTie.initialSourceOf {allocation : BlockAllocation} {memory : Memory.State}
    {sourceNext : SourceAddress} {objects : SourceAddress → CertiLean.Runtime.HeapObject}
    (notThunk : ∀ address, address < sourceNext → ∀ value closure,
      (objects address).payload ≠ .thunk (some value) closure) :
    ThunkTie allocation (GroundStatics.initialSourceOf sourceNext objects) memory := by
  intro address object value closure found payload
  by_cases below : address < sourceNext
  · rw [GroundStatics.initialSourceOf_heap below] at found
    cases found
    exact absurd payload (notThunk address below value closure)
  · simp only [GroundStatics.initialSourceOf, below, ↓reduceIte, reduceCtorEq] at found

/-- **The thunk tie at the initial source state.** The source state `GroundStatics.initialSource`
holds only string objects, so it satisfies the thunk tie in every world and memory. -/
theorem ThunkTie.initialSource {allocation : BlockAllocation} {memory : Memory.State}
    {sourceNext : SourceAddress} {text : SourceAddress → String} :
    ThunkTie allocation (GroundStatics.initialSource sourceNext text) memory :=
  ThunkTie.initialSourceOf fun _ _ _ _ payload => by cases payload

end CertiLean.Tactic.Certify.ThunkCall

