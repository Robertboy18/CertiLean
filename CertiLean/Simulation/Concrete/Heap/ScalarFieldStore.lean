/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Heap.Counts
public import CertiLean.Simulation.Concrete.HeapImage

/-!
# One store into the scalar area of a constructor object

`lean_alloc_ctor` leaves the `size_t` fields and the scalar bytes of a constructor object to the
setters `lean_ctor_set_usize`, `lean_ctor_set_uint8` and their kin, one store each.
`ScalarFieldStore` is such a step on a source state and a memory: a store of any chunk into the
block of a constructor object, past its object fields, with a constructor object of the same header,
object fields and numbers of `size_t` fields and scalar bytes in its place. The step does not say
that the new source values are the stored ones: a relation of the scalar areas
(`EmbeddedConstructorScalarHeapRelation`) says it after the last store.

* `ScalarFieldStore.next_eq`, `ScalarFieldStore.object_cases`: the source heap keeps its frontier
  and all its objects but one, which keeps its header and its object fields;
* `ScalarFieldStore.relation`: the step keeps the allocation state relation, at the same world and
  the same reserved blocks;
* `ScalarFieldStore.counts`: it keeps the counts of the heap;
* `ScalarFieldStore.keeps`: it keeps every premise with the law `KeepsReplaceStore` of the setters.

All results hold for every world, source state and memory.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

/-- **One store into the scalar area of a constructor object.** The store of `value` in the chunk
`chunk` at byte `start` of the block of the constructor object at `address`, at or after the end of
its object fields, gives the memory, and the source object gets the `size_t` fields `words` and the
scalar bytes `bytes`, as many as it had. -/
inductive ScalarFieldStore (allocation : BlockAllocation) (state : CertiLean.Runtime.State)
    (memory : Memory.State) : CertiLean.Runtime.State → Memory.State → Prop
  | intro {address : SourceAddress} {object : CertiLean.Runtime.HeapObject}
      {objectFields : List SourceValue} {usizeFields words : List UInt64}
      {scalarBytes bytes : List UInt8} {chunk : Clight.MemoryChunk} {start : Nat} {value : Value}
      {stored : Memory.State}
      (found : state.heap address = some object)
      (payload : object.payload = .constructor objectFields usizeFields scalarBytes)
      (wordCount : words.length = usizeFields.length)
      (byteCount : bytes.length = scalarBytes.length)
      (beyond : 8 + 8 * objectFields.length ≤ start) (startFit : start < 2 ^ 64)
      (storedEquation :
        memory.store chunk (allocation.embedding address) (Int.ofNat start) value = some stored) :
      ScalarFieldStore allocation state memory
        (state.replaceObject address
          { object with payload := .constructor objectFields words bytes })
        stored

namespace ScalarFieldStore

variable {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
  {allocation : BlockAllocation} {state later : CertiLean.Runtime.State}
  {memory laterMemory : Memory.State}

/-- The step keeps the frontier of the source heap. -/
theorem next_eq (step : ScalarFieldStore allocation state memory later laterMemory) :
    later.next = state.next := by
  cases step
  rfl

/-- The step keeps the frontier of the memory. -/
theorem nextBlock_eq (step : ScalarFieldStore allocation state memory later laterMemory) :
    laterMemory.nextBlock = memory.nextBlock := by
  cases step with
  | intro _ _ _ _ _ _ storedEquation => exact Memory.State.nextBlock_store storedEquation

/-- The step does not read the table of digits of the world. -/
theorem withDigits (step : ScalarFieldStore allocation state memory later laterMemory)
    (digits : DigitTable) :
    ScalarFieldStore (allocation.withDigits digits) state memory later laterMemory := by
  cases step with
  | intro found payload wordCount byteCount beyond startFit stored =>
      exact .intro found payload wordCount byteCount beyond startFit stored

/-- **The objects after the step.** Every object is one from before, or it is the constructor object
that replaces one with the same header and the same object fields at its address. -/
theorem object_cases (step : ScalarFieldStore allocation state memory later laterMemory)
    {address : SourceAddress} {object : CertiLean.Runtime.HeapObject}
    (found : later.heap address = some object) :
    state.heap address = some object ∨
      ∃ (old : CertiLean.Runtime.HeapObject) (objectFields : List SourceValue)
        (usizeFields words : List UInt64) (scalarBytes bytes : List UInt8),
        state.heap address = some old ∧ object.header = old.header ∧
          old.payload = .constructor objectFields usizeFields scalarBytes ∧
          object.payload = .constructor objectFields words bytes := by
  cases step with
  | @intro set old _ _ _ _ _ _ _ _ _ oldFound payload _ _ _ _ _ =>
      by_cases same : address = set
      · subst same
        obtain rfl :=
          Option.some.inj ((CertiLean.Runtime.Heap.insert_self _ _ _).symm.trans found)
        exact .inr ⟨old, _, _, _, _, _, oldFound, rfl, payload, rfl⟩
      · exact .inl ((CertiLean.Runtime.Heap.insert_other _ _ _ _ same).symm.trans found)

/-- **The step keeps every premise that the setters keep** (`KeepsReplaceStore`): each part of the
ties of the claims has this law. -/
theorem keeps {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (step : ScalarFieldStore allocation state memory later laterMemory)
    (law : KeepsReplaceStore good)
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (holds : good allocation state memory) : good allocation later laterMemory := by
  cases step with
  | intro found _ _ _ beyond _ storedEquation =>
      exact law relation found rfl ⟨_, _, _, rfl⟩ (by simp only [Int.ofNat_eq_natCast]; omega)
        storedEquation holds

/-- The step keeps the counts of the heap: it changes no count, and its store is past the count
word. -/
theorem counts {headroom : Nat} (step : ScalarFieldStore allocation state memory later laterMemory)
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (held : CountsReady headroom allocation state memory) :
    CountsReady headroom allocation later laterMemory := by
  cases step with
  | intro found _ _ _ beyond _ storedEquation =>
      exact held.replaceObject_store relation found rfl
        (by simp only [Int.ofNat_eq_natCast]; omega) storedEquation

/-- **The step keeps the allocation state relation.** The replaced object has the header, the object
fields and the size of the old one, and the store is past its object fields. -/
theorem relation (step : ScalarFieldStore allocation state memory later laterMemory)
    (related : AllocationStateRelation ids reserved allocation state memory) :
    AllocationStateRelation ids reserved allocation later laterMemory := by
  cases step with
  | @intro address object objectFields usizeFields words scalarBytes bytes chunk start value _ found
      payload wordCount byteCount beyond startFit storedEquation =>
      have kept := related.constructors.storeBeyond
        (fun _ _ lookup => related.heapAddressBelow lookup) found payload beyond startFit
        storedEquation
      exact
        { sourceNext_eq := related.sourceNext_eq
          targetNext_eq :=
            (Memory.State.nextBlock_store storedEquation).trans related.targetNext_eq
          sourceWellFormed :=
            CertiLean.Runtime.State.replaceObject_wellFormed _ _ _ _ related.sourceWellFormed found
              (by
                have valid := related.sourceWellFormed.validObjects _ _ found
                simp only [CertiLean.Runtime.HeapObject.Valid, payload] at valid
                simpa only [CertiLean.Runtime.HeapObject.Valid, wordCount, byteCount] using valid)
          avoidsReserved := related.avoidsReserved
          constructors := fun other otherObject _ _ _ lookup otherPayload => by
            by_cases same : other = address
            · subst same
              obtain rfl :=
                Option.some.inj ((CertiLean.Runtime.Heap.insert_self _ _ _).symm.trans lookup)
              cases otherPayload
              exact (kept _ _ _ _ _ found payload).ofLengths wordCount byteCount
            · exact kept _ _ _ _ _
                ((CertiLean.Runtime.Heap.insert_other _ _ _ _ same).symm.trans lookup)
                otherPayload }

end ScalarFieldStore

end CertiLean.CompCert.V318.Concrete.Runtime
