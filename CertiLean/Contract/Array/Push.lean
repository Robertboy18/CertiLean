/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Contract
import CertiLean.Simulation.Contract.Row
import CertiLean.Source.Claim.ArrayRep

/-!
# The contract of `lean_array_push`

`Array.push` is `lean_array_push` (lean.h:1226), compiled C++ of the runtime, outside `lean.h`,
so this module states what it does as a contract, in the style of `Contract.Entry`. The contract
covers the branch that writes in place: on an exclusive array (`m_rc = 1`, `lean_is_exclusive`,
lean.h:783-789) with a free slot (`m_size < m_capacity`), the runtime stores the pushed value in
slot `m_size`, increments `m_size` and returns the array itself. The branches that copy a shared
array or expand a full one are outside the contract: a call on such an array has no admitted
result.

* `arrayPushStores`: the two stores of the in-place branch, `m_data[m_size] = v`, then
  `m_size = m_size + 1`.
* `ArrayPushInPlace`: the rule, on an array (`Source.Claim.ArrayFields`) of size `size` and
  capacity `capacity` with `size < capacity` and `m_rc = 1`, and a pushed value that is a C
  object pointer value (`Scalar.CanonicalFor` of `lean_object *`): the result is the array
  pointer and the final memory is the memory after `arrayPushStores`.
* `arrayPushEntry`: the entry `lean_object * lean_array_push(lean_object *, lean_object *)` with
  that rule (the rule reads no MPZ object, so it ignores the ghost).
* `ArrayPushInPlace.det`, `ArrayPushInPlace.result_eq`: the rule is deterministic and returns
  its array argument.
* `ArrayPushInPlace.result_rep`: **the meaning of the rule**: if the argument represents `xs` by
  `arrayRep E` and the pushed value represents `y` by `E`, and the stores keep `E`, the result
  represents `xs ++ [y]`, for every element representation `E`.
* `arrayPushModel`, `arrayPush_model`: an implementation that meets the rule, the two stores
  after reading `m_size`, on every exclusive array with a free slot whose slot and size word are
  writable; `externalCall_arrayPush` is the external call of the contract at every runtime
  extended by the entry, and `includesOf_arrayPush` says that such a runtime includes the
  contract (`ContractLayer.IncludesOf`).
* `ArrayPushInPlace.after`: the array after a call, its fields, `m_rc`, access and slots.
* `ArrayPushes`, `arrayPushes_exists`: the contract admits every sequence of pushes that fits in
  the capacity of an exclusive writable array, and the final array represents the concatenation;
  `arrayLiteral_exists`: from the model `Source.Claim.arrayAllocationMemory` of
  `lean_mk_empty_array_with_capacity`, every list is a literal through the contract.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.Source.Claim (arrayDataOffset ArrayFields ArraySlots ArrayWritable arrayRep MemRep
  valueRep arrayRep_nil arrayAllocationMemory arrayAllocationMemory_exists)

/-- The stores of the in-place branch of `lean_array_push` on the array at `block` of size
`size`: the pushed value `x` into slot `size` (offset `arrayDataOffset + 8 * size`), then
`m_size = size + 1` at offset 8. -/
def arrayPushStores (memory : Memory.State) (block : Block) (size : Nat) (x : Value) :
    Option Memory.State :=
  (memory.store .int64 block ((arrayDataOffset + 8 * size : Nat) : Int) x).bind fun filled =>
    filled.store .int64 block 8 (.long (UInt64.ofNat (size + 1)))

/--
The calls of `lean_object * lean_array_push(lean_obj_arg a, lean_obj_arg v)` that the contract
admits, the branch that writes in place: `a` points to offset 0 of an array object of size `size`
and capacity `capacity` (`ArrayFields`) with `size < capacity` whose `m_rc` (the `int32` at 0) is
1, and `v` is a value of type `lean_object *`. The result is `a`, and the final memory is the
memory after `arrayPushStores`.
-/
def ArrayPushInPlace (arguments : List Value) (memory : Memory.State) (result : Value)
    (finalMemory : Memory.State) : Prop :=
  ∃ block size capacity x, arguments = [.pointer block Offset.zero, x] ∧
    ArrayFields memory block size capacity ∧ size < capacity ∧
    memory.load .int32 block 0 = some (.int Word32.one) ∧
    Scalar.CanonicalFor (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) x ∧
    arrayPushStores memory block size x = some finalMemory ∧ result = .pointer block Offset.zero

/-- The registry entry of `lean_object * lean_array_push(lean_object *, lean_object *)`, with the
rule `ArrayPushInPlace` at every ghost. -/
def arrayPushEntry : Entry where
  spec :=
    ⟨"lean_array_push",
      [RuntimeHeaderClight.objectPointerType LP64ClightContext.context,
        RuntimeHeaderClight.objectPointerType LP64ClightContext.context],
      RuntimeHeaderClight.objectPointerType LP64ClightContext.context⟩
  rule _ := ArrayPushInPlace

namespace ArrayPushInPlace

variable {arguments : List Value} {memory finalMemory finalMemory' : Memory.State}
  {result result' : Value}

/-- The rule is deterministic: the arguments and the memory fix the result and the final
memory (the array fields determine the size, `ArrayFields.size_eq`). -/
theorem det (call : ArrayPushInPlace arguments memory result finalMemory)
    (call' : ArrayPushInPlace arguments memory result' finalMemory') :
    result = result' ∧ finalMemory = finalMemory' := by
  obtain ⟨block, size, capacity, x, rfl, fields, -, -, -, stores, rfl⟩ := call
  obtain ⟨block', size', capacity', x', same, fields', -, -, -, stores', rfl⟩ := call'
  obtain ⟨rfl, rfl⟩ : block = block' ∧ x = x' := by simpa using same
  obtain rfl := fields.size_eq fields'
  exact ⟨rfl, Option.some.inj (stores.symm.trans stores')⟩

/-- The rule returns its array argument. -/
theorem result_eq {block : Block} {x : Value}
    (call : ArrayPushInPlace [.pointer block Offset.zero, x] memory result finalMemory) :
    result = .pointer block Offset.zero := by
  obtain ⟨block', _, _, x', same, _, _, _, _, _, rfl⟩ := call
  obtain ⟨rfl, -⟩ : block = block' ∧ x = x' := by simpa using same
  rfl

/-- **The array after a call.** On the array at `block` of size `size` and capacity `capacity`,
the call leaves an array of size `size + 1` and the same capacity whose slots below `size` are
kept and whose slot `size` holds the pushed value; `m_rc` and every access permission of the
block are kept. -/
theorem after {block : Block} {x : Value} {size capacity : Nat}
    (call : ArrayPushInPlace [.pointer block Offset.zero, x] memory result finalMemory)
    (fields : ArrayFields memory block size capacity) :
    ArrayFields finalMemory block (size + 1) capacity ∧
      finalMemory.load .int32 block 0 = memory.load .int32 block 0 ∧
      (∀ chunk offset permission, finalMemory.validAccess chunk block offset permission =
        memory.validAccess chunk block offset permission) ∧
      (∀ i < size, finalMemory.load .int64 block ((arrayDataOffset + 8 * i : Nat) : Int) =
        memory.load .int64 block ((arrayDataOffset + 8 * i : Nat) : Int)) ∧
      finalMemory.load .int64 block ((arrayDataOffset + 8 * size : Nat) : Int) = some x := by
  obtain ⟨block', size', capacity', x', same, fields', room, -, canonical, stores, -⟩ := call
  obtain ⟨rfl, rfl⟩ : block = block' ∧ x = x' := by simpa using same
  obtain rfl := fields.size_eq fields'
  obtain rfl := fields.capacity_eq fields'
  obtain ⟨filled, filledStore, finalStore⟩ : ∃ filled,
      memory.store .int64 block ((arrayDataOffset + 8 * size : Nat) : Int) x = some filled ∧
        filled.store .int64 block 8 (.long (UInt64.ofNat (size + 1))) = some finalMemory := by
    simpa [arrayPushStores, Option.bind_eq_some_iff] using stores
  obtain ⟨⟨carrier, headed⟩, -, held, -, fits⟩ := fields
  have kept : ∀ (chunk : Clight.MemoryChunk) (offset : Int),
      offset + Int.ofNat (Memory.chunkSize chunk) ≤ 8 →
        finalMemory.load chunk block offset = memory.load chunk block offset := by
    intro chunk offset below
    rw [Memory.State.load_store_other_same_block finalStore (Or.inr below),
      Memory.State.load_store_other_same_block filledStore
        (Or.inr (by simp [arrayDataOffset] at below ⊢; omega))]
  have keptAbove : ∀ (offset : Int), 16 ≤ offset →
      offset + 8 ≤ ((arrayDataOffset + 8 * size : Nat) : Int) →
        finalMemory.load .int64 block offset = memory.load .int64 block offset := by
    intro offset above below
    rw [Memory.State.load_store_other_same_block finalStore
        (Or.inl (by simp [Memory.chunkSize]; omega)),
      Memory.State.load_store_other_same_block filledStore
        (Or.inr (by simpa [Memory.chunkSize] using below))]
  refine ⟨⟨⟨carrier, ?_⟩, ?_, ?_, by omega, fits⟩, kept .int32 0 (by simp [Memory.chunkSize]),
    fun chunk offset permission => ?_, fun i below => ?_, ?_⟩
  · rw [kept .int32 4 (by simp [Memory.chunkSize])]
    exact headed
  · rw [Memory.State.load_store_same finalStore,
      Memory.decode_encode_of_canonical (type := .long .unsigned Clight.noAttr)
        (value := .long (UInt64.ofNat (size + 1))) (by rfl) trivial]
  · rw [keptAbove 16 (Int.le_refl _) (by simp [arrayDataOffset]; omega)]
    exact held
  · rw [Memory.State.validAccess_store finalStore, Memory.State.validAccess_store filledStore]
  · exact keptAbove _ (by simp [arrayDataOffset]; omega) (by simp [arrayDataOffset]; omega)
  · rw [Memory.State.load_store_other_same_block finalStore
        (Or.inl (by simp [Memory.chunkSize, arrayDataOffset]; omega)),
      Memory.State.load_store_same filledStore, Memory.decode_encode_of_canonical (by rfl) canonical]

/-- The slots after a call hold the elements before it with the pushed value last. -/
theorem slots {block : Block} {x : Value} {elements : List Value} {size : Nat}
    (after : (∀ i < size, finalMemory.load .int64 block ((arrayDataOffset + 8 * i : Nat) : Int) =
        memory.load .int64 block ((arrayDataOffset + 8 * i : Nat) : Int)) ∧
      finalMemory.load .int64 block ((arrayDataOffset + 8 * size : Nat) : Int) = some x)
    (slots : ArraySlots memory block elements) (length : elements.length = size) :
    ArraySlots finalMemory block (elements ++ [x]) := by
  intro i inside
  by_cases old : i < size
  · rw [after.1 i old, List.getElem_append_left (by omega)]
    exact slots i (by omega)
  · have last : i = size := by simp at inside; omega
    subst last
    rw [after.2, List.getElem_concat_length length.symm]

/-- **A push represents the list with the pushed entry last.** If the array argument represents
`xs` by `arrayRep E`, the pushed value represents `y` by `E`, and the stores keep `E` (every
entry a value represents in `memory` it represents in `finalMemory`), the result represents
`xs ++ [y]` by `arrayRep E` in `finalMemory`, for every element representation `E`. -/
theorem result_rep {B : Type} {E : MemRep B} {a x : Value} {xs : List B} {y : B}
    (call : ArrayPushInPlace [a, x] memory result finalMemory)
    (array : (arrayRep E).holds memory xs a) (element : E.holds memory y x)
    (keeps : ∀ {z w}, E.holds memory z w → E.holds finalMemory z w) :
    (arrayRep E).holds finalMemory (xs ++ [y]) result := by
  obtain ⟨block, capacity, elements, rfl, fields, length, slots, all⟩ := array
  obtain rfl := call.result_eq
  obtain ⟨fields', -, -, after⟩ := call.after fields
  refine ⟨block, capacity, elements ++ [x], rfl, by simpa using fields', by simp [length],
    ArrayPushInPlace.slots after slots length, ?_⟩
  · intro i hx he
    by_cases old : i < xs.length
    · rw [List.getElem_append_left old, List.getElem_append_left (by omega)]
      exact keeps (all i old (by omega))
    · have at_end : i = xs.length := by simp at hx; omega
      subst at_end
      rw [List.getElem_concat_length rfl, List.getElem_concat_length length.symm]
      exact keeps element

end ArrayPushInPlace

/--
A model implementation of `lean_array_push` on its in-place branch: on a pointer to an array and
a value, it reads `m_size` at offset 8 and performs the stores `arrayPushStores`; the result is
the array pointer.
-/
def arrayPushModel (memory : Memory.State) : List Value → Option (Value × Memory.State)
  | [.pointer block offset, x] =>
      match memory.load .int64 block 8 with
      | some (.long size) =>
          (arrayPushStores memory block size.toNat x).map fun final => (.pointer block offset, final)
      | _ => none
  | _ => none

/-- **NON-VACUITY of `ArrayPushInPlace`.** On every array object (`ArrayFields`) with a free slot
and `m_rc = 1` whose slot `size` and size word are writable, and every value of type
`lean_object *`, the model implementation `arrayPushModel` returns a result and a final memory,
and the rule admits them. -/
theorem arrayPush_model {memory : Memory.State} {block : Block} {size capacity : Nat} {x : Value}
    (fields : ArrayFields memory block size capacity) (room : size < capacity)
    (exclusive : memory.load .int32 block 0 = some (.int Word32.one))
    (canonical :
      Scalar.CanonicalFor (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) x)
    (slotWritable :
      memory.validAccess .int64 block ((arrayDataOffset + 8 * size : Nat) : Int) .writable = true)
    (sizeWritable : memory.validAccess .int64 block 8 .writable = true) :
    ∃ result finalMemory,
      arrayPushModel memory [.pointer block Offset.zero, x] = some (result, finalMemory) ∧
        ArrayPushInPlace [.pointer block Offset.zero, x] memory result finalMemory := by
  obtain ⟨filled, filledStore⟩ := Memory.State.store_exists_of_validAccess memory .int64 block _ x
    slotWritable
  have filledWritable : filled.validAccess .int64 block 8 .writable = true := by
    rw [Memory.State.validAccess_store filledStore]
    exact sizeWritable
  obtain ⟨final, finalStore⟩ := Memory.State.store_exists_of_validAccess filled .int64 block 8
    (.long (UInt64.ofNat (size + 1))) filledWritable
  have stores : arrayPushStores memory block size x = some final := by
    rw [arrayPushStores, filledStore]
    exact finalStore
  have sized : (UInt64.ofNat size).toNat = size := by
    obtain ⟨-, -, -, le, fits⟩ := fields
    unfold arrayDataOffset at fits
    exact UInt64.toNat_ofNat_of_lt' (by omega)
  refine ⟨.pointer block Offset.zero, final, ?_,
    block, size, capacity, x, rfl, fields, room, exclusive, canonical, stores, rfl⟩
  simp [arrayPushModel, fields.2.1, sized, stores]

/-- **The contract as an external call.** At the runtime that extends `base` by the calls of
`arrayPushEntry` at `ghost` (`ContractLayer.Call`), the external `lean_array_push` on every
exclusive array object with a free slot whose slot and size word are writable, and every value of
type `lean_object *`, returns the result of `arrayPushModel`, with the empty trace. -/
theorem externalCall_arrayPush (base : Runtime.Interface) (ghost : MpzGhost)
    {memory : Memory.State} {block : Block} {size capacity : Nat} {x : Value}
    (fields : ArrayFields memory block size capacity) (room : size < capacity)
    (exclusive : memory.load .int32 block 0 = some (.int Word32.one))
    (canonical :
      Scalar.CanonicalFor (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) x)
    (slotWritable :
      memory.validAccess .int64 block ((arrayDataOffset + 8 * size : Nat) : Int) .writable = true)
    (sizeWritable : memory.validAccess .int64 block 8 .writable = true) :
    ∃ result finalMemory,
      arrayPushModel memory [.pointer block Offset.zero, x] = some (result, finalMemory) ∧
        (externalUnion base (ContractLayer.Call [arrayPushEntry] ghost base)).externalCall
          arrayPushEntry.external [.pointer block Offset.zero, x] memory base.emptyTrace result
          finalMemory :=
  let ⟨result, finalMemory, model, rule⟩ :=
    arrayPush_model fields room exclusive canonical slotWritable sizeWritable
  ⟨result, finalMemory, model, Or.inr (.entry (List.mem_singleton_self _) rfl rfl rule)⟩

/-- **The extended runtime includes the contract.** The runtime that extends `base` by the calls
of `arrayPushEntry` at `ghost` (`ContractLayer.Call`) includes the contract of `lean_array_push`
at `ghost`, for every base runtime and every ghost. -/
theorem includesOf_arrayPush (base : Runtime.Interface) (ghost : MpzGhost) :
    ContractLayer.IncludesOf [arrayPushEntry]
      (externalUnion base (ContractLayer.Call [arrayPushEntry] ghost base)) ghost := by
  constructor
  intro external arguments memory trace result finalMemory call
  cases call with
  | entry member external_eq trace_eq rule =>
      exact Or.inr (.entry member external_eq trace_eq rule)

/-- The calls of `lean_array_push` under the contract that push the values `xs` in order on the
array `a`, from `memory` to `finalMemory`; each call returns `a`. -/
inductive ArrayPushes (a : Value) : List Value → Memory.State → Memory.State → Prop
  | nil (memory : Memory.State) : ArrayPushes a [] memory memory
  | cons {x : Value} {xs : List Value} {memory pushed finalMemory : Memory.State} :
      ArrayPushInPlace [a, x] memory a pushed → ArrayPushes a xs pushed finalMemory →
      ArrayPushes a (x :: xs) memory finalMemory

/-- The calls keep the allocation frontier. -/
theorem ArrayPushes.nextBlock_eq {a : Value} {xs : List Value} {memory finalMemory : Memory.State}
    (pushes : ArrayPushes a xs memory finalMemory) : finalMemory.nextBlock = memory.nextBlock := by
  induction pushes with
  | nil => rfl
  | cons call _ rest =>
      obtain ⟨_, size, _, x, -, -, -, -, -, stores, -⟩ := call
      obtain ⟨filled, filledStore, finalStore⟩ := Option.bind_eq_some_iff.mp stores
      rw [rest, Memory.State.nextBlock_store finalStore, Memory.State.nextBlock_store filledStore]

/-- **Every push sequence that fits is admitted.** On an exclusive array of capacity `capacity`
that represents `xs` by `arrayRep valueRep` and whose size word and slots are writable
(`ArrayWritable`), the contract admits the pushes of every list `ys` of values of type
`lean_object *` with `xs.length + ys.length ≤ capacity`, and the final array represents
`xs ++ ys`, with the fields of that size and capacity `capacity`, `m_rc = 1` and the size word and
slots still writable. -/
theorem arrayPushes_exists {block : Block} {capacity : Nat} :
    ∀ (ys : List Value) {memory : Memory.State} {xs : List Value},
      (arrayRep valueRep).holds memory xs (.pointer block Offset.zero) →
      ArrayFields memory block xs.length capacity →
      memory.load .int32 block 0 = some (.int Word32.one) →
      ArrayWritable memory block capacity →
      xs.length + ys.length ≤ capacity →
      (∀ y ∈ ys,
        Scalar.CanonicalFor (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) y) →
      ∃ finalMemory, ArrayPushes (.pointer block Offset.zero) ys memory finalMemory ∧
        (arrayRep valueRep).holds finalMemory (xs ++ ys) (.pointer block Offset.zero) ∧
        ArrayFields finalMemory block (xs ++ ys).length capacity ∧
        finalMemory.load .int32 block 0 = some (.int Word32.one) ∧
        ArrayWritable finalMemory block capacity
  | [], memory, _, array, fields, exclusive, writable, _, _ =>
    ⟨memory, .nil memory, by simpa using array, by simpa using fields, exclusive, writable⟩
  | y :: ys, _, _, array, fields, exclusive, writable, room, canonical => by
    simp only [List.length_cons] at room
    obtain ⟨result, pushed, -, call⟩ := arrayPush_model fields (by omega) exclusive
      (canonical y List.mem_cons_self) (writable.2 _ (by omega)) writable.1
    obtain rfl := call.result_eq
    obtain ⟨fields', kept, access, -, -⟩ := call.after fields
    obtain ⟨finalMemory, pushes, final, finalFields, finalExclusive, finalWritable⟩ :=
      arrayPushes_exists ys
      (call.result_rep array (y := y) rfl fun same => same) (by simpa using fields')
      (by rw [kept]; exact exclusive)
      ⟨by rw [access]; exact writable.1, fun i below => by rw [access]; exact writable.2 i below⟩
      (by simp; omega) fun z mem => canonical z (List.mem_cons_of_mem _ mem)
    exact ⟨finalMemory, .cons call pushes, by simpa using final, by simpa using finalFields,
      finalExclusive, finalWritable⟩

/-- **A literal through the contract, for every list.** For every memory and every list `ys` of
values of type `lean_object *` whose object size `arrayDataOffset + 8 * ys.length` fits in 64
bits, the model `arrayAllocationMemory` of `lean_mk_empty_array_with_capacity` at capacity
`ys.length` returns an array that the contract pushes `ys` on, and the final array, at the valid
block `memory.nextBlock`, represents `ys` by `arrayRep valueRep`, with size and capacity
`ys.length`, `m_rc = 1` and the size word and slots writable. -/
theorem arrayLiteral_exists (memory : Memory.State) (ys : List Value)
    (fits : arrayDataOffset + 8 * ys.length < UInt64.size)
    (canonical : ∀ y ∈ ys,
      Scalar.CanonicalFor (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) y) :
    ∃ allocated finalMemory, arrayAllocationMemory memory ys.length = some allocated ∧
      ArrayPushes (.pointer memory.nextBlock Offset.zero) ys allocated finalMemory ∧
      (arrayRep valueRep).holds finalMemory ys (.pointer memory.nextBlock Offset.zero) ∧
      finalMemory.validBlock memory.nextBlock ∧
      ArrayFields finalMemory memory.nextBlock ys.length ys.length ∧
      finalMemory.load .int32 memory.nextBlock 0 = some (.int Word32.one) ∧
      ArrayWritable finalMemory memory.nextBlock ys.length := by
  obtain ⟨allocated, equation, fields, exclusive, writable, valid⟩ :=
    arrayAllocationMemory_exists memory fits
  obtain ⟨finalMemory, pushes, final, finalFields, finalExclusive, finalWritable⟩ :=
    arrayPushes_exists ys (arrayRep_nil valueRep fields) fields exclusive writable (by simp)
      canonical
  refine ⟨allocated, finalMemory, equation, pushes, by simpa using final, ?_,
    by simpa using finalFields, finalExclusive, finalWritable⟩
  show memory.nextBlock.toNat < finalMemory.nextBlock.toNat
  rw [pushes.nextBlock_eq]
  exact valid

/-! The contract row of `lean_array_push`: the entry `arrayPushEntry`, met by `arrayPushModel`
(`arrayPush_model`), for `Array.push`. -/
attribute [contract_row "lean_array_push" arrayPush_model Array.push] arrayPushEntry

end CertiLean.CompCert.V318.Concrete.Runtime.Contract
