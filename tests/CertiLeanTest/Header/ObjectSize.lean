/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Contract.Rows.ObjectSize
import CertiLeanTest.Header.ArraySize

/-!
# NON-VACUITY of the size body on every object with `m_size` at byte 8

The program of `CertiLeanTest.Header.ArraySize` holds the body `ArraySizeClight.getSizeFunction`
with its callees and a composite whose `m_size` sits at byte 8; at the identifiers of
`lean_sarray_size`, `lean_to_sarray` and `lean_sarray_object` the same program is the one of
`lean_byte_array_size`, so its `CallTarget`s and `sizeOffset` are the program premises of
`ObjectSize.callReturnsFrom_getSizeWord` and `ObjectSize.callReturnsFrom_byteArraySize`.

* `emptyBytes_holds`: from every memory, the model allocation of an object of capacity 0 gives a
  byte array object of `[]` (`byteArrayRep`) at the valid block `memory.nextBlock`.
* `emptyBytes_size`: there `lean_byte_array_size` returns `lean_box(0)`, at every runtime.
* `pairWord_size`: on the array `#[1, 3]` built from `Memory.empty` the size word is 2, and the
  body returns `lean_box(2)` by `callReturnsFrom_getSizeWord`.
* `symbol_eq`: the symbol of `lean_byte_array_size` is the C name of the contract entry of
  `ByteArray.size`.

These are examples of the theorems, which hold for every program and every object.
-/

namespace CertiLeanTest.Header.ObjectSize

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime.Header.Inline (CallReturnsFrom)
open CertiLean.EmitC.ArraySizeClight (getSizeFunction)
open CertiLean.Source.Claim (arrayRep valueRep byteArrayRep arrayAllocationMemory_exists)
open CertiLean.Tactic.Header.ObjectSize
open CertiLeanTest.Header.ArraySize (objectPointer ids testProgram sizeTarget toArrayTarget
  boxTarget sizeOffset)
open CertiLeanTest.Header.Int64SintSmall (boxIds)

/-- From every memory, the model allocation of an object of capacity 0 leaves a byte array
object of `[]` at offset 0 of the valid block `memory.nextBlock`. -/
theorem emptyBytes_holds (memory : Memory.State) :
    ∃ allocated, allocated.validBlock memory.nextBlock ∧
      byteArrayRep.holds allocated [] (.pointer memory.nextBlock Offset.zero) := by
  obtain ⟨allocated, -, ⟨-, sizeWord, -⟩, -, -, valid⟩ :=
    arrayAllocationMemory_exists memory (capacity := 0) (by decide)
  exact ⟨allocated, valid, memory.nextBlock, rfl, by decide, sizeWord,
    fun _ _ found => by simp at found⟩

/-- **`lean_byte_array_size` on the empty byte array.** From every memory, at every runtime, the
body of `lean_byte_array_size` in `testProgram` returns `lean_box(0)` on the empty byte array of
`emptyBytes_holds`. -/
theorem emptyBytes_size (runtime : Runtime.Interface) (memory : Memory.State) :
    ∃ allocated finalMemory, byteArrayRep.holds allocated [] (.pointer memory.nextBlock Offset.zero) ∧
      CallReturnsFrom testProgram runtime (getSizeFunction objectPointer ids)
        [.pointer memory.nextBlock Offset.zero] allocated finalMemory (.long (taggedWord 0)) := by
  obtain ⟨allocated, valid, holds⟩ := emptyBytes_holds memory
  obtain ⟨finalMemory, -, run⟩ :=
    callReturnsFrom_byteArraySize ids boxIds sizeTarget toArrayTarget boxTarget sizeOffset valid holds
  exact ⟨allocated, finalMemory, holds, run⟩

/-- **The size word of `#[1, 3]`.** On the array `#[1, 3]` that the model allocation and the
pushes under the contract of `lean_array_push` build from `Memory.empty`
(`Contract.arrayLiteral_exists`), a valid block whose word at byte 8 is 2,
`callReturnsFrom_getSizeWord` gives `lean_box(2)`. -/
theorem pairWord_size (runtime : Runtime.Interface) :
    ∃ (arrayMemory finalMemory : Memory.State),
      arrayMemory.load .int64 Memory.empty.nextBlock 8 = some (.long (UInt64.ofNat 2)) ∧
      CallReturnsFrom testProgram runtime (getSizeFunction objectPointer ids)
        [.pointer Memory.empty.nextBlock Offset.zero] arrayMemory finalMemory
        (.long (taggedWord 2)) := by
  obtain ⟨-, arrayMemory, -, -, -, valid, ⟨-, sizeWord, -⟩, -⟩ :=
    Contract.arrayLiteral_exists Memory.empty [.long 1, .long 3] (by decide)
      fun y mem => by simp at mem; rcases mem with rfl | rfl <;> trivial
  obtain ⟨finalMemory, -, run⟩ := callReturnsFrom_getSizeWord ids boxIds sizeTarget toArrayTarget
    boxTarget sizeOffset valid sizeWord (by decide)
  exact ⟨arrayMemory, finalMemory, sizeWord, run⟩

/-- The symbol of `lean_byte_array_size` is the C name of the contract entry of `ByteArray.size`. -/
theorem symbol_eq :
    CertiLean.EmitC.ByteArraySizeClight.symbol = Contract.byteArraySizeEntry.spec.name := rfl

/-- info: #assert_axioms: checked 6, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms emptyBytes_holds emptyBytes_size pairWord_size symbol_eq callReturnsFrom_getSizeWord
  callReturnsFrom_byteArraySize

end CertiLeanTest.Header.ObjectSize
