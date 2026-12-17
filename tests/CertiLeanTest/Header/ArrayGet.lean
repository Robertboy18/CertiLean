/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Header.ArrayGet
import CertiLean.Runtime.Contract.ArrayPush
import CertiLean.Tactic.Kernel
import CertiLean.Tactic.Axioms

/-!
# NON-VACUITY of `lean_array_get_core` and `lean_array_uget_borrowed`

* `testProgram`: a checked program with a `lean_array_object` composite whose `m_data` sits at
  byte 24 (the header as one 64-bit word, then `m_size`, `m_capacity` and the flexible array
  `m_data`), and the bodies of `lean_to_array`, `lean_array_get_core` and
  `lean_array_uget_borrowed`; `getCoreTarget`, `toArrayTarget` and `dataOffset` are the program
  premises of `ArrayGet.callReturnsFrom_ugetBorrowed`.
* `pairSlot_ugetBorrowed`: on the array `#[1, 3]` that the model allocation and the pushes under
  the contract of `lean_array_push` build from `Memory.empty`, `lean_array_uget_borrowed(a, 1)`
  returns the slot word `3`, at every runtime.
* `pairSlot_contract`: the same call through `callReturnsFrom_ugetBorrowed_of_contract`, from the
  admission of the call by the contract `ArrayUgetBorrowed`.
* `symbol_eq`: the symbol of `lean_array_uget_borrowed` is the C name of the contract entry of
  `Array.ugetBorrowed`.

These are examples of the theorems, which hold for every program and every array object.
-/

namespace CertiLeanTest.Header.ArrayGet

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.EmitC.StringSizeClight (toStringFunction)
open CertiLean.EmitC.ArrayGetClight
open CertiLean.Source.Claim (arrayRep valueRep arrayDataOffset)
open CertiLean.Tactic.Header.ArrayGet

/-- The LP64 `lean_object *`. -/
abbrev objectPointer : Clight.CType :=
  InitializationHeaderClight.objectPointerType LP64ClightContext.context

/-- The identifiers of the functions, their variables and the composite, `1` to `12`, and
`lean_unbox`, `16`. -/
abbrev ids : Identifiers where
  toString := .one
  size := .bit0 .one
  box := .bit1 .one
  stringObject := .bit0 (.bit0 .one)
  sizeMember := .bit1 (.bit0 .one)
  object := .bit0 (.bit1 .one)
  string := .bit1 (.bit1 .one)
  firstTemporary := .bit0 (.bit0 (.bit0 .one))
  secondTemporary := .bit1 (.bit0 (.bit0 .one))
  dataMember := .bit0 (.bit1 (.bit0 .one))
  index := .bit1 (.bit1 (.bit0 .one))
  getCore := .bit0 (.bit0 (.bit1 .one))
  unbox := .bit0 (.bit0 (.bit0 (.bit0 .one)))

/-- The identifier of `lean_array_uget_borrowed`, `13`. -/
abbrev ugetId : Clight.Ident := .bit1 (.bit0 (.bit1 .one))

/-- The other members of the array composite: the header word and `m_capacity`, `14` and
`15`. -/
abbrev headerMember : Clight.Ident := .bit0 (.bit1 (.bit1 .one))
@[inherit_doc headerMember] abbrev capacityMember : Clight.Ident := .bit1 (.bit1 (.bit1 .one))

/-- The composite `lean_array_object` of the test: the 8 header bytes as one 64-bit word, then
`m_size` and `m_capacity`, each a 64-bit word, then `lean_object * m_data[]`. -/
def arrayComposite : Clight.CompositeDefinition where
  name := ids.stringObject
  kind := .struct
  members := [.plain headerMember ScalarClight.uint64Type,
    .plain ids.sizeMember ScalarClight.uint64Type, .plain capacityMember ScalarClight.uint64Type,
    .plain ids.dataMember (dataType objectPointer)]
  attr := Clight.noAttr

/-- The program input of `lean_to_array`, `lean_array_get_core` and
`lean_array_uget_borrowed`. -/
def testInput : Clight.ProgramInput where
  compositeTypes := [arrayComposite]
  definitions :=
    [(ids.toString, .function (.internal (toStringFunction objectPointer ids.toIdentifiers))),
      (ids.getCore, .function (.internal (getCoreFunction objectPointer ids))),
      (ugetId, .function (.internal (ugetBorrowedFunction objectPointer ids)))]
  publicNames := []
  main := ugetId

/-- The checked program of `testInput`, with its composite environment. -/
def testProgram : CheckedProgram where
  input := testInput
  composites :=
    (buildCompositeEnvironment testInput.compositeTypes).toOption.getD CompositeEnvironment.empty
  compositeCheck := by kernel_rfl

/-- The definition names of `testProgram` are distinct. -/
theorem namesNodup : (testProgram.input.definitions.map Prod.fst).Nodup := by
  decide

/-- The call target of `lean_array_get_core` in `lean_array_uget_borrowed`. -/
theorem getCoreTarget :
    CallTarget testProgram (ugetBorrowedFunction objectPointer ids) ids.getCore
      (getCoreFunction objectPointer ids) :=
  ⟨namesNodup, .tail _ (.head _), by decide⟩

/-- The call target of `lean_to_array` in `lean_array_get_core`. -/
theorem toArrayTarget :
    CallTarget testProgram (getCoreFunction objectPointer ids) ids.toString
      (toStringFunction objectPointer ids.toIdentifiers) :=
  ⟨namesNodup, .head _, by decide⟩

/-- `m_data` sits at byte 24 of the composite of `testProgram`. -/
theorem dataOffset :
    FieldLayout.structFieldOffset testProgram.composites ids.stringObject ids.dataMember =
      some (Offset.ofInt 24, .full) := by
  decide +kernel

/-- The array `#[1, 3]` from `Memory.empty`: a valid block whose array fields have size 2 and
whose slot 1 holds `3`. -/
theorem pair_exists :
    ∃ arrayMemory : Memory.State, arrayMemory.validBlock Memory.empty.nextBlock ∧
      CertiLean.Source.Claim.ArrayFields arrayMemory Memory.empty.nextBlock 2 2 ∧
      arrayMemory.load .int64 Memory.empty.nextBlock ((arrayDataOffset + 8 * 1 : Nat) : Int) =
        some (.long 3) := by
  obtain ⟨-, arrayMemory, -, -, holds, valid, fields, -⟩ :=
    Contract.arrayLiteral_exists Memory.empty [.long 1, .long 3] (by decide)
      fun y mem => by simp at mem; rcases mem with rfl | rfl <;> trivial
  obtain ⟨block, -, elements, same, -, length, slots, all⟩ := holds
  obtain rfl : Memory.empty.nextBlock = block := by simpa using same
  have element : elements[1]'(by rw [length]; decide) = .long 3 :=
    all 1 (by decide) (by rw [length]; decide)
  exact ⟨arrayMemory, valid, fields, element ▸ slots 1 (by rw [length]; decide)⟩

/-- **`lean_array_uget_borrowed` on `#[1, 3]`.** At every runtime, on the array `#[1, 3]` of
`pair_exists`, the body of `lean_array_uget_borrowed` in `testProgram` returns slot 1, the word
`3`. -/
theorem pairSlot_ugetBorrowed (runtime : Runtime.Interface) :
    ∃ arrayMemory finalMemory : Memory.State,
      CallReturnsFrom testProgram runtime (ugetBorrowedFunction objectPointer ids)
        [.pointer Memory.empty.nextBlock Offset.zero, .long 1] arrayMemory finalMemory
        (.long 3) := by
  obtain ⟨arrayMemory, valid, -, slot⟩ := pair_exists
  obtain ⟨finalMemory, -, run⟩ := callReturnsFrom_ugetBorrowed (runtime := runtime) ids
    getCoreTarget toArrayTarget dataOffset (by decide) (by decide) valid (index := 1)
    (by decide) (.inr ⟨3, rfl⟩) slot
  exact ⟨arrayMemory, finalMemory, run⟩

/-- **The contract call on `#[1, 3]`.** The contract `ArrayUgetBorrowed` admits the call of
`lean_array_uget_borrowed` on `#[1, 3]` and the index 1 with the result `3`, and
`callReturnsFrom_ugetBorrowed_of_contract` gives the same call of the body. -/
theorem pairSlot_contract (runtime : Runtime.Interface) :
    ∃ arrayMemory finalMemory : Memory.State,
      Contract.ArrayUgetBorrowed [.pointer Memory.empty.nextBlock Offset.zero, .long 1]
        arrayMemory (.long 3) arrayMemory ∧
      CallReturnsFrom testProgram runtime (ugetBorrowedFunction objectPointer ids)
        [.pointer Memory.empty.nextBlock Offset.zero, .long 1] arrayMemory finalMemory
        (.long 3) := by
  obtain ⟨arrayMemory, valid, fields, slot⟩ := pair_exists
  have admitted : Contract.ArrayUgetBorrowed [.pointer Memory.empty.nextBlock Offset.zero, .long 1]
      arrayMemory (.long 3) arrayMemory :=
    ⟨_, 2, 2, 1, rfl, fields, by decide, rfl, slot⟩
  obtain ⟨finalMemory, -, run⟩ := callReturnsFrom_ugetBorrowed_of_contract (runtime := runtime)
    ids getCoreTarget toArrayTarget dataOffset (by decide) (by decide) admitted
    (fun _ found => by cases found; exact valid) (.inr ⟨3, rfl⟩)
  exact ⟨arrayMemory, finalMemory, admitted, run⟩

/-- The symbol of `lean_array_uget_borrowed` is the C name of the contract entry of
`Array.ugetBorrowed`. -/
theorem symbol_eq : ArrayGetClight.symbol = Contract.arrayUgetBorrowedEntry.spec.name := rfl

/-- info: #assert_axioms: checked 8, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms pair_exists pairSlot_ugetBorrowed pairSlot_contract symbol_eq slotOffset_toNat
  callReturnsFrom_getCore callReturnsFrom_ugetBorrowed callReturnsFrom_ugetBorrowed_of_contract

end CertiLeanTest.Header.ArrayGet
