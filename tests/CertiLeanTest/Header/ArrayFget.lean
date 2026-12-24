/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Contract.Rows.ArrayFget
import CertiLeanTest.Header.ArrayGet

/-!
# NON-VACUITY of `lean_array_fget_borrowed`

* `testProgram`: the program of `Header.ArrayGet` with the inline header's `lean_unbox` and the
  body of `lean_array_fget_borrowed`; `unboxCall`, `getCoreTarget` and `toArrayTarget` are the
  program premises of `ArrayGet.callReturnsFrom_fgetBorrowed`.
* `pairSlot_fgetBorrowed`: on the array `#[1, 3]` of `Header.ArrayGet.pair_exists`,
  `lean_array_fget_borrowed(a, lean_box(1))` returns the slot word `3`, at every runtime.
* `pairSlot_contract`: the same call through `callReturnsFrom_fgetBorrowed_of_contract`, from the
  admission of the call by the contract `ArrayGetBorrowed`.

These are examples of the theorems, which hold for every program and every array object.
-/

namespace CertiLeanTest.Header.ArrayFget

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.StringSizeClight (toStringFunction)
open CertiLean.EmitC.ArrayGetClight
open CertiLean.Tactic.Header.ArrayGet
open CertiLeanTest.Header.ArrayGet (objectPointer ids arrayComposite pair_exists)

/-- The identifier of `lean_array_fget_borrowed`, `17`. -/
abbrev fgetId : Clight.Ident := .bit1 (.bit0 (.bit0 (.bit0 .one)))

/-- The identifiers of the inline header, whose `lean_unbox` the program defines. -/
abbrev headerIds : InlineHeaderClight.Identifiers := Program.GeneratedMainInlineHeader.identifiers

/-- The program input of `lean_to_array`, `lean_array_get_core`, `lean_unbox` and
`lean_array_fget_borrowed`. -/
def testInput : Clight.ProgramInput where
  compositeTypes := [arrayComposite]
  definitions :=
    [(ids.toString, .function (.internal (toStringFunction objectPointer ids.toIdentifiers))),
      (ids.getCore, .function (.internal (getCoreFunction objectPointer ids))),
      (ids.unbox, .function (.internal (Clight1Header.unboxFunction headerIds))),
      (fgetId, .function (.internal (fgetBorrowedFunction objectPointer ids)))]
  publicNames := []
  main := fgetId

/-- The checked program of `testInput`, with its composite environment. -/
def testProgram : CheckedProgram where
  input := testInput
  composites :=
    (buildCompositeEnvironment testInput.compositeTypes).toOption.getD CompositeEnvironment.empty
  compositeCheck := by kernel_rfl

/-- The definition names of `testProgram` are distinct. -/
theorem namesNodup : (testProgram.input.definitions.map Prod.fst).Nodup := by
  decide

/-- The call of `lean_unbox` in `lean_array_fget_borrowed` is the inline header's. -/
theorem unboxCall {runtime : Runtime.Interface} :
    CertiLean.Tactic.Header.Unbox.UnboxCall testProgram runtime
      (fgetBorrowedFunction objectPointer ids) ids.unbox objectPointer :=
  .internal rfl ⟨namesNodup, .tail _ (.tail _ (.head _)), by decide⟩

/-- The call target of `lean_array_get_core` in `lean_array_fget_borrowed`. -/
theorem getCoreTarget :
    CallTarget testProgram (fgetBorrowedFunction objectPointer ids) ids.getCore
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

/-- **`lean_array_fget_borrowed` on `#[1, 3]`.** At every runtime, on the array `#[1, 3]` of
`pair_exists` and the boxed index `lean_box(1)`, the body of `lean_array_fget_borrowed` in
`testProgram` returns slot 1, the word `3`. -/
theorem pairSlot_fgetBorrowed (runtime : Runtime.Interface) :
    ∃ arrayMemory finalMemory : Memory.State,
      CallReturnsFrom testProgram runtime (fgetBorrowedFunction objectPointer ids)
        [.pointer Memory.empty.nextBlock Offset.zero, .long (taggedWord 1)] arrayMemory
        finalMemory (.long 3) := by
  obtain ⟨arrayMemory, valid, -, slot⟩ := pair_exists
  obtain ⟨finalMemory, -, run⟩ := callReturnsFrom_fgetBorrowed (runtime := runtime) ids unboxCall
    getCoreTarget toArrayTarget dataOffset (by decide) (by decide) valid (index := 1)
    (by decide) (by decide) (.inr ⟨3, rfl⟩) slot
  exact ⟨arrayMemory, finalMemory, run⟩

/-- **The contract call on `#[1, 3]`.** The contract `ArrayGetBorrowed` admits the call of
`lean_array_fget_borrowed` on `#[1, 3]` and the boxed index `lean_box(1)` with the result `3`,
and `callReturnsFrom_fgetBorrowed_of_contract` gives the same call of the body. -/
theorem pairSlot_contract (runtime : Runtime.Interface) :
    ∃ arrayMemory finalMemory : Memory.State,
      Contract.ArrayGetBorrowed
        [.pointer Memory.empty.nextBlock Offset.zero, .long (taggedWord 1)] arrayMemory (.long 3)
        arrayMemory ∧
      CallReturnsFrom testProgram runtime (fgetBorrowedFunction objectPointer ids)
        [.pointer Memory.empty.nextBlock Offset.zero, .long (taggedWord 1)] arrayMemory
        finalMemory (.long 3) := by
  obtain ⟨arrayMemory, valid, fields, slot⟩ := pair_exists
  have admitted : Contract.ArrayGetBorrowed
      [.pointer Memory.empty.nextBlock Offset.zero, .long (taggedWord 1)] arrayMemory (.long 3)
      arrayMemory :=
    ⟨_, 2, 2, 1, rfl, fields, by decide, rfl, slot⟩
  obtain ⟨finalMemory, -, run⟩ := callReturnsFrom_fgetBorrowed_of_contract (runtime := runtime)
    ids unboxCall getCoreTarget toArrayTarget dataOffset (by decide) (by decide) admitted
    (fun _ found => by cases found; exact valid) (.inr ⟨3, rfl⟩)
  exact ⟨arrayMemory, finalMemory, admitted, run⟩

/-- info: #assert_axioms: checked 5, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms pairSlot_fgetBorrowed pairSlot_contract
  CertiLean.Tactic.Header.Unbox.UnboxCall.callsReturnFrom
  callReturnsFrom_fgetBorrowed callReturnsFrom_fgetBorrowed_of_contract

end CertiLeanTest.Header.ArrayFget
