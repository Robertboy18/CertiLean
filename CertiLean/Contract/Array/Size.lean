/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Contract
public import CertiLean.Source.Claim.ArrayRep

/-!
# The contract of `lean_array_get_size`

`Array.size` is `lean_array_get_size` (lean.h:1086-1088), a static inline function of `lean.h`
whose body the LP64 header does not hold, so a program that calls it through its prototype calls
an external. This module states its calls as a contract, in the style of `Contract.Entry`: on a
pointer to an array object whose size is below the bound of the scalar objects, the call leaves
the memory unchanged and returns the scalar object of the size (`lean_box(m_size)`).

* `ArrayGetSize`: the calls that the contract admits.
* `arraySizeEntry`: the registry entry of `lean_object * lean_array_get_size(lean_object *)`.
* `arraySizeModel`, `arraySize_model`: a model implementation that reads `m_size` at offset 8, and
  its non-vacuity: on every array object below the bound the model returns a result that the rule
  admits. For every memory and every array object.
* The contract row of `arraySizeEntry` for `Array.size` (`@[contract_row]`), from which the table
  of the `Array` calls is generated.
* `ArrayUsize`, `arrayUsizeEntry`, `arrayUsizeModel`, `arrayUsize_model`: the same for
  `size_t lean_array_size(b_lean_obj_arg a)` (lean.h:1040), the unboxed size behind `Array.usize`,
  whose result is `m_size` itself; its contract row is for `Array.usize`.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.Source.Claim (ArrayFields)

/-- The calls of `lean_object * lean_array_get_size(b_lean_obj_arg a)` that the contract admits:
`a` points to offset 0 of an array object of size `size` and capacity `capacity` (`ArrayFields`)
with `size` below the bound of the scalar objects (`Source.Model.bound`); the final memory is the
memory and the result is the scalar object of `size` (`taggedWord`, `lean_box`). -/
def ArrayGetSize (arguments : List Value) (memory : Memory.State) (result : Value)
    (finalMemory : Memory.State) : Prop :=
  ∃ block size capacity, arguments = [.pointer block Offset.zero] ∧
    ArrayFields memory block size capacity ∧ size < Source.Model.bound ∧ finalMemory = memory ∧
    result = .long (taggedWord size)

/-- The registry entry of `lean_object * lean_array_get_size(lean_object *)`, with the rule
`ArrayGetSize` at every ghost. -/
def arraySizeEntry : Entry where
  spec :=
    ⟨"lean_array_get_size", [RuntimeHeaderClight.objectPointerType LP64ClightContext.context],
      RuntimeHeaderClight.objectPointerType LP64ClightContext.context⟩
  rule _ := ArrayGetSize

/-- A model implementation of `lean_array_get_size`: on a pointer to an array it reads `m_size`
at offset 8 and returns its scalar object; the memory is unchanged. -/
def arraySizeModel (memory : Memory.State) : List Value → Option (Value × Memory.State)
  | [.pointer block _] =>
      match memory.load .int64 block 8 with
      | some (.long size) => some (.long (taggedWord size.toNat), memory)
      | _ => none
  | _ => none

/-- **NON-VACUITY of `ArrayGetSize`.** On every array object (`ArrayFields`) whose size is below
the bound of the scalar objects, the model implementation `arraySizeModel` returns a result and a
final memory, and the rule admits them. -/
theorem arraySize_model {memory : Memory.State} {block : Block} {size capacity : Nat}
    (fields : ArrayFields memory block size capacity) (small : size < Source.Model.bound) :
    ∃ result finalMemory,
      arraySizeModel memory [.pointer block Offset.zero] = some (result, finalMemory) ∧
        ArrayGetSize [.pointer block Offset.zero] memory result finalMemory := by
  have sized : (UInt64.ofNat size).toNat = size := by
    obtain ⟨-, -, -, le, fits⟩ := fields
    unfold CertiLean.Source.Claim.arrayDataOffset at fits
    exact UInt64.toNat_ofNat_of_lt' (by omega)
  refine ⟨.long (taggedWord size), memory, ?_, block, size, capacity, rfl, fields, small, rfl, rfl⟩
  simp [arraySizeModel, fields.2.1, sized]

/-! The contract row of `lean_array_get_size`: the entry `arraySizeEntry`, met by `arraySizeModel`
(`arraySize_model`), for `Array.size`. -/
attribute [contract_row "lean_array_get_size" arraySize_model Array.size] arraySizeEntry

/-- The calls of `size_t lean_array_size(b_lean_obj_arg a)` that the contract admits: `a` points
to offset 0 of an array object of size `size` and capacity `capacity` (`ArrayFields`); the final
memory is the memory and the result is the word of `size` (`m_size`, no boxing). -/
def ArrayUsize (arguments : List Value) (memory : Memory.State) (result : Value)
    (finalMemory : Memory.State) : Prop :=
  ∃ block size capacity, arguments = [.pointer block Offset.zero] ∧
    ArrayFields memory block size capacity ∧ finalMemory = memory ∧
    result = .long (UInt64.ofNat size)

/-- The registry entry of `size_t lean_array_size(lean_object *)`, with the rule `ArrayUsize` at
every ghost. -/
def arrayUsizeEntry : Entry where
  spec :=
    ⟨"lean_array_size", [RuntimeHeaderClight.objectPointerType LP64ClightContext.context],
      ScalarClight.sizeType LP64ClightContext.context⟩
  rule _ := ArrayUsize

/-- A model implementation of `lean_array_size`: on a pointer to an array it returns the word at
offset 8 (`m_size`); the memory is unchanged. -/
def arrayUsizeModel (memory : Memory.State) : List Value → Option (Value × Memory.State)
  | [.pointer block _] => (memory.load .int64 block 8).map fun size => (size, memory)
  | _ => none

/-- **NON-VACUITY of `ArrayUsize`.** On every array object (`ArrayFields`), the model
implementation `arrayUsizeModel` returns a result and a final memory, and the rule admits them. -/
theorem arrayUsize_model {memory : Memory.State} {block : Block} {size capacity : Nat}
    (fields : ArrayFields memory block size capacity) :
    ∃ result finalMemory,
      arrayUsizeModel memory [.pointer block Offset.zero] = some (result, finalMemory) ∧
        ArrayUsize [.pointer block Offset.zero] memory result finalMemory :=
  ⟨_, memory, by simp only [arrayUsizeModel, fields.2.1, Option.map_some], block, size, capacity,
    rfl, fields, rfl, rfl⟩

/-! The contract row of `lean_array_size`: the entry `arrayUsizeEntry`, met by `arrayUsizeModel`
(`arrayUsize_model`), for `Array.usize`. -/
attribute [contract_row "lean_array_size" arrayUsize_model Array.usize] arrayUsizeEntry

end CertiLean.CompCert.V318.Concrete.Runtime.Contract
