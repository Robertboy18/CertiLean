/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLeanTest.Header.ArraySize
import CertiLean.Tactic.Certify.ArraySizeReady
import CertiLean.Runtime.Contract.ArraySize

/-!
# `SizeReady` of the test program by kernel lookups

The instance of `Tactic.Certify.ArrayCall.SizeReady.ofFunctionAt` at one example program:
`testProgram` of `CertiLeanTest.Header.ArraySize` meets `SizeReady` at its identifiers `ids` and
`boxIds` from the functions that `functionAt` finds (by `rfl`), the `freshIn` checks (by kernel
evaluation) and the offset of `m_size`. The second example shows that `freshIn` rejects an
identifier that is a parameter of `lean_array_get_size`. The last one is an instance of the rule
`Contract.ArrayGetSize` of the contract of `lean_array_get_size`: the call on the empty array of
capacity 1 allocated in the empty memory.
-/

namespace CertiLeanTest.Header.ArraySizeReady

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC.ArraySizeClight
open CertiLean.Tactic.Certify.ArrayCall
open CertiLeanTest.Header.ArraySize
open CertiLeanTest.Header.Int64SintSmall (boxIds)

/-- `testProgram` meets `SizeReady` at `ids` and `boxIds` by `SizeReady.ofFunctionAt`. -/
example : SizeReady testProgram ids boxIds :=
  SizeReady.ofFunctionAt namesNodup rfl rfl rfl (by decide +kernel) sizeOffset

/-- The identifier of the parameter of `lean_array_get_size` is not fresh in it. -/
example : freshIn (getSizeFunction objectPointer ids) ids.string = false := by
  decide +kernel

/-- The rule of `lean_array_get_size` admits a call on the empty array of capacity 1 that
`arrayAllocationMemory` allocates in the empty memory (`Contract.arraySize_model`). -/
example : ∃ memory result finalMemory,
    Runtime.Contract.ArrayGetSize [.pointer Memory.empty.nextBlock Offset.zero] memory result
      finalMemory := by
  obtain ⟨memory, -, fields, -, -, -⟩ :=
    CertiLean.Source.Claim.arrayAllocationMemory_exists Memory.empty (capacity := 1) (by decide)
  obtain ⟨result, finalMemory, -, rule⟩ := Runtime.Contract.arraySize_model fields (by decide)
  exact ⟨memory, result, finalMemory, rule⟩

end CertiLeanTest.Header.ArraySizeReady
