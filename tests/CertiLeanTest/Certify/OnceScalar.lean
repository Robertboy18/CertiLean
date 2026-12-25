/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

/-!
# The once route at the five scalar once reads

The module imports only `Init`. Each of `int8Max`, `int16Max`, `int32Max`, `int64Max` and
`isizeMax` is the largest value of its signed type, as `Int8.maxValueSealed` of
Init.Data.Range.Polymorphic.SInt: the Lean 4.37 compiler extracts the value as a closed term of
the IR type `UInt8`, `UInt16`, `UInt32`, `UInt64` or `USize`, and the body of the definition reads
it through the scalar once read of that type, `lean_uint8_once`, `lean_uint16_once`,
`lean_uint32_once`, `lean_uint64_once` or `lean_usize_once` (lean.h:3830-3871,
`EmitC.Direct.closedTermReadName`), which the lowering defines as an internal helper
(`ToClight.onceDefinitions`). The once route of certify (`Tactic.Certify.Once`) takes the five
bodies with the one theorem `Closing.Input.CalleeEntryReady.onceCellsCallRefines` at the one-entry
table of the closed term of each, at its slot type: compiler IR → C refinement under the premise that the once cell read is warm (`OnceStatics.Warm caller`),
for every value of the IR type in the slot. Each body also has the cold claim
`f.certified.refines_cold` of `Closing.Input.CalleeEntryReady.onceColdReadsCallRefines` at its one
read, from a caller world whose cell is cold or warm (`OnceStatics.ColdOrWarm caller`), under the premise that the
initializer of the closed term refines the value (`OnceInitRefines`), and the claim
`f.certified.refines_initial` from the initial memory of the program (`OnceInitialRefines`), where
the kernel checks that the lowered file defines the slot as a global of the width of the chunk of
the read, 1, 2, 4 or 8 bytes (`OnceStatics.cellsDefinedCheck`). The call route takes the
initializers of the closed terms of `int8Max`, `int16Max` and `int32Max`, so certify also states
`f.certified.refines_initial_closed` of these three, the claim from the initial memory with no
premise (`Once.addInitialClosedClaim`). The `int64Max` initializer constructs `2^63 - 1` with
`lean_uint64_to_nat`, converts it with `lean_int64_of_nat`, then calls `lean_dec` on the temporary.
-/

namespace CertiLean.Tactic.OnceScalarTests

/-- The largest `Int8`, read through `lean_uint8_once`. -/
def int8Max : Int8 := Int8.maxValue

/-- The largest `Int16`, read through `lean_uint16_once`. -/
def int16Max : Int16 := Int16.maxValue

/-- The largest `Int32`, read through `lean_uint32_once`. -/
def int32Max : Int32 := Int32.maxValue

/-- The largest `Int64`, read through `lean_uint64_once`. -/
def int64Max : Int64 := Int64.maxValue

/-- The largest `ISize`, read through `lean_usize_once`. -/
def isizeMax : ISize := ISize.maxValue

end CertiLean.Tactic.OnceScalarTests
