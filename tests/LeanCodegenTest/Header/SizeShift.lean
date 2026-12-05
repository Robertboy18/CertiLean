/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Header.SizeShift
import LeanCodegen.Tactic.Header.Table
import LeanCodegen.Tactic.Axioms

/-!
# Tests for the shifts of `size_t` and `ptrdiff_t`

* The theorems of `Tactic.Header.SizeShift` depend on no axiom outside `propext`,
  `Classical.choice` and `Quot.sound` (the generated `USize.computes_shiftLeft` and
  `computes_shiftRight` with the other theorems of `Tactic.Header.USize`, in
  `LeanCodegenTest.Header.USize`).
* `headerTheorem?` maps `USize.shiftLeft`, `USize.shiftRight`, `ISize.shiftLeft` and
  `ISize.shiftRight` and their C functions to their theorems, and matches neither the C function
  of the `uint64_t` or `int64_t` shift nor that of the other shift.
* The bodies at the parameters `1` and `2` and the temporaries `3`, `4` and `5`:
  `lean_isize_shift_right` on the bits of `-128` and `65` has an execution returning those of `-64`
  (the amount is `65 % 64 = 1`), on the bits of `-128` and `-1` those of `-1` (the amount is `63`),
  `lean_isize_shift_left` on `3` and the bits of `-63` has an execution returning `6` (the amount is
  `((-63 % 64) + 64) % 64 = 1`), and `lean_usize_shift_left` and `lean_usize_shift_right` on a word
  and `65` have executions returning it shifted by `1` when `System.Platform.numBits = 64`.
* `@[header_row]` rejects a row of `ISize.shiftLeft` whose C function is `lean_isize_shift_right`.
  The kernel rejects the body of `lean_uint64_shift_left` (the amount `b % 64`, without
  `sizeof`) for `lean_usize_shift_left`, and that of `lean_int64_shift_right` for
  `lean_isize_shift_left`, in `LeanCodegenTest.Header.Definitions`.

Here a call *has an execution returning* a value when it `Computes` that value: for every initial
memory there exists a final memory preserving its existing blocks such that, for every continuation,
some finite execution returns the stated value to `continuation.callContinuation` in that final
memory. Nothing is said about the other executions.
-/

open Lean
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.Runtime.Header.Inline
open LeanCodegen.EmitC
open LeanCodegen.Tactic.Header

#assert_axioms LeanCodegen.Tactic.Header.SizeShift.sizeOf_long
  LeanCodegen.Tactic.Header.USize.toUInt64_shiftLeft_of_numBits
  LeanCodegen.Tactic.Header.USize.toUInt64_shiftRight_of_numBits
  LeanCodegen.Tactic.Header.ISize.toInt64_shiftLeft
  LeanCodegen.Tactic.Header.ISize.toInt64_shiftRight
  LeanCodegen.Tactic.Header.UIntType.computes_sizeShiftLeft
  LeanCodegen.Tactic.Header.UIntType.computes_sizeShiftRight
  LeanCodegen.Tactic.Header.ISize.computes_sizeShiftLeft
  LeanCodegen.Tactic.Header.ISize.computes_sizeShiftRight
  LeanCodegen.Tactic.Header.ISize.computes_shiftLeft
  LeanCodegen.Tactic.Header.ISize.computes_shiftRight
  LeanCodegen.Tactic.Header.USize.computes_shiftLeft
  LeanCodegen.Tactic.Header.USize.computes_shiftRight

namespace LeanCodegenTest.Header.SizeShift

/-- Fails unless `headerTheorem? f symbol` is `expected`. -/
def expectRow (f : Name) (symbol : String) (expected : Option Name) : CoreM Unit := do
  let row ← headerTheorem? f symbol
  unless row == expected do
    throwError "headerTheorem? {f} {symbol} is {row}, not {expected}"

run_meta do
  for (type, word) in [(`USize, "usize"), (`ISize, "isize")] do
    expectRow (type ++ `shiftLeft) s!"lean_{word}_shift_left"
      (some (`LeanCodegen.Tactic.Header ++ type ++ `computes_shiftLeft))
    expectRow (type ++ `shiftRight) s!"lean_{word}_shift_right"
      (some (`LeanCodegen.Tactic.Header ++ type ++ `computes_shiftRight))
    -- Not the C function of the other shift.
    expectRow (type ++ `shiftLeft) s!"lean_{word}_shift_right" none
    expectRow (type ++ `shiftRight) s!"lean_{word}_shift_left" none
  -- Not the C function of the 64-bit shift.
  expectRow `USize.shiftLeft "lean_uint64_shift_left" none
  expectRow `USize.shiftRight "lean_uint64_shift_right" none
  expectRow `ISize.shiftLeft "lean_int64_shift_left" none
  expectRow `ISize.shiftRight "lean_int64_shift_right" none

variable (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)

-- `-128 >> (65 % 64)` is `-64`.
example : Computes program runtime
    (SignedHeaderClight.sizeShiftRight .one (.bit0 .one) (.bit1 .one) (.bit0 (.bit0 .one))
      (.bit1 (.bit0 .one)))
    [.long 18446744073709551488, .long 65] (.long 18446744073709551552) :=
  ISize.computes_sizeShiftRight (by decide) (by decide) (by decide) (by decide) (-128) 65

-- `-128 >> 63` is `-1`: the amount `-1` is `63` modulo `64`.
example : Computes program runtime
    (SignedHeaderClight.sizeShiftRight .one (.bit0 .one) (.bit1 .one) (.bit0 (.bit0 .one))
      (.bit1 (.bit0 .one)))
    [.long 18446744073709551488, .long 18446744073709551615] (.long 18446744073709551615) :=
  ISize.computes_sizeShiftRight (by decide) (by decide) (by decide) (by decide) (-128) (-1)

-- `3 << 1` is `6`: the amount `-63` is `1` modulo `64`.
example : Computes program runtime
    (SignedHeaderClight.sizeShiftLeft .one (.bit0 .one) (.bit1 .one) (.bit0 (.bit0 .one)))
    [.long 3, .long 18446744073709551553] (.long 6) :=
  ISize.computes_sizeShiftLeft (by decide) (by decide) 3 (-63)

-- A shift of `size_t` by `65` is the shift by `1`.
example (numBits : System.Platform.numBits = 64) (a b : USize) (amount : b.toUInt64 = 65) :
    Computes program runtime (UIntHeaderClight.sizeShiftLeft .one (.bit0 .one))
      [.long a.toUInt64, .long 65] (.long (a.toUInt64 <<< 1)) := by
  have h := UIntType.computes_sizeShiftLeft (program := program) (runtime := runtime)
    (first := .one) (second := .bit0 .one) numBits (by decide) a b
  simp only [UIntType.value, USize.toUInt64_shiftLeft_of_numBits numBits, amount] at h
  exact h

example (numBits : System.Platform.numBits = 64) (a b : USize) (amount : b.toUInt64 = 65) :
    Computes program runtime (UIntHeaderClight.sizeShiftRight .one (.bit0 .one))
      [.long a.toUInt64, .long 65] (.long (a.toUInt64 >>> 1)) := by
  have h := UIntType.computes_sizeShiftRight (program := program) (runtime := runtime)
    (first := .one) (second := .bit0 .one) numBits (by decide) a b
  simp only [UIntType.value, USize.toUInt64_shiftRight_of_numBits numBits, amount] at h
  exact h

/--
error: ISize.shiftLeft is implemented by the C function lean_isize_shift_left, not
lean_isize_shift_right
-/
#guard_msgs (whitespace := lax) in
@[header_row ISize.shiftLeft "lean_isize_shift_right"]
theorem wrongSymbol (numBits : System.Platform.numBits = 64) {first second size rhs : Clight.Ident}
    (distinct : first ≠ second) (distinctSizeRhs : size ≠ rhs) (a b : _root_.ISize) :
    Computes program runtime (SignedHeaderClight.sizeShiftLeft first second size rhs)
      [.long a.toUSize.toUInt64, .long b.toUSize.toUInt64]
      (.long (ISize.shiftLeft a b).toUSize.toUInt64) :=
  ISize.computes_shiftLeft numBits distinct distinctSizeRhs a b

end LeanCodegenTest.Header.SizeShift
