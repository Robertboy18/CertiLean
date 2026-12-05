/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Header.Table
import LeanCodegen.Tactic.Axioms

/-!
# Tests for the width-generic unsigned header theorems

* Every theorem of `Tactic.Header.UIntType` (`Tactic.Header.Unsigned`) depends on no axiom outside
  `propext`, `Classical.choice` and `Quot.sound`.
* The per-width rows are the generic theorems at their width, with the same statements.
* `@[header_row]` rejects a theorem registered for a C function that is not the one of its Lean
  function (`lean_uint32_shift_right` for `UInt32.shiftLeft`), and a theorem about a function with
  no C function whose statement mentions no constant implemented by the C function; neither is
  registered, and `headerTheorem?` matches neither pair.
* `header_computes` does not prove a row whose Lean function differs from the C body: the body
  `return a1 << a2;` (no reduction of the amount modulo 32) against `UInt32.shiftLeft`, and the
  body `return a1 << (a2 % 32);` of `lean_uint32_shift_left` against the shift by the whole amount
  (`a <<< b.toNat` on the bits).
-/

open Lean
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.Runtime.Header.Inline
open LeanCodegen.EmitC
open LeanCodegen.Tactic.Header

namespace LeanCodegenTest.Header.Unsigned

#assert_axioms prefix LeanCodegen.Tactic.Header.UIntType

variable (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
  {first second : Clight.Ident}

-- The per-width rows are the generic theorems at their width.
example (distinct : first ≠ second) (a b : UInt8) :
    UInt8.computes_add (program := program) (runtime := runtime) distinct a b =
      UIntType.computes_add .uint8 trivial distinct a b := rfl
example (numBits : System.Platform.numBits = 64) (distinct : first ≠ second) (a b : USize) :
    USize.computes_sub (program := program) (runtime := runtime) numBits distinct a b =
      UIntType.computes_sub .usize numBits distinct a b := rfl
example (a : UInt16) :
    UInt16.computes_toUInt64 (program := program) (runtime := runtime) (first := first) a =
      UIntType.computes_conversion .uint16 .uint64 trivial a := rfl

-- The C function of the row must be the one of its Lean function.
/--
error: UInt32.shiftLeft is implemented by the C function lean_uint32_shift_left, not
lean_uint32_shift_right
-/
#guard_msgs (whitespace := lax) in
@[header_row UInt32.shiftLeft "lean_uint32_shift_right"]
theorem wrongSymbol (distinct : first ≠ second) (a b : UInt32) :
    Computes program runtime (UIntHeaderClight.shiftLeft .uint32 first second) [.int a, .int b]
      (.int (UInt32.shiftLeft a b)) :=
  UInt32.computes_shiftLeft distinct a b

/-- `UInt32.add`, without the `@[extern]` attribute. -/
def addWithoutExtern (a b : UInt32) : UInt32 := a + b

/--
error: LeanCodegenTest.Header.Unsigned.addWithoutExtern has no C function, and no constant of the
statement of LeanCodegenTest.Header.Unsigned.noSymbol is implemented by lean_uint32_add
-/
#guard_msgs (whitespace := lax) in
@[header_row addWithoutExtern "lean_uint32_add"]
theorem noSymbol (distinct : first ≠ second) (a b : UInt32) :
    Computes program runtime (UIntHeaderClight.add .uint32 first second) [.int a, .int b]
      (.int (addWithoutExtern a b)) :=
  UInt32.computes_add distinct a b

-- Neither is registered, and neither pair is matched.
run_meta do
  for row in ← headerRows do
    if row.computes == ``wrongSymbol || row.computes == ``noSymbol then
      throwError "{row.computes} is registered"
  if (← headerTheorem? `UInt32.shiftLeft "lean_uint32_shift_right").isSome then
    throwError "UInt32.shiftLeft is matched with lean_uint32_shift_right"
  if (← headerTheorem? ``addWithoutExtern "lean_uint32_add").isSome then
    throwError "addWithoutExtern is matched with lean_uint32_add"

-- A C shift without the reduction of the amount modulo 32 does not compute `UInt32.shiftLeft`:
-- CompCert's `<<` has no value for an amount of 32 or more.
example : True := by
  fail_if_success
    have : ∀ (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
        (first second : Clight.Ident) (_ : first ≠ second) (a b : UInt32),
        Computes program runtime
          (UIntHeaderClight.binaryOperation .uint32 .shiftLeft first second) [.int a, .int b]
          (.int (UInt32.shiftLeft a b)) := by
      intro program runtime first second distinct a b
      header_computes [distinct, Ne.symm distinct]
  trivial

-- The body of `lean_uint32_shift_left` does not compute the shift by the whole amount, which is
-- `0` for an amount of 32 or more.
example : True := by
  fail_if_success
    have : ∀ (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
        (first second : Clight.Ident) (_ : first ≠ second) (a b : UInt32),
        Computes program runtime (UIntHeaderClight.shiftLeft .uint32 first second)
          [.int a, .int b] (.int (UInt32.ofBitVec (a.toBitVec <<< b.toNat))) := by
      intro program runtime first second distinct a b
      header_computes [distinct, Ne.symm distinct]
  trivial

-- The positive control: the same tactic proves the row of `UInt32.shiftLeft`.
example (distinct : first ≠ second) (a b : UInt32) :
    Computes program runtime (UIntHeaderClight.shiftLeft .uint32 first second) [.int a, .int b]
      (.int (UInt32.shiftLeft a b)) := by
  header_computes [distinct, Ne.symm distinct]

end LeanCodegenTest.Header.Unsigned
