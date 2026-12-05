/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

/-!
# A closed program with the `USize` functions of lean.h that have a contract

The `USize` counterpart of `LeanCodegenTest.CompCert.Arithmetic64`, for the
exporter of `lake exe certify --compcert` (`LeanCodegenCertify.CompCert`). The
generated C of `mix` calls each of `lean_usize_add`, `lean_usize_sub`,
`lean_usize_mul`, `lean_usize_div`, `lean_usize_mod`, `lean_usize_land`,
`lean_usize_lor`, `lean_usize_xor`, `lean_usize_shift_left` and
`lean_usize_shift_right`, including a division and a remainder by zero and a
shift by more than 63; that of `order` calls `lean_usize_dec_lt`,
`lean_usize_dec_le`, `lean_usize_dec_eq`, `lean_usize_complement` and
`lean_usize_neg`; `main` calls `lean_usize_to_uint32`. The module imports
nothing, so no other module's `main` is in scope.
-/

/-- A combination of the ten `USize` binary operations; not inlined, so the
generated C calls it with its arguments unknown. -/
@[noinline] def mix (a b : USize) : USize :=
  ((a * b - a / b) ^^^ ((a % b) <<< (b + 60))) |||
    (((a >>> 1) &&& b) + a / (b - 7) + a % (b - 7))

/-- The three `USize` comparisons and the two unary operations; not inlined,
so the generated C calls it with its arguments unknown. -/
@[noinline] def order (a b : USize) : USize :=
  (if a < b then 1 else 0) + (if a ≤ b then 2 else 0) + (if a == b then 4 else 0) +
    (~~~a &&& 8) + (-b &&& 16)

/- The kernel cannot reduce the `USize` operations (the width
`System.Platform.numBits` is opaque), so the exit code is checked by the
interpreter on this 64-bit host instead of by `decide`. -/
#guard ((mix 1000 7 >>> 5) + order 3 200).toUInt32 == 250

set_option compiler.extract_closed false in
/--
The process entry point: on a 64-bit platform the exit code is
`((mix 1000 7 >>> 5) + order 3 200).toUInt32 = 250`. Closed-term
extraction is off, so the value is computed when `main` runs, not cached in a
once cell by the module initializer.
-/
def main : IO UInt32 := pure ((mix 1000 7 >>> 5) + order 3 200).toUInt32
