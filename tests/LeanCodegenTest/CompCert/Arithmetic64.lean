/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

/-!
# A closed program with the `UInt64` functions of lean.h that have a contract

The `UInt64` counterpart of `LeanCodegenTest.CompCert.Arithmetic`, for the
exporter of `lake exe certify --compcert` (`LeanCodegenCertify.CompCert`). The
generated C of `mix` calls each of `lean_uint64_add`, `lean_uint64_sub`,
`lean_uint64_mul`, `lean_uint64_div`, `lean_uint64_mod`, `lean_uint64_land`,
`lean_uint64_lor`, `lean_uint64_xor`, `lean_uint64_shift_left` and
`lean_uint64_shift_right`, including a division and a remainder by zero and a
shift by more than 63; that of `order` calls `lean_uint64_dec_lt`,
`lean_uint64_dec_le`, `lean_uint64_dec_eq`, `lean_uint64_complement` and
`lean_uint64_neg`; `main` calls `lean_uint64_to_uint32`. The module imports
nothing, so no other module's `main` is in scope.
-/

/-- A combination of the ten `UInt64` binary operations; not inlined, so the
generated C calls it with its arguments unknown. -/
@[noinline] def mix (a b : UInt64) : UInt64 :=
  ((a * b - a / b) ^^^ ((a % b) <<< (b + 60))) |||
    (((a >>> 1) &&& b) + a / (b - 7) + a % (b - 7))

/-- The three `UInt64` comparisons and the two unary operations; not inlined,
so the generated C calls it with its arguments unknown. -/
@[noinline] def order (a b : UInt64) : UInt64 :=
  (if a < b then 1 else 0) + (if a ≤ b then 2 else 0) + (if a == b then 4 else 0) +
    (~~~a &&& 8) + (-b &&& 16)

/-- The exit code of `main`, computed by the kernel. -/
example : ((mix 1000 7 >>> 5) + order 3 200).toUInt32 = 250 := by decide

set_option compiler.extract_closed false in
/--
The process entry point: the exit code is
`((mix 1000 7 >>> 5) + order 3 200).toUInt32 = 250`. Closed-term
extraction is off, so the value is computed when `main` runs, not cached in a
once cell by the module initializer.
-/
def main : IO UInt32 := pure ((mix 1000 7 >>> 5) + order 3 200).toUInt32
