/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

/-!
# A closed program with the `UInt32` functions of lean.h that have a contract

A closed example with a root `main` for the exporter of
`lake exe certify --compcert` (`LeanCodegenCertify.CompCert`), beside
`LeanCodegenTest.CompCert.Twice`. The generated C of `mix` calls each of
`lean_uint32_add`, `lean_uint32_sub`, `lean_uint32_mul`, `lean_uint32_div`,
`lean_uint32_mod`, `lean_uint32_land`, `lean_uint32_lor`, `lean_uint32_xor`,
`lean_uint32_shift_left` and `lean_uint32_shift_right`, including a division
and a remainder by zero and a shift by more than 31; that of `order` calls
`lean_uint32_dec_lt`, `lean_uint32_dec_le`, `lean_uint32_dec_eq`,
`lean_uint32_complement` and `lean_uint32_neg`. The module imports nothing, so
no other module's `main` is in scope.
-/
/-- A combination of the ten `UInt32` binary operations; not inlined, so the
generated C calls it with its arguments unknown. -/
@[noinline] def mix (a b : UInt32) : UInt32 :=
  ((a * b - a / b) ^^^ ((a % b) <<< (b + 28))) |||
    (((a >>> 1) &&& b) + a / (b - 7) + a % (b - 7))

/-- The three `UInt32` comparisons and the two unary operations; not inlined,
so the generated C calls it with its arguments unknown. -/
@[noinline] def order (a b : UInt32) : UInt32 :=
  (if a < b then 1 else 0) + (if a ≤ b then 2 else 0) + (if a == b then 4 else 0) +
    (~~~a &&& 8) + (-b &&& 16)

/-- The exit code of `main`, computed by the kernel. -/
example : (mix 1000 7 >>> 5) + order 3 200 = 250 := by decide

set_option compiler.extract_closed false in
/--
The process entry point: the exit code is
`(mix 1000 7 >>> 5) + order 3 200 = 250`. Closed-term
extraction is off, so the value is computed when `main` runs, not cached in a
once cell by the module initializer (`lean_uint32_once`, which
`LeanRuntimeContracts.v` does not model).
-/
def main : IO UInt32 := pure ((mix 1000 7 >>> 5) + order 3 200)
