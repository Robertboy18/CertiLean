/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

/-!
# A closed program with the `UInt8` and `UInt16` functions of lean.h

The `UInt8` and `UInt16` counterpart of `LeanCodegenTest.CompCert.Arithmetic`,
for the exporter of `lake exe certify --compcert`
(`LeanCodegenCertify.CompCert`). For each of the two widths, the generated C
of `mix8` and `mix16` calls the ten binary operations (`lean_uint8_add`,
`lean_uint8_sub`, `lean_uint8_mul`, `lean_uint8_div`, `lean_uint8_mod`,
`lean_uint8_land`, `lean_uint8_lor`, `lean_uint8_xor`,
`lean_uint8_shift_left`, `lean_uint8_shift_right` and those with the prefix
`lean_uint16_`), including a division and a remainder by zero and a shift by
at least the width; that of `order16` calls the comparisons `_dec_lt`,
`_dec_le`, `_dec_eq` and the unary `_complement` and `_neg`, and that of
`order8` all of them but `lean_uint8_dec_eq`;
`main` calls `lean_uint8_to_uint32` and `lean_uint16_to_uint32`. Each of them
has a body in `EmitC.UIntHeaderClight.definitions`, so the lowering defines it
as an internal Clight function of the unit (`ToClight.headerBodies`), and the
exported program calls it as an internal function. The module imports nothing,
so no other module's `main` is in scope.
-/

/-- A combination of the ten `UInt8` binary operations; not inlined, so the
generated C calls it with its arguments unknown. -/
@[noinline] def mix8 (a b : UInt8) : UInt8 :=
  ((a * b - a / b) ^^^ ((a % b) <<< (b + 4))) |||
    (((a >>> 1) &&& b) + a / (b - 7) + a % (b - 7))

/-- Two `UInt8` comparisons and the two unary operations; not inlined, so
the generated C calls it with its arguments unknown. It does not compare with
`==`, so the generated C does not call `lean_uint8_dec_eq`. -/
@[noinline] def order8 (a b : UInt8) : UInt8 :=
  (if a < b then 1 else 0) + (if a ≤ b then 2 else 0) + (if b ≤ a then 4 else 0) +
    (~~~a &&& 8) + (-b &&& 16)

/-- A combination of the ten `UInt16` binary operations; not inlined, so the
generated C calls it with its arguments unknown. -/
@[noinline] def mix16 (a b : UInt16) : UInt16 :=
  ((a * b - a / b) ^^^ ((a % b) <<< (b + 12))) |||
    (((a >>> 1) &&& b) + a / (b - 7) + a % (b - 7))

/-- The three `UInt16` comparisons and the two unary operations; not inlined,
so the generated C calls it with its arguments unknown. -/
@[noinline] def order16 (a b : UInt16) : UInt16 :=
  (if a < b then 1 else 0) + (if a ≤ b then 2 else 0) + (if a == b then 4 else 0) +
    (~~~a &&& 8) + (-b &&& 16)

/-- The exit code of `main`, computed by the kernel. -/
example : ((mix8 100 7 >>> 2) + order8 3 200).toUInt32 +
    ((mix16 1000 7 >>> 8) + order16 3 200).toUInt32 = 144 := by decide

set_option compiler.extract_closed false in
/--
The process entry point: the exit code is
`((mix8 100 7 >>> 2) + order8 3 200).toUInt32 + ((mix16 1000 7 >>> 8) + order16 3 200).toUInt32
= 144`. Closed-term extraction is off, so the value is computed when `main`
runs, not cached in a once cell by the module initializer.
-/
def main : IO UInt32 :=
  pure (((mix8 100 7 >>> 2) + order8 3 200).toUInt32 +
    ((mix16 1000 7 >>> 8) + order16 3 200).toUInt32)
