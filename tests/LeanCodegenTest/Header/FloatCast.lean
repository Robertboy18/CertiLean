/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Header.FloatCast

/-!
# Tests for the order of unpacked floats and the casts of `double`

Instances of the premises of `Tactic.Header.FloatOrder` at concrete `double`s, all satisfiable:
the canonical form (`Canonical`, `canonical_of_unpack`) of `3.75` and of the bound `256.`, the
integral value of the bound (`bound_scaled`), `lt_iff` at `3.75 < 256.`, `toInt_of_le_false` at
`-1.`, `le_toInt` at `300.` and `floatToIntInRange_eq` at `3.75`; on the signed side
`toInt_le` at `-300.`, `le_toInt_signed` at `300.` and `floatToIntInRange_signed` at `-3.75`;
the premises of the branches of `computes_cast` at a NaN (`a != a` holds, and `0. <= a` fails)
and at `-300.` (`-129. < a` fails); the axioms of the generic theorems and of the rows of
`Float.toUInt8` and `Float.toInt8`; and the rows at concrete identifiers, among them the signed
rows at the NaN, which returns `0`, and at `-300.`, which returns `INT8_MIN`. The rows are proved
for every `Float`; these instances check that their premises hold.
-/

open Float.Model Float.Model.UnpackedFloat
open LeanCodegen.Tactic.Header.FloatOrder
open LeanCodegen.Tactic.Header.FloatCast

/-- The bits of `3.75` unpack to `15 * 2 ^ 49 * 2 ^ -51`. -/
theorem unpack_three : UnpackedFloat.unpack .binary64 (0x400E000000000000 : BitVec 64) =
    .finite .positive (15 * 2 ^ 49) (-51) (by decide) := rfl

/-- `canonical_of_unpack` at the bits of `3.75`. -/
example : Canonical .binary64 (15 * 2 ^ 49) (-51) := canonical_of_unpack unpack_three

/-- The premises `Canonical` and the integral value of `lt_iff` hold of the bound `256.`, and
`3.75 < 256.` holds since its truncation `3` is below `256`. -/
example : (UnpackedFloat.unpack .binary64 (0x400E000000000000 : BitVec 64)).lt
    (.finite .positive (2 ^ 52) (-44) (by decide)) = true :=
  (lt_iff UInt8.bound_canonical UInt8.bound_scaled unpack_three).mpr (by decide)

/-- `toInt_of_le_false` at `-1.`: `0. <= -1.` fails and the clamped truncation is `0`. -/
example : ((UnpackedFloat.unpack .binary64 (0xBFF0000000000000 : BitVec 64)).toInt 0 255).toNat =
    0 :=
  toInt_of_le_false (by decide)

/-- `le_toInt` at `300.`: `0. <= 300.` holds and `300. < 256.` fails, so the truncation is at
least `255`. -/
example : 255 ≤ (UnpackedFloat.unpack .binary64 (0x4072C00000000000 : BitVec 64)).toInt 0 255 :=
  le_toInt (hc := by decide) UInt8.bound_canonical UInt8.bound_scaled (by decide) (by decide)
    (by decide)

/-- `floatToIntInRange_eq` at `3.75`: the range check of `[0, 2 ^ 32 - 1]` returns the truncation
`3`. -/
example : LeanCodegen.CompCert.V318.Concrete.floatToIntInRange 0 (2 ^ 32 - 1)
    (UnpackedFloat.unpack .binary64 (0x400E000000000000 : BitVec 64)) = some 3 := by
  obtain ⟨h, -, -⟩ := floatToIntInRange_eq (spec := .binary64)
    (b := (0x400E000000000000 : BitVec 64)) (U := 255) (L := 0) (H := 2 ^ 32 - 1)
    (hc := by decide) UInt8.bound_canonical UInt8.bound_scaled (by decide) (by decide)
    (by decide) (by decide)
  rw [h]
  decide

/-- `toInt_le` at `-300.`: `-129. < -300.` fails, so the truncation clamped to `[-128, 127]` is at
most `-128`. -/
example : (UnpackedFloat.unpack .binary64 (0xC072C00000000000 : BitVec 64)).toInt (-128) 127 ≤
    -128 :=
  toInt_le (hc := by decide) Int8.low_canonical Int8.low_scaled (by decide) (by decide)
    (by decide)

/-- `le_toInt_signed` at `300.`: `-129. < 300.` holds and `300. < 128.` fails, so the truncation is
at least `127`. -/
example :
    127 ≤ (UnpackedFloat.unpack .binary64 (0x4072C00000000000 : BitVec 64)).toInt (-128) 127 :=
  le_toInt_signed (ml := 129 * 2 ^ 45) (el := -45) (hl := by decide) (hh := by decide) (L := -128)
    Int8.high_canonical Int8.high_scaled (by decide) (by decide) (by decide)

/-- `floatToIntInRange_signed` at `-3.75`: the range check of `[-2 ^ 31, 2 ^ 31 - 1]` returns the
truncation `-3`. -/
example : LeanCodegen.CompCert.V318.Concrete.floatToIntInRange (-(2 ^ 31)) (2 ^ 31 - 1)
    (UnpackedFloat.unpack .binary64 (0xC00E000000000000 : BitVec 64)) = some (-3) := by
  obtain ⟨h, -, -⟩ := floatToIntInRange_signed (spec := .binary64)
    (b := (0xC00E000000000000 : BitVec 64)) (L := -128) (U := 127) (Lr := -(2 ^ 31))
    (Hr := 2 ^ 31 - 1) (hl := by decide)
    (hh := by decide) Int8.low_canonical Int8.low_scaled Int8.high_canonical Int8.high_scaled
    (by decide) (by decide) (by decide) (by decide)
  rw [h]
  decide

open LeanCodegen.CompCert.V318.Concrete in
/-- The premises of the NaN branch of `computes_cast` hold at the NaN of bits `0x7FF8…`: `a != a`
holds and `0. <= a` fails. -/
example : Binary64.notEqual 0x7FF8000000000000 0x7FF8000000000000 = true ∧
    Binary64.lessEqual 0 0x7FF8000000000000 = false := by
  decide

open LeanCodegen.CompCert.V318.Concrete in
/-- The premises of the lower branch of the signed rows hold at `-300.`: `a != a` fails and
`-129. < a` fails. -/
example : Binary64.notEqual 0xC072C00000000000 0xC072C00000000000 = false ∧
    Binary64.less (Binary64.neg 0x4060200000000000) 0xC072C00000000000 = false := by
  decide

/--
info: 'LeanCodegen.Tactic.Header.FloatCast.computes_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms computes_cast

/--
info: 'LeanCodegen.Tactic.Header.FloatOrder.lt_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms lt_iff

/--
info: 'LeanCodegen.Tactic.Header.Float.computes_toUInt8' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LeanCodegen.Tactic.Header.Float.computes_toUInt8

/--
info: 'LeanCodegen.Tactic.Header.FloatOrder.floatToIntInRange_signed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms floatToIntInRange_signed

/--
info: 'LeanCodegen.Tactic.Header.Float.computes_toInt8' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LeanCodegen.Tactic.Header.Float.computes_toInt8

open LeanCodegen LeanCodegen.CompCert.V318 in
/-- The rows of `Float.toUInt16` and `Float.toUInt32` at the identifiers `1` and `2`. -/
example (program : Concrete.CheckedProgram) (runtime : Concrete.Runtime.Interface) (a : Float) :
    Runtime.Header.Inline.Computes program runtime
        (EmitC.FloatCastClight.unsignedCast EmitC.ScalarClight.float64Type
          EmitC.FloatCastClight.Target.uint16 .one (.bit0 .one))
        [.float a.toBits] (.int a.toUInt16.toUInt32) ∧
      Runtime.Header.Inline.Computes program runtime
        (EmitC.FloatCastClight.unsignedCast EmitC.ScalarClight.float64Type
          EmitC.FloatCastClight.Target.uint32 .one (.bit0 .one))
        [.float a.toBits] (.int a.toUInt32) :=
  ⟨Tactic.Header.Float.computes_toUInt16 a, Tactic.Header.Float.computes_toUInt32 a⟩

open LeanCodegen LeanCodegen.CompCert.V318 in
/-- The row of `Float.toInt8` at the identifiers `1`, `2` and `3` on the NaN of bits `0x7FF8…`
returns `0`, and on `-300.` returns `INT8_MIN`, the byte `0x80`. -/
example (program : Concrete.CheckedProgram) (runtime : Concrete.Runtime.Interface) :
    Runtime.Header.Inline.Computes program runtime
        (EmitC.FloatCastClight.signedCast EmitC.FloatCastClight.SignedTarget.int8 .one
          (.bit0 .one) (.bit1 .one))
        [.float 0x7FF8000000000000] (.int 0) ∧
      Runtime.Header.Inline.Computes program runtime
        (EmitC.FloatCastClight.signedCast EmitC.FloatCastClight.SignedTarget.int8 .one
          (.bit0 .one) (.bit1 .one))
        [.float 0xC072C00000000000] (.int 0x80) := by
  have nan := Tactic.Header.Float.computes_toInt8 (program := program) (runtime := runtime)
    (first := .one) (result := .bit0 .one) (temporary := .bit1 .one) (by decide)
    (Float.ofBits 0x7FF8000000000000)
  have low := Tactic.Header.Float.computes_toInt8 (program := program) (runtime := runtime)
    (first := .one) (result := .bit0 .one) (temporary := .bit1 .one) (by decide)
    (Float.ofBits 0xC072C00000000000)
  rw [show (Float.ofBits 0x7FF8000000000000).toBits = 0x7FF8000000000000 by decide +kernel,
    show (Float.ofBits 0x7FF8000000000000).toInt8 = 0 by decide +kernel] at nan
  rw [show (Float.ofBits 0xC072C00000000000).toBits = 0xC072C00000000000 by decide +kernel,
    show (Float.ofBits 0xC072C00000000000).toInt8 = -128 by decide +kernel] at low
  exact ⟨nan, low⟩

open LeanCodegen LeanCodegen.CompCert.V318 in
/-- The rows of `Float.toInt16`, `Float.toInt32` and `Float.toInt64` at the identifiers `1`, `2`
and `3`. -/
example (program : Concrete.CheckedProgram) (runtime : Concrete.Runtime.Interface) (a : Float) :
    Runtime.Header.Inline.Computes program runtime
        (EmitC.FloatCastClight.signedCast EmitC.FloatCastClight.SignedTarget.int16 .one
          (.bit0 .one) (.bit1 .one))
        [.float a.toBits] (.int a.toInt16.toUInt16.toUInt32) ∧
      Runtime.Header.Inline.Computes program runtime
        (EmitC.FloatCastClight.signedCast EmitC.FloatCastClight.SignedTarget.int32 .one
          (.bit0 .one) (.bit1 .one))
        [.float a.toBits] (.int a.toInt32.toUInt32) ∧
      Runtime.Header.Inline.Computes program runtime
        (EmitC.FloatCastClight.signedCast EmitC.FloatCastClight.SignedTarget.int64 .one
          (.bit0 .one) (.bit1 .one))
        [.float a.toBits] (.long a.toInt64.toUInt64) :=
  ⟨Tactic.Header.Float.computes_toInt16 (by decide) a,
    Tactic.Header.Float.computes_toInt32 (by decide) a,
    Tactic.Header.Float.computes_toInt64 (by decide) a⟩
