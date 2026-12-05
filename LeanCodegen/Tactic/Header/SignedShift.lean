/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Header.SignedArithmetic

/-!
# The shifts of the signed integer types of `lean.h`

`lean.h` defines `lean_intN_shift_right` and `lean_intN_shift_left` at `N` = 8, 16, 32 and 64 as
`intN_t lhs = (intN_t)a1; intN_t rhs = (((intN_t)a2 % N) + N) % N; return (uintN_t)(lhs >> rhs);`
and `intN_t rhs = (((intN_t)a2 % N) + N) % N; return a1 << (uintN_t)rhs;` on the bits of the
arguments (`SignedHeaderClight.shiftRight` and `SignedHeaderClight.shiftLeft` of
`Runtime.Header.Inline.SignedShift`). For each of the eight, `IntN.computes_shiftRight`
(`computes_shiftLeft`) states that this body, run by the concrete model
`Concrete.clightModel program runtime` on the values of the bits of `a b : IntN`, returns the
bits of `IntN.shiftRight a b` (of `IntN.shiftLeft a b`), for all `a` and `b`, all distinct
parameter identifiers and (for the right shift) distinct temporaries. These are the functions
that `lean.h` gives the `@[extern]` declarations `Int8.shiftRight`, ..., `Int64.shiftLeft` of
`Init.Data.SInt.Basic`, which shift by `b.toBitVec.smod N`.

In CompCert the remainders `%` are `Word32.signedRem` (`Word64.signedRem` at `int64_t`) on the
sign extension of `a2`, so the amount is `((b.toInt tmod N) + N) tmod N` = `b.toInt % N`
(`Shift.srem_add_srem_eq`), the Euclidean remainder that `BitVec.smod` takes at a positive `N`
(`Shift.toNat_smod`); it is below `N` and so below the width of the promoted type, where
CompCert's shift is defined. The right shift is `Word32.signedShiftRight` on the sign extension of
`a1`, whose low `N` bits are the arithmetic shift at `N` bits
(`Shift.setWidth_sshiftRight_signExtend`); the left shift is on the zero extension of `a1`, whose
low `N` bits are the shift at `N` bits.
`header_signed_shift` proves each theorem, and `signed_shift_header_theorems Int8` (and at
`Int16`, `Int32`, `Int64`) generates the two theorems of a type with their attributes
`@[header_row]`, from the shifts of the table of `Tactic.Header.Generate.Signed`
(`signedShiftOperations`). At `Int8`, `Int16` and `Int32` the run of the body is
`Shift.shiftRight_exec` or `Shift.shiftLeft_exec`, proved once for the three widths
(`Shift.shiftRight_steps`, `Shift.shiftLeft_steps`) one statement at a time from the steps of the
concrete model (`Shift.lift_eval`, `Shift.binary_mod_int`, `Shift.signedRem?_ofNat`, ..., and
`Shift.cast_int` and `Shift.widths`, declared in `Tactic.Header.SignedArithmetic`), so that
no step evaluates `2 ^ 32`, which the Rocq import computes in unary. At `Int64` it is
`Shift.shiftRight_long_exec` or `Shift.shiftLeft_long_exec` (`Shift.shiftRight_long_steps`,
`Shift.shiftLeft_long_steps`, from `Shift.amount_eval`, `Shift.binary_mod_long`,
`Checked.cast_steps`, ...), on the word identities and the shifts at `long` that the `ISize` rows
of `Tactic.Header.SizeShift` share (`ISize.amount_toNat`, `ISize.binary_shiftRight_long`,
`ISize.toUInt64_shiftRight`, ..., declared here), so that no step evaluates `2 ^ 64`.

The 8 bodies are entries of the lowering table `UIntHeaderClight.definitions` and the 8 rows are
rows of `Source.Header.rowTable`, generated with the bitwise operations from the one table
`Tactic.Header.Generate.signedShiftRows` (in `signedBitwiseRows`), so `lake exe certify` relates a
call of `lean_int8_shift_right` … `lean_int64_shift_left` to its row.

The shifts of `ISize` and `USize`, whose bodies take `sizeof(ptrdiff_t) * 8` and
`sizeof(size_t) * 8` (`Runtime.Header.Inline.SizeShift`), are rows of `Tactic.Header.SizeShift`
and `Tactic.Header.USize`.
-/

/- `simp` closes `a ≤ a` with `Std.le_refl`, whose `Std.Refl` instance Lean finds through the type's
`Std.LinearOrderPackage` (`Std.instReflLeOfIsPreorder`, at `Int` and the fixed-width integers), and so names
`Std.LawfulOrderOrd`, `Std.LawfulOrderBEq` and four more Std order classes. This module's `simp` calls close it
with the type's own `le_refl` (`Int.le_refl`, `UInt32.le_refl`, ..., also `@[simp]`) instead. -/
attribute [-simp] Std.le_refl

namespace LeanCodegen.Tactic.Header.Shift

/-- `((v tmod N) + N) tmod N` is the Euclidean remainder `v % N`, for `0 < N`: C's
`(v % N + N) % N`. -/
theorem tmod_add_tmod (v : Int) {N : Int} (h : 0 < N) : (v.tmod N + N).tmod N = v % N := by
  have lo := Int.lt_tmod_of_pos v h
  rw [Int.tmod_eq_emod_of_nonneg (by omega), Int.add_emod_right, Int.tmod_eq_emod]
  split
  · simp
  · have : (N.natAbs : Int) = N := Int.natAbs_of_nonneg (by omega)
    rw [this, Int.sub_emod_right, Int.emod_emod]

/-- The signed value of the bit vector of a small natural number `N` (`2 * N < 2 ^ P`) is `N`. -/
theorem toInt_ofNat_small {P N : Nat} (small : 2 * N < 2 ^ P) : (BitVec.ofNat P N).toInt = N := by
  have small' : (2 * N : Int) < 2 ^ P := by exact_mod_cast small
  rw [BitVec.toInt_ofNat']
  apply Int.bmod_eq_of_le_mul_two <;> omega

/-- `(x srem N + N) srem N` is `x.toInt % N` on the signed values, for `0 < N` and `4 * N ≤ 2 ^ P`:
the shift amount of `lean.h` at `P` bits. -/
theorem srem_add_srem {P N : Nat} (x : BitVec P) (pos : 0 < N) (small : 4 * N ≤ 2 ^ P) :
    ((x.srem (BitVec.ofNat P N) + BitVec.ofNat P N).srem (BitVec.ofNat P N)).toInt =
      x.toInt % N := by
  have hN := toInt_ofNat_small (P := P) (N := N) (by omega)
  have small' : (4 * N : Int) ≤ 2 ^ P := by exact_mod_cast small
  have lo := Int.lt_tmod_of_pos x.toInt (b := N) (by omega)
  have hi := Int.tmod_lt_of_pos x.toInt (b := N) (by omega)
  rw [BitVec.toInt_srem, BitVec.toInt_add, BitVec.toInt_srem, hN,
    Int.bmod_eq_of_le_mul_two (by omega) (by omega)]
  exact tmod_add_tmod x.toInt (by omega)

/-- The amount `b.smod N` of the Lean shifts is the natural number `(b.toInt % N).toNat`, for
`0 < N` and `2 * N < 2 ^ w`. -/
theorem toNat_smod {w N : Nat} (b : BitVec w) (pos : 0 < N) (small : 2 * N < 2 ^ w) :
    (b.smod (BitVec.ofNat w N)).toNat = (b.toInt % N).toNat := by
  have hN := toInt_ofNat_small (P := w) (N := N) small
  have := BitVec.toInt_smod (x := b) (y := BitVec.ofNat w N)
  rw [hN, Int.fmod_eq_emod_of_nonneg _ (by omega)] at this
  have nonneg : 0 ≤ (b.smod (BitVec.ofNat w N)).toInt := by
    rw [this]; exact Int.emod_nonneg _ (by omega)
  have msb : (b.smod (BitVec.ofNat w N)).msb = false := by
    rw [BitVec.msb_eq_toInt]; simp; omega
  rw [← this, BitVec.toInt_eq_toNat_of_msb msb]; simp

/-- The arithmetic shift at a wider width `v` of a sign extension, truncated back to `w`, is the
arithmetic shift at `w`. -/
theorem setWidth_sshiftRight_signExtend {w v : Nat} (h : w ≤ v) (x : BitVec w) (k : Nat) :
    ((x.signExtend v).sshiftRight k).setWidth w = x.sshiftRight k := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_setWidth, BitVec.getElem_sshiftRight]
  have hv : i < v := by omega
  simp only [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_signExtend, BitVec.msb_signExtend]
  by_cases a : k + i < w
  · have : k + i < v := by omega
    simp [a, this, hv]
  · by_cases b : k + i < v
    · simp [a, b, hv]
    · have : ¬ v ≤ i := by omega
      have : 0 < v := by omega
      by_cases c : v ≤ w
      · simp [*, show w - v = 0 by omega, BitVec.msb]
      · simp [*]

/-- The shift amount `(x srem N + N) srem N` of `lean.h` is the bit vector of
`(x.toInt % N).toNat`, for `0 < N` and `4 * N ≤ 2 ^ P`. -/
theorem srem_add_srem_eq {P N : Nat} (x : BitVec P) (pos : 0 < N) (small : 4 * N ≤ 2 ^ P) :
    (x.srem (BitVec.ofNat P N) + BitVec.ofNat P N).srem (BitVec.ofNat P N) =
      BitVec.ofNat P (x.toInt % N).toNat := by
  apply BitVec.eq_of_toInt_eq
  have small' : (4 * N : Int) ≤ 2 ^ P := by exact_mod_cast small
  rw [srem_add_srem x pos small, BitVec.toInt_ofNat']
  have lo : 0 ≤ x.toInt % N := Int.emod_nonneg _ (by omega)
  have hi : x.toInt % N < N := Int.emod_lt_of_pos _ (by omega)
  rw [Int.toNat_of_nonneg lo, Int.bmod_eq_of_le_mul_two (by omega) (by omega)]

/-- The sign extension to `P ≥ w` bits of the bit vector of a small `k` (`2 * k < 2 ^ w`) is
`k`. -/
theorem toNat_signExtend_ofNat {w P k : Nat} (h : w ≤ P) (small : 2 * k < 2 ^ w) :
    ((BitVec.ofNat w k).signExtend P).toNat = k := by
  have hk : k < 2 ^ w := by omega
  have hkP : k < 2 ^ P := Nat.lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) h)
  have msb : (BitVec.ofNat w k).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt]; simp [Nat.mod_eq_of_lt hk]; omega
  rw [BitVec.signExtend_eq_setWidth_of_msb_false msb]
  simp [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hkP]

/-- The sign extension to `P ≥ w` bits of the bit vector of the shift amount `(v % m).toNat`
(`0 < m`, `2 * m ≤ 2 ^ w`) is that amount. -/
theorem toNat_signExtend_ofNat_emod {w P : Nat} (v m : Int) (h : w ≤ P) (pos : 0 < m)
    (small : 2 * m ≤ 2 ^ w) :
    ((BitVec.ofNat w (v % m).toNat).signExtend P).toNat = (v % m).toNat := by
  have lo := Int.emod_nonneg v (b := m) (by omega)
  have hi := Int.emod_lt_of_pos v pos
  apply toNat_signExtend_ofNat h
  have : ((v % m).toNat : Int) = v % m := Int.toNat_of_nonneg lo
  have : ((2 ^ w : Nat) : Int) = 2 ^ w := by push_cast; rfl
  omega


/-- `(v % m).toNat` is below `n` when `0 < m ≤ n`. -/
theorem toNat_emod_mod (v m : Int) (n : Nat) (pos : 0 < m) (small : m ≤ n) :
    (v % m).toNat % n = (v % m).toNat := by
  have lo := Int.emod_nonneg v (b := m) (by omega)
  have hi := Int.emod_lt_of_pos v pos
  apply Nat.mod_eq_of_lt
  have : ((v % m).toNat : Int) = v % m := Int.toNat_of_nonneg lo
  omega

/-- `v % m < M` for `0 < m ≤ M`. -/
theorem emod_lt_of_le (v m M : Int) (pos : 0 < m) (h : m ≤ M) : v % m < M := by
  have hi := Int.emod_lt_of_pos v pos
  omega


section Steps

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.Runtime.Header.Inline
open LeanCodegen.EmitC

/-- The signed remainder `x % N` at `w` bits by the bit vector of a constant `N` with `0 < N`,
`2 * N < 2 ^ k` and `k ≤ w` is defined: `N` is not `0`, and its sign bit is clear while that of `-1`
is set, so `FixedWidth.signedRem?` returns `x.srem N`. The bound is on `2 ^ k`, not `2 ^ w`, which
the Rocq import computes in unary. -/
theorem signedRem?_ofNat {w N k : Nat} (x : BitVec w) (pos : 0 < N) (small : 2 * N < 2 ^ k)
    (le : k ≤ w) :
    FixedWidth.signedRem? x (BitVec.ofNat w N) = some (x.srem (BitVec.ofNat w N)) := by
  have lt : 2 * N < 2 ^ w := Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) le)
  have toNat : (BitVec.ofNat w N).toNat = N := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hw : 0 < w := by
    cases w with
    | zero => simp at lt; omega
    | succ => exact Nat.succ_pos _
  have msb : (BitVec.ofNat w N).msb = false :=
    BitVec.msb_eq_false_iff_two_mul_lt.2 (by rw [toNat]; exact lt)
  have minus : (FixedWidth.minusOne w).msb = true := by
    show (BitVec.ofInt w (-1)).msb = true
    rw [BitVec.ofInt_neg, BitVec.ofInt_ofNat, BitVec.neg_one_eq_allOnes]
    exact BitVec.msb_allOnes hw
  have zero : ¬ (BitVec.ofNat w N = FixedWidth.zero w) := by
    show ¬ (BitVec.ofNat w N = BitVec.ofInt w 0)
    rw [BitVec.ofInt_ofNat]
    intro e
    have := congrArg BitVec.toNat e
    rw [toNat, BitVec.toNat_ofNat, Nat.zero_mod] at this
    omega
  have one : ¬ (x = FixedWidth.repr w (FixedWidth.minSigned w) ∧
      BitVec.ofNat w N = FixedWidth.minusOne w) := fun h =>
    Bool.false_ne_true (msb.symm.trans ((congrArg BitVec.msb h.2).trans minus))
  unfold FixedWidth.signedRem?
  rw [ite_eq_right zero, ite_eq_right one]
  rfl

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
  {first second lhs rhs : Clight.Ident}

/-- `x % y` in the concrete model of a word `x` at the signed integer type of size `sz` and an `int`
`y`, both promoted to `int`: the word of `x.srem y`, when `FixedWidth.signedRem?` is defined there
(`signedRem?_ofNat`). -/
theorem binary_mod_int (x y : UInt32) (sz : Clight.IntSize) (a : Clight.Attr)
    (h : FixedWidth.signedRem? x.toBitVec y.toBitVec = some (x.toBitVec.srem y.toBitVec))
    (memory : (clightModel program runtime).Memory) :
    (clightModel program runtime).binary .mod (Value.int x) (.int sz .signed a) (Value.int y)
      UIntHeaderClight.intType memory =
      (some (Value.int (Word32.ofBits (x.toBitVec.srem y.toBitVec))) :
        Option (clightModel program runtime).Value) := by
  cases sz <;> simp only [header_simp, Word32.cast_i32, h, ↓reduceIte, reduceCtorEq, Option.map_some]

/-- `x + y` of two `int`s in the concrete model: the word `Word32.add x y`. -/
theorem binary_add_int (x y : UInt32) (memory : (clightModel program runtime).Memory) :
    (clightModel program runtime).binary .add (Value.int x) UIntHeaderClight.intType (Value.int y)
      UIntHeaderClight.intType memory =
      (some (Value.int (Word32.add x y)) : Option (clightModel program runtime).Value) := by
  simp only [header_simp, Word32.cast_i32, ↓reduceIte, reduceCtorEq]

/-- `x >> y` in the concrete model at the signed integer type of size `sz`, promoted to `int`, by an
amount `y` below `32`: the word of the arithmetic shift of `x.toBitVec` by `y`. -/
theorem binary_shiftRight_int (x y : UInt32) (h : y.toBitVec.toNat < 32) (sz : Clight.IntSize)
    (memory : (clightModel program runtime).Memory) :
    (clightModel program runtime).binary .shiftRight (Value.int x) (.int sz .signed Clight.noAttr)
      (Value.int y) (.int sz .signed Clight.noAttr) memory =
      (some (Value.int (Word32.ofBits (FixedWidth.signedShiftRight x.toBitVec y.toBitVec.toNat))) :
        Option (clightModel program runtime).Value) := by
  cases sz <;> simp only [header_simp, h, ↓reduceIte, Option.map_some]

/-- `x << y` in the concrete model at the integer type of size `sz` and signedness `sg`, promoted
to `int` or `unsigned int`, by an amount `y` below `32`: the word of `x.toBitVec <<< y`. -/
theorem binary_shiftLeft_int (x y : UInt32) (h : y.toBitVec.toNat < 32) (sz : Clight.IntSize)
    (sg : Clight.Signedness) (memory : (clightModel program runtime).Memory) :
    (clightModel program runtime).binary .shiftLeft (Value.int x) (.int sz sg Clight.noAttr)
      (Value.int y) (.int sz sg Clight.noAttr) memory =
      (some (Value.int (Word32.ofBits (x.toBitVec <<< y.toBitVec.toNat))) :
        Option (clightModel program runtime).Value) := by
  cases sz <;> cases sg <;> simp only [header_simp, h, ↓reduceIte, Option.map_some]

/-- `SignedHeaderClight.lift e` at the integer type of size `sz` (`_Bool` excluded) and signedness
`sg` evaluates to `Word32.cast sz sg x`, where `x` is the value of the expression `e` of an integer
type: a cast at `i8` and `i16` (`cast_int`), `e` itself at `i32`. -/
theorem lift_eval {sz sz' : Clight.IntSize}
    {sg sg' : Clight.Signedness} {a' : Clight.Attr} (hsz : sz ≠ .ibool)
    {var : Clight.Ident → Clight.CType → Option (clightModel program runtime).Value}
    {memory : (clightModel program runtime).Memory}
    {temps : ClightSemantics.TempEnvironment (clightModel program runtime)} {e : Clight.Expr}
    {x : UInt32} (h : evalExpr? (clightModel program runtime) var temps memory e = some (Value.int x))
    (ht : e.typeOf = .int sz' sg' a') :
    evalExpr? (clightModel program runtime) var temps memory
      (SignedHeaderClight.lift e (.int sz sg Clight.noAttr)) =
      some (Value.int (Word32.cast sz sg x)) := by
  cases sz
  · exact Checked.cast_some h (ht ▸ cast_int x .i8 sz' sg sg' _ a' nofun memory)
  · exact Checked.cast_some h (ht ▸ cast_int x .i16 sz' sg sg' _ a' nofun memory)
  · rw [Word32.cast_i32]; exact h
  · exact absurd rfl hsz

/-- The run, one statement at a time, of the body `intN_t lhs = (intN_t)a1; intN_t rhs =
(((intN_t)a2 % N) + N) % N; return (uintN_t)(lhs >> rhs);` of `lean_intN_shift_right`
(`SignedHeaderClight.shiftRight`) at `N` = `n` = 8, 16 or 32 (`hw`), for all distinct temporaries,
variables, memories and temporaries, when `first` and `second` read the words `x` and `y` whose low
`n` bits are `A` and `B`: `lhs` is the sign extension of `A` (`lift_eval`), `rhs` the amount
`(B.toInt % n).toNat` (`binary_mod_int`, `binary_add_int`, `srem_add_srem_eq`), and the body
returns every word `r` of the bits of `A.sshiftRight' (B.smod n)`
(`setWidth_sshiftRight_signExtend`, `toNat_smod`). No step evaluates `2 ^ 32`. -/
theorem shiftRight_steps {sz : Clight.IntSize} {n : Nat}
    (hw : (sz = .i8 ∧ n = 8) ∨ (sz = .i16 ∧ n = 16) ∨ (sz = .i32 ∧ n = 32)) {O P : Clight.CType}
    (distinctTemporaries : lhs ≠ rhs)
    (var : Clight.Ident → Clight.CType → Option (clightModel program runtime).Value)
    (memory : (clightModel program runtime).Memory)
    (temps : ClightSemantics.TempEnvironment (clightModel program runtime))
    (x y r : UInt32) (A B : BitVec n)
    (hx' : var first (.int sz .unsigned Clight.noAttr) = some (Value.int x))
    (hy' : var second (.int sz .unsigned Clight.noAttr) = some (Value.int y))
    (hx : x.toBitVec = A.setWidth 32) (hy : y.toBitVec = B.setWidth 32)
    (hr : r.toBitVec = (A.sshiftRight' (B.smod (BitVec.ofNat n n))).setWidth 32) :
    execStmt? (clightModel program runtime) var (.int sz .unsigned Clight.noAttr) memory
      (SignedHeaderClight.shiftRight (.int sz .signed Clight.noAttr)
        ⟨.int sz .unsigned Clight.noAttr, O, P, UInt32.ofNat n⟩ first second lhs rhs).body temps =
      some (.returned (Value.int r)) := by
  obtain ⟨hsz, ge8, le32, castS, castU⟩ := widths hw
  have pos : 0 < n := by omega
  have small : 2 * n < 2 ^ 8 := Nat.lt_of_le_of_lt (by omega : 2 * n ≤ 64) (by decide)
  have four : 4 * n ≤ 2 ^ 32 := Nat.le_trans (by omega : 4 * n ≤ 128)
    (Nat.le_trans (by decide : 128 ≤ 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by decide)))
  have pow : 2 ^ 8 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) ge8
  have hA : (x.toBitVec.setWidth n) = A := by
    rw [hx, BitVec.setWidth_setWidth_of_le _ le32, BitVec.setWidth_eq]
  have hB : (y.toBitVec.setWidth n) = B := by
    rw [hy, BitVec.setWidth_setWidth_of_le _ le32, BitVec.setWidth_eq]
  -- the amount
  let k := (B.toInt % n).toNat
  have hk : k < n := by
    have := Int.emod_lt_of_pos B.toInt (by omega : (0 : Int) < n)
    have := Int.emod_nonneg B.toInt (by omega : (n : Int) ≠ 0)
    omega
  have h1 := Checked.cast_some (memory := memory) (t := .int sz .signed Clight.noAttr)
    ((Checked.var_eval (temps.set lhs (Value.int (Word32.cast sz .signed (Word32.cast sz .signed x))))
      second _).trans hy') (cast_int y sz sz .signed .unsigned Clight.noAttr Clight.noAttr hsz memory)
  have h2 := (Checked.binary_eval (t := UIntHeaderClight.intType) h1
    (Checked.const_eval _ (UInt32.ofNat n) UIntHeaderClight.intType)).trans
    (binary_mod_int _ (UInt32.ofNat n) sz Clight.noAttr (signedRem?_ofNat (k := 8) _ pos small (by decide)) memory)
  have h3 := (Checked.binary_eval (t := UIntHeaderClight.intType) h2
    (Checked.const_eval _ (UInt32.ofNat n) UIntHeaderClight.intType)).trans
    (binary_add_int _ (UInt32.ofNat n) memory)
  have h4 := (Checked.binary_eval (t := UIntHeaderClight.intType) h3
    (Checked.const_eval _ (UInt32.ofNat n) UIntHeaderClight.intType)).trans
    (binary_mod_int _ (UInt32.ofNat n) .i32 Clight.noAttr (signedRem?_ofNat (k := 8) _ pos small (by decide)) memory)
  have h5 := lift_eval (sg := .signed) hsz h4 rfl
  have hL := lift_eval (sg := .signed) hsz (Checked.cast_some (t := .int sz .signed Clight.noAttr)
    ((Checked.var_eval temps first _).trans hx')
    (cast_int x sz sz .signed .unsigned Clight.noAttr Clight.noAttr hsz memory)) rfl
  have hX : (Word32.add (Word32.ofBits ((Word32.cast sz .signed y).toBitVec.srem
      (UInt32.ofNat n).toBitVec)) (UInt32.ofNat n)).toBitVec.srem (UInt32.ofNat n).toBitVec =
      BitVec.ofNat 32 k := by
    show ((Word32.cast sz .signed y).toBitVec.srem (BitVec.ofNat 32 n) + BitVec.ofNat 32 n).srem
      (BitVec.ofNat 32 n) = _
    rw [srem_add_srem_eq _ pos four, castS, hB, BitVec.toInt_signExtend_of_le le32]
  have n2 : 2 * (n : Int) ≤ 2 ^ n := by exact_mod_cast Nat.le_of_lt (Nat.lt_of_lt_of_le small pow)
  have hb5 : (Word32.cast sz .signed (Word32.ofBits ((Word32.add (Word32.ofBits
      ((Word32.cast sz .signed y).toBitVec.srem (UInt32.ofNat n).toBitVec)) (UInt32.ofNat n)).toBitVec.srem
      (UInt32.ofNat n).toBitVec))).toBitVec.toNat = k := by
    rw [castS]
    show ((BitVec.setWidth n (BitVec.srem _ _)).signExtend 32).toNat = k
    rw [hX, BitVec.setWidth_ofNat_of_le le32]
    exact toNat_signExtend_ofNat_emod B.toInt n le32 (by omega) n2
  have rl : ((temps.set lhs (Value.int (Word32.cast sz .signed (Word32.cast sz .signed x)))).set rhs
      (Value.int (Word32.cast sz .signed (Word32.ofBits ((Word32.add (Word32.ofBits
      ((Word32.cast sz .signed y).toBitVec.srem (UInt32.ofNat n).toBitVec)) (UInt32.ofNat n)).toBitVec.srem
      (UInt32.ofNat n).toBitVec)))) : ClightSemantics.TempEnvironment (clightModel program runtime))
      lhs = some (Value.int (Word32.cast sz .signed (Word32.cast sz .signed x))) := by
    show (if lhs = rhs then _ else if lhs = lhs then _ else _) = _
    rw [ite_eq_right distinctTemporaries, ite_eq_left rfl]; rfl
  have hs := (Checked.binary_eval (t := UIntHeaderClight.intType)
    ((Checked.temp_eval (var := var) (memory := memory) _ lhs (.int sz .signed Clight.noAttr)).trans rl)
    ((Checked.temp_eval (var := var) (memory := memory) _ rhs (.int sz .signed Clight.noAttr)).trans
      (Checked.set_self _ _ _))).trans
    (binary_shiftRight_int _ _ (by rw [hb5]; exact Nat.lt_of_lt_of_le hk le32) sz memory)
  have hE := Checked.cast_some (t := .int sz .unsigned Clight.noAttr) hs
    (cast_int _ sz .i32 .unsigned .signed Clight.noAttr Clight.noAttr hsz memory)
  have run := (Checked.sequence_normal (Checked.setTemp_some hL)).trans
    ((Checked.sequence_normal (Checked.setTemp_some h5)).trans
      (Checked.return_some hE (cast_int _ sz sz .unsigned .unsigned Clight.noAttr Clight.noAttr hsz memory)))
  have word : Word32.cast sz .unsigned (Word32.cast sz .unsigned (Word32.ofBits
      (FixedWidth.signedShiftRight (Word32.cast sz .signed (Word32.cast sz .signed x)).toBitVec k))) = r := by
    apply UInt32.toBitVec_inj.1
    rw [hr, Word32.cast_idempotent, castU, Word32.cast_idempotent]
    show BitVec.setWidth 32 (BitVec.setWidth n ((Word32.cast sz .signed x).toBitVec.sshiftRight k)) = _
    rw [castS, hA, setWidth_sshiftRight_signExtend le32, BitVec.sshiftRight_eq',
      toNat_smod B pos (Nat.lt_of_lt_of_le small pow)]
  rw [← word, ← hb5]
  exact run

/-- The run, one statement at a time, of the body `intN_t rhs = (((intN_t)a2 % N) + N) % N; return
a1 << (uintN_t)rhs;` of `lean_intN_shift_left` (`SignedHeaderClight.shiftLeft`) at `N` = `n` = 8,
16 or 32 (`hw`), for all variables, memories and temporaries, when `first` and `second` read the
words `x` and `y` whose low `n` bits are `A` and `B`: `rhs` is the amount `(B.toInt % n).toNat`, as
in `shiftRight_steps`, and the body returns every word `r` of the bits of `A <<< B.smod n`
(`BitVec.setWidth_shiftLeft_of_le`, `toNat_smod`). No step evaluates `2 ^ 32`. -/
theorem shiftLeft_steps {sz : Clight.IntSize} {n : Nat}
    (hw : (sz = .i8 ∧ n = 8) ∨ (sz = .i16 ∧ n = 16) ∨ (sz = .i32 ∧ n = 32)) {sgO : Clight.Signedness}
    {P : Clight.CType}
    (var : Clight.Ident → Clight.CType → Option (clightModel program runtime).Value)
    (memory : (clightModel program runtime).Memory)
    (temps : ClightSemantics.TempEnvironment (clightModel program runtime))
    (x y r : UInt32) (A B : BitVec n)
    (hx' : var first (.int sz .unsigned Clight.noAttr) = some (Value.int x))
    (hy' : var second (.int sz .unsigned Clight.noAttr) = some (Value.int y))
    (hx : x.toBitVec = A.setWidth 32) (hy : y.toBitVec = B.setWidth 32)
    (hr : r.toBitVec = (A <<< (B.smod (BitVec.ofNat n n))).setWidth 32) :
    execStmt? (clightModel program runtime) var (.int sz .unsigned Clight.noAttr) memory
      (SignedHeaderClight.shiftLeft (.int sz .signed Clight.noAttr)
        ⟨.int sz .unsigned Clight.noAttr, .int .i32 sgO Clight.noAttr, P, UInt32.ofNat n⟩
        first second rhs).body temps =
      some (.returned (Value.int r)) := by
  obtain ⟨hsz, ge8, le32, castS, castU⟩ := widths hw
  have pos : 0 < n := by omega
  have small : 2 * n < 2 ^ 8 := Nat.lt_of_le_of_lt (by omega : 2 * n ≤ 64) (by decide)
  have four : 4 * n ≤ 2 ^ 32 := Nat.le_trans (by omega : 4 * n ≤ 128)
    (Nat.le_trans (by decide : 128 ≤ 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by decide)))
  have pow : 2 ^ 8 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) ge8
  have hA : (x.toBitVec.setWidth n) = A := by
    rw [hx, BitVec.setWidth_setWidth_of_le _ le32, BitVec.setWidth_eq]
  have hB : (y.toBitVec.setWidth n) = B := by
    rw [hy, BitVec.setWidth_setWidth_of_le _ le32, BitVec.setWidth_eq]
  let k := (B.toInt % n).toNat
  have hk : k < n := by
    have := Int.emod_lt_of_pos B.toInt (by omega : (0 : Int) < n)
    have := Int.emod_nonneg B.toInt (by omega : (n : Int) ≠ 0)
    omega
  have h1 := Checked.cast_some (memory := memory) (t := .int sz .signed Clight.noAttr)
    ((Checked.var_eval temps second _).trans hy')
    (cast_int y sz sz .signed .unsigned Clight.noAttr Clight.noAttr hsz memory)
  have h2 := (Checked.binary_eval (t := UIntHeaderClight.intType) h1
    (Checked.const_eval _ (UInt32.ofNat n) UIntHeaderClight.intType)).trans
    (binary_mod_int _ (UInt32.ofNat n) sz Clight.noAttr (signedRem?_ofNat (k := 8) _ pos small (by decide)) memory)
  have h3 := (Checked.binary_eval (t := UIntHeaderClight.intType) h2
    (Checked.const_eval _ (UInt32.ofNat n) UIntHeaderClight.intType)).trans
    (binary_add_int _ (UInt32.ofNat n) memory)
  have h4 := (Checked.binary_eval (t := UIntHeaderClight.intType) h3
    (Checked.const_eval _ (UInt32.ofNat n) UIntHeaderClight.intType)).trans
    (binary_mod_int _ (UInt32.ofNat n) .i32 Clight.noAttr (signedRem?_ofNat (k := 8) _ pos small (by decide)) memory)
  have h5 := lift_eval (sg := .signed) hsz h4 rfl
  have hX : (Word32.add (Word32.ofBits ((Word32.cast sz .signed y).toBitVec.srem
      (UInt32.ofNat n).toBitVec)) (UInt32.ofNat n)).toBitVec.srem (UInt32.ofNat n).toBitVec =
      BitVec.ofNat 32 k := by
    show ((Word32.cast sz .signed y).toBitVec.srem (BitVec.ofNat 32 n) + BitVec.ofNat 32 n).srem
      (BitVec.ofNat 32 n) = _
    rw [srem_add_srem_eq _ pos four, castS, hB, BitVec.toInt_signExtend_of_le le32]
  have k8 : k < 2 ^ 8 := Nat.lt_of_lt_of_le hk (Nat.le_trans le32 (by decide))
  have n2 : 2 * (n : Int) ≤ 2 ^ n := by exact_mod_cast Nat.le_of_lt (Nat.lt_of_lt_of_le small pow)
  have hb5 : (Word32.cast sz .signed (Word32.ofBits ((Word32.add (Word32.ofBits
      ((Word32.cast sz .signed y).toBitVec.srem (UInt32.ofNat n).toBitVec)) (UInt32.ofNat n)).toBitVec.srem
      (UInt32.ofNat n).toBitVec))).toBitVec.toNat = k := by
    rw [castS]
    show ((BitVec.setWidth n (BitVec.srem _ _)).signExtend 32).toNat = k
    rw [hX, BitVec.setWidth_ofNat_of_le le32]
    exact toNat_signExtend_ofNat_emod B.toInt n le32 (by omega) n2
  have hc5 : (Word32.cast sz .unsigned (Word32.cast sz .signed (Word32.ofBits ((Word32.add (Word32.ofBits
      ((Word32.cast sz .signed y).toBitVec.srem (UInt32.ofNat n).toBitVec)) (UInt32.ofNat n)).toBitVec.srem
      (UInt32.ofNat n).toBitVec)))).toBitVec.toNat = k := by
    rw [castU, BitVec.toNat_setWidth, BitVec.toNat_setWidth, hb5,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le k8 pow),
      UIntType.mod_two_pow_of_lt k8 (by decide)]
  have run := (Checked.sequence_normal (Checked.setTemp_some h5)).trans
    (Checked.return_some ((Checked.binary_eval (t := .int .i32 sgO Clight.noAttr)
      ((Checked.var_eval _ first _).trans hx')
      (Checked.cast_some (t := .int sz .unsigned Clight.noAttr)
        ((Checked.temp_eval (var := var) (memory := memory) _ rhs (.int sz .signed Clight.noAttr)).trans
          (Checked.set_self _ _ _))
        (cast_int _ sz sz .unsigned .signed Clight.noAttr Clight.noAttr hsz memory))).trans
      (binary_shiftLeft_int _ _ (by rw [hc5]; exact Nat.lt_of_lt_of_le hk le32) sz .unsigned memory))
    (cast_int _ sz .i32 .unsigned sgO Clight.noAttr Clight.noAttr hsz memory))
  have word : Word32.cast sz .unsigned (Word32.ofBits (x.toBitVec <<< k)) = r := by
    apply UInt32.toBitVec_inj.1
    rw [hr, castU]
    show BitVec.setWidth 32 (BitVec.setWidth n (x.toBitVec <<< k)) = _
    rw [BitVec.setWidth_shiftLeft_of_le le32, hA, BitVec.shiftLeft_eq',
      toNat_smod B pos (Nat.lt_of_lt_of_le small pow)]
  rw [← word, ← hc5]
  exact run

/-- `shiftRight_steps` on the parameters: the body of `lean_intN_shift_right` at `N` = 8, 16 or 32,
run on the values `[x, y]` of its distinct parameters (`UIntType.parameterValue?_first`,
`UIntType.parameterValue?_second`), returns `r`. This is the last premise of
`computes_of_execStmt?` in `header_signed_shift` at `Int8`, `Int16` and `Int32`. -/
theorem shiftRight_exec {sz : Clight.IntSize} {n : Nat}
    (hw : (sz = .i8 ∧ n = 8) ∨ (sz = .i16 ∧ n = 16) ∨ (sz = .i32 ∧ n = 32)) {O P : Clight.CType}
    (distinct : first ≠ second) (distinctTemporaries : lhs ≠ rhs) (x y r : UInt32) (A B : BitVec n)
    (hx : x.toBitVec = A.setWidth 32) (hy : y.toBitVec = B.setWidth 32)
    (hr : r.toBitVec = (A.sshiftRight' (B.smod (BitVec.ofNat n n))).setWidth 32) :
    ∀ memory temps, execStmt? (clightModel program runtime)
      (parameterValue? (SignedHeaderClight.shiftRight (.int sz .signed Clight.noAttr)
        ⟨.int sz .unsigned Clight.noAttr, O, P, UInt32.ofNat n⟩ first second lhs rhs).parameters
        [Value.int x, Value.int y])
      (SignedHeaderClight.shiftRight (.int sz .signed Clight.noAttr)
        ⟨.int sz .unsigned Clight.noAttr, O, P, UInt32.ofNat n⟩ first second lhs rhs).returnType memory
      (SignedHeaderClight.shiftRight (.int sz .signed Clight.noAttr)
        ⟨.int sz .unsigned Clight.noAttr, O, P, UInt32.ofNat n⟩ first second lhs rhs).body temps =
      some (.returned (Value.int r)) := fun memory temps =>
  shiftRight_steps hw distinctTemporaries _ memory temps x y r A B
    (UIntType.parameterValue?_first _ (by cases sz <;> rfl) _ _)
    (UIntType.parameterValue?_second distinct _ (by cases sz <;> rfl) _ _) hx hy hr

/-- `shiftLeft_steps` on the parameters: the body of `lean_intN_shift_left` at `N` = 8, 16 or 32,
run on the values `[x, y]` of its distinct parameters, returns `r`, as `shiftRight_exec`. -/
theorem shiftLeft_exec {sz : Clight.IntSize} {n : Nat}
    (hw : (sz = .i8 ∧ n = 8) ∨ (sz = .i16 ∧ n = 16) ∨ (sz = .i32 ∧ n = 32)) {sgO : Clight.Signedness}
    {P : Clight.CType} (distinct : first ≠ second) (x y r : UInt32) (A B : BitVec n)
    (hx : x.toBitVec = A.setWidth 32) (hy : y.toBitVec = B.setWidth 32)
    (hr : r.toBitVec = (A <<< (B.smod (BitVec.ofNat n n))).setWidth 32) :
    ∀ memory temps, execStmt? (clightModel program runtime)
      (parameterValue? (SignedHeaderClight.shiftLeft (.int sz .signed Clight.noAttr)
        ⟨.int sz .unsigned Clight.noAttr, .int .i32 sgO Clight.noAttr, P, UInt32.ofNat n⟩ first second
          rhs).parameters [Value.int x, Value.int y])
      (SignedHeaderClight.shiftLeft (.int sz .signed Clight.noAttr)
        ⟨.int sz .unsigned Clight.noAttr, .int .i32 sgO Clight.noAttr, P, UInt32.ofNat n⟩ first second
          rhs).returnType memory
      (SignedHeaderClight.shiftLeft (.int sz .signed Clight.noAttr)
        ⟨.int sz .unsigned Clight.noAttr, .int .i32 sgO Clight.noAttr, P, UInt32.ofNat n⟩ first second
          rhs).body temps =
      some (.returned (Value.int r)) := fun memory temps =>
  shiftLeft_steps hw _ memory temps x y r A B
    (UIntType.parameterValue?_first _ (by cases sz <;> rfl) _ _)
    (UIntType.parameterValue?_second distinct _ (by cases sz <;> rfl) _ _) hx hy hr

end Steps

end LeanCodegen.Tactic.Header.Shift

namespace LeanCodegen.Tactic.Header.ISize

/-! The word identities and the shifts of the concrete model at `long` that the `Int64` rows of this
module and the `ISize` rows of `Tactic.Header.SizeShift` share: `lean_int64_shift_right` and
`lean_isize_shift_right` (and the left shifts) take the same amount `((b % 64) + 64) % 64` of a
`long` and shift a `long` or an `unsigned long` by it. -/

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.Runtime.Header.Inline
open LeanCodegen.EmitC

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}

/-- The signed remainder `x % 64` of the `long` words is defined: `64` is not `0`, and it is not
`-1` (its sign bit is clear, that of `-1` is set), so `FixedWidth.signedRem?` returns
`x.srem 64`, without evaluating `2 ^ 64`, which the Rocq import computes in unary. -/
theorem signedRem?_sizeBits (x : UInt64) :
    FixedWidth.signedRem? x.toBitVec (64 : UInt64).toBitVec =
      some (x.toBitVec.srem (64 : UInt64).toBitVec) := by
  have msb : (64 : UInt64).toBitVec.msb = false := BitVec.msb_eq_false_iff_two_mul_lt.2 (by
    rw [UIntType.toNat_toBitVec_bits.2.2.2]
    exact Nat.lt_of_lt_of_le (by decide : 2 * 64 < 2 ^ 8)
      (Nat.pow_le_pow_right (by decide) (by decide)))
  have minus : (FixedWidth.minusOne 64).msb = true := by
    show (BitVec.ofInt 64 (-1)).msb = true
    rw [BitVec.ofInt_neg, BitVec.ofInt_ofNat, BitVec.neg_one_eq_allOnes]
    exact BitVec.msb_allOnes (by decide)
  have zero : ¬ ((64 : UInt64).toBitVec = FixedWidth.zero 64) :=
    of_eq_false UIntType.toBitVec_bits_eq_zero.2
  have one : ¬ (x.toBitVec = FixedWidth.repr 64 (FixedWidth.minSigned 64) ∧
      (64 : UInt64).toBitVec = FixedWidth.minusOne 64) := fun h =>
    Bool.false_ne_true (msb.symm.trans ((congrArg BitVec.msb h.2).trans minus))
  unfold FixedWidth.signedRem?
  simp only [zero, one, ↓reduceIte]
  rfl

/-- The shift amount `((b % 64) + 64) % 64` of the `long` word `b` (`Shift.amount_eval` and
`ISize.amount_exec`), as a number: `(b.toInt % 64).toNat`, below `64` (`Shift.srem_add_srem_eq`,
`Shift.toNat_emod_mod`), without evaluating `2 ^ 64`. -/
theorem amount_toNat (b : UInt64) :
    (Word64.ofBits ((Word64.add (Word64.ofBits (b.toBitVec.srem (64 : UInt64).toBitVec))
      64).toBitVec.srem (64 : UInt64).toBitVec)).toBitVec.toNat = (b.toBitVec.toInt % 64).toNat ∧
    (b.toBitVec.toInt % 64).toNat < 64 := by
  have lt : (b.toBitVec.toInt % 64).toNat < 64 := by
    have := Shift.emod_lt_of_le b.toBitVec.toInt 64 64 (by decide) (Int.le_refl 64)
    have := Int.emod_nonneg b.toBitVec.toInt (by decide : (64 : Int) ≠ 0)
    omega
  refine ⟨?_, lt⟩
  show ((b.toBitVec.srem (BitVec.ofNat 64 64) + BitVec.ofNat 64 64).srem
    (BitVec.ofNat 64 64)).toNat = _
  rewrite [Shift.srem_add_srem_eq b.toBitVec (by decide) (Nat.le_trans
    (by decide : 4 * 64 ≤ 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by decide))),
    BitVec.toNat_ofNat]
  exact Shift.toNat_emod_mod _ 64 (2 ^ 64) (by decide) (Int.ofNat_le.2 (Nat.le_trans
    (by decide : 64 ≤ 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by decide))))

/-- The shift `x << y` of an `unsigned long` in the concrete model, by an amount `y` below `64`:
the word of `x.toBitVec <<< y.toBitVec.toNat`. -/
theorem binary_shiftLeft_long (x y : UInt64) (h : y.toBitVec.toNat < 64)
    (memory : (clightModel program runtime).Memory) :
    (clightModel program runtime).binary .shiftLeft (Value.long x) ScalarClight.uint64Type
      (Value.long y) ScalarClight.uint64Type memory =
      (some (Value.long (Word64.ofBits (x.toBitVec <<< y.toBitVec.toNat))) :
        Option (clightModel program runtime).Value) := by
  simp only [header_simp, h, ↓reduceIte, Option.map_some]

/-- The shift `x >> y` of a `long` in the concrete model, by an amount `y` below `64`: the word of
the arithmetic shift of `x.toBitVec` by `y.toBitVec.toNat`. -/
theorem binary_shiftRight_long (x y : UInt64) (h : y.toBitVec.toNat < 64)
    (memory : (clightModel program runtime).Memory) :
    (clightModel program runtime).binary .shiftRight (Value.long x) (.long .signed Clight.noAttr)
      (Value.long y) (.long .signed Clight.noAttr) memory =
      (some (Value.long (Word64.ofBits (FixedWidth.signedShiftRight x.toBitVec y.toBitVec.toNat))) :
        Option (clightModel program runtime).Value) := by
  simp only [header_simp, h, ↓reduceIte, Option.map_some]

/-- The word of `Int64.shiftLeft a b` is the word of the shift of the bits of `a` by
`(b.toInt % 64).toNat` (`Shift.toNat_smod`). -/
theorem toUInt64_shiftLeft (a b : Int64) :
    (Int64.shiftLeft a b).toUInt64 =
      Word64.ofBits (a.toUInt64.toBitVec <<< (b.toUInt64.toBitVec.toInt % 64).toNat) := by
  apply UInt64.toBitVec_inj.1
  show a.toBitVec <<< (b.toBitVec.smod (BitVec.ofNat 64 64)) =
    a.toBitVec <<< (b.toBitVec.toInt % 64).toNat
  rewrite [BitVec.shiftLeft_eq', Shift.toNat_smod b.toBitVec (N := 64) (by decide)
    (Nat.lt_of_lt_of_le (by decide : 2 * 64 < 2 ^ 8)
      (Nat.pow_le_pow_right (by decide) (by decide)))]
  rfl

/-- The word of `Int64.shiftRight a b` is the word of the arithmetic shift of the bits of `a` by
`(b.toInt % 64).toNat` (`Shift.toNat_smod`). -/
theorem toUInt64_shiftRight (a b : Int64) :
    (Int64.shiftRight a b).toUInt64 = Word64.ofBits
      (FixedWidth.signedShiftRight a.toUInt64.toBitVec (b.toUInt64.toBitVec.toInt % 64).toNat) := by
  apply UInt64.toBitVec_inj.1
  show BitVec.sshiftRight' a.toBitVec (b.toBitVec.smod (BitVec.ofNat 64 64)) =
    FixedWidth.signedShiftRight a.toBitVec (b.toBitVec.toInt % 64).toNat
  rewrite [BitVec.sshiftRight_eq', Shift.toNat_smod b.toBitVec (N := 64) (by decide)
    (Nat.lt_of_lt_of_le (by decide : 2 * 64 < 2 ^ 8)
      (Nat.pow_le_pow_right (by decide) (by decide)))]
  rfl

end LeanCodegen.Tactic.Header.ISize

namespace LeanCodegen.Tactic.Header.Shift

section Long

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.Runtime.Header.Inline
open LeanCodegen.EmitC

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
  {first second lhs rhs : Clight.Ident}

/-- `x % y` in the concrete model of a `long` `x` and an `int` `y`, both promoted to `long`: the
word of `x.srem y'`, where `y'` is the sign extension of `y`, when `FixedWidth.signedRem?` is defined
there (`ISize.signedRem?_sizeBits` at `y' = 64`). -/
theorem binary_mod_long (x y' : UInt64) (y : UInt32) (a : Clight.Attr)
    (hy : Word32.toLong .signed y = y')
    (h : FixedWidth.signedRem? x.toBitVec y'.toBitVec = some (x.toBitVec.srem y'.toBitVec))
    (memory : (clightModel program runtime).Memory) :
    (clightModel program runtime).binary .mod (Value.long x) (.long .signed a) (Value.int y)
      UIntHeaderClight.intType memory =
      (some (Value.long (Word64.ofBits (x.toBitVec.srem y'.toBitVec))) :
        Option (clightModel program runtime).Value) := by
  subst hy
  simp only [header_simp, h, Option.map_some]

/-- `x + y` in the concrete model of a `long` `x` and an `int` `y`, both promoted to `long`: the
word `Word64.add x y'`, where `y'` is the sign extension of `y`. -/
theorem binary_add_long (x y' : UInt64) (y : UInt32) (a : Clight.Attr)
    (hy : Word32.toLong .signed y = y') (memory : (clightModel program runtime).Memory) :
    (clightModel program runtime).binary .add (Value.long x) (.long .signed a) (Value.int y)
      UIntHeaderClight.intType memory =
      (some (Value.long (Word64.add x y')) : Option (clightModel program runtime).Value) := by
  subst hy
  simp only [header_simp]

/-- The sign extension of the `int` constant `N = 64` of the `int64_t` bodies is the `long` `64`
(`Word32.toLong_signed_ofNat`, with `64 < 2 ^ 31` from `2 ^ 8`). -/
theorem toLong_bits : Word32.toLong .signed UIntHeaderClight.Width.uint64.bits = 64 :=
  Word32.toLong_signed_ofNat (Nat.lt_of_lt_of_le (by decide : 64 < 2 ^ 8)
    (Nat.pow_le_pow_right (by decide) (by decide)))

/-- The shift amount `(((int64_t)a2 % 64) + 64) % 64` of `lean_int64_shift_right` and
`lean_int64_shift_left` (`SignedHeaderClight.shiftAmount` at `long` and `Width.uint64`), when the
variable `second` reads the `uint64_t` word `b`: the cast keeps the word (`Checked.cast_steps`),
the remainders are `srem 64` (`binary_mod_long`, `ISize.signedRem?_sizeBits`) and the sum is
`Word64.add` (`binary_add_long`), the amount of `ISize.amount_toNat`. -/
theorem amount_eval
    {var : Clight.Ident → Clight.CType → Option (clightModel program runtime).Value}
    {memory : (clightModel program runtime).Memory}
    (temps : ClightSemantics.TempEnvironment (clightModel program runtime)) (b : UInt64)
    (hb : var second ScalarClight.uint64Type = some (Value.long b)) :
    evalExpr? (clightModel program runtime) var temps memory
      (SignedHeaderClight.shiftAmount (.long .signed Clight.noAttr) UIntHeaderClight.Width.uint64
        second) =
      some (Value.long (Word64.ofBits ((Word64.add (Word64.ofBits (b.toBitVec.srem
        (64 : UInt64).toBitVec)) 64).toBitVec.srem (64 : UInt64).toBitVec))) := by
  have h1 := Checked.cast_some (memory := memory) (t := .long .signed Clight.noAttr)
    ((Checked.var_eval temps second ScalarClight.uint64Type).trans hb)
    (Checked.cast_steps b memory).2.2
  have h2 := (Checked.binary_eval (t := .long .signed Clight.noAttr) h1
    (Checked.const_eval _ UIntHeaderClight.Width.uint64.bits UIntHeaderClight.intType)).trans
    (binary_mod_long b 64 _ Clight.noAttr toLong_bits (ISize.signedRem?_sizeBits b) memory)
  have h3 := (Checked.binary_eval (t := .long .signed Clight.noAttr) h2
    (Checked.const_eval _ UIntHeaderClight.Width.uint64.bits UIntHeaderClight.intType)).trans
    (binary_add_long _ 64 _ Clight.noAttr toLong_bits memory)
  exact (Checked.binary_eval (t := .long .signed Clight.noAttr) h3
    (Checked.const_eval _ UIntHeaderClight.Width.uint64.bits UIntHeaderClight.intType)).trans
    (binary_mod_long _ 64 _ Clight.noAttr toLong_bits (ISize.signedRem?_sizeBits _) memory)

/-- The run, one statement at a time, of the body `int64_t lhs = (int64_t)a1; int64_t rhs =
(((int64_t)a2 % 64) + 64) % 64; return (uint64_t)(lhs >> rhs);` of `lean_int64_shift_right`
(`SignedHeaderClight.shiftRight` at `long` and `Width.uint64`), for all distinct temporaries,
variables, memories and temporaries, when `first` and `second` read the words `x` and `y`: `lhs` is
`x` (`Checked.cast_steps`), `rhs` the amount (`amount_eval`, `ISize.amount_toNat`), and the body
returns the word of the arithmetic shift of `x` by `(y.toInt % 64).toNat`
(`ISize.binary_shiftRight_long`). No step evaluates `2 ^ 64`. -/
theorem shiftRight_long_steps (distinctTemporaries : lhs ≠ rhs)
    (var : Clight.Ident → Clight.CType → Option (clightModel program runtime).Value)
    (memory : (clightModel program runtime).Memory)
    (temps : ClightSemantics.TempEnvironment (clightModel program runtime)) (x y : UInt64)
    (hx : var first ScalarClight.uint64Type = some (Value.long x))
    (hy : var second ScalarClight.uint64Type = some (Value.long y)) :
    execStmt? (clightModel program runtime) var ScalarClight.uint64Type memory
      (SignedHeaderClight.shiftRight (.long .signed Clight.noAttr) UIntHeaderClight.Width.uint64
        first second lhs rhs).body temps =
      some (.returned (Value.long (Word64.ofBits
        (FixedWidth.signedShiftRight x.toBitVec (y.toBitVec.toInt % 64).toNat)))) := by
  have hL := Checked.cast_some (memory := memory) (t := .long .signed Clight.noAttr)
    ((Checked.var_eval temps first ScalarClight.uint64Type).trans hx)
    (Checked.cast_steps x memory).2.2
  have h5 := amount_eval (temps.set lhs (Value.long x)) y hy (memory := memory)
  have rl : ((temps.set lhs (Value.long x)).set rhs (Value.long (Word64.ofBits ((Word64.add
      (Word64.ofBits (y.toBitVec.srem (64 : UInt64).toBitVec)) 64).toBitVec.srem
      (64 : UInt64).toBitVec))) : ClightSemantics.TempEnvironment (clightModel program runtime))
      lhs = some (Value.long x) := by
    show (if lhs = rhs then _ else if lhs = lhs then _ else _) = _
    rw [ite_eq_right distinctTemporaries, ite_eq_left rfl]; rfl
  have hs := (Checked.binary_eval (t := .long .signed Clight.noAttr)
    ((Checked.temp_eval (var := var) (memory := memory) _ lhs (.long .signed Clight.noAttr)).trans rl)
    ((Checked.temp_eval (var := var) (memory := memory) _ rhs (.long .signed Clight.noAttr)).trans
      (Checked.set_self _ _ _))).trans
    (ISize.binary_shiftRight_long _ _ (by rw [(ISize.amount_toNat y).1]; exact (ISize.amount_toNat y).2)
      memory)
  have hE := Checked.cast_some (t := ScalarClight.uint64Type) hs (Checked.cast_steps _ memory).1
  have run := (Checked.sequence_normal (Checked.setTemp_some hL)).trans
    ((Checked.sequence_normal (Checked.setTemp_some h5)).trans
      (Checked.return_some hE (Checked.cast_steps _ memory).2.1))
  rw [← (ISize.amount_toNat y).1]
  exact run

/-- The run, one statement at a time, of the body `int64_t rhs = (((int64_t)a2 % 64) + 64) % 64;
return a1 << (uint64_t)rhs;` of `lean_int64_shift_left` (`SignedHeaderClight.shiftLeft` at `long`
and `Width.uint64`), for all variables, memories and temporaries, when `first` and `second` read the
words `x` and `y`: `rhs` is the amount, as in `shiftRight_long_steps`, and the body returns the
word of the shift of `x` by `(y.toInt % 64).toNat` (`ISize.binary_shiftLeft_long`). No step
evaluates `2 ^ 64`. -/
theorem shiftLeft_long_steps
    (var : Clight.Ident → Clight.CType → Option (clightModel program runtime).Value)
    (memory : (clightModel program runtime).Memory)
    (temps : ClightSemantics.TempEnvironment (clightModel program runtime)) (x y : UInt64)
    (hx : var first ScalarClight.uint64Type = some (Value.long x))
    (hy : var second ScalarClight.uint64Type = some (Value.long y)) :
    execStmt? (clightModel program runtime) var ScalarClight.uint64Type memory
      (SignedHeaderClight.shiftLeft (.long .signed Clight.noAttr) UIntHeaderClight.Width.uint64
        first second rhs).body temps =
      some (.returned (Value.long (Word64.ofBits (x.toBitVec <<< (y.toBitVec.toInt % 64).toNat)))) := by
  have h5 := amount_eval temps y hy (memory := memory)
  have run := (Checked.sequence_normal (Checked.setTemp_some h5)).trans
    (Checked.return_some ((Checked.binary_eval (t := ScalarClight.uint64Type)
      ((Checked.var_eval _ first _).trans hx)
      (Checked.cast_some (t := ScalarClight.uint64Type)
        ((Checked.temp_eval (var := var) (memory := memory) _ rhs (.long .signed Clight.noAttr)).trans
          (Checked.set_self _ _ _))
        (Checked.cast_steps _ memory).1)).trans
      (ISize.binary_shiftLeft_long _ _ (by rw [(ISize.amount_toNat y).1]; exact (ISize.amount_toNat y).2)
        memory))
    (Checked.cast_steps _ memory).2.1)
  rw [← (ISize.amount_toNat y).1]
  exact run

/-- `shiftRight_long_steps` on the parameters: the body of `lean_int64_shift_right`, run on the
values `[x, y]` of its distinct parameters (`UIntType.parameterValue?_first`,
`UIntType.parameterValue?_second`), returns every word `r` of the arithmetic shift. This is the
last premise of `computes_of_execStmt?` in `header_signed_shift` at `Int64`, with `r` the word of
`Int64.shiftRight a b` (`ISize.toUInt64_shiftRight`). -/
theorem shiftRight_long_exec (distinct : first ≠ second) (distinctTemporaries : lhs ≠ rhs)
    (x y r : UInt64)
    (hr : r = Word64.ofBits (FixedWidth.signedShiftRight x.toBitVec (y.toBitVec.toInt % 64).toNat)) :
    ∀ memory temps, execStmt? (clightModel program runtime)
      (parameterValue? (SignedHeaderClight.shiftRight (.long .signed Clight.noAttr)
        UIntHeaderClight.Width.uint64 first second lhs rhs).parameters [Value.long x, Value.long y])
      (SignedHeaderClight.shiftRight (.long .signed Clight.noAttr)
        UIntHeaderClight.Width.uint64 first second lhs rhs).returnType memory
      (SignedHeaderClight.shiftRight (.long .signed Clight.noAttr)
        UIntHeaderClight.Width.uint64 first second lhs rhs).body temps =
      some (.returned (Value.long r)) := fun memory temps => hr ▸
  shiftRight_long_steps distinctTemporaries _ memory temps x y
    (UIntType.parameterValue?_first _ rfl _ _) (UIntType.parameterValue?_second distinct _ rfl _ _)

/-- `shiftLeft_long_steps` on the parameters: the body of `lean_int64_shift_left`, run on the
values `[x, y]` of its distinct parameters, returns every word `r` of the shift, as
`shiftRight_long_exec` (`ISize.toUInt64_shiftLeft` at `Int64`). -/
theorem shiftLeft_long_exec (distinct : first ≠ second) (x y r : UInt64)
    (hr : r = Word64.ofBits (x.toBitVec <<< (y.toBitVec.toInt % 64).toNat)) :
    ∀ memory temps, execStmt? (clightModel program runtime)
      (parameterValue? (SignedHeaderClight.shiftLeft (.long .signed Clight.noAttr)
        UIntHeaderClight.Width.uint64 first second rhs).parameters [Value.long x, Value.long y])
      (SignedHeaderClight.shiftLeft (.long .signed Clight.noAttr)
        UIntHeaderClight.Width.uint64 first second rhs).returnType memory
      (SignedHeaderClight.shiftLeft (.long .signed Clight.noAttr)
        UIntHeaderClight.Width.uint64 first second rhs).body temps =
      some (.returned (Value.long r)) := fun memory temps => hr ▸
  shiftLeft_long_steps _ memory temps x y
    (UIntType.parameterValue?_first _ rfl _ _) (UIntType.parameterValue?_second distinct _ rfl _ _)

end Long

end LeanCodegen.Tactic.Header.Shift

/-- Prove `Computes program runtime (SignedHeaderClight.shiftRight ..) [a, b] v` or
`Computes program runtime (SignedHeaderClight.shiftLeft ..) [a, b] v` for a shift of a signed type
of `lean.h` at all arguments, with the distinctness of the parameters (both ways) and of the
temporaries in the context: the body runs (`computes_of_execStmt?`) and its parameters are casted
(`UIntWidth.castedValue`). `header_signed_shift exec` takes the run of the body from the term
`exec`: `Shift.shiftRight_exec` or `Shift.shiftLeft_exec` at `Int8`, `Int16` and `Int32`,
`Shift.shiftRight_long_exec` or `Shift.shiftLeft_long_exec` at `Int64`, whose steps evaluate no
`2 ^ 32` or `2 ^ 64`. Its `simp` call for the first premise rewrites with
`Option.bind_some` by the step `bindSome` (as `UIntType.computes_add`). -/
macro (name := tacticHeader_signed_shift) "header_signed_shift" ppSpace colGt exec:term :
    tactic =>
  `(tactic| (
    refine LeanCodegen.Runtime.Header.Inline.computes_of_execStmt?
      (by simp [header_simp, -Option.bind_some, LeanCodegen.Tactic.Header.bindSome,
        LeanCodegen.EmitC.SignedHeaderClight.shiftRight,
        LeanCodegen.EmitC.SignedHeaderClight.shiftLeft,
        LeanCodegen.EmitC.UIntHeaderClight.binaryFunction, *])
      (LeanCodegen.Runtime.Header.Inline.byValueType_of_all rfl) rfl ?_ ?_
    · simp only [LeanCodegen.Runtime.Header.Inline.ParametersCasted, header_simp,
        LeanCodegen.EmitC.SignedHeaderClight.shiftRight,
        LeanCodegen.EmitC.SignedHeaderClight.shiftLeft,
        LeanCodegen.EmitC.UIntHeaderClight.binaryFunction]
      and_intros <;> first
        | trivial
        | exact LeanCodegen.Runtime.Header.Inline.UIntWidth.uint8.castedValue _
        | exact LeanCodegen.Runtime.Header.Inline.UIntWidth.uint16.castedValue _
        | exact LeanCodegen.Runtime.Header.Inline.UIntWidth.uint32.castedValue _
        | exact LeanCodegen.Runtime.Header.Inline.UIntWidth.uint64.castedValue _
    · exact $exec))

namespace LeanCodegen.Tactic.Header.Generate

open Lean Elab Command

/-- The theorem `computes_shiftRight` or `computes_shiftLeft` of the shift `op` at the signed type
`s`: the Clight body `SignedHeaderClight.shiftRight` or `SignedHeaderClight.shiftLeft` at the
Clight type of the signed word and the width of the bits (`signedBitwiseBody`), on the bits of the
arguments, returns the bits of the Lean function, by `header_signed_shift` with the run of the body
`Shift.shiftRight_exec` or `Shift.shiftLeft_exec` at `Int8`, `Int16` and `Int32`, and
`Shift.shiftRight_long_exec` or `Shift.shiftLeft_long_exec` at `Int64`. -/
def signedShiftTheorem (s : Signed) (op : Operation) : MacroM Command := do
  let first := mkIdent `first
  let second := mkIdent `second
  let lhs := mkIdent `lhs
  let rhs := mkIdent `rhs
  let distinct := mkIdent `distinct
  let distinctTemporaries := mkIdent `distinctTemporaries
  let a := mkIdent `a
  let b := mkIdent `b
  let ident := mkCIdent `LeanCodegen.CompCert.V318.Clight.Ident
  let computes := mkCIdent `LeanCodegen.Runtime.Header.Inline.Computes
  let right := op.name == "shiftRight"
  let names := if right then #[first, second, lhs, rhs] else #[first, second, rhs]
  let temporaries ← if right then
      pure #[← `(bracketedBinder| {$lhs $rhs : $ident}),
        ← `(bracketedBinder| ($distinctTemporaries : $lhs ≠ $rhs))]
    else pure #[← `(bracketedBinder| {$rhs : $ident})]
  -- The run of the body: `Shift.shiftRight_exec` or `Shift.shiftLeft_exec` at the width premise
  -- `hw` of `Int8`, `Int16` or `Int32` and the equation of the 32-bit word of the bits
  -- (`narrowWidth`), on the bits of `a` and `b`; `Shift.shiftRight_long_exec` or
  -- `Shift.shiftLeft_long_exec` at `Int64`, with the word of the Lean shift
  -- (`ISize.toUInt64_shiftRight`, `ISize.toUInt64_shiftLeft`).
  let width ← narrowWidth s
  let exec : Term ← match width, s.type with
    | some (hw, word), _ =>
      if right then
        `($(mkCIdent ``Shift.shiftRight_exec) $hw $distinct $distinctTemporaries _ _ _
          ($a).toBitVec ($b).toBitVec $word $word $word)
      else
        `($(mkCIdent ``Shift.shiftLeft_exec) $hw $distinct _ _ _ ($a).toBitVec
          ($b).toBitVec $word $word $word)
    | none, "Int64" =>
      if right then
        `($(mkCIdent ``Shift.shiftRight_long_exec) $distinct $distinctTemporaries _ _ _
          ($(mkCIdent ``ISize.toUInt64_shiftRight) $a $b))
      else
        `($(mkCIdent ``Shift.shiftLeft_long_exec) $distinct _ _ _
          ($(mkCIdent ``ISize.toUInt64_shiftLeft) $a $b))
    | none, type => Macro.throwError s!"no run of the shift bodies at {type}"
  let run ← `(tactic| header_signed_shift $exec)
  let proof ← if right then
      `(by
          have := $(mkCIdent ``Ne.symm) $distinct
          have := $(mkCIdent ``Ne.symm) $distinctTemporaries
          $run:tactic)
    else `(by have := $(mkCIdent ``Ne.symm) $distinct; $run:tactic)
  signedHeaderCommand s op.name op.symbol
    s!"`lean_{s.symbol}_{op.symbol}` on the bits of `a` and `b` returns the bits of \
      `{s.type}.{op.name} a b`, the {if right then "arithmetic shift" else "shift"} of `a` by \
      `b` modulo {s.bits.bits}."
    ((← modelBinders) ++ #[← `(bracketedBinder| {$first $second : $ident}),
      ← `(bracketedBinder| ($distinct : $first ≠ $second))] ++ temporaries ++
      #[← `(bracketedBinder| ($a $b : $(mkCIdent (.mkSimple s.type))))])
    (← `($computes $(mkIdent `program) $(mkIdent `runtime) $(← signedBitwiseBody s op names)
      [$(← s.value a), $(← s.value b)] $(← s.value (← `($(s.const op.name) $a $b)))))
    proof

/-- `signed_shift_header_theorems Int8` declares the header theorems `computes_shiftLeft` and
`computes_shiftRight` of the shifts of the signed type `Int8` (or `Int16`, `Int32`, `Int64`) in the
current namespace, each with its attribute `@[header_row]`. -/
elab "signed_shift_header_theorems " type:ident : command => do
  let some s := Signed.find? type.getId
    | throwErrorAt type "{type.getId} is not a signed type of the shifts (Int8, Int16, Int32, \
        Int64)"
  for op in signedShiftOperations do
    elabCommand (← liftMacroM (signedShiftTheorem s op))

end LeanCodegen.Tactic.Header.Generate

namespace LeanCodegen.Tactic.Header.Int8

signed_shift_header_theorems Int8

end LeanCodegen.Tactic.Header.Int8

namespace LeanCodegen.Tactic.Header.Int16

signed_shift_header_theorems Int16

end LeanCodegen.Tactic.Header.Int16

namespace LeanCodegen.Tactic.Header.Int32

signed_shift_header_theorems Int32

end LeanCodegen.Tactic.Header.Int32

namespace LeanCodegen.Tactic.Header.Int64

signed_shift_header_theorems Int64

end LeanCodegen.Tactic.Header.Int64
