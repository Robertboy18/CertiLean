/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import Lean.Meta.Tactic.Simp

/-!
# Products and quotients by a power of two

The constant folder of Lean's compiler (`Lean.Compiler.LCNF.Simp.ConstantFold`) writes a shift for a
product or a quotient by a literal power of two: `x <<< k` for `x * 2 ^ k` and `2 ^ k * x`
(`Folder.mulShift`), and `x >>> k` for `x / 2 ^ k` (`Folder.divShift`). It does so for `UInt8`,
`UInt16`, `UInt32`, `UInt64` and `USize`, and for the quotients of `Nat`. The two sides are equal, but not by
definition, so an equation between the value of the compiled code and that of the Lean function needs a
proof.

* `Words α`: the type `α` of words with its operations as those of bit vectors, with an instance
  for each of the five types.
* `mul_two_pow`, `two_pow_mul`, `div_two_pow`: the equations for every such type;
  `nat_div_two_pow` for `Nat`.
* `shiftStep`: the step of `simp` that rewrites by them.
-/

public section

namespace CertiLean.PowerOfTwo

/-- The type `α` is a type of words of `bits` bits: `word` maps its values one to one to bit vectors,
its numerals, products and quotients to those of bit vectors, and its shifts to those by the count
modulo `bits`. -/
class Words (α : Type) [Mul α] [Div α] [ShiftLeft α] [ShiftRight α] [∀ n, OfNat α n] where
  /-- The number of bits, which for `USize` depends on the platform. -/
  bits : Nat
  /-- A number of bits that the type has on every platform. -/
  least : Nat
  least_le : least ≤ bits
  /-- The bits of a word. -/
  word : α → BitVec bits
  word_inj {x y : α} : word x = word y → x = y
  word_ofNat (n : Nat) : word (OfNat.ofNat n) = BitVec.ofNat bits n
  word_mul (x y : α) : word (x * y) = word x * word y
  word_div (x y : α) : word (x / y) = word x / word y
  word_shiftLeft (x y : α) : word (x <<< y) = word x <<< ((word y).toNat % bits)
  word_shiftRight (x y : α) : word (x >>> y) = word x >>> ((word y).toNat % bits)

instance : Words UInt8 where
  bits := 8
  least := 8
  least_le := Nat.le_refl _
  word := UInt8.toBitVec
  word_inj := UInt8.toBitVec_inj.1
  word_ofNat _ := rfl
  word_mul _ _ := rfl
  word_div _ _ := rfl
  word_shiftLeft _ _ := rfl
  word_shiftRight _ _ := rfl

instance : Words UInt16 where
  bits := 16
  least := 16
  least_le := Nat.le_refl _
  word := UInt16.toBitVec
  word_inj := UInt16.toBitVec_inj.1
  word_ofNat _ := rfl
  word_mul _ _ := rfl
  word_div _ _ := rfl
  word_shiftLeft _ _ := rfl
  word_shiftRight _ _ := rfl

instance : Words UInt32 where
  bits := 32
  least := 32
  least_le := Nat.le_refl _
  word := UInt32.toBitVec
  word_inj := UInt32.toBitVec_inj.1
  word_ofNat _ := rfl
  word_mul _ _ := rfl
  word_div _ _ := rfl
  word_shiftLeft _ _ := rfl
  word_shiftRight _ _ := rfl

instance : Words UInt64 where
  bits := 64
  least := 64
  least_le := Nat.le_refl _
  word := UInt64.toBitVec
  word_inj := UInt64.toBitVec_inj.1
  word_ofNat _ := rfl
  word_mul _ _ := rfl
  word_div _ _ := rfl
  word_shiftLeft _ _ := rfl
  word_shiftRight _ _ := rfl

/-- The count of a shift of `USize` words is taken modulo the number of bits of the platform. -/
private theorem toNat_umod_numBits (y : BitVec System.Platform.numBits) :
    (y % (System.Platform.numBits : BitVec System.Platform.numBits)).toNat =
      y.toNat % System.Platform.numBits := by
  rw [BitVec.toNat_umod, BitVec.natCast_eq_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (a := System.Platform.numBits) Nat.lt_two_pow_self]

instance : Words USize where
  bits := System.Platform.numBits
  least := 32
  least_le := System.Platform.le_numBits
  word := USize.toBitVec
  word_inj := USize.toBitVec_inj.1
  word_ofNat _ := rfl
  word_mul _ _ := rfl
  word_div _ _ := rfl
  word_shiftLeft x y := by
    rw [USize.toBitVec_shiftLeft, BitVec.shiftLeft_eq', toNat_umod_numBits]
  word_shiftRight x y := by
    rw [USize.toBitVec_shiftRight, BitVec.ushiftRight_eq', toNat_umod_numBits]

section Words

variable {α : Type} [Mul α] [Div α] [ShiftLeft α] [ShiftRight α] [∀ n, OfNat α n] [Words α]

/-- The word of the numeral `2 ^ k` has one bit, at `k`. -/
private theorem word_two_pow (k : Nat) :
    Words.word (OfNat.ofNat (2 ^ k) : α) = BitVec.twoPow (Words.bits α) k := by
  rw [Words.word_ofNat]
  exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, BitVec.toNat_twoPow])

/-- A shift by the numeral `k` below the number of bits is one by `k`. -/
private theorem count_eq {k : Nat} (small : k < Words.least α) :
    (Words.word (OfNat.ofNat k : α)).toNat % Words.bits α = k := by
  have small := Nat.lt_of_lt_of_le small (Words.least_le (α := α))
  rw [Words.word_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans small Nat.lt_two_pow_self), Nat.mod_eq_of_lt small]

/-- `x * 2 ^ k = x <<< k` for a `k` below the number of bits. -/
theorem mul_two_pow (x : α) {n k : Nat} (power : n = 2 ^ k) (small : k < Words.least α) :
    x * OfNat.ofNat n = x <<< (OfNat.ofNat k : α) := by
  subst power
  apply Words.word_inj
  rw [Words.word_mul, Words.word_shiftLeft, count_eq small, word_two_pow,
    BitVec.mul_twoPow_eq_shiftLeft]

/-- `2 ^ k * x = x <<< k` for a `k` below the number of bits. -/
theorem two_pow_mul (x : α) {n k : Nat} (power : n = 2 ^ k) (small : k < Words.least α) :
    OfNat.ofNat n * x = x <<< (OfNat.ofNat k : α) := by
  subst power
  apply Words.word_inj
  rw [Words.word_mul, Words.word_shiftLeft, count_eq small, word_two_pow,
    BitVec.twoPow_mul_eq_shiftLeft]

/-- `x / 2 ^ k = x >>> k` for a `k` below the number of bits. -/
theorem div_two_pow (x : α) {n k : Nat} (power : n = 2 ^ k) (small : k < Words.least α) :
    x / OfNat.ofNat n = x >>> (OfNat.ofNat k : α) := by
  subst power
  apply Words.word_inj
  rw [Words.word_div, Words.word_shiftRight, count_eq small, word_two_pow,
    BitVec.udiv_twoPow_eq_of_lt (Nat.lt_of_lt_of_le small Words.least_le)]

end Words

/-- `x / 2 ^ k = x >>> k` for natural numbers. -/
theorem nat_div_two_pow (x : Nat) {n k : Nat} (power : n = 2 ^ k) : x / n = x >>> k := by
  rw [power, Nat.shiftRight_eq_div_pow]

open Lean Meta

/-- The types with an instance of `Words`, with `Words.least` of each. -/
private def widths : List (Name × Nat) :=
  [(``UInt8, 8), (``UInt16, 16), (``UInt32, 32), (``UInt64, 64), (``USize, 32)]

/-- The exponent `k` of the numeral `e = 2 ^ k` of the type `type`, when `0 < k`: the compiler folds a
product by `1` to its other factor. -/
private def exponentOf? (type : Name) (e : Expr) : MetaM (Option (Nat × Nat)) := do
  let some (n, _) ← getOfNatValue? e type | return none
  let k := n.log2
  return if 0 < k && 2 ^ k == n then some (n, k) else none

/-- The equation `theoremName x` at the numeral `n = 2 ^ k` of the word type `type`, when `k` is
below `least`: its proof and its right side. -/
private def wordShift? (theoremName : Name) (type : Expr) (least n k : Nat) (x : Expr) :
    MetaM (Option Simp.Result) := do
  unless k < least do return none
  let power ← mkEqRefl (mkRawNatLit n)
  let small ← mkDecideProof (← mkLt (mkRawNatLit k) (mkRawNatLit least))
  -- `simp` runs its steps at reducible transparency, where `Words.least` does not reduce.
  let proof ← withDefault <| mkAppOptM theoremName
    #[type, none, none, none, none, none, none, x, mkRawNatLit n, mkRawNatLit k, power, small]
  let some (_, _, shift) := (← inferType proof).eq? | return none
  return some { expr := shift, proof? := some proof }

/-- The step of `simp` that writes the shifts of the compiler for products and quotients by a literal
power of two: `x * 2 ^ k` and `2 ^ k * x` as `x <<< k` (`mul_two_pow`, `two_pow_mul`) and
`x / 2 ^ k` as `x >>> k` (`div_two_pow`) at the types of `Words`, for `0 < k` below the number of bits
that the type has on every platform, and `x / 2 ^ k` as `x >>> k` at `Nat` (`nat_div_two_pow`). -/
def shiftStep : Simp.Simproc := fun e => do
  let_expr op@HMul.hMul type _ _ _ x y ← e
    | let_expr HDiv.hDiv type _ _ _ x y ← e | return .continue
      let .const name _ := type | return .continue
      let some (n, k) ← exponentOf? name y | return .continue
      if name == ``Nat then
        let shift ← mkAppM ``HShiftRight.hShiftRight #[x, mkNatLit k]
        let power ← mkEqRefl (mkRawNatLit n)
        let proof ← withDefault <| mkAppOptM ``nat_div_two_pow #[x, y, mkNatLit k, power]
        return .done { expr := shift, proof? := some proof }
      let some least := widths.lookup name | return .continue
      let some result ← wordShift? ``div_two_pow type least n k x | return .continue
      return .done result
  let .const name _ := type | return .continue
  let some least := widths.lookup name | return .continue
  for (theoremName, factor, power) in [(``mul_two_pow, x, y), (``two_pow_mul, y, x)] do
    if let some (n, k) ← exponentOf? name power then
      if let some result ← wordShift? theoremName type least n k factor then return .done result
  return .continue

/-- `simprocs` with `shiftStep` on the products and the quotients. -/
def withShifts (simprocs : Simprocs) : Simprocs :=
  [``HMul.hMul, ``HDiv.hDiv].foldl (init := simprocs) fun simprocs operation =>
    simprocs.addCore (#[.const operation 6] ++ Array.replicate 6 .star) ``shiftStep (post := true)
      (.inl shiftStep)

end CertiLean.PowerOfTwo
