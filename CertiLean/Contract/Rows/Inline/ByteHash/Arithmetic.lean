/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Rows.Inline.ByteHash.Body
public import CertiLean.Simulation.Rows.SignedShift

/-!
# The byte hash's word operations

Both forms of pointer arithmetic use the byte stride. The tail's
integer indices and shift counts are nonnegative signed literals.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.ByteHash

open CertiLean.CompCert.V318 ClightSemantics Concrete Concrete.Runtime
open CertiLean.CompCert.V318.Clight (Expr)
open CertiLean.EmitC ScalarClight
open CertiLean.Runtime.Header.Inline
open ObjectBody (bytePointer size)

variable {p : CheckedProgram} {rt : Runtime.Interface}
  {locals : LocalEnvironment (clightModel p rt)}
  {temps : TempEnvironment (clightModel p rt)} {m : Memory.State}
  {e : Expr} {x : UInt64} {block : Block} {base i : Nat}

/-- The literal multiplier of `MurmurHash64A`. -/
theorem times_eval (type : e.typeOf = size)
    (read : EvalExpr (clightModel p rt) locals temps m e (.long x)) :
    EvalExpr (clightModel p rt) locals temps m (times e) (.long (x * multiplier)) :=
  .binary read .constLong (by rw [type]; rfl)

/-- The right shifts are unsigned and the fixed count 47 is below 64. -/
theorem flipped_eval (type : e.typeOf = size)
    (read : EvalExpr (clightModel p rt) locals temps m e (.long x)) :
    EvalExpr (clightModel p rt) locals temps m (flipped e) (.long (scramble x)) := by
  have shift : EvalExpr (clightModel p rt) locals temps m
      (.binary .shiftRight e (.constInt 47 signedIntType) size) (.long (x >>> 47)) :=
    .binary read .constInt (by rw [type]; rfl)
  exact .binary read shift (by rw [type]; rfl)

/-- The LP64 byte address at the given offset. -/
def cursor (b : Block) (pos : Nat) : Value := .pointer b (UInt64.ofNat pos)

theorem scaled (small : base + i < 2 ^ 64) :
    FixedWord.add (UInt64.ofNat base) (Scalar.scaledOffset 1 (UInt64.ofNat i)) =
      UInt64.ofNat (base + i) := by
  have a := UInt64.toNat_ofNat_of_lt' (n := base) (by change base < 2^64; omega)
  have b := UInt64.toNat_ofNat_of_lt' (n := i) (by change i < 2^64; omega)
  apply UInt64.toNat_inj.mp
  refine (HasValue.toNat_add_scaledOffset (start := UInt64.ofNat base)
    (index := UInt64.ofNat i) (width := 1) (by decide)
    (by rw [a, b, Nat.one_mul]; exact small)).trans ?_
  rw [a, b, Nat.one_mul, UInt64.toNat_ofNat_of_lt' small]

theorem long_add (small : base + i < 2 ^ 64) :
    (clightModel p rt).binary .add (cursor block base) bytePointer (.long (UInt64.ofNat i)) size m =
      some (cursor block (base + i)) := by
  unfold cursor
  rw [← scaled small]
  rfl

/-- Promotion of a switch index or pointer increment at most eight. -/
theorem index_word (tiny : i ≤ 8) :
    Word32.toLong .signed (UInt32.ofNat i) = UInt64.ofNat i := by
  apply UInt64.toNat_inj.mp
  change ((BitVec.ofNat 32 i).signExtend 64).toNat = _
  rw [CertiLean.Tactic.Header.Shift.toNat_signExtend_ofNat (by decide) (by omega),
    UInt64.toNat_ofNat_of_lt' (by change i < 2^64; omega)]

theorem int_add (small : base + i < 2 ^ 64) (tiny : i ≤ 8) :
    (clightModel p rt).binary .add (cursor block base) bytePointer
      (.int (UInt32.ofNat i)) signedIntType m = some (cursor block (base + i)) := by
  unfold cursor
  rw [← scaled small, ← index_word tiny]
  rfl

/-- A case test compares the low three bits to its promoted literal. -/
theorem case_test {n : Nat} (low : n ≤ 7) (tiny : i ≤ 7) :
    (clightModel p rt).binary .equal (.long (UInt64.ofNat n)) size
      (.int (UInt32.ofNat i)) signedIntType m =
      some (Scalar.valueOfBool (decide (n = i))) := by
  have eq := ObjectBody.equal_words (program := p) (runtime := rt) (UInt64.ofNat n)
    (Word32.toLong .signed (UInt32.ofNat i)) m
  refine eq.trans ?_
  rw [index_word (by omega)]
  have same : decide (UInt64.ofNat n = UInt64.ofNat i) = decide (n = i) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, ← UInt64.toNat_inj,
      UInt64.toNat_ofNat_of_lt' (by change n < 2^64; omega),
      UInt64.toNat_ofNat_of_lt' (by change i < 2^64; omega)]
  rw [same]

/-- The selector's mask is the byte count modulo the block width. -/
theorem mask (small : i < 2 ^ 64) :
    (clightModel p rt).binary .and (.long (UInt64.ofNat i)) size (.int 7) signedIntType m =
      some (.long (UInt64.ofNat (i % 8))) := by
  change some (Value.long (UInt64.ofNat i &&& 7)) = _
  have eq : UInt64.ofNat i &&& 7 = UInt64.ofNat (i % 8) := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and, UInt64.toNat_ofNat_of_lt' small,
      UInt64.toNat_ofNat_of_lt' (by change i % 8 < 2^64; omega)]
    exact Nat.and_two_pow_sub_one_eq_mod i 3
  rw [eq]
  rfl

/-- Shift a byte into one of the seven possible tail positions.
In particular the largest count is 48, well within the word. -/
theorem shift_byte (i : Nat) (tiny : i < 7) (x : UInt64) :
    (clightModel p rt).binary .shiftLeft (.long x) size
      (.int (UInt32.ofNat (8 * i))) signedIntType m =
      some (.long (x <<< UInt64.ofNat (8 * i))) := by
  match i, tiny with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => rfl

/-- Casting a zero-extended byte to the result width. -/
theorem widen (b : UInt8) :
    (clightModel p rt).cast (.int b.toUInt32) uint8Type size m = some (.long b.toUInt64) := by
  change some (Value.long b.toUInt32.toUInt64) = _
  rw [UInt8.toUInt64_toUInt32]
  rfl

end CertiLean.Tactic.Header.Inline.ByteHash
