/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Rows.Inline.Utf8Get.Assembly

/-!
# The code point range checks

The two-byte and four-byte alternatives reject overlong encodings.
The three-byte alternative also tests that the word is outside the
surrogate range. The short-circuit order follows runtime/object.cpp.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.Utf8Get

open CertiLean.CompCert.V318 ClightSemantics Concrete Concrete.Runtime
open CertiLean.CompCert.V318.Clight (Statement BinaryOperation)
open CertiLean.Runtime.Header.Inline
open ObjectBody (t1 t5 t6 t7 t8)
open ByteArray.utf8DecodeChar?

variable {p : CheckedProgram} {rt : Runtime.Interface} {m : Memory.State}
    {t : TempEnvironment (clightModel p rt)} {v : Reader}
    {mode : Mode} {pending : List Statement} {w x y z : UInt8} {r : UInt32}

/-- Comparisons after the C usual arithmetic conversions. All constants
in the decoder are nonnegative and fit a signed int. -/
def accepts : BinaryOperation → UInt32 → UInt32 → Bool
  | .greaterEqual, x, n => decide (n.toNat ≤ x.toNat)
  | .less, x, n => decide (x.toNat < n.toNat)
  | .greater, x, n => decide (n.toNat < x.toNat)
  | .lessEqual, x, n => decide (x.toNat ≤ n.toNat)
  | _, _, _ => false

theorem branch {op : BinaryOperation} {bound : UInt32} {hit miss : Statement} {take : Bool}
    (read : t t1 = some (.int r))
    (kind : op = .greaterEqual ∨ op = .less ∨ op = .greater ∨ op = .lessEqual)
    (test : accepts op r bound = take)
    (result : BodyUpdates p rt mode.code.function m (.int r)
      (if take then hit else miss) pending m v t) :
    BodyUpdates p rt mode.code.function m (.int r)
      (.ifThenElse (threshold op bound) hit miss) pending m v t := by
  refine .ifThenElse take (.binary (v := Scalar.valueOfBool take) (.temporary read) (.int _ _) ?_)
    (fun _ => by cases take <;> rfl) result
  intro _
  rw [← test]
  rcases kind with rfl | rfl | rfl | rfl <;> rfl

theorem done (read : t t1 = some (.int r)) :
    BodyUpdates p rt mode.code.function m (.int r) ok pending m v t :=
  .return (.temporary read) (fun _ => rfl)

theorem pair_runs (a : t t5 = some (.int w.toUInt32)) (b : t t6 = some (.int x.toUInt32))
    (low : 0x80 ≤ assemble₂Unchecked w x) :
    BodyUpdates p rt mode.code.function m (.int (assemble₂Unchecked w x)) result₂ pending m v t :=
  .sequence <| .setTemp (pair_value a b) <| .next <|
    branch (take := true) rfl (.inl rfl) (decide_eq_true (UInt32.le_iff_toNat_le.mp low)) (done rfl)

theorem triple_runs (a : t t5 = some (.int w.toUInt32)) (b : t t6 = some (.int x.toUInt32))
    (c : t t7 = some (.int y.toUInt32))
    (low : 0x800 ≤ assemble₃Unchecked w x y)
    (scalar : assemble₃Unchecked w x y < 0xd800 ∨ 0xdfff < assemble₃Unchecked w x y) :
    BodyUpdates p rt mode.code.function m (.int (assemble₃Unchecked w x y)) result₃ pending m v t := by
  refine .sequence <| .setTemp (triple_value a b c) <| .next <|
    branch (take := true) rfl (.inl rfl) (decide_eq_true (UInt32.le_iff_toNat_le.mp low)) ?_
  rcases scalar with before | after
  · exact branch (take := true) rfl (.inr (.inl rfl))
      (decide_eq_true (UInt32.lt_iff_toNat_lt.mp before)) (done rfl)
  · have above := UInt32.lt_iff_toNat_lt.mp after
    have outside : ¬ (assemble₃Unchecked w x y).toNat < (0xd800 : UInt32).toNat :=
      Nat.not_lt_of_ge (Nat.le_trans (by decide : (0xd800 : UInt32).toNat ≤
        (0xdfff : UInt32).toNat) (Nat.le_of_lt above))
    exact branch (take := false) rfl (.inr (.inl rfl)) (decide_eq_false outside) <|
      branch (take := true) rfl (.inr (.inr (.inl rfl))) (decide_eq_true above) (done rfl)

theorem quad_runs (a : t t5 = some (.int w.toUInt32)) (b : t t6 = some (.int x.toUInt32))
    (c : t t7 = some (.int y.toUInt32)) (d : t t8 = some (.int z.toUInt32))
    (low : 0x10000 ≤ assemble₄Unchecked w x y z) (high : assemble₄Unchecked w x y z ≤ 0x10ffff) :
    BodyUpdates p rt mode.code.function m (.int (assemble₄Unchecked w x y z)) result₄ pending m v t :=
  .sequence <| .setTemp (quad_value a b c d) <| .next <|
    branch (take := true) rfl (.inl rfl) (decide_eq_true (UInt32.le_iff_toNat_le.mp low)) <|
    branch (take := true) rfl (.inr (.inr (.inr rfl)))
      (decide_eq_true (UInt32.le_iff_toNat_le.mp high)) (done rfl)

end CertiLean.Tactic.Header.Inline.Utf8Get
