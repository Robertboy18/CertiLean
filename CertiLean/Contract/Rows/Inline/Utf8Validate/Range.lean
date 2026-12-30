/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Rows.Inline.Utf8Validate.Execution

/-!
# Range tests in the UTF-8 validator

The validation function rejects each bad continuation before assembling
the code point, and rejects each disallowed code point before moving
the cursor. Both outcomes have a machine execution.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.Utf8Validate

open CertiLean.CompCert.V318 ClightSemantics Concrete Concrete.Runtime
open CertiLean.CompCert.V318.Clight (Statement BinaryOperation)
open CertiLean.EmitC ScalarClight
open CertiLean.Runtime.Header.Inline
open Utf8Get (threshold accepts pair_value triple_value quad_value masked_value)
open ObjectBody (t1 t5 t6 t7 t8)
open ByteArray.utf8DecodeChar?

variable {p : CheckedProgram} {rt : Runtime.Interface}
    {l : LocalEnvironment (clightModel p rt)} {m : Memory.State}
    {t : TempEnvironment (clightModel p rt)}
    {P : TempEnvironment (clightModel p rt) → Prop} {b : Bool}
    {block : Block} {len i count : Nat} {w x y z : UInt8}

/-- Execute the unsigned comparison for either outcome. -/
theorem threshold_runs {op : BinaryOperation} {value limit : UInt32} {yes no : Statement}
    (read : t t1 = some (.int value))
    (kind : op = .greaterEqual ∨ op = .less ∨ op = .greater ∨ op = .lessEqual)
    (rest : Check l m t (if accepts op value limit then yes else no) b P) :
    Check l m t (.ifThenElse (threshold op limit) yes no) b P := by
  exact .split (accepts op value limit)
    (x := Scalar.valueOfBool (accepts op value limit))
    (.binary (.temp read) .constInt (by rcases kind with rfl | rfl | rfl | rfl <;> rfl))
    (by cases accepts op value limit <;> rfl) rest

/-- The validator uses unsigned `(byte & 0xc0) != 0x80`. -/
theorem cont_runs {id : Clight.Ident} {rest : Statement}
    (read : t id = some (.int x.toUInt32)) (next : Check l m t rest b P) :
    Check l m t (cont id rest) (if !x.isUTF8ContinuationByte then false else b) P := by
  have diff : decide ((x &&& 0xc0).toUInt32 = 0x80) = x.isUTF8ContinuationByte := by
    unfold UInt8.isUTF8ContinuationByte
    rw [Bool.eq_iff_iff, decide_eq_true_eq, beq_iff_eq, ← UInt32.toNat_inj,
      ← UInt8.toNat_inj, UInt8.toNat_toUInt32]
    rfl
  refine Check.split (!x.isUTF8ContinuationByte)
    (x := Scalar.valueOfBool (!x.isUTF8ContinuationByte))
    (.binary (evaluate (masked_value read)) .constInt ?_)
    (by cases x.isUTF8ContinuationByte <;> rfl) ?_
  · rw [← diff]
    exact congrArg (fun b => some (Scalar.valueOfBool (!b)))
      (ObjectBody.equal_decide UInt32.toBitVec_inj.mp _ _)
  · cases x.isUTF8ContinuationByte
    · exact .fail
    · exact next

theorem lower_runs {r bound : UInt32} {yes : Statement}
    (read : t t1 = some (.int r))
    (next : Check l m t yes b P) :
    Check l m t (.ifThenElse (threshold .less bound) failure yes)
      (decide (bound ≤ r) && b) P := by
  refine threshold_runs read (.inr (.inl rfl)) ?_
  simp only [accepts, UInt32.le_iff_toNat_le]
  by_cases low : r.toNat < bound.toNat
  · simp only [decide_eq_true low, decide_eq_false (Nat.not_le_of_gt low), ↓reduceIte]
    exact .fail
  · simp only [decide_eq_false low, decide_eq_true (Nat.le_of_not_gt low)]
    exact next

theorem Cursor.two (c : Cursor t block len i count)
    (a : t t5 = some (.int w.toUInt32)) (b : t t6 = some (.int x.toUInt32)) :
    Check l m t (cont t6 check₂) (verify₂ w x) (fun u => Cursor u block len (i+2) count) := by
  refine cont_runs b <| .set (evaluate (pair_value a b)) ?_
  have next := c.put (id := t1) (x := .int (assemble₂Unchecked w x)) (by decide +kernel)
  have h := lower_runs (l := l) (m := m) (bound := 0x80) (r := assemble₂Unchecked w x) rfl
    (next.advance (k := 2) (by decide) (by decide))
  rw [Bool.and_true] at h
  exact h

theorem three_range {r : UInt32} (c : Cursor t block len i count)
    (read : t t1 = some (.int r)) :
    Check l m t (.ifThenElse (threshold .greaterEqual 0xd800)
      (.ifThenElse (threshold .lessEqual 0xdfff) failure (advance 3)) (advance 3))
      (decide (r < 0xd800 ∨ 0xdfff < r)) (fun u => Cursor u block len (i+3) count) := by
  refine threshold_runs read (.inl rfl) ?_
  simp only [accepts, UInt32.lt_iff_toNat_lt]
  by_cases below : r.toNat < (0xd800 : UInt32).toNat
  · simp only [decide_eq_false (Nat.not_le_of_gt below), below, true_or, decide_true]
    exact c.advance (by decide) (by decide)
  simp only [decide_eq_true (Nat.le_of_not_gt below), ↓reduceIte]
  refine threshold_runs read (.inr (.inr (.inr rfl))) ?_
  simp only [accepts]
  by_cases mid : r.toNat ≤ (0xdfff : UInt32).toNat
  · simp only [decide_eq_true mid, below, Nat.not_lt_of_ge mid, false_or, decide_false, ↓reduceIte]
    exact .fail
  · simp only [decide_eq_false mid, Nat.lt_of_not_ge mid, or_true, decide_true]
    exact c.advance (by decide) (by decide)

theorem ordered_checks (b c : Bool) {b₁ : Bool} :
    (if b || c then false else b₁) = (if b then false else if c then false else b₁) := by
  cases b <;> cases c <;> rfl

private theorem both (a b : Prop) [Decidable a] [Decidable b] :
    decide (a ∧ b) = (decide a && decide b) := by
  simp

theorem Cursor.three (c : Cursor t block len i count)
    (a : t t5 = some (.int w.toUInt32)) (b : t t6 = some (.int x.toUInt32))
    (d : t t7 = some (.int y.toUInt32)) :
    Check l m t (cont t6 (cont t7 check₃)) (verify₃ w x y)
      (fun u => Cursor u block len (i+3) count) := by
  unfold verify₃
  simp only [both, ordered_checks]
  refine cont_runs b <| cont_runs d <| .set (evaluate (triple_value a b d)) ?_
  exact lower_runs rfl (three_range (c.put (by decide +kernel)) rfl)

theorem four_range {r : UInt32} (c : Cursor t block len i count) (read : t t1 = some (.int r)) :
    Check l m t (.ifThenElse (threshold .greater 0x10ffff) failure (advance 4))
      (decide (r ≤ 0x10ffff)) (fun u => Cursor u block len (i+4) count) := by
  refine threshold_runs read (.inr (.inr (.inl rfl))) ?_
  simp only [accepts, UInt32.le_iff_toNat_le]
  by_cases high : (0x10ffff : UInt32).toNat < r.toNat
  · simp only [decide_eq_true high, decide_eq_false (Nat.not_le_of_gt high), ↓reduceIte]
    exact .fail
  · simp only [decide_eq_false high, decide_eq_true (Nat.le_of_not_gt high)]
    exact c.advance (by decide) (by decide)

theorem Cursor.four (c : Cursor t block len i count)
    (a : t t5 = some (.int w.toUInt32)) (b : t t6 = some (.int x.toUInt32))
    (d : t t7 = some (.int y.toUInt32)) (e : t t8 = some (.int z.toUInt32)) :
    Check l m t (cont t6 (cont t7 (cont t8 check₄))) (verify₄ w x y z)
      (fun u => Cursor u block len (i+4) count) := by
  unfold verify₄
  simp only [both, ordered_checks]
  refine cont_runs b <| cont_runs d <| cont_runs e <| .set (evaluate (quad_value a b d e)) ?_
  exact lower_runs rfl (four_range (c.put (by decide +kernel)) rfl)

end CertiLean.Tactic.Header.Inline.Utf8Validate
