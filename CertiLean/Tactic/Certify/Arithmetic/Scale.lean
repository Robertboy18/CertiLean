/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Certify.Arithmetic.Range

/-! Bounds for scaling by a positive coefficient read from an initialized integer cell. -/

@[expose] public section

namespace CertiLean.Tactic.Certify.Scale
open CertiLean.Source.Model

/-- Exactly the small signed operands whose product with a positive factor
fits the signed payload. The two endpoints differ when the factor divides 2^31. -/
def Fits (c x : Int) : Prop :=
  -(2 ^ 31 / c) ≤ x ∧ x ≤ (2 ^ 31 - 1) / c

/-- Euclidean division by a positive factor gives the maximal input interval.
Both directions include the asymmetric negative endpoint of the signed range. -/
theorem fits_iff {c x : Int} (positive : 0 < c) : Fits c x ↔ IntSmall (x * c) := by
  unfold Fits IntSmall
  have lo : -(2 ^ 31 / c) ≤ x ↔ -x ≤ 2 ^ 31 / c := by omega
  rw [lo, Int.le_ediv_iff_mul_le positive, Int.le_ediv_iff_mul_le positive, Int.neg_mul]
  omega

/-- A positive integer multiplier cannot reduce the absolute value. -/
theorem inputSmall {c x : Int} (positive : 0 < c) (fits : Fits c x) : IntSmall x := by
  have result := (fits_iff positive).mp fits
  have one : 1 ≤ c := by omega
  unfold IntSmall at *
  by_cases hx : 0 ≤ x
  · have h := Int.mul_le_mul_of_nonneg_left one hx
    rw [Int.mul_one] at h
    omega
  · have h := Int.mul_le_mul_of_nonneg_left one (show 0 ≤ -x by omega)
    rw [Int.mul_one, Int.neg_mul] at h
    omega

/-- Each represented positive multiplier has nonzero inputs on both sides of zero. -/
theorem nontrivial {c : Int} (positive : 0 < c) (small : IntSmall c) :
    Fits c (-1) ∧ Fits c 1 := by
  rw [fits_iff positive, fits_iff positive, Int.neg_mul, Int.one_mul]
  unfold IntSmall at *
  omega

/-- Integer scaling by one small, positive constant. Division distinguishes
rounding toward zero from Euclidean division on negative operands. -/
inductive Op where
  | mul | tdiv | ediv

/-- The source equation to check at each supported call. -/
def Op.apply : Op → Int → Int → Int
  | .mul => Int.mul
  | .tdiv => Int.tdiv
  | .ediv => Int.ediv

/-- Division by a positive integer preserves the entire small range. -/
def Op.inputs : Op → Int → Int → Prop
  | .mul => Fits
  | .tdiv | .ediv => fun _ => IntSmall

/-- The primitive entry associated with each source operation. -/
def Op.primitive : Op → IntOp
  | .mul => .mul
  | .tdiv => .tdiv
  | .ediv => .ediv

/-- For either quotient, multiply both range endpoints by the denominator:
the lower moves down and the upper moves up. This also covers -2^31. -/
theorem Op.bounds (op : Op) {c x : Int} (positive : 0 < c) (fits : op.inputs c x) :
    IntSmall x ∧ IntSmall (op.apply x c) := by
  have lo : -(2 ^ 31) * c ≤ -(2 ^ 31) := by omega
  have hi : (2 ^ 31 - 1) ≤ (2 ^ 31 - 1) * c := by omega
  cases op with
  | mul => exact ⟨inputSmall positive fits, (fits_iff positive).mp fits⟩
  | tdiv =>
    change IntSmall x at fits
    refine ⟨fits, Int.le_tdiv_of_mul_le positive (Int.le_trans lo fits.1), ?_⟩
    have h := Int.tdiv_le_tdiv positive (show x ≤ 2 ^ 31 - 1 from by unfold IntSmall at fits; omega)
    exact Int.lt_of_le_of_lt (Int.le_trans h (Int.tdiv_le_self c (by decide))) (by decide)
  | ediv =>
    change IntSmall x at fits
    refine ⟨fits, Int.le_ediv_of_mul_le positive (Int.le_trans lo fits.1), ?_⟩
    exact Int.lt_of_le_of_lt (Int.ediv_le_of_le_mul positive
      (Int.le_trans (by unfold IntSmall at fits; omega) hi)) (by decide)

/-- Every represented input yields the source result without heap allocation. -/
theorem Op.prim (op : Op) {c : Int} (positive : 0 < c) (small : IntSmall c)
    (f : Int → Int) (same : ∀ x, f x = op.apply x c) (x : Subtype (op.inputs c))
    (s : CertiLean.Runtime.State) :
    Prim op.primitive.name [.tagged (intPayload x.val), .tagged (intPayload c)] s s
      (.tagged (intPayload (f x.val))) := by
  rw [same]
  obtain ⟨input, result⟩ := op.bounds positive x.property
  refine .intArith (op := op.primitive) (is := [x.val, c]) (i := op.apply x.val c)
    (.cons (.inl ⟨input, rfl⟩) (.cons (.inl ⟨small, rfl⟩) .nil)) ?_ ?_
  · cases op <;> rfl
  · cases op <;> exact Or.inl ⟨result, rfl, rfl⟩

end CertiLean.Tactic.Certify.Scale
