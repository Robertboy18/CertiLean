/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Rows.FloatBits

/-!
# The comparison rule for IEEE extrema

The portable alternatives in Lean 4.37.0's lean.h first handle NaNs,
then break a tie by the sign of the first argument. This agrees with
the unpacked definitions of all four operations. In the tie proof the
only unequal inputs comparing equal are the two signs of zero.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.Extremum

open Float.Model Float.Model.UnpackedFloat

/-- Maximum or minimum, returning the number in a mixed NaN pair
exactly for the two `Number` variants. -/
structure Mode where
  high : Bool
  number : Bool

def Mode.apply (op : Mode) (a b : UnpackedFloat) : UnpackedFloat :=
  match op.high, op.number with
  | false, false => a.minimum b
  | false, true => a.minimumNumber b
  | true, false => a.maximum b
  | true, true => a.maximumNumber b

/-- The observations made by the C conditions. -/
structure Tests where
  firstNaN : Bool
  secondNaN : Bool
  equal : Bool
  negative : Bool
  less : Bool
  greater : Bool

/-- The portable implementation uses the sum for NaN propagation. -/
def choose {α : Type} (op : Mode) (tests : Tests) (a b sum : α) : α :=
  if tests.firstNaN then
    if op.number && !tests.secondNaN then b else sum
  else if tests.secondNaN then
    if op.number then a else sum
  else if tests.equal then
    if tests.negative != op.high then a else b
  else if (if op.high then tests.greater else tests.less) then a else b

theorem map_choose {α β : Type} (f : α → β) (op : Mode) (tests : Tests) (a b sum : α) :
    f (choose op tests a b sum) = choose op tests (f a) (f b) (f sum) := by
  simp only [choose, apply_ite f]

private theorem comparison (a b : UnpackedFloat) :
    b.compare a = (a.compare b).map Ordering.swap ∧
    (a.compare b = none → a = .notANumber ∨ b = .notANumber) ∧
    (a.compare b = some .eq → a = b ∨ ∃ s t, a = .zero s ∧ b = .zero t) := by
  cases a <;> cases b
  all_goals try cases ‹Sign›
  all_goals try cases ‹Sign›
  all_goals simp [UnpackedFloat.compare, Ordering.swap_then, ← Std.OrientedOrd.eq_swap,
    Ordering.then_eq_eq]
  all_goals first | rfl | omega

def Tests.ofValues (a b : UnpackedFloat) (negative : Bool) : Tests :=
  ⟨a.isNaN, b.isNaN, a.beq b, negative, a.lt b, b.lt a⟩

/-- The ordinary order suffices away from NaNs and pairs of zeros.
In the equality case both ordinary results denote exactly one value. -/
private theorem ordered (op : Mode) (a b sum : UnpackedFloat) (negative : Bool)
    (first : a ≠ .notANumber) (second : b ≠ .notANumber)
    (different : ¬∃ s t, a = .zero s ∧ b = .zero t) :
    choose op (Tests.ofValues a b negative) a b sum =
      if op.high then (if a.le b then b else a) else (if a.le b then a else b) := by
  obtain ⟨swap, incomparable, tied⟩ := comparison a b
  have ha : a.isNaN = false := by cases a <;> first | rfl | contradiction
  have hb : b.isNaN = false := by cases b <;> first | rfl | contradiction
  simp only [Tests.ofValues, choose, ha, hb, UnpackedFloat.beq, UnpackedFloat.le,
    UnpackedFloat.lt, swap]
  have ordered : a.compare b ≠ none := fun h => (incomparable h).elim first second
  obtain ⟨ord, h⟩ := Option.ne_none_iff_exists'.mp ordered
  simp only [h]
  cases ord with
  | lt | gt => cases op.high <;> rfl
  | eq =>
    have same := (tied h).resolve_right different
    subst b
    cases op.high <;> cases negative <;> rfl

private theorem regular (a b : UnpackedFloat)
    (first : a ≠ .notANumber) (second : b ≠ .notANumber)
    (different : ¬∃ s t, a = .zero s ∧ b = .zero t) :
    a.minimum b = (if a.le b then a else b) ∧
    a.minimumNumber b = (if a.le b then a else b) ∧
    a.maximum b = (if a.le b then b else a) ∧
    a.maximumNumber b = (if a.le b then b else a) := by
  cases a <;> cases b
  all_goals first | exact ⟨rfl, rfl, rfl, rfl⟩ | contradiction |
    exact False.elim (different ⟨_, _, rfl, rfl⟩)

/-- The sign test is relevant only to a tie between signed zeros. -/
theorem choose_eq (op : Mode) (spec : Format) (a b : UnpackedFloat) (negative : Bool)
    (sign : ∀ s, a = .zero s → negative = decide (s = .negative)) :
    choose op (Tests.ofValues a b negative) a b (UnpackedFloat.add spec a b) = op.apply a b := by
  obtain ⟨high, number⟩ := op
  by_cases first : a = .notANumber
  · subst a
    cases b <;> cases high <;> cases number <;> rfl
  by_cases second : b = .notANumber
  · subst b
    cases a <;> cases high <;> cases number <;> rfl
  by_cases both : ∃ s t, a = .zero s ∧ b = .zero t
  · obtain ⟨s, t, rfl, rfl⟩ := both
    rw [sign _ rfl]
    cases s <;> cases t <;> cases high <;> cases number <;> rfl
  rw [ordered _ _ _ _ _ first second both]
  obtain ⟨lo, loNum, hi, hiNum⟩ := regular a b first second both
  cases high <;> cases number
  · exact lo.symm
  · exact loNum.symm
  · exact hi.symm
  · exact hiNum.symm

end CertiLean.Tactic.Header.Inline.Extremum
