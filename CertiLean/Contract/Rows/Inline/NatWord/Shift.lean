/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public meta import CertiLean.Contract.Rows.Inline.NatWord.ShiftBody
public import CertiLean.Contract.Rows.Inline.NatWord.ShiftBody

/-!
# `Nat.shiftLeft` for every result representable by a tag

The domain is a condition on the mathematical result. It implies that
the base is tagged. It forces the count below 64 only when the base
is positive. In particular a zero base accepts an MPZ shift count and
returns before any read of that argument. The slow call for MPZ results
is outside the claim.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.NatWord.Shift

open CertiLean.CompCert.V318 ClightSemantics Concrete Concrete.Runtime
open CertiLean.CompCert.V318.Clight (Expr Statement)
open CertiLean.EmitC ScalarClight
open CertiLean.Runtime.Header.Inline
open ObjectBody (object sizeTemp size t2 t3 t4)

local notation "cName" => LP64ClightContext.sourceIdentifier

variable {p : CheckedProgram} {rt : Runtime.Interface}
  {locals : LocalEnvironment (clightModel p rt)}
  {temps : TempEnvironment (clightModel p rt)} {mem : Memory.State}

/-- The width check makes the two unmasked C shifts defined. The second
comparison checks that shifting right recovers the original word. -/
theorem run_trial {x y : UInt64} (a : temps t2 = some (.long x)) (b : temps t3 = some (.long y))
    (short : y < 64) (fits : x <<< y ≤ Contract.NatArith.maxSmall)
    (back : x <<< y >>> y = x) :
    Runs (clightModel p rt) locals object trial temps mem
      (.returned (.long (taggedWord (x <<< y).toNat)) mem) := by
  have identity : y % 64 = y := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_mod, Nat.mod_eq_of_lt (UInt64.lt_iff_toNat_lt.mp short)]
  have left := UIntType.binary_shiftLeft_uint64Type (program := p) (runtime := rt) x y mem
  have right := UIntType.binary_shiftRight_uint64Type (program := p) (runtime := rt) (x <<< y) y mem
  rw [identity] at left
  rw [identity, back] at right
  let next := temps.set t4 (.long (x <<< y))
  have t : EvalExpr (clightModel p rt) locals next mem reversible (.int 1) := by
    have check := ObjectBody.equal_words (program := p) (runtime := rt) x x mem
    rw [decide_eq_true (Eq.refl x)] at check
    exact .binary (.binary (.temp rfl) (.temp b) right) (.temp a) check
  have ret : EvalExpr (clightModel p rt) locals next mem (sizeTemp t4) (.long (x <<< y)) := .temp rfl
  refine .sequence (.setTemp (.binary (.temp a) (.temp b) left)) ?_
  exact .ifThenElse (decision := true) (test_limit rfl fits) rfl <|
    .ifThenElse (decision := true) t rfl <| .returnSome (boxed_eval rfl ret) rfl

theorem small_base {a b : Nat} (fits : a <<< b < Source.Model.bound) :
    a < Source.Model.bound := by
  rw [Nat.shiftLeft_eq] at fits
  exact Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos b)) fits

/-- At zero the second argument can be an arbitrary machine value.
Otherwise the shift count is tagged and its value is below 64. -/
theorem computes {a b : Nat} {y : Value} (fits : a <<< b < Source.Model.bound)
    (count : a ≠ 0 → y = .long (taggedWord b)) :
    Computes p rt function [.long (taggedWord a), y] (.long (taggedWord (a <<< b))) := by
  refine computes_of_runs (by decide +kernel) ?_ rfl ?_
  · intro param member
    simp only [function, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> constructor
  intro initial locals temps mem entry
  have firstRead := argument (n := a) (id := cName "a1") entry (.head _ _) temps
  let start := temps.set t2 (.long (UInt64.ofNat a))
  have check := test_zero (p := p) (rt := rt) (temps := start)
    (locals := locals) (mem := mem) (x := UInt64.ofNat a) rfl
  refine ⟨mem, .sequenceReturn (.ifThenElse (decision := true) (scalar_eval rfl firstRead)
    rfl (.sequence (.setTemp (unboxed_eval rfl firstRead (small_base fits))) ?_))⟩
  by_cases zero : a = 0
  · subst a
    rw [Nat.zero_shiftLeft]
    have read := argument (n := 0) (id := cName "a1") entry (.head _ _) start
    exact .sequenceReturn (.ifThenElse (decision := true) check rfl (.returnSome read rfl))
  obtain rfl := count zero
  have small : b < Source.Model.bound :=
    Nat.lt_trans (Contract.NatCall.shift_lt (Nat.pos_of_ne_zero zero) fits) (by decide)
  obtain ⟨nz, short, limit, back, answer⟩ := fast_checks (small_base fits) small zero fits
  rw [decide_eq_false nz] at check
  have read := argument (n := b) (id := cName "a2") entry (.tail _ _ _ (.head _ _)) start
  refine .sequence (.ifThenElse (decision := false) check rfl .skip) <|
    .ifThenElse (decision := true) (scalar_eval rfl read) rfl <|
    .sequence (.setTemp (unboxed_eval rfl read small)) <|
    .ifThenElse (decision := true) (test_width rfl short) rfl ?_
  rw [← answer]
  exact run_trial rfl rfl short limit back

/-- Both input representations are real runtime numbers. The only
restriction is that the result be smaller than `2^63`. -/
def step : Step :=
  fun vs s t result => ∃ a b y, vs = [.tagged a, y] ∧ Source.Model.NatRep s b y ∧
    a <<< b < Source.Model.bound ∧ t = s ∧ result = .tagged (a <<< b)

theorem within : step.Within (.calls Nat.shiftLeft) := by
  rintro _ _ _ _ _ ⟨a, b, y, rfl, represented, fits, rfl, rfl⟩
  exact ⟨a, _, [y], rfl, Or.inl rfl, b, y, [], rfl, Or.inr represented, rfl,
    Source.Model.NatRep.small fits⟩

/-- All and only shifts with tagged results, including shifts of zero
by any represented count. No MPZ arithmetic contract is assumed. -/
@[inline_row Nat.shiftLeft]
theorem refines : Refines (.of (.calls Nat.shiftLeft) step within) Untied code := by
  have sound : code.Sound := ⟨by decide +kernel, by decide +kernel, by simp [code]⟩
  refine refines_of_reads untied_keeps (fun ⟨_, _, _, _, _, _, same, _⟩ => same) ?_
    sound.foreign (Sample.covers sound.names sound.placed Sample.untied
      ⟨[.tagged 0, .tagged 0], _, _, ⟨0, 0, _, rfl, Source.Model.NatRep.small (by decide),
        by decide, rfl, rfl⟩, by passes⟩)
  rintro p rt ids ghost _ _ _ args s t result ⟨a, b, y, rfl, represented, fits, rfl, rfl⟩
    reserved allocation mem vs _ _ related
  cases related with | cons head tail =>
  cases tail with | cons arg tail =>
  cases tail
  obtain ⟨_, rfl⟩ := head.bound_of_tagged
  refine ⟨_, (computes fits ?_).reads mem, .tagged _ fits, trivial⟩
  intro positive
  have small : b < Source.Model.bound :=
    Nat.lt_trans (Contract.NatCall.shift_lt (Nat.pos_of_ne_zero positive) fits) (by decide)
  rcases represented with ⟨_, rfl⟩ | ⟨large, _⟩
  · exact arg.bound_of_tagged.2
  · exact absurd large (Nat.not_le_of_gt small)

end CertiLean.Tactic.Header.Inline.NatWord.Shift
