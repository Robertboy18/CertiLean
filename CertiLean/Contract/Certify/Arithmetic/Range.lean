/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Simulation.Claim.TotalNat

/-! Arithmetic domains for tagged arguments and results at the dispatcher. -/

@[expose] public section

namespace CertiLean.Tactic.Certify.LeanScalar

open CertiLean.Source.Model

/-- The shared scalar domain of tagged naturals and nonnegative signed integers. -/
def fitsSigned (n : Nat) : Prop := n < 2 ^ 31

/-- An Int produced by a conversion in the shared scalar domain. -/
def nonnegativeSmall (i : Int) : Prop := 0 ≤ i ∧ i < 2 ^ 31

/-- The input bound transports to the actual source result. The equation is
checked in the kernel for each function selected as an integer conversion. -/
def ofNatResult (n : Subtype fitsSigned) (i : Int) (same : i = Int.ofNat n.val) :
    Subtype nonnegativeSmall :=
  ⟨i, by
    have bound : n.val < 2 ^ 31 := n.property
    unfold nonnegativeSmall
    change i = (n.val : Int) at same
    omega⟩

/-- Encoding the nonnegative result as a tagged natural is injective on its domain. -/
theorem nonnegativeTag_injective (x y : Subtype nonnegativeSmall)
    (same : CompCert.V318.Concrete.Value.long (CompCert.V318.Concrete.Runtime.taggedWord x.val.toNat) =
      .long (CompCert.V318.Concrete.Runtime.taggedWord y.val.toNat)) : x = y := by
  have hx := x.property
  have hy := y.property
  unfold nonnegativeSmall at hx hy
  have h := Source.Claim.taggedWord_injective (n := x.val.toNat) (n' := y.val.toNat)
    (by change x.val.toNat < 2 ^ 63; omega) (by change y.val.toNat < 2 ^ 63; omega)
    (CompCert.V318.Concrete.Value.long.inj same)
  exact Subtype.ext (by omega)

/-- Leave one sign bit available for a sum, difference or negation. -/
def additiveOperand (i : Int) : Prop := -2 ^ 30 ≤ i ∧ i < 2 ^ 30

/-- Every input in the additive domain fits the runtime's small integer representation. -/
theorem operandSmall (x : Subtype additiveOperand) : IntSmall x.val := by
  have hx := x.property
  unfold additiveOperand at hx
  unfold IntSmall
  omega

/-- Negation cannot overflow on the additive domain. -/
theorem negSmall (x : Subtype additiveOperand) : IntSmall (-x.val) := by
  have hx := x.property
  unfold additiveOperand at hx
  unfold IntSmall
  omega

/-- Addition cannot overflow on the additive domain. -/
theorem addSmall (x y : Subtype additiveOperand) : IntSmall (x.val + y.val) := by
  have hx := x.property
  have hy := y.property
  unfold additiveOperand at hx hy
  unfold IntSmall
  omega

/-- Subtraction cannot overflow on the additive domain. -/
theorem subSmall (x y : Subtype additiveOperand) : IntSmall (x.val - y.val) := by
  have hx := x.property
  have hy := y.property
  unfold additiveOperand at hx hy
  unfold IntSmall
  omega

/-- The signed payload can be recovered from its tag and decoded on the full
small integer range. This is what permits small integer results at the root. -/
theorem smallIntTag_injective (x y : Subtype IntSmall)
    (same : CompCert.V318.Concrete.Value.long
      (CompCert.V318.Concrete.Runtime.taggedWord (intPayload x.val)) =
      .long (CompCert.V318.Concrete.Runtime.taggedWord (intPayload y.val))) : x = y := by
  have fits (i : Int) : intPayload i < 2 ^ 63 := Nat.lt_trans (intPayload_lt i) (by decide)
  have tags := Source.Claim.taggedWord_injective (fits x.val) (fits y.val)
    (CompCert.V318.Concrete.Value.long.inj same)
  apply Subtype.ext
  rw [← intOfPayload_intPayload x.property, ← intOfPayload_intPayload y.property, tags]

end CertiLean.Tactic.Certify.LeanScalar
