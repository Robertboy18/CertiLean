/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.CompCert.V318.PositiveNumber

namespace CertiLean.CompCert.V318.Concrete.Runtime

/-- Compare identifiers by number when checking calls against a function's locals.
The kernel can share the conversion across all comparisons with the same identifier. -/
@[instance_reducible]
def identifierEq : DecidableEq Clight.Positive := fun x y =>
  decidable_of_iff (x.number = y.number) (by
    rw [Clight.Positive.number_eq_toNat]
    exact Clight.Positive.toNat_injective.eq_iff)

/-- Compiled checks keep the short-circuiting comparison of bits. -/
@[csimp] theorem identifierEq_eq : identifierEq = Clight.instDecidableEqPositive := by
  funext x y
  exact Subsingleton.elim _ _

end CertiLean.CompCert.V318.Concrete.Runtime
