/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import Lean.Meta

/-! # Assemble check proofs for a single kernel pass -/

public meta section
namespace CertiLean.Tactic.Certify
open Lean Meta

/-- Build a candidate from the expected side of each equation. Unfold only
the requested predicates, avoiding costly reduction of the program itself.
The kernel validates every equation when checking the resulting declaration. -/
partial def dischargeChecks (goal : Expr) (reduce : Expr → Bool := fun _ => false) : MetaM Expr := do
  if let some (_, _, rhs) := goal.eq? then return ← mkEqRefl rhs
  if let (``And, #[left, right]) := goal.getAppFnArgs then
    return mkApp4 (mkConst ``And.intro) left right
      (← dischargeChecks left reduce) (← dischargeChecks right reduce)
  if reduce goal then
    let t ← whnf goal
    if t != goal then return ← dischargeChecks t reduce
  mkDecideProof goal

/-- Apply a constructor whose remaining fields are independent checks.
Keep the application raw until the final declaration enters the kernel. -/
def checkedRecord (ctor : Expr) (reduce : Expr → Bool := fun _ => false) : MetaM Expr := do
  forallTelescope (← inferType ctor) fun xs _ => do
    let ps ← xs.mapM fun x => do dischargeChecks (← inferType x) reduce
    return mkAppN ctor ps

end CertiLean.Tactic.Certify
