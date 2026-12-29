/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.Cached.Entry
public import CertiLean.EndToEnd.Certify.Payload
public import CertiLean.Tactic.Certify.Discharge

/-! # Matching a static closure to its source value -/

public meta section
namespace CertiLean.Tactic.Certify
open Lean Meta Elab EndToEnd EmitC
open Lean.Elab.Term (TermElabM)

/-- Require the very declaration named by the certificate. Check the
closure symbol, the ABI, and the equation under an injective projection.
This proves the identity of the stored value, independently of all calls. -/
def entryTarget (cert read loaded : Expr) (target : Name)
    (symbol : String) (arity erased : Nat) (rhs result : Expr) : TermElabM Expr := do
  unless rhs.getAppFn.isConstOf target && rhs.getAppNumArgs == erased do
    throwError "the stored target is not {target} applied to the erased prefix"
  let (view, inj) ← Direct.resultView (← inferType rhs) result
  unless ← isDefEq rhs (mkApp view result) do
    throwError "the stored target {target} does not recover the source value"
  let mut proof ← mkAppM ``Cached.entry #[cert, read, toExpr target, mkStrLit symbol,
    mkRawNatLit arity, mkRawNatLit erased, loaded, rhs, view, inj, result]
  for _ in [:2] do
    proof := mkApp proof (← dischargeChecks (← whnf (← inferType proof)).bindingDomain!)
  instantiateMVars (mkApp proof (← mkEqRefl rhs))

end CertiLean.Tactic.Certify
