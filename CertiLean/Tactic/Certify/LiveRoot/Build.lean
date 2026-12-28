/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.LiveRoot.Generate
public import CertiLean.Tactic.Certify.LiveRoot.Ordered

/-!
# Attaching a counted reader to a linked startup

The reader uses the exact same resolved code map and the same foreign
answers as the checked initializer calls. The kernel accepts the final
proof only when the entire ordered replay succeeds.
-/

public meta section

namespace CertiLean.Tactic.Certify.CountedRoute

open Lean Meta
open CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime

/-- Apply the ordinary graph reader to the same code map as the
initializer sequence, with every foreign answer left in scope. -/
def orderedGraphs (ns : Name) (input context need : Expr) : MetaM (Expr × Expr) := do
  let program := mkApp (mkConst ``Closing.Input.program) input
  let built ← Answers.constE (ns ++ `refines_built)
  let reader ← withLocalDeclD `other (← mkArrow (mkConst ``Name) (mkConst ``Value)) fun other => do
    let map := mkApp3 (mkConst ``codePointerMap) program context other
    let proof ← cellReader built (need.getArg! 0) other (some map)
    mkLambdaFVars #[other] proof
  let .forallE name domain type _ ← inferType reader | throwError "missing caller code map"
  unless type.isAppOfArity ``AfterCells.Implies 2 do throwError "missing graph step"
  let after := Expr.lam name domain type.appArg! .default
  return (after, reader)

/-- The final arguments for `LiveRoot.checked`. The equalities certify
the actual import, slot separation, reader table and direct-access bit. -/
def orderedReader (ns : Name) (key : Name × String) (access : Bool)
    (input context need included seen : Expr) : MetaM (Array Expr) := do
  let (after, reader) ← orderedGraphs ns input context need
  let trueE := RunCheck.trueRefl
  return #[included, seen, ← mkEqRefl (toExpr false), toExpr key, trueE, trueE, trueE, trueE,
    toExpr access, ← mkEqRefl (toExpr access), after, reader]

end CertiLean.Tactic.Certify.CountedRoute
