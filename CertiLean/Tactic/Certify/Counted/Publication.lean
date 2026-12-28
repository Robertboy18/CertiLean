/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Publication.Checked
public import CertiLean.Tactic.Certify.LiveRoot.Build

/-! # Applying the nullary reader proof at the original code map -/

public meta section

namespace CertiLean.Tactic.Certify.CountedRoute

open Lean Meta Lean.Compiler.LCNF
open CertiLean.EndToEnd

/-- Recover the original operation switches and closed declarations from
the checked graph step. The kernel checks the signatures, the source
execution with no arguments, and the exact Clight return. -/
def publicationReader (ns : Name) (input context need fuel : Expr) :
    MetaM (Array Expr × Expr × Expr × Expr) := do
  let (_, reader) ← orderedGraphs ns input context need
  let .lam name domain step info := reader | throwError "missing reader at code map"
  unless step.isAppOfArity ``AfterCells.atCodes.graphs 14 do
    throwError "a fresh cell requires a direct reader"
  let args := step.getAppArgs
  let .lam _ _ prims _ := args[11]! | throwError "missing initialized source primitives"
  unless prims.isAppOfArity ``CertiLean.Runtime.Primitives.closeCalls 2 &&
      prims.appArg!.isAppOfArity ``CertiLean.Runtime.Primitives.withWarmCells 2 do
    throwError "expected a reader of initialized cells"
  let base := prims.appArg!.getArg! 0
  unless base.isAppOfArity ``Source.Model.routePrims 2 do throwError "expected counted source calls"
  let source ← mkEqRefl (mkApp (mkConst ``List.nil [0])
    (mkApp (mkConst ``Param) (mkConst ``Purity.impure)))
  let target ← mkEqRefl (mkApp (mkConst ``CompCert.V318.Clight.Function.parameters) args[7]!)
  let ready := mkAppN (mkConst ``CellPublication.ready)
    (args.extract 0 11 ++ #[prims.getArg! 0, base.getArg! 0, base.appArg!, fuel,
      args[12]!, source, target, args[13]!])
  let proof := Expr.lam name domain ready info
  let .forallE _ _ type _ ← inferType proof | throwError "missing checked reader"
  unless type.isAppOfArity ``CellPublication.Ready 8 do throwError "expected a reader proof"
  let tables := type.getAppArgs.extract 3 6
  let verify := type.getArg! 6
  if tables.any (·.hasLooseBVars) || verify.hasLooseBVars then
    throwError "source check depends on target code pointers"
  return (tables, verify, .lam name domain type.appArg! info, proof)

end CertiLean.Tactic.Certify.CountedRoute
