/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public meta import CertiLean.Tactic.Certify.Static.Initial
public import CertiLean.Tactic.Certify.LiveRoot.Ordered
public import CertiLean.Tactic.Certify.PersistentRef.Start
public import CertiLean.Tactic.Certify.Answers

/-! # Installing a reader with writable persistent references

Reuse the exact recorded sequence, certificates and code map of the
ordinary reader. The kernel rechecks the startup with the stronger
heap check and a separately supplied proof of the reader step.
-/

public meta section

namespace CertiLean.Tactic.Certify.PersistentRef

open Lean Meta CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime

/-- Inspect only a generated theorem in the current environment. Its
proof supplies terms, never an unchecked execution or heap fact. -/
private def application (call : Expr) : MetaM Expr := do
  let some name := call.getAppFn.constName? | throwError "expected a named placement proof"
  let .thmInfo info ← getConstInfo name | throwError "expected a theorem of placement"
  return (mkAppN info.value call.getAppArgs).headBeta.consumeMData

/-- Replace the reader step with a proof needing the stronger heap
invariant. The slot, order, startup contracts and code map stay fixed.
For an ordered reader the callback receives the actual filled layout. -/
def installReader (graph : Name) (step : Expr → Option Expr → MetaM Expr) :
    MetaM (Expr × Expr) := do
  let call ← Answers.constE graph
  let .forallE n domain type _ ← inferType call | throwError "missing caller code map"
  withLocalDeclD n domain fun other => do
    let claim := (type.instantiate1 other).consumeMData
    let ordered := claim.isAppOfArity ``LiveRoot.Origin.Ordered 19 ||
      claim.isAppOfArity ``LiveRoot.Ordered 18
    let localSlot := claim.isAppOf ``LiveRoot.Origin.Runs || claim.isAppOf ``LiveRoot.Origin.Ordered
    unless ordered || claim.isAppOfArity ``LiveRoot.Runs 9 ||
        claim.isAppOfArity ``LiveRoot.Origin.Runs 10 do throwError "missing placement claim"
    let outer ← application (mkApp call other)
    let core ← if ordered then application outer else pure outer
    unless if ordered then core.isAppOf ``LiveRoot.checked || core.isAppOf ``LiveRoot.Origin.checkedOrder
      else core.isAppOf ``LiveRoot.run || core.isAppOf ``LiveRoot.Origin.run do
      throwError "the reader uses an unknown placement rule"
    let args ← StaticInitial.namedArguments core
    let some need := args.lookup `need | throwError "missing initialized heap layout"
    let flags := if ordered then mkApp (mkConst ``RouteConfig.toRouteNeeds) need
      else mkConst ``RouteNeeds.all
    let ok := RunCheck.trueRefl
    let place := mkApp3 (mkConst ``placement) flags ok ok
    let codes := claim.getArg! (if localSlot then 1 else 0)
    let reader ← step codes (if ordered then some need else none)
    let action ← inferType reader
    unless action.isAppOfArity ``AfterCells.Implies 2 do throwError "missing graph step"
    let after := action.appArg!
    let general (e : Expr) := if ordered then mkLambdaFVars #[other] e else pure e
    let origin := mkConst (if localSlot then ``LiveRoot.Origin.defined else ``LiveRoot.Origin.imported)
    let chosen := [(`origin, origin), (`place, place), (`safe, ok), (`replay, ok),
      (`reader, ← general reader), (`after, ← general after)] ++ args
    let rule := if ordered then ``LiveRoot.Origin.checkedWith else ``LiveRoot.Origin.runWith
    let proof ← StaticInitial.atNames rule chosen
    let result := mkApp claim.appFn! after
    return (← mkForallFVars #[other] result, ← mkLambdaFVars #[other] proof)

end CertiLean.Tactic.Certify.PersistentRef
