/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Route.HeaderCalls
import CertiLean.Tactic.Certify.Route.ReachedSource
import CertiLean.EndToEnd.Closing.Arguments

/-! # Recheck a counted module on the original header runtime -/

namespace CertiLean.Tactic.Certify

open Lean Meta CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime

/-- The counted checker stores a single body directly or projects each
member from a conjunction. Only extract the selected body certificate. -/
private def bodyProof (env : Environment) : Expr → Option Expr
  | .const n _ => (env.find? n).bind (·.value? true)
  | .proj ``And i parent => do
    let proof ← bodyProof env parent
    guard (proof.isAppOfArity ``And.intro 4)
    proof.getAppArgs[i+2]?
  | _ => none

/-- Inline each member's witness under the data profile of the original
runtime. Comparison calls keep both world parameters. Other calls
may discard them only when the checks no longer refer to them. -/
private def dataChecks (env : Environment) (runtime callees : Expr) (contracts : Bool) : MetaM Expr := do
  let checks := callees.getLambdaBody.replace fun e => do
    let some n@(.str _ "body_ready") := e.getAppFn.constName? | none
    guard (e.getAppNumArgs == 2)
    let v ← (env.find? n).bind (·.value? true)
    let check ← if v.isLambda then some v else bodyProof env v
    guard (check.getLambdaBody.isAppOf ``RouteWitness.check_sound)
    return check.getLambdaBody
  let word (ghost : Expr) : Option Expr := do
    guard (ghost.isAppOfArity ``MpzGhost.headed 1)
    guard (ghost.appArg!.isAppOfArity ``MpzGhost.withMalloc 2)
    return mkAppN (mkConst ``MpzGhost.withWord) ghost.appArg!.getAppArgs
  let checks := checks.replace fun e => do
    if e.isAppOfArity ``contractArrayRuntimeOver 2 then
      if contracts then return mkApp runtime (← word e.appArg!)
      return runtime
    guard (e.isAppOfArity ``RouteProfile.header 7)
    let b := e.getAppArgs
    if contracts then
      return mkApp5 (mkConst ``Closing.Input.comparisonProfile) b[0]! b[1]! b[2]! (← word b[3]!) b[4]!
    return mkApp4 (mkConst ``Closing.Input.dataProfile) b[0]! b[1]! b[2]! b[4]!
  if contracts then
    let .lam x t (.lam y u _ j) i := callees | throwError "expected two world binders"
    return .lam x t (.lam y u checks j) i
  if checks.hasLooseBVars then throwError "member check depends on the entry world"
  return checks

/-- Keep every index of the original reached theorem except the argument
precondition. In particular a counted certificate on a different program
or a different source model cannot stand in for this check. -/
def headerReplay (env : Environment) (original proof : Expr) : MetaM Expr := do
  let (``Closing.Input.routeModuleCallRefinesOver, a) := proof.getAppFnArgs
    | throwError "expected a closed counted module"
  unless a.size == 25 && a[6]!.isConstOf ``Source.Model.Externs.none &&
      a[7]!.isConstOf ``Bool.false do
    throwError "expected ordinary source primitives and full tags"
  let x := original.getAppArgs
  let (``Runtime.Primitives.closeCalls, #[p, base]) := x[3]!.getAppFnArgs
    | throwError "expected a closed source program"
  unless base.isConstOf ``Source.Model.prims do throwError "expected ordinary primitives"
  let input := a[0]!
  let yes ← mkEqRefl (mkConst ``Bool.true)
  let no ← mkEqRefl (mkConst ``Bool.false)
  let program := mkApp (mkConst ``Closing.Input.program) input
  let data := mkApp3 (mkConst ``DataRuntime) (mkConst ``dispatcherBase) program a[4]!
  let contracts := x[1]!.getLambdaBody.isAppOf ``ContractLayer.extend
  let runtime := if contracts then mkApp (mkConst ``ContractLayer.extend) data else data
  let checks ← dataChecks env runtime a[18]! contracts
  let (prim, calls, transport) ← if contracts then do
      let (``Closing.Input.CalleeEntryReady.routeFunctions, b) := a[16]!.getAppFnArgs
        | throwError "expected a comparison map"
      unless b.size == 26 do throwError "unexpected comparison map"
      let prim := mkAppN (mkConst ``Closing.Input.CalleeEntryReady.comparisons)
        (b.extract 0 5 ++ #[b[9]!, b[10]!, b[12]!, a[5]!, a[10]!])
      pure (prim, ``Closing.Input.headerCallsOn, ``Closing.Input.onComparisons)
    else pure (yes, ``Closing.Input.headerCalls, ``Closing.Input.onHeader)
  let body := mkAppN (mkConst calls)
    (#[input, a[1]!, runtime, a[4]!, a[5]!, a[8]!] ++ a.extract 10 16 ++
      #[prim, a[17]!, checks] ++ a.extract 19 25 ++ #[no])
  let header ← mkAppM transport #[input, yes, body]
  let y := (← inferType header).getAppArgs
  let q := y[3]!.getAppArgs[0]!
  let sub := mkApp3 (mkConst ``Submodule.subset) p q (← mkEqRefl p)
  let runs ← if x[4]!.isAppOf ``id then mkAppM ``CountedReachedRuns.keepAll #[header, yes]
    else pure header
  let value := mkAppN (mkConst ``CountedReachedRuns.submodule)
    (x.extract 0 3 ++ #[p, q, toExpr false, mkConst ``Source.Model.Externs.none] ++ x.extract 4 8 ++
      #[runs, sub, yes, no])
  mkExpectedTypeHint value (mkAppN original.getAppFn (x.set! 8 y[8]!))

end CertiLean.Tactic.Certify
