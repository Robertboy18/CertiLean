/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Counted.Pointed
import CertiLean.Tactic.Certify.Decision
import CertiLean.Base.Attempt
import CertiLean.EndToEnd.Closing.Closure.Accumulator
import CertiLean.EndToEnd.Closing.Closure.TailsHeader
import CertiLean.EndToEnd.Closing.Closure.ForwardRoots

/-! # Checked switches on the forwarded arguments of a loop -/

namespace CertiLean.Tactic.Certify

open Lean Meta Elab Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.EndToEnd

/-- Rebuild the loop certificate with checked switches. The nine binders
are the closure relation, code, callee runs, reads, results, three frame
properties and pointers. A tenth binder can supply the result condition. -/
private def checkedLoop (xs common : Array Expr) : MetaM (Array Expr) := do
  unless (xs.size == 9 || xs.size == 10) && common.size >= 20 do
    throwError "expected a checked closure loop"
  let member := common[1]!
  let some memberName := member.constName? | throwError "expected the loop input"
  let inner := memberName.getPrefix
  let memberReady := common[3]!
  let on := mkConst ``Bool.true
  let noFunctions := mkLambda `_ .default (mkConst ``Name)
    (mkApp (mkConst ``Option.none [0]) (mkConst ``Clight.Function))
  let binders := #[xs[0]!] ++ xs.extract 5 8 ++ xs.extract 9 xs.size
  let safe := mkLambda `_ .default (← mkEq on on) (← mkEqRefl on)
  let loop := mkAppN (mkConst ``Closing.Input.CalleeEntryReady.headerPathRuns)
    #[on, on, member, mkApp2 (mkConst ``Closing.Input.LineCalleeReady.toCalleeEntryReady)
        member memberReady,
      mkApp2 (mkConst ``Closing.Input.LineCalleeReady.calleeBody) member memberReady,
      mkConst (inner ++ `inline_closure), common[7]!, common[9]!, common[12]!, ← mkListLit (mkConst ``Name) [], on,
      xs[0]!, xs[1]!, noFunctions, xs[2]!, xs[3]!, xs[4]!, xs[8]!, safe,
      mkAppN (mkConst (inner ++ `body_ready)) binders]
  return common.set! 16 loop

/-- Keep the original return-loop proof and the check of the continuation.
Only the loop simulation and the derivation of its paths change. -/
private def accumulatorPaths (xs args : Array Expr) : MetaM Expr := do
  let some cases := args[18]? | throwError "expected a wrapper"
  let (``Closing.Input.LineCalleeReady.caseWrapper, a) := cases.getAppFnArgs
    | throwError "expected a branch on the result"
  let on := mkConst ``Bool.true
  let checked ← checkedLoop xs a
  let branch := mkAppN (mkConst ``Closing.Input.LineCalleeReady.casePaths) (#[on] ++ checked)
  let wrapper := mkAppN (mkConst ``CasePathWrapper.accumulator) (#[on] ++ args.set! 18 branch)
  let some fits := Counted.roomFits? a[13]? | throwError "expected the loop room"
  mkLambdaFVars xs (← mkAppM ``AccumulatorPaths.roots #[wrapper, fits])

/-- Check the same caller inputs, ownership selectors and lookup as for the
original wrapper. The roots proof checks that every tracked parameter is kept. -/
private def pathWrapper (xs : Array Expr) (raw : Expr) : MetaM Expr := do
  let (rule, args) := raw.getAppFnArgs
  if rule == ``CaseWrapperRefines.accumulator then return ← accumulatorPaths xs args
  let plain := rule == ``Closing.Input.LineCalleeReady.closureWrapper
  let packs := rule == ``Closing.Input.LineCalleeReady.wrapperThen
  unless (plain && args.size == 28 || packs && args.size == 30 ||
      rule == ``Closing.Input.LineCalleeReady.scalarWrapper && args.size == 29) do
    throwError "expected a forwarding proof"
  let init := if plain then mkConst ``ForwardScalars.done else args[0]!
  let a := if plain then args else args.extract 1 args.size
  let common ← checkedLoop xs (a.extract 0 20)
  let caller := if packs then a.extract 20 a.size else
    a.extract 20 23 ++ #[mkApp2 (mkConst ``Code.return) (mkConst ``Purity.impure) a[23]!,
      mkApp (mkConst ``NoFurtherCalls.ret) a[23]!] ++ a.extract 24 a.size
  let on := mkConst ``Bool.true
  let wrapper := mkAppN (mkConst ``Closing.Input.LineCalleeReady.wrapperPaths)
    (#[on, init] ++ common ++ caller)
  let some fits := Counted.roomFits? a[13]? | throwError "expected the loop room"
  let arity ← mkEqRefl (← mkAppM ``Array.size #[a[22]!])
  mkLambdaFVars xs (← mkAppM ``PathWrapper.roots #[wrapper, fits, arity, ← mkEqRefl on])

/-- Replay a forwarding certificate on reached roots. Unsupported shapes or
failed checks leave the original theorems and diagnostics in place. -/
def countedPaths? (original name : Name) : TermElabM (Option (KernelCost × Array Name × Nat)) := do
  let some info := (← getEnv).find? original | return none
  let some val := info.value? true | return none
  unless val.getLambdaBody.isAppOf ``CaseWrapperRefines.accumulator ||
      val.getLambdaBody.isAppOf ``Closing.Input.LineCalleeReady.closureWrapper ||
      val.getLambdaBody.isAppOf ``Closing.Input.LineCalleeReady.scalarWrapper ||
      val.getLambdaBody.isAppOf ``Closing.Input.LineCalleeReady.wrapperThen do return none
  attemptOr (keep := Option.isSome) (do
    let value ← lambdaTelescope val fun xs raw => pathWrapper xs raw
    let cost ← addTheorem name (← inferType value) value
      "The checked switches read their selected tags on paths from the forwarded roots."
    let .ok axioms ← (auditedAxioms [name]).run | return none
    let size ← declarationSize [name]
    Core.checkMaxHeartbeats "forwarding claim"
    return some (cost, axioms, size))
    fun error => do
      trace[CertiLean.kernel] "no forwarding claim for {original}: {error.toMessageData}"
      return none

end CertiLean.Tactic.Certify
