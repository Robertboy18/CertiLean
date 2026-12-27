/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Body.Search
public import CertiLean.Tactic.Certify.Route.Restart

/-! # Recheck a shaped module at the empty signature -/

public meta section

namespace CertiLean.Tactic.Certify
open Lean Meta Elab Lean.Compiler.LCNF
open CertiLean.EndToEnd CertiLean.Simulation.Concrete.Heap
open CertiLean.CompCert.V318.Concrete.Runtime

/-- Replay a tail member under its own switch invariant. -/
private def tailProof (v : Expr) : MetaM Expr := do
  let a := v.getAppArgs
  let some name := a[18]!.constName? | throwError "missing body"
  let info ← getConstInfo name
  let some value := info.value? true | throwError "no body proof"
  let (``BodyModule.validateShapedWith_sound, b) := value.getAppFnArgs
    | throwError "unexpected body proof"
  unless b.size == 24 do throwError "unexpected shaped body arguments"
  let (``Code.cases, #[_, cs]) := (← Body.kernelWhnf b[22]!).getAppFnArgs
    | throwError "no switch"
  let x ← mkAppM ``Cases.discr #[cs]
  let yes ← mkEqRefl (mkConst ``Bool.true)
  let proof ← withLocalDeclD `ls (mkApp (mkConst ``List [0]) (mkConst ``ConstructorLayout)) fun ls => do
    let shape := mkApp2 (mkConst ``EntrySwitch.shape) x ls
    let sig := mkApp2 (mkConst ``EntrySwitch.localShape) x ls
    let body := mkAppN value.getAppFn ((b.set! 15 shape).set! 23 yes)
    mkLambdaFVars #[ls] (mkAppN v.getAppFn ((a.set! 13 sig).set! 18 body))
  mkAppM ``EntrySwitch.restart #[proof, yes]

/-- The original declaration checks, member lookup, signatures of external
calls and definitions stay fixed. Check the module without shape assumptions
and validate each tail body at every possible discriminant layout. -/
def replayTails (v : Expr) : MetaM Expr := do
  let (head, a) := v.getAppFnArgs
  unless (head == ``Closing.Input.shapedModuleCallRefines_of_tail_linked && a.size == 20) ||
      (head == ``Closing.Input.shapedModuleCallRefines_of_tails_linked && a.size == 25) do
    throwError "the claim does not come from the self tail module route"
  let empty := mkConst ``EntrySwitch.empty
  let yes ← mkEqRefl (mkConst ``Bool.true)
  let mut args := a.map fun arg => arg.replace fun e => if e == a[3]! then some empty else none
  -- The kernel rechecks checkModule and the proofs of the tail members.
  args := args.set! 13 yes
  args := args.set! 7 (← Meta.transform args[7]! (pre := fun e => do
    if e.isAppOfArity ``SelfTailCallee.shapedModuleBody_of_ready 19 then
      return .done (← tailProof e)
    return .continue))
  -- A separate wrapper also needs its own local shape and body checks.
  if args.size == 25 then
    let shapes := mkLambda `x .default (mkConst ``FVarId)
      (mkApp (mkConst ``Option.none [0]) (mkConst ``ObjectShape))
    args := ((args.set! 14 shapes).set! 22 yes).set! 24 yes
  let proof := mkAppN v.getAppFn args
  mkAppM ``EntrySwitch.wrapper #[proof, yes]

end CertiLean.Tactic.Certify
