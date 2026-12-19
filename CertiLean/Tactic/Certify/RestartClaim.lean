/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.ClosureRestartRoom
import CertiLean.Impure.Fuel
import CertiLean.Tactic.Certify.Module

namespace CertiLean.Tactic.Certify.Counted

open Lean Meta Elab
open CertiLean.EndToEnd

/-- Specialize the existing claim when the body establishes its restart
budget from closure results. Check first with the room needed at a restart,
then with enough for a restart and a whole extra path of increments.
The primary theorem stays available when the application contract is unknown. -/
def addRestart? (hooks : Module.Hooks) (principal name : Name) :
    TermElabM (Array (Name × Nat)) := do
  let info ← getConstInfo principal
  forallTelescope info.type fun xs _ => do
    for h : i in [:xs.size] do
      let type ← inferType xs[i]
      unless type.isAppOfArity ``Closing.SelfTailCallsFrom 5 do continue
      let #[applyClosure, globals, decl, body, fits] := type.getAppArgs | return #[]
      unless fits.isAppOfArity ``Closing.HeapCountsFit 1 do return #[]
      let room := fits.appArg!
      let fuel ← mkAppM ``codeFuel #[body]
      let yes := mkConst ``Bool.true
      for budget in #[room, mkApp2 (mkConst ``Nat.add) room room] do
        let check ← mkAppM ``Closing.RestartRoom.check #[room, budget, fuel,
          mkApp (mkConst ``Option.none [.zero]) (mkConst ``Nat), body]
        unless (Kernel.isDefEq (← getEnv) (← getLCtx) check yes).toOption == some true do
          continue
        let domain := mkApp2 (mkConst ``Closing.ApplicationsReturnRoom) budget applyClosure
        return ← withLocalDeclD `returnsRoom domain fun returns => do
          let restricted := mkAppN (mkConst ``Closing.SelfTailCallsFrom.of_applicationRoom)
            #[applyClosure, globals, decl, body, room, budget, fuel, ← mkEqRefl yes, returns]
          let value ← mkLambdaFVars (xs.set i returns)
            (mkAppN (mkConst principal) (xs.set i restricted))
          let cost ← hooks.addTheorem name (← inferType value) value
            s!"The claim `{principal}` under a postcondition on closure applications. \
              The kernel checks the room at every restart, including increments after \
              an application, by `Closing.SelfTailCallsFrom.of_applicationRoom`."
          return #[(name, cost)]
      return #[]
    return #[]

end CertiLean.Tactic.Certify.Counted
