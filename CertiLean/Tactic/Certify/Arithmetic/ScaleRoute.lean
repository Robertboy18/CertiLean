/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Tactic.Certify.Arithmetic.WarmResult
import CertiLean.Tactic.Certify.OnceInitNested
import CertiLean.Tactic.Certify.CallRoute

namespace CertiLean.Tactic.Certify
open Lean Meta Elab

/-- Recover the constant from a checked initialization theorem and connect
the emitted arithmetic call to the projected source function by reduction. -/
def Scale.build? (context : Module.Context) (name : Name) : Term.TermElabM (Option (Expr × Expr)) := do
  let j :: _ := context.members | return none
  let some root := context.evaluation.definitions[j]? | return none
  let .code (.let _ (.let op (.return result))) := root.declaration.value | return none
  let .fap callee _ := op.value | return none
  unless result == op.fvarId do return none
  let operation ← match callee with
    | ``Int.mul => pure (mkConst ``Scale.Op.mul)
    | ``Int.tdiv => pure (mkConst ``Scale.Op.tdiv)
    | ``Int.ediv => pure (mkConst ``Scale.Op.ediv)
    | _ => return none
  let closed := mkConst name
  let t ← inferType closed
  unless t.isAppOfArity ``CertiLean.EndToEnd.ContractOnceClosedCellRuns 10 do return none
  let args := t.getAppArgs
  let cell := (mkApp args[5]! (toExpr Name.anonymous)).headBeta
  unless cell.isAppOfArity ``CertiLean.Runtime.Value.tagged 1 do return none
  let some n ← getNatValue? cell.appArg! | return none
  unless 0 < n && n < 2^31 do return none
  let factor := mkApp (mkConst ``Int.ofNat) (mkNatLit n)
  let decl ← Calls.declarationLean context.f
  let .forallE _ arg _ _ ← inferType decl | return none
  let wrapper ← numberConstructor? arg
  unless (← whnf ((wrapper.map Prod.fst).getD arg)).isConstOf ``Int do return none
  withLocalDeclD `x (mkConst ``Int) fun x => do
    let a := (wrapper.map fun (_, build) => mkApp build x).getD x
    let some i ← integerField? (mkApp decl a) | return none
    unless ← isDefEq i (mkApp2 (mkConst callee) x factor) do return none
    let proj ← mkLambdaFVars #[x] i
    let expected := mkAppN (mkConst ``Scale.WarmReturns)
      #[args[0]!, args[1]!, args[2]!, args[4]!, args[3]!, args[5]!, args[7]!, operation, factor, proj]
    let P ← Term.exprToSyntax proj
    let O ← Term.exprToSyntax operation
    let C ← Term.exprToSyntax factor
    let H ← Term.exprToSyntax closed
    let proof ← Term.elabTermEnsuringType (← `(term| by
      refine Scale.run $H $O $C $P (by decide) (by decide) (fun _ => rfl) ?_ ?_ ?_
      · exact fun n => .cons (.tagged _ _ rfl) .nil
      · exact fun _ _ _ => .cons rfl .nil
      · intro x s
        refine ⟨_, ?final, rfl, ?exec⟩
        case exec =>
          refine .letStep (.fullApply .nil (CertiLean.Source.closedCall_prim
            (Scale.readTag (by rfl)))) ?_
          refine .letStep (.fullApply (.cons (.fvar rfl) (.cons (.fvar rfl) .nil))
            (CertiLean.Source.closedCall_prim (CertiLean.Runtime.Primitives.withWarmCells_of_call
              (by rfl) (Scale.Op.prim $O (c := $C) (by decide) (by decide) $P (fun _ => rfl) x _)))) ?_
          refine .return ?_
          rfl)) expected
    Term.synthesizeSyntheticMVarsNoPostponing
    let proof ← instantiateMVars proof
    if proof.hasMVar then throwError "incomplete proof"
    return some (expected, proof)

end CertiLean.Tactic.Certify
