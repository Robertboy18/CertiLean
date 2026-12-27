/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Arithmetic.WarmResult
public import CertiLean.Tactic.Certify.Call.Route
public import CertiLean.Tactic.Certify.Once.InitNested

/-!
# The warm-return theorem of the `Int` scaling route

`Scale.build?` states and proves `Scale.WarmReturns` for the root of a module from its checked
initialization theorem `name` (`ContractOnceClosedCellRuns`). It takes a root whose LCNF body reads
a closed term, applies `Int.mul`, `Int.tdiv` or `Int.ediv` (`Scale.Op`) to the parameter and the
value read and returns the result; whose cell value in the statement of `name` is a tagged `n` with
`0 < n < 2 ^ 31`, the constant `c = n`; and whose Lean definition, on `Int` or on a single-field
structure over `Int` (`numberConstructor?`), has as integer field of its result (`integerField?`) a
term definitionally equal to `op x c`, which gives the projection `f`. The proof is `Scale.run`,
with the source run of the body checked by `rfl`. It returns `none` when the shape of the body (two
`let`s, the second a call of one of these functions, and the return of its result), the statement
of `name` or the source equation do not match, and throws an error when the proof of a body of that
shape fails. `Tactic.Certify.ContractCells` adds the result as `f.certified.returns_warm`.
-/

public meta section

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
