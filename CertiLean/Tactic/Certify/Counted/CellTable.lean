/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Closing.Route.SlotIndex
public import CertiLean.Tactic.Certify.ContractModule.Profile
public import CertiLean.Tactic.Certify.RunCheck

/-! # Generating checked slot, separation and distinctness proofs -/

public meta section

namespace CertiLean.Tactic.Certify.CountedRoute

open Lean Meta
open CertiLean.EndToEnd CertiLean.CompCert.V318.Concrete.Runtime

/-- The proof for a slot table uses the same definitions, cells and chunk
function as the premise. Index the type lookup only for the ordinary table. -/
private def indexedSlots (type : Expr) : MetaM Expr := do
  let some (_, check, _) := type.eq? | throwError "expected a cell definition check"
  let_expr OnceStatics.cellsDefinedCheck definitions cells chunk := check
    | throwError "unexpected cell check{indentExpr check}"
  let_expr OnceStatics.cellChunk entries := chunk
    | return mkApp4 (mkConst ``OnceStatics.of_indexedCells) definitions cells chunk RunCheck.trueRefl
  return mkApp4 (mkConst ``OnceStatics.of_indexedChunk) definitions cells entries RunCheck.trueRefl

/-- Instantiate the forward direction without running the indexed test in
the elaborator. Its reduction belongs to the kernel check of the proof. -/
private def byIndex (rule : Expr) : MetaM Expr := do
  let_expr Iff check goal := (← inferType rule) | throwError "expected an index equivalence"
  return mkApp4 (mkConst ``Iff.mp) check goal rule RunCheck.trueRefl

/-- Plans and ground tables use different separation checks. Only a plan
with explicit global positions benefits from the static pointer index. -/
private def indexedApart (type : Expr) : MetaM Expr := do
  let some (_, check, _) := type.eq? | return RunCheck.trueRefl
  let_expr StaticPlan.apartCheck plan items names cells := check | return RunCheck.trueRefl
  byIndex (mkApp4 (mkConst ``StaticPlan.indexedApart_iff) plan items names cells)

/-- Discharge the slot and distinctness premises of the chosen rule. Short
tables use direct reduction. Large tables share an index for each lookup. -/
def checkCellTable (rule : Expr) (before : Array Expr) (apart : Bool)
    (size : Nat) : MetaM (Array Expr) := do
  let direct := size < 8
  let defined ← if direct then pure RunCheck.trueRefl
    else indexedSlots (← ContractModule.binderAt rule before)
  let args := before.push defined
  let args ← if !apart then pure args else do
    let proof ← if direct then pure RunCheck.trueRefl
      else indexedApart (← ContractModule.binderAt rule args)
    pure (args.push proof)
  let needed ← ContractModule.binderAt rule args
  let distinct ← if direct then mkDecideProof needed else do
    let_expr List.Nodup _ names := needed | throwError "expected distinct cell names"
    byIndex (mkApp (mkConst ``EmitC.ToClight.namesNodupCheck_iff) names)
  let args := args.push distinct
  let needed ← ContractModule.binderAt rule args
  if direct then return args.push (← mkDecideProof needed)
  let_expr List.Nodup _ ids := needed | throwError "expected distinct identifiers"
  return args.push (mkApp2 (mkConst ``OnceStatics.distinctIdentifiers) ids RunCheck.trueRefl)

end CertiLean.Tactic.Certify.CountedRoute
