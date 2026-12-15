/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.JoinShapedCalls
import CertiLean.Tactic.Certify.ContractNodes
import CertiLean.Tactic.Certify.ContractShaped
import CertiLean.Tactic.Certify.NatToIntCalls
import CertiLean.Tactic.Certify.OfBitVecCalls
import CertiLean.EndToEnd.Closing.JoinContract

/-!
# The contract route of bodies with join points, object `cases` and calls in the tactic

The terms of the closing theorem `Closing.Input.CalleeEntryReady.joinContractDataRefines_linked`
for `certilean`, for a body of the shaped join route with call `let`s whose calls outside
the header rows are calls of the comparisons of the contract registry (`Calls.contractNodes`):

* `comparisonSelection`: the contract selection of the comparisons of a list of nodes alone (no
  `ofNat`, `ofInt` or `ofBitVec` function) and its slices `Closing.ContractSelection.Slices`;
* `contractTerms`: the leading arguments of the closing theorem, from the input to the call
  table, over the function map `Closing.Input.contractCellFunctions` with no `Int.ofNat`, no
  further functions and no once cells (`ContractShaped.functionsE`);
* `contractCheckE`: the `let` check of the closing theorem at those arguments, `joinStepCheck` of
  the contract profile `BodyProfile.headerContractOver`, read off the theorem's statement;
* `contractClaim`: the claim `HeaderContractShapedCallRefines` and its proof, at the body facts
  `callsBodyE` of that check.

It is meta code and states no theorem itself.
-/

namespace CertiLean.Tactic.Certify.JoinShaped

open Lean Meta
open CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime

/-- The contract selection of the comparisons of `nodes` alone over the program `program` with
the distinct definition names `namesNodup` (`Calls.contractSelection`, with the `ofNat`, `ofInt`
and `ofBitVec` selections of no node), as `Closing.ContractSelection.mk`, and the proof of its
`Closing.ContractSelection.Slices` at `program`. -/
def comparisonSelection (nodes : List Calls.ContractNode) (program namesNodup : Expr) :
    MetaM (Expr × Expr) := do
  let (selected, ids, slices) ← Calls.contractSelection nodes program namesNodup
  let (ofNatSelected, ofNatIds, ofNatSlices) ← Calls.ofNatSelection [] program namesNodup
  let (ofIntSelected, ofIntIds, scalarToInt64, ofIntSlices) ←
    Calls.ofIntSelection [] program namesNodup
  let (ofBitVecSelected, ofBitVecIds, ofBitVecMk, decIds, ofBitVecSlices) ←
    Calls.ofBitVecSelection [] program namesNodup
  let selection := mkAppN (mkConst ``Closing.ContractSelection.mk)
    #[selected, ids, ofNatSelected, ofNatIds, ofIntSelected, ofIntIds, scalarToInt64,
      ofBitVecSelected, ofBitVecIds, ofBitVecMk, decIds]
  return (selection, mkAppN (mkConst ``Closing.ContractSelection.Slices.mk)
    #[selection, program, slices, ofNatSlices, ofIntSlices, ofBitVecSlices])

/-- The arguments of `Closing.Input.CalleeEntryReady.joinContractDataRefines_linked` before the
body facts, at the input `inputE` evaluated with the inline-closure header (`inlineE`), the
shape context `shapesE`, the entry readiness `readyE`, the links `linksE` with their proof
`linkedE`, the comparisons of `nodes` with the distinct definition names `namesNodup` and the
header targets `headerTargets` (a function of the program and the function map): the call table
`BodyModule.ofTargets` of the header targets and the targets of the nodes
(`Calls.ContractNode.targets`) over the function map `ContractShaped.functionsE` of the selection
`comparisonSelection` without `Int.ofNat`. -/
def contractTerms (inputE shapesE readyE inlineE linksE linkedE : Expr)
    (nodes : List Calls.ContractNode) (namesNodup : Expr)
    (headerTargets : Expr → Expr → List Expr) : MetaM (Array Expr) := do
  let programE := mkApp (mkConst ``Closing.Input.program) inputE
  let (selectionE, slicedE) ← comparisonSelection nodes programE namesNodup
  let functionsE ← ContractShaped.functionsE inputE linksE selectionE (mkConst ``Bool.false)
    Calls.natToIntIdsE
  let targetsE ← mkListLit (mkApp2 (mkConst ``CallTarget) programE functionsE)
    (headerTargets programE functionsE ++
      nodes.flatMap (·.targets programE functionsE namesNodup))
  let moduleE := mkApp3 (mkConst ``BodyModule.ofTargets) programE functionsE targetsE
  return #[inputE, shapesE, readyE, inlineE, linksE, linkedE, selectionE, slicedE,
    Calls.natToIntIdsE, moduleE]

/-- The `let` check of `Closing.Input.CalleeEntryReady.joinContractDataRefines_linked` at the
arguments `terms` (`contractTerms`): the last argument of the type of its body facts
`Closing.Input.JoinShapedCallsBody`, `joinStepCheck` of `BodyProfile.headerContractOver` at the
call table. -/
def contractCheckE (terms : Array Expr) : MetaM Expr := do
  let info ← getConstInfo ``Closing.Input.CalleeEntryReady.joinContractDataRefines_linked
  let (binders, _, _) ← forallMetaTelescope info.type
  let some body := binders[terms.size]? |
    throwError "joinContractDataRefines_linked takes fewer arguments than its terms"
  for (binder, term) in binders.zip terms do
    binder.mvarId!.assign term
  return (← instantiateMVars (← inferType body)).appArg!

/-- The claim `HeaderContractShapedCallRefines` of the contract route of a join body and its
proof, `Closing.Input.CalleeEntryReady.joinContractDataRefines_linked` at the arguments `terms`
(`contractTerms`) and the body facts `callsBodyE` of `contractCheckE` at the evaluation
`evaluationBits` with its proof `evaluationBitsEq`. -/
def contractClaim (terms : Array Expr) (evaluationBits evaluationBitsEq : Expr) :
    MetaM (Expr × Expr) := do
  let checkE ← contractCheckE terms
  let (_, bodyE) := callsBodyE terms[0]! terms[1]! checkE evaluationBits evaluationBitsEq
  let value := mkAppN (mkConst ``Closing.Input.CalleeEntryReady.joinContractDataRefines_linked)
    (terms.push bodyE)
  return (← instantiateMVars (← inferType value), value)

end CertiLean.Tactic.Certify.JoinShaped
