/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import CertiLean.Tactic.Certify.Calls.OfBitVec
public meta import CertiLean.Tactic.Certify.Nat.ToIntCalls

public import CertiLean.EndToEnd.Rows.NatArithJoin
public import CertiLean.Tactic.Certify.Calls.OfBitVec
public import CertiLean.Tactic.Certify.Contract.Nodes
public import CertiLean.Tactic.Certify.Contract.Shaped
public import CertiLean.Tactic.Certify.Join.ShapedCalls
public import CertiLean.Tactic.Certify.Nat.ArithCalls
public import CertiLean.Tactic.Certify.Nat.ToIntCalls

/-!
# The contract route of bodies with join points, object `cases` and calls in the tactic

The terms of the closing theorems `Closing.Input.CalleeEntryReady.joinContractDataRefines_linked`
and `Closing.Input.CalleeEntryReady.joinNatArithDataRefines_linked` for `certilean`, for a
body of the shaped join route with call `let`s whose calls outside the header rows are calls of
the comparisons of the contract registry (`Calls.contractNodes`) and of the Nat arithmetic of
`lean.h` (`Calls.natArithNode?`):

* `comparisonSelection`: the contract selection of the comparisons of a list of nodes alone (no
  `ofNat`, `ofInt` or `ofBitVec` function) and its slices `Closing.ContractSelection.Slices`;
* `contractTerms`: the closing theorem, the first without Nat arithmetic nodes and the second with
  them, and its leading arguments, from the input to the call table, over the function map
  `Closing.Input.contractCellFunctions` with no `Int.ofNat` and no once cells
  (`ContractShaped.functionsE`), whose further map is `NatArithRun.selectedFunctions` of the kinds
  of the Nat arithmetic nodes (`Calls.natArithSelection`) when there are such nodes;
* `contractCheckE`: the `let` check of the closing theorem at those arguments, `joinStepCheck` of
  the contract profile `BodyProfile.headerContractOver`, read off the theorem's statement;
* `contractClaim`: the claim `HeaderContractShapedCallRefines` or
  `HeaderNatArithShapedCallRefines` and its proof, at the body facts `callsBodyE` of that check;
* `comparisonNodes`, `natArithNodes` and `calleeNodes`: the comparison and Nat arithmetic nodes
  of the lowered file for the calls of a body outside the header rows;
* `callsCandidate`: a body with no object `cases` on a parameter that has join points or reads
  scalar or `usize` fields and calls such a comparison or Nat arithmetic, which the route then
  takes at the empty shape context;
* `readsCandidate`: the second kind, which the contract route at the inline-closure header leaves
  to this route.

It is meta code and states no theorem itself.
-/

public meta section

namespace CertiLean.Tactic.Certify.JoinShaped

open Lean Meta
open CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime

/-- The contract selection of the comparisons of `nodes` alone over the program `program` with
the distinct definition names `namesNodup` (`Calls.contractSelection`, with the `ofNat`, `ofInt`
and `ofBitVec` selections of no node), as `Closing.ContractSelection.mk`, and the proof of its
`Closing.ContractSelection.Slices` at `program`. With `ofNat` the identifiers of the comparisons
that no node selects are those of the LP64 header, so that the selection exists without a
comparison node. -/
def comparisonSelection (nodes : List Calls.ContractNode) (program namesNodup : Expr)
    (ofNat : Bool := false) : MetaM (Expr × Expr) := do
  let (selected, ids, slices) ← Calls.contractSelection nodes program namesNodup ofNat
  let (ofNatSelected, ofNatIds, ofNatSlices) ← Calls.ofNatSelection [] program namesNodup
  let (ofIntSelected, ofIntIds, scalarToInt64, ofIntSlices) ←
    Calls.ofIntSelection [] program namesNodup
  let (ofBitVecSelected, ofBitVecIds, ofBitVecMk, decIds, ofBitVecSlices) ←
    Calls.noOfBitVecSelection program
  let selection := mkAppN (mkConst ``Closing.ContractSelection.mk)
    #[selected, ids, ofNatSelected, ofNatIds, ofIntSelected, ofIntIds, scalarToInt64,
      ofBitVecSelected, ofBitVecIds, ofBitVecMk, decIds]
  return (selection, mkAppN (mkConst ``Closing.ContractSelection.Slices.mk)
    #[selection, program, slices, ofNatSlices, ofIntSlices, ofBitVecSlices])

/-- The closing theorem of the route and its arguments before the body facts, at the input
`inputE` evaluated with the inline-closure header (`inlineE`), the shape context `shapesE`, the
entry readiness `readyE`, the links `linksE` with their proof `linkedE`, the comparisons of
`nodes` and the Nat arithmetic nodes `natNodes` with the distinct definition names `namesNodup`
and the header targets `headerTargets` (a function of the program and the function map). The
theorem is `Closing.Input.CalleeEntryReady.joinContractDataRefines_linked` when `natNodes` is
empty and `Closing.Input.CalleeEntryReady.joinNatArithDataRefines_linked` otherwise, whose further
arguments are the kinds of `natNodes` and their slices (`Calls.natArithSelection`). The call table
is `BodyModule.ofTargets` of the header targets, the targets of the comparisons
(`Calls.ContractNode.targets`) and those of the Nat arithmetic nodes
(`Calls.NatArithNode.targets`) over the function map `ContractShaped.functionsE` of the selection
`comparisonSelection` without `Int.ofNat`, with the further map `NatArithRun.selectedFunctions` of
those kinds when `natNodes` is not empty. -/
def contractTerms (inputE shapesE readyE inlineE linksE linkedE : Expr)
    (nodes : List Calls.ContractNode) (natNodes : List Calls.NatArithNode) (namesNodup : Expr)
    (headerTargets : Expr → Expr → List Expr) : MetaM (Name × Array Expr) := do
  let programE := mkApp (mkConst ``Closing.Input.program) inputE
  let (selectionE, slicedE) ← comparisonSelection nodes programE namesNodup !natNodes.isEmpty
  let (natSelectedE, natSlicedE) ← Calls.natArithSelection inputE natNodes
  let contractE ← ContractShaped.functionsE inputE linksE selectionE (mkConst ``Bool.false)
    Calls.natToIntIdsE
  let functionsE := if natNodes.isEmpty then contractE else
    mkAppN contractE.getAppFn (contractE.getAppArgs.set! 5
      (mkApp (mkConst ``Header.NatArithRun.selectedFunctions) natSelectedE))
  let targetsE ← mkListLit (mkApp2 (mkConst ``CallTarget) programE functionsE)
    (headerTargets programE functionsE ++
      nodes.flatMap (·.targets programE functionsE namesNodup) ++
      natNodes.flatMap (·.targets programE functionsE namesNodup))
  let moduleE := mkApp3 (mkConst ``BodyModule.ofTargets) programE functionsE targetsE
  let leading := #[inputE, shapesE, readyE, inlineE, linksE, linkedE, selectionE, slicedE,
    Calls.natToIntIdsE]
  return if natNodes.isEmpty then
      (``Closing.Input.CalleeEntryReady.joinContractDataRefines_linked, leading.push moduleE)
    else
      (``Closing.Input.CalleeEntryReady.joinNatArithDataRefines_linked,
        leading ++ #[natSelectedE, natSlicedE, moduleE])

/-- The `let` check of the closing theorem `theoremName` at the arguments `terms`
(`contractTerms`): the last argument of the type of its body facts
`Closing.Input.JoinShapedCallsBody`, `joinStepCheck` of `BodyProfile.headerContractOver` at the
call table. -/
def contractCheckE (theoremName : Name) (terms : Array Expr) : MetaM Expr := do
  let info ← getConstInfo theoremName
  let (binders, _, _) ← forallMetaTelescope info.type
  let some body := binders[terms.size]? |
    throwError "{theoremName} takes fewer arguments than its terms"
  for (binder, term) in binders.zip terms do
    binder.mvarId!.assign term
  return (← instantiateMVars (← inferType body)).appArg!

/-- The claim of the contract route of a join body and its proof, the closing theorem
`theoremName` at the arguments `terms` (`contractTerms`) and the body facts `callsBodyE` of
`contractCheckE` at the evaluation `evaluationBits` with its proof `evaluationBitsEq`. -/
def contractClaim (theoremName : Name) (terms : Array Expr)
    (evaluationBits evaluationBitsEq : Expr) : MetaM (Expr × Expr) := do
  let checkE ← contractCheckE theoremName terms
  let (_, bodyE) := callsBodyE terms[0]! terms[1]! checkE evaluationBits evaluationBitsEq
  let value := mkAppN (mkConst theoremName) (terms.push bodyE)
  return (← instantiateMVars (← inferType value), value)

/-- The comparison nodes of the lowered file of `evaluation` at the input `inputE` evaluated with
the inline-closure header (`Calls.contractNodes`) that the callees `untargeted` name
(`Calls.ContractNode.names`), when every name of `untargeted` is one of theirs; otherwise none. -/
def comparisonNodes (evaluation : Evaluation) (inputE : Expr) (untargeted : List Name) :
    MetaM (List Calls.ContractNode) := do
  if untargeted.isEmpty then return []
  let nodes := (← Calls.contractNodes evaluation inputE true).filter
    (·.names.any untargeted.contains)
  return if untargeted.all fun name => nodes.any (·.names.contains name) then nodes else []

/-- The Nat arithmetic nodes of the lowered file of `evaluation` at the input `inputE` evaluated
with the inline-closure header, whose distinct definition names are `namesNodupE`
(`Calls.natArithNode?`), of the kinds of which the callees `untargeted` name an operation
(`Calls.natArithNames`). -/
def natArithNodes (evaluation : Evaluation) (inputE namesNodupE : Expr)
    (untargeted : List Name) : MetaM (List Calls.NatArithNode) :=
  EmitC.NatArithClight.Kind.all.filterMapM fun kind =>
    if (Calls.natArithNames kind).any untargeted.contains then
      Calls.natArithNode? evaluation inputE namesNodupE true kind
    else pure none

/-- The Nat arithmetic nodes (`natArithNodes`) and the comparison nodes (`comparisonNodes`) of the
lowered file of `evaluation` at the input `inputE` evaluated with the inline-closure header, whose
distinct definition names are `namesNodupE`, for the callees `untargeted` outside the header rows:
the comparison nodes are those of the callees that no Nat arithmetic node names, and both lists
are empty when some such callee is not named by a comparison node (or `untargeted` is empty). -/
def calleeNodes (evaluation : Evaluation) (inputE namesNodupE : Expr) (untargeted : List Name) :
    MetaM (List Calls.NatArithNode × List Calls.ContractNode) := do
  let natNodes ← natArithNodes evaluation inputE namesNodupE untargeted
  let rest := untargeted.filter fun name =>
    !natNodes.any fun node => (Calls.natArithNames node.kind).contains name
  let nodes ← comparisonNodes evaluation inputE rest
  return if rest.isEmpty || !nodes.isEmpty then (natNodes, nodes) else ([], [])

/-- Whether the definition `f` of the evaluation `compiled?` under `Config.lp64` is a body of the
join route with call `let`s at no claim: it has the parameters of the callee route and no object
`cases` on a parameter (`claims?` gives no claim), and either it declares a join point and calls a
Nat arithmetic operation of `lean.h` (`Calls.natArithNames`) or a comparison of the contract
registry (`ContractShaped.comparisonNames`) (`Module.codeCalls`), which only `contractTerms`
targets, or it declares no join point, reads a scalar or `usize` field (`reads`) and calls such a
comparison or such a Nat arithmetic operation: the `let` check of the contract and Nat arithmetic
routes with field reads takes those reads, and the validator of the call route takes no field
read. -/
def callsCandidate (compiled? : Option (Except Evaluation.Error Evaluation)) (f : Name) :
    MetaM Bool := do
  let some (.ok evaluation) := compiled? | return false
  let some definition := evaluation.definitions.find? (·.declaration.name == f) | return false
  let .code code := definition.declaration.value | return false
  let parameters := definition.declaration.params
  unless (calleeParameterRejection parameters.toList).isNone do return false
  let joinFree := CodeJoinFree.check code
  unless !joinFree || reads code do return false
  let some [] ← claims? parameters code | return false
  let calls := Module.codeCalls code
  let compares := calls.any fun name => ContractShaped.comparisonNames.contains (some name)
  let arithmetic := calls.any fun name =>
    EmitC.NatArithClight.Kind.all.any fun kind => (Calls.natArithNames kind).contains name
  return compares || arithmetic

/-- Whether `callsCandidate` holds for the definition `f` of the evaluation `compiled?` with a body
that declares no join point: such a body reads a scalar or `usize` field, which the validator of
the contract route at the inline-closure header (`ContractHeader.candidate`) does not take, so the
selection leaves it to the join route (`Verdict.routeFlagsWithRoots`). -/
def readsCandidate (compiled? : Option (Except Evaluation.Error Evaluation)) (f : Name) :
    MetaM Bool := do
  let some (.ok evaluation) := compiled? | return false
  let some definition := evaluation.definitions.find? (·.declaration.name == f) | return false
  let .code code := definition.declaration.value | return false
  unless CodeJoinFree.check code do return false
  callsCandidate compiled? f

end CertiLean.Tactic.Certify.JoinShaped
