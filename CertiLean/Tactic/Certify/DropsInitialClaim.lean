/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.CountedInitialClaim
import CertiLean.Tactic.Header.DropsInitial

/-!
# The claims of the contract route with drops from the initial memory

The contract route of a module with count steps and drops (`Tactic.Certify.ContractModule`) proves
one of the claims `EndToEnd.CountedDropsModuleCallRefines`,
`HeaderCountedDropsModuleCallRefines`, `Closing.Input.CountedDropsNatArithModuleCallRefines`,
`HeaderCountedDropsNatArithModuleCallRefines` and `Closing.Input.CountedDropsNatCallModuleCallRefines`,
all forms of `CountedDropsModuleCallRefinesAtPrims`, from every caller whose memory is
`CountsReady` and tied to the ghost of the entry, on arguments that are big numbers where the
body needs them. `add` adds, for a function of the route:

* when every parameter has a scalar type (`EndToEnd.scalarParameters`): `f.certified.counted`, the
  claim from every such caller, and `f.certified.refines`, the claim from the initial memory of the
  program and the empty source heap with the fact that the parameters are scalars
  (`EndToEnd.ScalarEntry` of the form of the claim in `initialHeads`, by
  `CountedDropsModuleCallRefinesAtPrims.initialRuns` at the world
  `Closing.Input.emptyInitialWorld` of the input). Every argument of such an entry is a scalar, so
  the empty source heap restricts no argument: a claim at level 1 with no premise;
* otherwise: `f.certified.refines`, the claim from every such caller. At the empty source heap an
  object argument is no big number, so the route has no claim from the initial memory for it.
-/

namespace CertiLean.Tactic.Certify.DropsInitialClaim

open Lean Meta Elab
open CertiLean.EndToEnd

/-- The claims of the contract route with count steps and drops, each with its form from the
initial memory and the empty source heap (`CountedDropsModuleInitialRunsAtPrims` at the same
arguments). -/
def initialHeads : List (Name × Name) :=
  [(``CountedDropsModuleCallRefines, ``CountedDropsModuleInitialRuns),
    (``HeaderCountedDropsModuleCallRefines, ``HeaderCountedDropsModuleInitialRuns),
    (``Closing.Input.CountedDropsNatArithModuleCallRefines,
      ``CountedDropsNatArithModuleInitialRuns),
    (``HeaderCountedDropsNatArithModuleCallRefines, ``HeaderCountedDropsNatArithModuleInitialRuns),
    (``Closing.Input.CountedDropsNatCallModuleCallRefines, ``CountedDropsNatCallModuleInitialRuns)]

/-- The claims of the function whose refinement theorem is `refinesName` (`f.certified.refines`),
from the claim `type` of the contract route and its proof `proof`, documented by `doc`; `inputE`
is the input of the function, `declarationE` its declaration and `scalar` whether every parameter
has a scalar type (`scalarParameters`). When `scalar` holds and the head of `type` is in
`initialHeads`: `f.certified.counted` is the claim `type`, and `refines` is `ScalarEntry
declarationE` of the form of `type` from the initial memory and the empty source heap, by
`CountedDropsModuleCallRefinesAtPrims.initialRuns` at the arguments of the unfolded claim, the
kernel's evaluation of `scalarParameters`, `Closing.Input.emptyInitialWorld inputE` and
`counted`. Otherwise `refines` is the claim `type`. The names of the theorems with the kernel's
heartbeats of each. -/
def add (hooks : Module.Hooks) (refinesName : Name) (scalar : Bool)
    (inputE declarationE type proof : Expr) (doc : String) : TermElabM (Array (Name × Nat)) := do
  let initialHead? :=
    if scalar then type.getAppFn.constName?.bind (List.lookup · initialHeads) else none
  let some initialHead := initialHead?
    | return #[(refinesName, ← hooks.addTheorem refinesName type proof doc)]
  -- The arguments of `CountedDropsModuleCallRefinesAtPrims` of the claim: at most two unfoldings
  -- (through `CountedDropsContractModuleCallRefinesOver`).
  let mut atPrims := type
  for _ in [0:2] do
    unless atPrims.isAppOf ``CountedDropsModuleCallRefinesAtPrims do
      let some unfolded ← unfoldDefinition? atPrims
        | throwError "drops: unexpected claim {type}"
      atPrims := unfolded
  unless atPrims.isAppOfArity ``CountedDropsModuleCallRefinesAtPrims 9 do
    throwError "drops: unexpected claim {type}"
  let countedName := refinesName.getPrefix ++ `counted
  let counted ← hooks.addTheorem countedName type proof doc
  let initialType := mkAppN (mkConst initialHead) type.getAppArgs
  let initialValue := mkAppN (mkConst ``CountedDropsModuleCallRefinesAtPrims.initialRuns)
    (atPrims.getAppArgs ++ #[← mkEqRefl (mkConst ``Bool.true),
      mkApp (mkConst ``Closing.Input.emptyInitialWorld) inputE, mkConst countedName])
  let refines ← Counted.addScalarEntry hooks refinesName declarationE initialType initialValue
    s!"Every parameter of the declaration has a scalar type (`EndToEnd.ScalarEntry`, \
      `EndToEnd.scalarParameters` evaluated by the kernel), and the claim `{countedName}` holds \
      from the initial memory of the program and the empty source heap (`{initialHead}`, by \
      `CountedDropsModuleCallRefinesAtPrims.initialRuns` at the initial world with no statics of \
      the input). Every argument of the parameter types is then a scalar, so the empty source \
      heap restricts no argument: claim level 1 with no premise."
  return #[(countedName, counted), (refinesName, refines)]

end CertiLean.Tactic.Certify.DropsInitialClaim
