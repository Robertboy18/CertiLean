/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Counted.Initial
public import CertiLean.EndToEnd.Closing.Counted.Placement
public import CertiLean.EndToEnd.Closing.Counted.Trees
public import CertiLean.Tactic.Certify.Answers
public import CertiLean.Tactic.Certify.Module

/-!
# The claims of the counted route from the initial memory

The counted route proves a counted claim: `EndToEnd.EntryCountedRefines`, or one of its module
forms `ModuleEntryCountedRefines`, `ModuleEntryCountedRefinesAt` and
`ModuleEntryCountedRefinesWith`, from every caller whose memory is `CountsReady`. Each head `H`
has the corollary `H.initialRuns`, whose implicit arguments are those of `H` in order: the claim
holds from the initial memory of the program and the empty source heap
(`EntryCountedInitialRuns`, `ModuleEntryCountedInitialRunsWith`), at the world
`Closing.Input.emptyInitialWorld` of the input (`Closing.Input.emptyInitialWorld_header` for the
program checked against the inline-closure header). `addClaims` adds, for every function of the
route:

* when every parameter has a scalar type (`EndToEnd.scalarParameters`): `f.certified.counted`, the
  counted claim, and `f.certified.refines`, the claim from the initial memory with the fact that
  the parameters are scalars (`EndToEnd.ScalarEntry`, which the kernel checks by evaluating
  `scalarParameters` at the declaration). Every argument of such an entry is a scalar, so the
  empty source heap restricts no argument: a claim by compiler IR → C refinement with no premise;
* otherwise: `f.certified.refines`, the counted claim, `f.certified.refines_initial`, the claim from
  the initial memory and the empty source heap, and `f.certified.refines_reached`, the run from
  every memory reached from the initial memory by emitted closure placements and constructor
  objects (`EndToEnd.CountedReachedRuns`, by `H.reachedRuns`, whose implicit arguments the counted
  claim fixes). An object argument of the runs of `refines_initial` is an address with no object,
  so that claim is by compiler IR → C refinement under the premise that the source heap is empty at the entry. The
  reached memories have the counts and the state relation (`ClosureEntryReached.ready`), so
  `refines_reached` holds there with the memory invariant derived under that restriction of the
  construction histories; from any other memory the claim is `refines`. At object signatures
  (`treeParameters`), `refines_trees` constructs the caller memory and arguments for every
  forest of buildable trees. With `certified.callerHeaps` (enabled in the CLI),
  `refines_placed` also permits caller allocations of
  opaque objects with count stores among the constructors and closures.
-/

@[expose] public meta section

namespace CertiLean.Tactic.Certify

register_option certified.callerHeaps : Bool := {
  defValue := false
  descr := "also construct caller heaps for counted entries, as in the certify CLI"
}

namespace Counted

open Lean Meta Elab
open Lean.Compiler.LCNF
open CertiLean.EndToEnd

/-- Adds `refinesName` as `ScalarEntry declarationE initialType`, documented by `doc`, from the
proof `initialValue` of the claim `initialType`: beside the claim, the fact that every parameter
of the declaration `declarationE` has a scalar type, which the kernel checks by evaluating
`scalarParameters` at the declaration. The kernel's heartbeats. -/
def addScalarEntry (hooks : Module.Hooks) (refinesName : Name)
    (declarationE initialType initialValue : Expr) (doc : String) : TermElabM Nat := do
  let refinesType := mkApp2 (mkConst ``ScalarEntry) declarationE initialType
  let some (scalarsType, _) := (← unfoldDefinition? refinesType).bind (·.and?)
    | throwError "counted: unexpected statement of ScalarEntry"
  hooks.addTheorem refinesName refinesType
    (mkApp4 (mkConst ``And.intro) scalarsType initialType (← mkEqRefl (mkConst ``Bool.true))
      initialValue)
    doc

/-- Add the tree claim when the kernel verifies the signature check of the corollary
`lemmaName` at the reached claim and the initial world. -/
def addTrees (hooks : Module.Hooks) (reachedName : Name) (foundE : Expr) (lemmaName : Name) :
    TermElabM (Array (Name × Nat)) := do
  let trees ← mkAppM lemmaName #[← Answers.constE reachedName, foundE]
  let .forallE _ signature _ _ ← inferType trees
    | throwError "counted: expected the tree parameter check"
  let some (_, check, _) := signature.eq?
    | throwError "counted: expected an equality for the tree parameters"
  let yes := mkConst ``Bool.true
  -- Take the prefix inside the macro scopes. Two initializers can differ only in
  -- their final scope, which must survive when we name a sibling theorem.
  let treesName := reachedName.modifyBase Name.getPrefix ++ `refines_trees
  unless ← kernelEqual treesName check yes do return #[]
  let value := mkApp trees (← mkEqRefl yes)
  let cost ← hooks.addTheorem treesName (← inferType value) value
    s!"For every forest of buildable argument trees, one per source parameter, \
      `EndToEnd.CountedTreeRuns` constructs the caller memory and both argument lists \
      from the initial world and gives the Clight call for each terminating run \
      (by `{lemmaName}` from `{reachedName}`)."
  return #[(treesName, cost)]

/-- The claims of the counted route for the function whose refinement theorem is `refinesName`
(`f.certified.refines`), from the counted claim `countedType`, an application of
`EndToEnd.EntryCountedRefines`, `ModuleEntryCountedRefines`, `ModuleEntryCountedRefinesAt` or
`ModuleEntryCountedRefinesWith` with all its arguments, and its proof `countedValue`, documented
by `doc`; `inputE` is the input of the function, `inline?` the proof that it is evaluated with the
inline-closure header when the claim is stated at `Closing.Input.headerProgram`, `declarationE`
its declaration and `scalar` whether every parameter has a scalar type (`scalarParameters`).
With `scalar`, `f.certified.counted` is the counted claim and `refines` is
`ScalarEntry declarationE` of the claim from the initial memory (`H.initialRuns` for the head
`H`); otherwise `refines` is the counted claim and `f.certified.refines_initial` the claim from the
initial memory, beside `f.certified.refines_reached`, the run from every memory reached from the
initial memory by emitted closure placements (`H.reachedRuns`). The names of the theorems with
the kernel's heartbeats of each. -/
def addClaims (hooks : Module.Hooks) (refinesName : Name) (scalar : Bool) (inputE : Expr)
    (inline? : Option Expr) (declarationE countedType countedValue : Expr) (doc : String) :
    TermElabM (Array (Name × Nat)) := do
  let ns := refinesName.modifyBase Name.getPrefix
  let some head := countedType.getAppFn.constName?
    | throwError "counted: unexpected claim {countedType}"
  let foundE := match inline? with
    | some inlineE => mkApp2 (mkConst ``Closing.Input.emptyInitialWorld_header) inputE inlineE
    | none => mkApp (mkConst ``Closing.Input.emptyInitialWorld) inputE
  let countedName := if scalar then ns ++ `counted else refinesName
  let counted ← hooks.addTheorem countedName countedType countedValue doc
  let initialValue := mkAppN (mkConst (head ++ `initialRuns))
    (countedType.getAppArgs ++ #[foundE, mkConst countedName])
  let initialType ← instantiateMVars (← inferType initialValue)
  let initialText := s!"from the initial memory of the program and the empty source heap \
    (`{initialType.getAppFn.constName!}`, by `{head ++ `initialRuns}` at the initial world with no \
    statics of the input)"
  if scalar then
    let refines ← addScalarEntry hooks refinesName declarationE initialType initialValue
      s!"Every parameter of the declaration has a scalar type (`EndToEnd.ScalarEntry`, \
        `EndToEnd.scalarParameters` evaluated by the kernel), and the counted claim \
        `{countedName}` holds {initialText}. Every argument of the parameter types is then a \
        scalar (`ParametersTyped.scalar_of_scalarParameters`), so the empty source heap \
        restricts no argument: compiler IR → C refinement with no premise."
    return #[(countedName, counted), (refinesName, refines)]
  let initialName := ns ++ `refines_initial
  let initial ← hooks.addTheorem initialName initialType initialValue
    s!"The counted claim `{refinesName}` holds {initialText}: compiler IR → C refinement under the premise \
      that the source heap is empty at the entry, so every object argument of these runs is an \
      address with no object. The claim from every caller whose memory has the counts is \
      `{refinesName}`."
  let reachedName := ns ++ `refines_reached
  let reachedValue ← mkAppM (head ++ `reachedRuns) #[mkConst refinesName]
  let reachedType ← instantiateMVars (← inferType reachedValue)
  let reached ← hooks.addTheorem reachedName reachedType reachedValue
    s!"The counted claim `{refinesName}` holds from every memory reached from the initial memory \
      of the program by emitted closure placements and constructor objects \
      (`EndToEnd.CountedReachedRuns`, by `{head ++ `reachedRuns}`): every such memory is related \
      to its source state and has the counts (`EndToEnd.ClosureEntryReached.ready`), so the \
      memory invariant is derived under the restriction of the construction histories to those \
      placements and objects: compiler IR → C refinement with no other premise at those memories. The initial \
      memory of the program is reached (`EndToEnd.ClosureEntryReached.initial` at \
      `Closing.Input.emptyInitialWorld`). From any other memory the claim is `{refinesName}`, \
      under `CountsReady 0` at the entry."
  let claims := #[(refinesName, counted), (initialName, initial), (reachedName, reached)]
  let claims := claims ++ (← addTrees hooks reachedName foundE ``CountedReachedRuns.treeRuns)
  unless certified.callerHeaps.get (← getOptions) do return claims
  -- The reached corollary supplies the exact source model and constant runtime
  -- of each entry head. Apply the placement lemma to the original counted proof.
  let #[program, runtimeMap, ids, prims, _, fn, decl, body, _] := reachedType.getAppArgs
    | throwError "counted: unexpected reached claim {reachedType}"
  let .lam _ _ (.lam _ _ runtime _) _ := runtimeMap
    | throwError "counted: expected a constant runtime map"
  let name := ns ++ `refines_placed
  let value := mkAppN (mkConst ``PlacedRuns.of_counted)
    #[program, runtime, ids, prims, fn, decl, body, mkConst refinesName]
  let cost ← hooks.addTheorem name (← inferType value) value
    s!"The counted claim `{refinesName}` from every `CountedPlacement`, including fresh \
      blocks of opaque objects initialized by count stores between constructor and closure \
      placements. At other memories `{refinesName}` requires `CountsReady 0`."
  return claims.push (name, cost)

/-- The name of the counted claim among the theorems `theorems` of the counted route for the
function whose refinement theorem is `refinesName`: `counted` beside it when the route added that
theorem (`addClaims` at an entry with scalar parameters), `refinesName` otherwise. -/
def countedName (refinesName : Name) (theorems : Array (Name × Nat)) : Name :=
  let counted := refinesName.modifyBase Name.getPrefix ++ `counted
  if theorems.any (·.1 == counted) then counted else refinesName

end Counted

end CertiLean.Tactic.Certify
