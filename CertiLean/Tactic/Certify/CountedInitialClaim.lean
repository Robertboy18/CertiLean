/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.CountedInitial
import CertiLean.Tactic.Certify.Module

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
  empty source heap restricts no argument: a claim at level 1 with no premise;
* otherwise: `f.certified.refines`, the counted claim, and `f.certified.refines_initial`, the claim
  from the initial memory and the empty source heap. An object argument of such a run is an
  address with no object, so that claim is at level 1 under the premise that the source heap is
  empty at the entry; the claim for every caller is `refines`.
-/

namespace CertiLean.Tactic.Certify.Counted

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
initial memory. The names of the theorems with the kernel's heartbeats of each. -/
def addClaims (hooks : Module.Hooks) (refinesName : Name) (scalar : Bool) (inputE : Expr)
    (inline? : Option Expr) (declarationE countedType countedValue : Expr) (doc : String) :
    TermElabM (Array (Name × Nat)) := do
  let ns := refinesName.getPrefix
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
        restricts no argument: claim level 1 with no premise."
    return #[(countedName, counted), (refinesName, refines)]
  let initialName := ns ++ `refines_initial
  let initial ← hooks.addTheorem initialName initialType initialValue
    s!"The counted claim `{refinesName}` holds {initialText}: claim level 1 under the premise \
      that the source heap is empty at the entry, so every object argument of these runs is an \
      address with no object. The claim from every caller whose memory has the counts is \
      `{refinesName}`."
  return #[(refinesName, counted), (initialName, initial)]

/-- The name of the counted claim among the theorems `theorems` of the counted route for the
function whose refinement theorem is `refinesName`: `counted` beside it when the route added that
theorem (`addClaims` at an entry with scalar parameters), `refinesName` otherwise. -/
def countedName (refinesName : Name) (theorems : Array (Name × Nat)) : Name :=
  let counted := refinesName.getPrefix ++ `counted
  if theorems.any (·.1 == counted) then counted else refinesName

end CertiLean.Tactic.Certify.Counted
