/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Counted.Initial
public import CertiLean.EndToEnd.Closing.Counted.ReachedInitial
public import CertiLean.EndToEnd.Closing.HeaderShapedReached
public import CertiLean.EndToEnd.Closing.TableLayout
public import CertiLean.Tactic.Certify.Decision
public import CertiLean.Tactic.Closing.ArrayReached

/-!
# The shaped counted claims from the reached memories

The shaped route proves a counted claim at headroom 0 under a premise on the arguments at the
entry: `CountedShapedCallRefines`, `CountedTypedCallRefines`, `CountedTableTypedCallRefines` or a
module form of one of them, from every caller whose memory is `CountsReady 0`. Each head `H` has
the corollary `H.reachedRuns` (`EndToEnd/Closing/Shaped/Reached.lean`), whose implicit arguments the
claim fixes: the same run from every memory reached from the initial memory of the program by
emitted closure placements and constructor objects (`EndToEnd.CountedReachedRuns`), where the
counts and the state relation hold (`EndToEnd.ClosureEntryReached.ready`). The claims of the array
route (`arrayHeads`: `ArrayCallRefines`, `CountedArrayCallRefines`, their module and runtime forms
and the contract claims at the reads of the table) have the corollary `H.reachedRuns` too
(`Tactic/Closing/ArrayReached.lean`), where the ties of their caller conditions (the array,
string and thunk ties, and the MPZ tie of the contract claims) hold at the reached memories, with
no premise on the arguments. The shaped claims of the contract route at the inline-closure header
(`headerHeads`: `HeaderContractShapedCallRefines`, `HeaderContractTypedCallRefines`,
`HeaderNatArithShapedCallRefines` and the module forms) have the corollary `H.reachedRuns`
(`EndToEnd/Closing/HeaderShapedReached.lean`), where the counts and the MPZ tie of their caller
condition hold at the reached memories, with the premise on the arguments kept. `add?` adds it
named after its source claim `n` as `n_reached`, at `f.certified.refines`
(`f.certified.refines_reached`) and at the principal claim of the route.

The initial memory of the program is reached (`EndToEnd.ClosureEntryReached.initial`), so each
such claim `n_reached` holds from it (`EndToEnd.CountedReachedRuns.initialRuns` at the initial
world of no statics of the closing input, `initialWorld?`). When every parameter of the
declaration has a scalar type (`EndToEnd.scalarParameters`), the empty source heap of that memory
restricts no argument, and `addInitial?` adds that claim with the fact that the parameters are
scalars (`EndToEnd.ScalarEntry`) as `n_reached_initial`: the claim from the initial memory of the
program, with the reached fact proved.
-/

public meta section

namespace CertiLean.Tactic.Certify.ShapedReached

open Lean Meta
open CertiLean.CompCert.V318.Concrete.Runtime

/-- Add the checked typed layout corollary alongside the general typed claim.
The single-body and module proofs choose their own argument map to Clight. -/
def addLayout? (name principal : Name) : MetaM (Option (Name × KernelCost)) := do
  let some info := (← getEnv).find? principal | return none
  let some head := info.type.consumeMData.getAppFn.constName? | return none
  let recursive := [``TableTypedModuleCallRefines, ``CountedTableTypedCallRefines,
    ``CountedTableTypedModuleCallRefines, ``CertiLean.EndToEnd.HeaderContractTypedCallRefines].contains head
  unless recursive || [``TypedModuleCallRefines, ``CountedTypedCallRefines,
      ``CountedTypedModuleCallRefines].contains head do return none
  let (proof, layout, lemma) ← if recursive then do
      let reached ← mkAppM (head ++ `reachedRuns) #[mkConst principal]
      let proof ← mkAppM ``CertiLean.EndToEnd.CountedReachedRuns.onTableInputs #[reached]
      pure (proof, "TableInputs.layout", "TableInputs.ofTypes")
    else do
      let proof ← mkAppM (head ++ `layoutRuns) #[mkConst principal]
      pure (proof, "TypedInputs.layout", "TypedInputs.represents")
  let type ← instantiateMVars (← inferType proof)
  let cost ← addTheorem name type proof
    s!"The typed claim `{principal}` on reached memories at arguments built by \
      `Runtime.{layout}` without a representation premise. The layout proof \
      `Runtime.{lemma}` supplies it from the constructor choices and fields."
  return some (name, cost)

/-- The heads of the shaped counted claims, each with the corollary `reachedRuns`. -/
def heads : List Name :=
  [``CountedShapedCallRefines, ``CountedShapedModuleCallRefines, ``CountedTypedCallRefines,
    ``CountedTypedModuleCallRefines, ``CountedTableTypedCallRefines,
    ``CountedTableTypedModuleCallRefines]

/-- The heads of the claims of the array route, each with the corollary `reachedRuns`. -/
def arrayHeads : List Name :=
  [``CertiLean.EndToEnd.ArrayCallRefines, ``CertiLean.EndToEnd.ArrayModuleCallRefines,
    ``CertiLean.EndToEnd.ArrayCallRefinesAt, ``CertiLean.EndToEnd.ArrayModuleCallRefinesAt,
    ``CertiLean.EndToEnd.CountedArrayCallRefines,
    ``CertiLean.EndToEnd.CountedArrayModuleCallRefines,
    ``CertiLean.EndToEnd.CountedArrayCallRefinesAt,
    ``CertiLean.EndToEnd.CountedArrayModuleCallRefinesAt,
    ``CertiLean.EndToEnd.ArrayContractCallRefines,
    ``CertiLean.EndToEnd.HeaderArrayContractCallRefines,
    ``CertiLean.EndToEnd.ArrayContractCallRefinesAt]

/-- The heads of the shaped claims of the contract route at the inline-closure header, each with
the corollary `reachedRuns`. -/
def headerHeads : List Name :=
  [``CertiLean.EndToEnd.HeaderContractShapedCallRefines,
    ``CertiLean.EndToEnd.HeaderContractShapedModuleCallRefines,
    ``CertiLean.EndToEnd.HeaderContractTypedCallRefines,
    ``CertiLean.EndToEnd.HeaderNatArithShapedCallRefines,
    ``CertiLean.EndToEnd.HeaderNatArithShapedModuleCallRefines]

/-- Adds the theorem `name`, the claim `principal` from the reached memories (`H.reachedRuns` at
the head `H` of its statement), when that statement is an application of one of `heads`,
`arrayHeads` or `headerHeads`;
the name and the kernel's cost. `none` otherwise, and when the corollary does not elaborate (the
environment is then unchanged). An error when `name` is a constant already (a name collision,
which `certificateSuffixes` reserves) or the kernel rejects the corollary. -/
def add? (name principal : Name) : MetaM (Option (Name × KernelCost)) := do
  let env ← getEnv
  let some info := env.find? principal | return none
  let some head := info.type.consumeMData.getAppFn.constName? | return none
  let array := arrayHeads.contains head
  let header := headerHeads.contains head
  unless heads.contains head || array || header do return none
  if env.contains name then
    throwError "{name} exists already; certify adds it as the claim {principal} from the reached \
      memories"
  let elaborated? ← do
    attemptOr (limits := false) (do
      let value ← mkAppM (head ++ `reachedRuns) #[mkConst principal]
      pure (some (value, ← instantiateMVars (← inferType value))))
      fun error => do
        claimFails name error
        return none
  let some (value, type) := elaborated? | return none
  let reached := s!"holds from every memory reached from the initial memory of the program by \
    emitted closure placements and constructor objects (`EndToEnd.CountedReachedRuns`, by \
    `{head ++ `reachedRuns}`): every such memory is related to its source state and has the \
    counts (`EndToEnd.ClosureEntryReached.ready`), and the memory invariant is derived there \
    under the restriction of the construction histories to those placements and objects"
  let cost ← addTheorem name type value <| if array then
      s!"The claim of the array route `{principal}` {reached}, where the ties of its caller \
        condition hold, with no premise on the arguments. From any other memory the claim is \
        `{principal}`, under its caller condition at the entry."
    else if header then
      s!"The shaped claim of the contract route `{principal}` {reached}, where the counts and the \
        MPZ tie of its caller condition hold, with the premise of `{principal}` on the arguments \
        at the entry. From any other memory the claim is `{principal}`, under its caller \
        condition at the entry."
    else
      s!"The shaped counted claim `{principal}` {reached}, with the premise of `{principal}` on \
        the arguments at the entry. From any other memory the claim is `{principal}`, under \
        `CountsReady 0` at the entry."
  return some (name, cost)

/-- The initial world of no statics at the initial memory of the program `program` of a claim,
read off the form of `program` after unfolding at most `fuel` constant definitions:
`Closing.Input.emptyInitialWorld input` at `Closing.Input.program input` and
`Closing.Input.emptyInitialWorld_header input inline` at `Closing.Input.headerProgram input
inline`; `none` at any other form. -/
def initialWorld? (program : Expr) : Nat → MetaM (Option Expr)
  | 0 => return none
  | fuel + 1 => do
    let program := program.consumeMData
    match program.getAppFn.constName?, program.getAppArgs with
    | some ``EndToEnd.Closing.Input.program, #[input] =>
        return some (mkApp (mkConst ``EndToEnd.Closing.Input.emptyInitialWorld) input)
    | some ``EndToEnd.Closing.Input.headerProgram, #[input, inline] =>
        return some
          (mkApp2 (mkConst ``EndToEnd.Closing.Input.emptyInitialWorld_header) input inline)
    | some name, #[] =>
        match (← getEnv).find? name with
        | some (.defnInfo info) => initialWorld? info.value fuel
        | _ => return none
    | _, _ => return none

/-- Adds the theorem `name`, the claim `reached` at the reached memories from the initial memory
of the program, when `scalar` holds (every parameter of the declaration has a scalar type, the
value of `EndToEnd.scalarParameters` at its parameters), the statement of `reached` is, under
its leading binders (the ghost of the array heads), an application of
`EndToEnd.CountedReachedRuns`, and its program is the program of a closing input
(`initialWorld?`): at every value of those binders, `EndToEnd.ScalarEntry` of the declaration and
`EndToEnd.CountedReachedInitialRuns`, by `EndToEnd.CountedReachedRuns.initialRuns` at the initial
world of no statics of the input, beside the fact that the parameters are scalars, which the
kernel checks by evaluating `EndToEnd.scalarParameters` at the declaration. The name and the
kernel's cost; `none` otherwise. An error when `name` is a constant already (a name collision,
which `certificateSuffixes` reserves) or the kernel rejects the claim. -/
def addInitial? (name reached : Name) (scalar : Bool) : MetaM (Option (Name × KernelCost)) := do
  unless scalar do return none
  let env ← getEnv
  let some info := env.find? reached | return none
  let built ← forallTelescope info.type fun binders type => do
    let type := type.consumeMData
    unless type.isAppOfArity ``EndToEnd.CountedReachedRuns 9 do return none
    let arguments := type.getAppArgs
    let some found ← initialWorld? arguments[0]! 4 | return none
    let initialType := mkAppN (mkConst ``EndToEnd.CountedReachedInitialRuns) arguments
    let initialValue := mkAppN (mkConst ``EndToEnd.CountedReachedRuns.initialRuns)
      (arguments ++ #[found, mkAppN (mkConst reached) binders])
    let entryType := mkApp2 (mkConst ``EndToEnd.ScalarEntry) arguments[6]! initialType
    let some (scalarsType, _) := (← unfoldDefinition? entryType).bind (·.and?)
      | throwError "shaped reached: unexpected statement of ScalarEntry"
    let entryValue := mkApp4 (mkConst ``And.intro) scalarsType initialType
      (← mkEqRefl (mkConst ``Bool.true)) initialValue
    return some (← mkForallFVars binders entryType, ← mkLambdaFVars binders entryValue)
  let some (entryType, entryValue) := built | return none
  if env.contains name then
    throwError "{name} exists already; certify adds it as the claim {reached} from the initial \
      memory"
  let cost ← addTheorem name entryType entryValue
    s!"The claim `{reached}` holds from the initial memory of the program: that memory is \
      reached (`EndToEnd.ClosureEntryReached.initial`), at the initial world of no statics of \
      the input (`EndToEnd.CountedReachedInitialRuns`, by \
      `EndToEnd.CountedReachedRuns.initialRuns`). Every parameter of the declaration has a \
      scalar type (`EndToEnd.ScalarEntry`, `EndToEnd.scalarParameters` evaluated by the kernel), \
      so every argument is a scalar and the empty source heap of that memory restricts no \
      argument. From any other memory the claim is `{reached}`."
  return some (name, cost)

/-- The claim `reached?` at the reached memories, when there is one, and then its claim from the
initial memory of the program `n_reached_initial` (`addInitial?` at `scalar`, whether every
parameter of the declaration has a scalar type) when certify adds it: the names and the kernel's
costs of the claims at the reached memories that certify adds for one source claim. -/
def withInitial (scalar : Bool) :
    Option (Name × KernelCost) → MetaM (Array (Name × KernelCost))
  | none => return #[]
  | some (name, cost) => do
    let initial? ← addInitial? (name.appendAfter "_initial") name scalar
    return #[(name, cost)] ++ initial?.toArray

end CertiLean.Tactic.Certify.ShapedReached
