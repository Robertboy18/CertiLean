/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Closure.Reached
public import CertiLean.EndToEnd.Closing.Scalar.ShapedReached
public import CertiLean.EndToEnd.Closing.StaticsReached
public import CertiLean.EndToEnd.Closing.Warm.StaticReached
public import CertiLean.Tactic.Certify.Counted.Pointed
public import CertiLean.Tactic.Certify.Decision

/-!
# The counted warm claims from the memories reached from an initial world with statics

The once and line routes prove a counted warm claim over the stored values of their statics,
`∀ value typed, EndToEnd.WarmCountedRefines …` or `… EndToEnd.WarmCountedRefinesAt …`, and the
counted read route a counted module claim `∀ value typed, Closing.WarmModuleCountedRefinesAt …`,
from every caller whose memory is related to the source state at reserved blocks and has its counts
(`CountsReady 0`). Each head `H` has the corollary `H.staticReached`
(`EndToEnd/Closing/Warm/StaticReached.lean`): the same run from every memory reached from an
initial world with statics by emitted closure placements, constructor objects and stores into
the reserved blocks, at reserved blocks that are pointer blocks of the statics or valid blocks of
no object of the world (`EndToEnd.WarmCountedStaticReachedAt`,
`Closing.WarmModuleCountedStaticReachedAt`), where the relation and the counts
hold (`EndToEnd.ClosureStaticReached.ready`). The run check routes prove a counted statics claim
`∀ value typed, StaticsCountedRefines …` or `… TaggedStaticsCountedRefines …` from an entry
headroom, whose corollary `H.staticReached` (`EndToEnd/Closing/StaticsReached.lean`) needs the room
`1 + headroom < 2 ^ 31` for the counts of the reached memories (`ClosureEntryReached.room_fits`,
which the kernel decides at a numeral); so do the counted claims of the run check routes without
statics, `ArgumentsCountedRefines …` or `TaggedArgumentsCountedRefines …`
(`ArgumentsCountedStaticReachedAt`, `TaggedArgumentsCountedStaticReachedAt`). The shaped route
proves a counted scalar shaped claim, `CountedScalarShapedCallRefines …` or
`CountedScalarShapedModuleCallRefines …`, from headroom 0, whose corollary `H.staticReached`
(`EndToEnd/Closing/Scalar/ShapedReached.lean`, `CountedScalarShapedStaticReachedAt`) keeps the
premises on the arguments and on the scalar heap of the caller. `add?` adds the
corollary under the same binders, named after its source claim `n` as `n_reached`, at the
principal claim of the route.
-/

public meta section

namespace CertiLean.Tactic.Certify.WarmReached

open Lean Meta

/-- The heads of the counted warm claims, each with the corollary `staticReached`. -/
def heads : List Name :=
  [``CertiLean.EndToEnd.WarmCountedRefines, ``CertiLean.EndToEnd.WarmCountedRefinesAt,
    ``CertiLean.EndToEnd.Closing.WarmModuleCountedRefinesAt]

/-- The heads of the counted statics claims, each with the corollary `staticReached` at the
room of its entry headroom, the argument at index 10. -/
def countedHeads : List Name :=
  [``CertiLean.CompCert.V318.Concrete.Runtime.StaticsCountedRefines,
    ``CertiLean.CompCert.V318.Concrete.Runtime.TaggedStaticsCountedRefines]

/-- The heads of the counted claims without statics, each with the corollary `staticReached` at
the room of its entry headroom, the argument at index 7. -/
def argumentsHeads : List Name :=
  [``CertiLean.CompCert.V318.Concrete.Runtime.ArgumentsCountedRefines,
    ``CertiLean.CompCert.V318.Concrete.Runtime.TaggedArgumentsCountedRefines]

/-- The heads of the counted scalar shaped claims, each with the corollary `staticReached`. -/
def scalarHeads : List Name :=
  [``CertiLean.CompCert.V318.Concrete.Runtime.CountedScalarShapedCallRefines,
    ``CertiLean.CompCert.V318.Concrete.Runtime.CountedScalarShapedModuleCallRefines]

/-- Adds the theorem `name`, the claim `principal` from the memories reached from an initial
world with statics (`H.staticReached` at the head `H` of its statement after its leading
binders, at the room of the entry headroom for `countedHeads` and `argumentsHeads`), when that
statement is an application of one of `heads`, `countedHeads`, `argumentsHeads` or `scalarHeads`
under binders;
the name and the kernel's cost. `none` otherwise, and when the corollary does not elaborate
(the environment is then unchanged). An error when `name` is a constant already (a name
collision, which `certificateSuffixes` reserves) or the kernel rejects the corollary. -/
def add? (name principal : Name) : MetaM (Option (Name × KernelCost)) := do
  let env ← getEnv
  let some info := env.find? principal | return none
  let some head := info.type.consumeMData.getForallBody.consumeMData.getAppFn.constName?
    | return none
  let room? : Option Nat := if countedHeads.contains head then some 10
    else if argumentsHeads.contains head then some 7 else none
  let counted := room?.isSome
  unless heads.contains head || scalarHeads.contains head || counted do return none
  if env.contains name then
    throwError "{name} exists already; certify adds it as the claim {principal} from the reached \
      memories"
  let elaborated? ← do
    attemptOr (limits := false) (do
      let value ← forallTelescope info.type fun binders body => do
        let refines := mkAppN (mkConst principal (info.levelParams.map mkLevelParam)) binders
        let arguments ← if counted then
            match Counted.roomFits? (room?.bind (body.consumeMData.getAppArgs[·]?)) with
            | some fits => pure #[refines, fits]
            | none => throwError "no room at the entry headroom"
          else pure #[refines]
        mkLambdaFVars binders (← mkAppM (head ++ `staticReached) arguments)
      pure (some (value, ← instantiateMVars (← inferType value))))
      fun error => do
        claimFails name error
        return none
  let some (value, type) := elaborated? | return none
  let (kind, room, entry) := if counted then
      (if countedHeads.contains head then "counted statics claim" else "counted claim",
        ", with room for the increments of the entry headroom, \
        `EndToEnd.ClosureStaticReached.countsReady`", "`CountsReady` at the entry headroom")
    else (if scalarHeads.contains head then "counted scalar shaped claim" else "counted warm claim",
      "", "`CountsReady 0` at the entry")
  let cost ← addTheorem name type value
    s!"The {kind} `{principal}` holds from every memory reached from an initial \
      world with statics by emitted closure placements, constructor objects and stores into the \
      reserved blocks, at reserved blocks that are pointer blocks of the statics or valid blocks \
      of no object of the world (by `{head ++ `staticReached}`): every such memory is related to \
      its source state and has the counts (`EndToEnd.ClosureStaticReached.ready`{room}), so this \
      run keeps only the caller premise of `{principal}` on the memory. From any other memory \
      the claim is `{principal}`, under {entry}."
  return some (name, cost)

end CertiLean.Tactic.Certify.WarmReached
