/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.ShapedReached
import CertiLean.Tactic.Certify.Decision

/-!
# The shaped counted claims from the reached memories

The shaped route proves a counted claim at headroom 0 under a premise on the arguments at the
entry: `CountedShapedCallRefines`, `CountedTypedCallRefines`, `CountedTableTypedCallRefines` or a
module form of one of them, from every caller whose memory is `CountsReady 0`. Each head `H` has
the corollary `H.reachedRuns` (`EndToEnd/Closing/ShapedReached.lean`), whose implicit arguments the
claim fixes: the same run from every memory reached from the initial memory of the program by
emitted closure placements and constructor objects (`EndToEnd.CountedReachedRuns`), where the
counts and the state relation hold (`EndToEnd.ClosureEntryReached.ready`). `add?` adds it named
after its source claim `n` as `n_reached`, at `f.certified.refines` (`f.certified.refines_reached`)
and at the principal claim of the route.
-/

namespace CertiLean.Tactic.Certify.ShapedReached

open Lean Meta
open CertiLean.CompCert.V318.Concrete.Runtime

/-- The heads of the shaped counted claims, each with the corollary `reachedRuns`. -/
def heads : List Name :=
  [``CountedShapedCallRefines, ``CountedShapedModuleCallRefines, ``CountedTypedCallRefines,
    ``CountedTypedModuleCallRefines, ``CountedTableTypedCallRefines,
    ``CountedTableTypedModuleCallRefines]

/-- Adds the theorem `name`, the claim `principal` from the reached memories (`H.reachedRuns` at
the head `H` of its statement), when that statement is an application of one of `heads`;
the name and the kernel's cost. `none` otherwise, and when the corollary does not elaborate (the
environment is then unchanged). An error when `name` is a constant already (a name collision,
which `certificateSuffixes` reserves) or the kernel rejects the corollary. -/
def add? (name principal : Name) : MetaM (Option (Name × KernelCost)) := do
  let env ← getEnv
  let some info := env.find? principal | return none
  let some head := info.type.consumeMData.getAppFn.constName? | return none
  unless heads.contains head do return none
  if env.contains name then
    throwError "{name} exists already; certify adds it as the claim {principal} from the reached \
      memories"
  let elaborated? ← do
    try
      let value ← mkAppM (head ++ `reachedRuns) #[mkConst principal]
      pure (some (value, ← instantiateMVars (← inferType value)))
    catch error =>
      trace[Meta.debug] "shaped reached: {principal}: {error.toMessageData}"
      setEnv env
      pure none
  let some (value, type) := elaborated? | return none
  let cost ← addTheorem name type value
    s!"The shaped counted claim `{principal}` holds from every memory reached from the initial \
      memory of the program by emitted closure placements and constructor objects \
      (`EndToEnd.CountedReachedRuns`, by `{head ++ `reachedRuns}`): every such memory is \
      related to its source state and has the counts (`EndToEnd.ClosureEntryReached.ready`), \
      and the memory invariant is derived there under the restriction of the construction \
      histories to those placements and objects, with the premise of `{principal}` on the \
      arguments at the entry. From any other memory the claim is `{principal}`, under \
      `CountsReady 0` at the entry."
  return some (name, cost)

end CertiLean.Tactic.Certify.ShapedReached
