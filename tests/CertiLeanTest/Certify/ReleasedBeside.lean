/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLeanTest.Certify.ReleasedModule

/-!
# The claims beside the claim with releases of owned objects

`Tactic.Certify.ReleasedRoute.beside` runs the pass with releases of owned objects of any kind and
then the other claims of the contract module route. No claim of the route is lost:

* `keepShort`, certified with the explicit member `copies`, has `f.certified.released` and also the
  claim `f.certified.refines` under big arguments, and `refines_reached` has no premise on them;
* `outcome` runs `beside` at passes that only add named definitions, one for each case: when the
  pass with releases adds no claim at the reached memories, the other claims keep theirs.
-/

namespace CertiLeanTest.Certify.ReleasedBeside

open Lean Meta Elab
open Lean.Elab.Term (TermElabM)
open CertiLean CertiLean.EndToEnd CertiLean.Tactic.Certify

/-- `n` copies of the list `x` in front of `acc`. -/
def copies (x : List Nat) : Nat → List (List Nat) → List (List Nat)
  | 0, acc => acc
  | n + 1, acc => copies x n (x :: acc)

/-- Two copies of the first list when `n` is below 3, the second list otherwise. -/
def keepShort (n : Nat) (x y : List Nat) : List (List Nat) :=
  if n < 3 then copies x 2 [] else [y]

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean keepShort with_members [copies]

example := (keepShort.certified.released : ReleasedModuleCallRefines false _ _ _ _ _)

/-- The claim under big arguments, which `keepShort` has without the claim with releases. -/
example := (keepShort.certified.refines : DeepSetsNatArithModuleCallRefines _ _ _ _ _ _)

/-- `keepShort` at every reached memory: no premise on the arguments. -/
example : ∃ runtime projectionIds model view,
    CountedReachedRuns keepShort.certified.program runtime projectionIds model view
      keepShort.certified.function keepShort.certified.declaration keepShort.certified.code
      (fun _ _ => True) :=
  ⟨_, _, _, _, keepShort.certified.refines_reached⟩

/-- The claims that `beside` leaves at passes which only add definitions named as the claims of the
route: `true` for a claim of the pass with releases, `false` for one of the other claims. The pass
with releases adds its claim at the reached memories if `reached`, and then throws if `raises`; the
other claims fail if `fails`. If `stops`, there is a limit of heartbeats, and the pass with releases
logs an error and runs until it reaches its limit; the other claims then check that heartbeats are
left and that the error is gone. If `othersStop`, there is the same limit, and the other claims
reach it after they added theirs. -/
def outcome (reached raises fails : Bool) (stops othersStop : Bool := false) :
    TermElabM (List (String × Bool)) := do
  let ns := `CertiLeanTest.Certify.ReleasedBeside.stub.certified
  let add (name : Name) (releases : Bool) : TermElabM (Name × Nat) := do
    addDecl (.defnDecl {
      name := ns ++ name, levelParams := [], type := mkConst ``Bool, value := toExpr releases
      hints := .abbrev, safety := .safe })
    return (ns ++ name, 0)
  let spend (name : String) : TermElabM Unit := do
    while true do
      discard <| mkFreshExprMVar (mkConst ``Nat)
      Core.checkMaxHeartbeats name
  let released := do
    let mut costs := #[← add `released true]
    if reached then costs := costs.push (← add `refines_reached true)
    if raises then throwError "no claim with releases"
    if stops then
      logError "an error of the dropped pass"
      spend "the pass with releases"
    return costs
  let others (beside : Bool) : TermElabM (Except String (Array (Name × Nat))) := do
    if fails then return .error "no other claim"
    if stops then
      Core.checkMaxHeartbeats "the other claims"
      if (← getThe Core.State).messages.hasErrors then throwError "an error is left"
    let mut costs := #[← add `refines false]
    unless beside do costs := costs.push (← add `refines_reached false)
    if othersStop then spend "the other claims"
    return .ok costs
  let env ← getEnv
  let now ← IO.getNumHeartbeats
  let limited (context : Core.Context) : Core.Context :=
    if stops || othersStop then { context with initHeartbeats := now, maxHeartbeats := 20000000 }
    else context
  let result ← withTheReader Core.Context limited <|
    ReleasedRoute.beside ns released others do
      Core.checkMaxHeartbeats "the claim from the one with releases"
      add `refines true
  let claims ← [`released, `refines, `refines_reached].filterMapM fun name => do
    let some info := (← getEnv).find? (ns ++ name) | return none
    return some (name.toString, info.value? == some (toExpr true))
  setEnv env
  match result with
  | .ok costs =>
    unless costs.size == claims.length do throwError "{costs.size} costs of {claims.length} claims"
    return claims
  | .error message => throwError message

-- Both passes: the claim at the reached memories is the one with releases.
/-- info: [("released", true), ("refines", false), ("refines_reached", true)] -/
#guard_msgs in
#eval outcome (reached := true) (raises := false) (fails := false)

-- No claim with releases at the reached memories: the other claims keep theirs.
/-- info: [("released", true), ("refines", false), ("refines_reached", false)] -/
#guard_msgs in
#eval outcome (reached := false) (raises := false) (fails := false)

-- The pass with releases throws after it added its claims: only the other claims are left.
/-- info: [("refines", false), ("refines_reached", false)] -/
#guard_msgs in
#eval outcome (reached := true) (raises := true) (fails := false)

-- The pass with releases reaches its limit after it added its claims: the other claims have the rest.
/-- info: [("refines", false), ("refines_reached", false)] -/
#guard_msgs in
#eval outcome (reached := true) (raises := false) (fails := false) (stops := true)

-- The other claims fail: `refines` is the claim with releases.
/-- info: [("released", true), ("refines", true), ("refines_reached", true)] -/
#guard_msgs in
#eval outcome (reached := true) (raises := false) (fails := true)

-- The other claims reach the limit after they added theirs: the same, and the claim still fits.
/-- info: [("released", true), ("refines", true), ("refines_reached", true)] -/
#guard_msgs in
#eval outcome (reached := true) (raises := false) (fails := false) (othersStop := true)

/-- error: no other claim -/
#guard_msgs in
#eval outcome (reached := true) (raises := true) (fails := true)

end CertiLeanTest.Certify.ReleasedBeside
