import CertiLean.Tactic.Certify.Certify
import CertiLean.Tactic.Certify.Report.Claim.Report

open Lean CertiLean.EndToEnd
/-! # Partial applications in a chain of once initializers -/

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Int.instLinearOrderPackage

run_meta do
  let env ← getEnv
  let claim := `Int.instLinearOrderPackage.certified.refines_initial_cells
  let some info := env.find? claim | throwError "missing initializer certificate"
  -- The initializer runs in any base runtime satisfying the empty contract list.
  let .forallE _ _ (.forallE _ runtime body _) _ := info.type | throwError "unexpected claim {info.type}"
  unless runtime.isAppOfArity ``RouteRuntime 4 && runtime.appArg!.isAppOf ``List.nil &&
      body.isAppOf ``BuilderRuns && body.getArg! 0 == .bvar 1 do
    throwError "unexpected claim {info.type}"
  unless CertiLeanCertify.fromFilledCells env claim &&
      (CertiLeanCertify.claimReport env claim).1 == some #[] do
    throwError "missing unconditional claim"

open CertiLean.CompCert.V318.Concrete.Runtime (CellUnit)

-- A missing target or a saturated call cannot be certified as a partial application.
example (u : CellUnit) (s : CertiLean.Runtime.State) (f : Name) :
    CellReplay.partialApply u
      { functionArity := fun _ => none, constructorTags := fun _ => [] }
      (fun _ => none) s f [] = none := by
  rfl

example (u : CellUnit) (s : CertiLean.Runtime.State) (f : Name) :
    CellReplay.partialApply u
      { functionArity := fun _ => some 1, constructorTags := fun _ => [] }
      (fun _ => none) s f [.erased] = none := by
  rfl

namespace CertiLeanTest.Certify.BuilderFlag

/-- A function that captures the platform-dependent argument in a closure. -/
@[noinline] def bump (x y : Nat) : Nat := x + y

/-- Cache a partial application containing the answer. -/
@[noinline] def shift : Option (Nat → Nat) :=
  some (bump (if System.Platform.getIsWindows () then 1 else 2))

/-- A reader of the cached closure. -/
def readShift (enabled : Bool) : Option (Nat → Nat) := if enabled then shift else none

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean readShift

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
#assert_axioms readShift.certified.refines_initial_cells

run_meta do
  let env ← getEnv
  let claim := ``readShift.certified.refines_initial_cells
  let some info := env.find? claim | throwError "missing initializer certificate"
  let .forallE _ _ (.forallE _ _ (.forallE _ runtime body _) _) _ := info.type
    | throwError "unexpected claim {info.type}"
  unless runtime.isAppOfArity ``RouteRuntime 4 && runtime.appArg!.isAppOf ``List.nil &&
      body.isAppOf ``OrderedBuilderRuns && body.getArg! 0 == .bvar 1 &&
      CertiLeanCertify.fromFilledCells env claim &&
      (CertiLeanCertify.claimReport env claim).1 == some #[] do
    throwError "unexpected claim {info.type}"

/-- The Windows branch uses an operation that requires a separate width hypothesis. -/
@[noinline] def index (x : UInt64) : Nat := (x.toUSize &&& 31).toNat

/-- The ordinary replay can evaluate only the branch that returns a literal. -/
@[noinline] def partialShift : Option (Nat → Nat) :=
  some (bump (if System.Platform.getIsWindows () then index 257 else 2))

/-- Read the closure whose initialization has a platform-specific branch. -/
def readPartial (enabled : Bool) : Option (Nat → Nat) := if enabled then partialShift else none

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean readPartial

run_meta do
  let env ← getEnv
  unless env.contains ``readPartial.certified.refines do
    throwError "missing portable reader"
  if env.contains (``readPartial ++ `certified.refines_initial_cells) then
    throwError "one platform answer cannot prove the unconditional claim"

end CertiLeanTest.Certify.BuilderFlag
