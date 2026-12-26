import CertiLean.Tactic.Certify.Certify
import CertiLeanCertify.Claim.Report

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
    CellReplay.partialApply u ⟨fun _ => none, fun _ => []⟩ (fun _ => none) s f [] = none := by
  rfl

example (u : CellUnit) (s : CertiLean.Runtime.State) (f : Name) :
    CellReplay.partialApply u ⟨fun _ => some 1, fun _ => []⟩ (fun _ => none) s f [.erased] = none := by
  rfl
