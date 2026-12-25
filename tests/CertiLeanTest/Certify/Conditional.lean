/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLeanCertify.Claim

/-! Test the choice of a counted claim beside a conditional verdict. -/

namespace CertiLeanTest.Certify.Conditional

open Lean Elab Command CertiLean.Tactic CertiLean.Tactic.Certify CertiLeanCertify

/-- Check both proofs and print which theorem supplies the report's premises. -/
elab "check_conditional " id:ident : command => do
  let names ← liftTermElabM do
    let f ← realizeGlobalConstNoOverload id
    let before ← getEnv
    let action : DecisionM Certified := do
      let (_, recording, _) ← prepareDeclaration f
      certifyRecorded f recording (← constructorCounts f) (← optionParameter f)
        (retry := retryConditional f)
    let .ok verdict ← action.run | throwError "rejected {f}"
    let added := addedTheorems before (← getEnv)
    let claim ← reportedClaim f verdict.refines added
    let ns := f ++ `certified
    let some reached := (reachedNames (ns ++ `refines_counted)).find? added.contains
      | throwError "missing counted claim"
    let some premises := claim.premises? | throwError "unclassified"
    logInfo m!"{claim.reported.replacePrefix ns .anonymous}, {premises.size} premises"
    return [verdict.refines, reached, claim.reported].eraseDups.toArray
  Axioms.assertAxioms names Axioms.defaultAllowed

def enabled : Std.Format.FlattenAllowability → Bool
  | .allow true => true
  | _ => false

/--
info: refines_counted_reached_complete, 0 premises
---
info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
check_conditional enabled

def result : Except ε α → Option α
  | .ok a => some a
  | .error _ => none

/--
info: refines_counted_images, 0 premises
---
info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
check_conditional result

/-- A list eliminator with an optional representation claim. -/
def first? : List α → Option α
  | [] => none
  | x :: _ => some x

/--
info: typed_reached_assumed, 0 premises
---
info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
check_conditional first?

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms first?.certified.refines_counted_source

/-- info: some ([]) [] -/
#guard_msgs in
run_elab do
  let env ← getEnv
  let name := ``first?.certified.refines_counted_source
  logInfo m!"{claimPremises env name} {claimAssumptions env [name]}"

/-- The original caller, program and runtime are unchanged. The new proof
needs no information from the representation hypothesis. -/
example : type_of% @first?.certified.typed_reached_assumed :=
  CertiLean.EndToEnd.CountedReachedRuns.mono first?.certified.refines_header
    (fun _ _ _ => trivial)

/-- info: some ([]) [] -/
#guard_msgs in
run_elab do
  let env ← getEnv
  let name := ``first?.certified.refines_header
  logInfo m!"{claimPremises env name} {claimAssumptions env [name]}"

/-- The source default arm does not bound the tag of the argument. -/
def detectsIdent : Lean.Syntax → Bool
  | .ident .. => true
  | _ => false

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean detectsIdent

open CertiLean.EndToEnd.EntrySwitch CertiLean.CompCert.V318.Concrete.Runtime in

/-- Every typed caller is still covered by the layout-independent proof. -/
example : type_of% @detectsIdent.certified.typed_assumed :=
  TypedModuleCallRefines.assumed
    (ShapedCallRefines.typed detectsIdent.certified.types detectsIdent.certified.types_covers
      (TagRuns.shaped detectsIdent.certified.refines_tag
        (shapes := detectsIdent.certified.shapes) rfl))

end CertiLeanTest.Certify.Conditional
