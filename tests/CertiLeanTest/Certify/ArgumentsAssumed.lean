/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLeanCertify.Claim
import CertiLeanTest.Certify.DropsReached
import CertiLeanTest.Certify.ObjectCasesCounted
import CertiLeanTest.Certify.ShapedTable
import CertiLeanTest.Certify.WrapperTyped

/-!
# Tests for the claims under the assumption on the arguments

Certify adds, beside the claim `m` that the report reads (`n_reached` of the principal claim `n`
when there is one, otherwise `n`), the claim `m_assumed` when the premise of `m` on the arguments
says that they are values of the types of their parameters: the same claim under the assumption
`ArgumentsRepresent` (the arguments represent Lean values of the parameter types) at the argument
types of that premise in its place (`Tactic.Certify.Assumed.add?`). This file pins it for one claim
of each premise:

* `ShapedTableTests.andAt.certified.typed_reached_assumed`, from `ParametersOfTypes` at the type
  table `andAt.certified.table` (`CountedReachedRuns.ofTypes_assumed`);
* `ObjectCasesCounted.tailWords.certified.typed_reached_assumed`, from `ParametersRepresent` at a
  type context (`CountedReachedRuns.represent_assumed`);
* `DropsReachedTests.pickFinIfLe.certified.refines_reached_assumed`, from `Runtime.SourceReps` at
  the source types `[.other, .nat, .nat]` (`CountedReachedRuns.sourceReps_assumed`), beside a
  claim at reached memories of the route;
* `ShapedTableTests.andAll.certified.typed_assumed`, from the typed claim with no reached form
  `TableTypedModuleCallRefines` (`TableTypedModuleCallRefines.assumed`), and
  `WrapperTypedTests.isEmptyAt.certified.typed_assumed`, from `TypedModuleCallRefines`
  (`TypedModuleCallRefines.assumed`), both `ArgumentsModuleCallRefines`.

Each gives the claim under the premise again (`CountedReachedRuns.congr` at the iff of the premise
with the assumption, `TableTypedModuleCallRefines.assumed_iff`,
`TypedModuleCallRefines.assumed_iff`), so no claim is weaker than before. The report reads `m_assumed`
(`claimTheorem`) and classifies it with no premise on the arguments; the assumption is in that
claim and not in the principal claim, and the report lists it all the same: `claimAssumptions` of
the principal claim alone is empty, and of the principal claim with the claim the report reads (as
the report collects them, from every claim the verdict lists) it is `ArgumentsRepresent`. A claim
whose premise has another form keeps it and has no such claim: `andAt.certified.refines_reached`
states `ParametersShaped entry`, and `andAt.certified.refines_reached_assumed` does not exist.

The report reads those names among the theorems that the certification added to the certifying
environment (`addedTheorems`: every theorem of the environment after it that the one before it
lacks, not a definition, not a constant it copied), and lists the premises of each other listed
claim off its own statement (`listClaims`; none for an unclassified statement).
-/

namespace CertiLeanTest.Certify.ArgumentsAssumed

open Lean CertiLeanCertify CertiLean.Tactic
open CertiLean.EndToEnd CertiLean.Simulation.Concrete.Heap
open CertiLean.Tactic.WrapperTypedTests (assumedText)

/-- `andAt.certified.typed_reached_assumed` is `typed_reached` under the assumption at the types
`ArgumentType.ofTable andAt.certified.types` of the parameters, at the table of the claim. -/
example := (ShapedTableTests.andAt.certified.typed_reached_assumed :
  CountedReachedRuns _ _ _ _ _ _ _ _ fun arguments state =>
    ArgumentsRepresent ShapedTableTests.andAt.certified.table
      (ArgumentType.ofTable ShapedTableTests.andAt.certified.types _) state arguments)

/-- It gives `andAt.certified.typed_reached` again. -/
example : type_of% ShapedTableTests.andAt.certified.typed_reached :=
  (CountedReachedRuns.congr fun _ _ => ArgumentsRepresent.ofTypes_iff).mpr
    ShapedTableTests.andAt.certified.typed_reached_assumed

/-- `tailWords.certified.typed_reached_assumed` is `typed_reached` under the assumption at the
table and the argument types of its type context. -/
example := (CertiLeanTest.Certify.ObjectCasesCounted.tailWords.certified.typed_reached_assumed :
  CountedReachedRuns _ _ _ _ _ _ _ _ fun arguments state =>
    ArgumentsRepresent (TypeTable.ofContext _ _) (ArgumentType.ofContext _ 0 _) state arguments)

/-- It gives `tailWords.certified.typed_reached` again. -/
example : type_of% CertiLeanTest.Certify.ObjectCasesCounted.tailWords.certified.typed_reached :=
  (CountedReachedRuns.congr fun _ _ => ArgumentsRepresent.represent_iff).mpr
    CertiLeanTest.Certify.ObjectCasesCounted.tailWords.certified.typed_reached_assumed

/-- `pickFinIfLe.certified.refines_reached_assumed` is `refines_reached` under the assumption at
the argument types `[.any, .nat, .nat]` of its source types, at the empty table. -/
example := (DropsReachedTests.pickFinIfLe.certified.refines_reached_assumed :
  CountedReachedRuns _ _ _ _ _ _ _ _ fun arguments state =>
    ArgumentsRepresent [] [.any, .nat, .nat] state arguments)

/-- It gives `pickFinIfLe.certified.refines_reached` again. -/
example : type_of% DropsReachedTests.pickFinIfLe.certified.refines_reached :=
  (CountedReachedRuns.congr fun _ _ => ArgumentsRepresent.sourceReps_iff).mpr
    DropsReachedTests.pickFinIfLe.certified.refines_reached_assumed

/-- `andAll.certified.typed_assumed` is `typed` under the assumption at the argument types
`ArgumentType.ofTable` of its type indices. -/
example := (ShapedTableTests.andAll.certified.typed_assumed :
  CertiLean.CompCert.V318.Concrete.Runtime.ArgumentsModuleCallRefines _ _ _ _ _
    (ArgumentType.ofTable _ _) _ _ _ _)

/-- It gives `andAll.certified.typed` again. -/
example : type_of% ShapedTableTests.andAll.certified.typed :=
  CertiLean.CompCert.V318.Concrete.Runtime.TableTypedModuleCallRefines.assumed_iff.mpr
    ShapedTableTests.andAll.certified.typed_assumed

/-- `isEmptyAt.certified.typed_assumed` is `typed` under the assumption at the table and the
argument types of its type context. -/
example := (WrapperTypedTests.isEmptyAt.certified.typed_assumed :
  CertiLean.CompCert.V318.Concrete.Runtime.ArgumentsModuleCallRefines _ _ _ _
    (TypeTable.ofContext _ _) (ArgumentType.ofContext _ 0 _) _ _ _ _)

/-- It gives `isEmptyAt.certified.typed` again. -/
example : type_of% WrapperTypedTests.isEmptyAt.certified.typed :=
  CertiLean.CompCert.V318.Concrete.Runtime.TypedModuleCallRefines.assumed_iff.mpr
    WrapperTypedTests.isEmptyAt.certified.typed_assumed

-- The claim the report reads, its premises, the assumptions of the principal claim alone, and
-- those of the principal claim with the claim the report reads (`WrapperTypedTests.assumedText`).
/--
info: "CertiLean.Tactic.ShapedTableTests.andAt.certified.typed_reached_assumed | (some #[]) | #[] | #[CertiLean.Simulation.Concrete.Heap.ArgumentsRepresent]"
-/
#guard_msgs in
#eval assumedText ``ShapedTableTests.andAt.certified.typed

/--
info: "CertiLeanTest.Certify.ObjectCasesCounted.tailWords.certified.typed_reached_assumed | (some #[]) | #[] | #[CertiLean.Simulation.Concrete.Heap.ArgumentsRepresent]"
-/
#guard_msgs in
#eval assumedText ``CertiLeanTest.Certify.ObjectCasesCounted.tailWords.certified.typed

/--
info: "CertiLean.Tactic.DropsReachedTests.pickFinIfLe.certified.refines_reached_assumed | (some #[]) | #[] | #[CertiLean.Simulation.Concrete.Heap.ArgumentsRepresent]"
-/
#guard_msgs in
#eval assumedText ``DropsReachedTests.pickFinIfLe.certified.refines

/--
info: "CertiLean.Tactic.ShapedTableTests.andAll.certified.typed_assumed | (some #[]) | #[] | #[CertiLean.Simulation.Concrete.Heap.ArgumentsRepresent]"
-/
#guard_msgs in
#eval assumedText ``ShapedTableTests.andAll.certified.typed

/--
info: "CertiLean.Tactic.WrapperTypedTests.isEmptyAt.certified.typed_assumed | (some #[]) | #[] | #[CertiLean.Simulation.Concrete.Heap.ArgumentsRepresent]"
-/
#guard_msgs in
#eval assumedText ``WrapperTypedTests.isEmptyAt.certified.typed

-- `andAt.certified.refines_reached` keeps its premise `ParametersShaped entry`, and has no claim
-- under the assumption.
/-- info: (some #["ParametersShaped entry"], false) -/
#guard_msgs in
#eval show CoreM (Option (Array String) × Bool) from do
  let env ← getEnv
  return (claimPremises env ``ShapedTableTests.andAt.certified.refines_reached,
    env.contains `CertiLean.Tactic.ShapedTableTests.andAt.certified.refines_reached_assumed)

-- `addedTheorems` lists the theorem added between two environments, not the definition, nor the
-- theorem in `copied`.
/-- info: #[`CertiLeanTest.Certify.ArgumentsAssumed.addedClaim] -/
#guard_msgs in
#eval show CoreM (Array Name) from do
  let before ← getEnv
  let claim := `CertiLeanTest.Certify.ArgumentsAssumed.addedClaim
  let copied := `CertiLeanTest.Certify.ArgumentsAssumed.addedCopy
  for name in [claim, copied] do
    addDecl <| .thmDecl ⟨⟨name, [], mkConst ``True⟩, mkConst ``True.intro, [name]⟩
  let definition := `CertiLeanTest.Certify.ArgumentsAssumed.addedDefinition
  addDecl <| .defnDecl <|
    mkDefinitionValEx definition [] (mkConst ``Nat) (mkRawNatLit 0) .opaque .safe [definition]
  let after ← getEnv
  setEnv before
  return addedTheorems before after (NameSet.empty.insert copied)

-- `listClaims` reads the premises of each claim off its own statement, and none of a statement
-- that certify does not classify.
/--
info: #[("typed", `CertiLean.Tactic.ShapedTableTests.andAt.certified.typed,
    some #["ParametersOfTypes entry", "CountsReady entry"]),
  ("reached", `CertiLean.Tactic.ShapedTableTests.andAt.certified.refines_reached, some #["ParametersShaped entry"]),
  ("other", `Nat.add_comm, none)]
-/
#guard_msgs in
#eval show MetaM _ from do
  let rows ← listClaims ``ShapedTableTests.andAt (← takenBy ``ShapedTableTests.andAt)
    [("typed", ``ShapedTableTests.andAt.certified.typed),
      ("reached", ``ShapedTableTests.andAt.certified.refines_reached), ("other", ``Nat.add_comm)]
  return rows.map fun row => (row.role, row.claim, row.reading.premises?)

/-- info: #assert_axioms: checked 5, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms ShapedTableTests.andAt.certified.typed_reached_assumed
  CertiLeanTest.Certify.ObjectCasesCounted.tailWords.certified.typed_reached_assumed
  DropsReachedTests.pickFinIfLe.certified.refines_reached_assumed
  ShapedTableTests.andAll.certified.typed_assumed
  WrapperTypedTests.isEmptyAt.certified.typed_assumed

end CertiLeanTest.Certify.ArgumentsAssumed
