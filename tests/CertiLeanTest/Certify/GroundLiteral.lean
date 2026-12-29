/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import CertiLean.Base.Kernel

/-!
# Tests for the constructor literals of the ground route

Two functions that case on an enumeration and return constructor statics, as the corpus rows
`Std.Http.Version.toNumber` (pairs of natural numbers) and
`Std.Tactic.BVDecide.LRAT.Internal.AssignValue.toOption` (`Option Bool`) do. `certilean`
certifies each on the ground route with the constructor literals of the statics and the run of the
body, `EndToEnd.GroundConstructorInitialRuns`
(`EndToEnd.Closing.Input.CalleeEntryReady.groundConstructorInitialRuns`):

* `gradeRange` returns `(0, 10)`, `(10, 20)` or `(20, 30)`, closed terms whose LCNF binds two
  natural number literals and returns `Prod.mk` of them: their constructor literals
  (`EndToEnd.constructorLiteral?`) are the tag `0` with the payloads `[0, 10]`, `[10, 20]` and
  `[20, 30]` (`gradeRange_literals`);
* `gradeFlag` returns `some false` or `some true` (two arms share the closed term of
  `some true`), closed terms whose LCNF binds a `UInt8` literal, boxes it and returns
  `Option.some` of it: their constructor literals are the tag `1` with the payloads `[0]` and `[1]`
  (`gradeFlag_literals`).
-/

namespace CertiLean.Tactic.GroundLiteralTests

/-- Three grades, an enumeration: a `UInt8` scalar in the impure LCNF. -/
inductive Grade where
  | low
  | mid
  | high

/-- The range of a grade: a constructor static of a pair of natural numbers for each arm. -/
def gradeRange : Grade → Nat × Nat
  | .low => (0, 10)
  | .mid => (10, 20)
  | .high => (20, 30)

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean gradeRange
#assert_axioms gradeRange.certified.refines gradeRange.certified.total

/-- The claim of `gradeRange` at the initial memory of `gradeRange.certified.program` with the
constructor literals of its closed terms and the run of its body. -/
theorem gradeRange_refines :
    EndToEnd.GroundConstructorInitialRuns gradeRange.certified.program
      gradeRange.certified.record.internalized.declarations.toList gradeRange.certified.statics
      gradeRange.certified.function gradeRange.certified.declaration gradeRange.certified.code :=
  gradeRange.certified.refines

/-- The constructor literals of the recorded declarations of `gradeRange`: its three closed terms,
`Prod.mk` (tag `0`) of `0` and `10`, of `10` and `20` and of `20` and `30`. -/
theorem gradeRange_literals :
    gradeRange.certified.record.internalized.declarations.toList.filterMap
        EndToEnd.constructorLiteral? =
      [(0, [0, 10]), (0, [10, 20]), (0, [20, 30])] := by
  kernel_rfl

/-- The flag of a grade: a constructor static of an `Option Bool` for each arm. -/
def gradeFlag : Grade → Option Bool
  | .low => some false
  | .mid => some true
  | .high => some true

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean gradeFlag

example := gradeFlag.certified.total

/-- The claim of `gradeFlag` at the initial memory of `gradeFlag.certified.program` with the
constructor literals of its closed terms and the run of its body. -/
theorem gradeFlag_refines :
    EndToEnd.GroundConstructorInitialRuns gradeFlag.certified.program
      gradeFlag.certified.record.internalized.declarations.toList gradeFlag.certified.statics
      gradeFlag.certified.function gradeFlag.certified.declaration gradeFlag.certified.code :=
  gradeFlag.certified.refines

/-- In the 4.37 recording, the shared `some true` precedes the direct `some false`. -/
theorem gradeFlag_literals :
    gradeFlag.certified.record.internalized.declarations.toList.filterMap
        EndToEnd.constructorLiteral? =
      [(1, [1]), (1, [0])] := by
  kernel_rfl

/-- The selected parameter, tag and payloads, for a static in the generated pointer table. -/
noncomputable def gradeFlagSelection (tag : Nat) : Option (Nat × Nat × List Nat) := do
  let (index, name) ← EndToEnd.casesReturn? gradeFlag.certified.declaration.params.toList tag
    gradeFlag.certified.code
  guard (gradeFlag.certified.statics.any fun entry => entry.1 == name)
  let declaration ← gradeFlag.certified.record.internalized.declarations.toList.find?
    (·.name == name)
  let (constructor, payloads) ← EndToEnd.constructorLiteral? declaration
  return (index, constructor, payloads)

/-- The low arm directly selects `some false`. -/
theorem gradeFlag_low_run : gradeFlagSelection 0 = some (0, 1, [0]) := by
  kernel_rfl

/-- The mid arm reaches the shared join for `some true`. -/
theorem gradeFlag_mid_run : gradeFlagSelection 1 = some (0, 1, [1]) := by
  kernel_rfl

/-- The high arm reaches the same join for `some true`. -/
theorem gradeFlag_high_run : gradeFlagSelection 2 = some (0, 1, [1]) := by
  kernel_rfl

/-- The direct arm followed by the shared arm lists the two literals in source order. -/
theorem gradeFlag_literals_sourceOrder :
    [0, 1].filterMap (fun tag => (gradeFlagSelection tag).map Prod.snd) =
      [(1, [0]), (1, [1])] := by
  kernel_rfl

end CertiLean.Tactic.GroundLiteralTests
