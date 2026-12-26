/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Linked
import CertiLeanCertify.Report
import CertiLeanTest.Certify.ConstantSource

/-!
# Ordered assignments and once cells

Check the initializer order and the source runs of direct assignments and once cells
with and without a static plan. A linked reader uses the recompiled
definitions of an imported scalar and an array. The nested pair has two closed terms in dependency order.
-/

namespace CertiLeanTest.Certify.FilledConstants

open Lean CertiLean.EndToEnd CertiLean.CompCert.V318.Concrete.Runtime

#assert_axioms RouteTie.fillResult RouteTie.assignConstant CellReady.run InitializersRun.constants
  AfterCells.FromTie.filledConstants of_constantCheck AfterCells.FromTie.filledConstantRuns
  Closing.Input.coldUnit StaticWorld.notCell AfterCells.FromTie.constantsAt
  AfterCells.FromTie.staticConstantRuns
  ConstantSlots.keepCells InitializersRun.assignments InitializerOrder.run
  Closing.Input.constantStart GroundStatics.placedValues AfterCells.FromTie.orderedRuns
  OrderedRuns.replay OrderedRuns.builtMemory

@[noinline] def count : Nat := 17
@[noinline] def nextCount : Nat := count
@[noinline] def word : UInt64 := 47
@[noinline] def emptyArray : Array Nat := #[]

def plusCount (n : Nat) := nextCount + n
def plusWord (n : UInt64) := word + n
def withStatic (n : UInt64) := (n + word, emptyArray)
def withOnce (n : UInt64) := (n + word, (37 : Int))
def withStaticOnce (n : Nat) := (n, emptyArray, (41 : Int))
@[noinline] def localWord : UInt64 := importedWord
def withImport (n : UInt64) := localWord + n
@[noinline] def localArray : Array Nat := importedArray
def withArray (n : Nat) := (n, localArray)
-- The signed literal is cached by a once cell. The direct assignment must read it
-- after its initialization, so doing all direct assignments first cannot work.
@[noinline] def signed : Int := 59
def plusSigned (n : Int) := n + signed

certilean plusCount
certilean plusWord
certilean withStatic
certilean withOnce
certilean withStaticOnce
certilean withImport with_imports
certilean withArray with_imports
certilean plusSigned

run_meta
  let env ← getEnv
  for (reader, names) in [(``plusCount, #[``count, ``nextCount]), (``plusWord, #[``word]),
      (``withStatic, #[``word]), (``withImport, #[``importedWord, ``localWord]),
      (``withArray, #[``importedArray, ``localArray]),
      (``plusSigned, #[``signed ++ `_closed_0, ``signed]),
      (``withOnce, #[``word, ``withOnce ++ `_closed_0]),
      (``withStaticOnce, #[``withStaticOnce ++ `_closed_0, ``withStaticOnce ++ `_closed_1])] do
    let claim := reader ++ `certified ++ `refines_initial_cells
    let inits := CertiLeanCertify.initializersRun env claim
    let some info := env.find? claim | throwError "missing {claim}"
    let head := if reader == ``withStaticOnce then ``EvaluatedStaticRuns
      else if reader == ``plusSigned then ``EvaluatedOrderedRuns
      else if [``withStatic, ``withArray].contains reader then ``EvaluatedStaticConstantRuns
      else ``EvaluatedConstantRuns
    let separate := ![``withStaticOnce, ``plusSigned].contains reader
    -- Read the conclusion under the quantifiers over the runtime and foreign answers.
    let body := CertiLean.Tactic.Certify.Answers.opened info.type
    let actual := CertiLeanCertify.initializerCells? env body.getAppArgs separate
    unless body.isAppOf head && inits.isEmpty && actual == some names do
      throwError "{reader} expected {head} with assignments {names}, got {body.getAppFn} {actual}"
    unless (CertiLeanCertify.claimReport env claim).1 == some #[] do
      throwError "{reader} unexpected premises"

end CertiLeanTest.Certify.FilledConstants
