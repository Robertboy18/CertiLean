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

Check the claim and the order of its source-run hypothesis. A linked reader uses the recompiled
definitions of an imported scalar and an array. The nested pair has two closed terms in dependency order.
-/

namespace CertiLeanTest.Certify.FilledConstants

open Lean CertiLean.EndToEnd CertiLean.CompCert.V318.Concrete.Runtime

#assert_axioms RouteTie.fillResult RouteTie.assignConstant CellReady.run InitializersRun.constants
  AfterCells.FromTie.filledConstants of_constantCheck AfterCells.FromTie.filledConstantRuns
  Closing.Input.coldUnit StaticWorld.notCell AfterCells.FromTie.constantsAt
  AfterCells.FromTie.staticConstantRuns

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

certilean plusCount
certilean plusWord
certilean withStatic
certilean withOnce
certilean withStaticOnce
certilean withImport with_imports
certilean withArray with_imports

run_meta
  let env ← getEnv
  for (reader, names) in [(``plusCount, #[``count, ``nextCount]), (``plusWord, #[``word]),
      (``withStatic, #[``word]), (``withImport, #[``importedWord, ``localWord]),
      (``withArray, #[``importedArray, ``localArray]),
      (``withOnce, #[``word, ``withOnce ++ `_closed_0]),
      (``withStaticOnce, #[``withStaticOnce ++ `_closed_0, ``withStaticOnce ++ `_closed_1])] do
    let claim := reader ++ `certified ++ `refines_initial_cells
    let inits := CertiLeanCertify.initializersRun env claim
    unless inits == names do throwError "{reader} expected {names}, got {inits}"
    unless (CertiLeanCertify.claimReport env claim).1 == some #[] do
      throwError "{reader} unexpected premises"

end CertiLeanTest.Certify.FilledConstants
