/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanCertify.Claim
import CertiLeanTest.Certify.Verdict

/-!
# `String.utf8ByteSize` on a borrowed and on an owned string

`String.utf8ByteSize` is an operation of the table of the array route
(`Source.Model.ArrayOp.utf8ByteSize`) with the contract row `Contract.stringUtf8ByteSizeEntry`.
On a borrowed string the array route takes a body that reads the size and builds a constructor
from the string and the size: `certifyImported` certifies `String.sliceFrom` (the read and a
`String.Slice` constructor) and `String.isEmpty` (the read and a comparison with zero) on it.
An owned argument must be released after the read. The array route proves
`sizeOwned` under the caller's ownership and heap conditions. The comparison in
`emptyOwned` and `String.Internal.isEmptyImpl` uses the contract module route.
-/

namespace CertiLeanTest.Certify.StringSizeDrop

open Lean Elab
open CertiLean.Tactic.Certify.Imported (certifyImported)
/-- The fragment of the certificate of the imported declaration `f`, or the phase and reason of
its rejection. -/
private def importedVerdict (f : Name) : TermElabM String := do
  match ← (certifyImported f).run with
  | .error rejection => return s!"{rejection.phase}: {rejection.reason}"
  | .ok certified => return s!"certified {certified.fragment}"

/-- The UTF-8 size of an owned string: one call of `String.utf8ByteSize`, then `dec s`. -/
@[export certilean_test_size_owned]
def sizeOwned (s : String) : Nat := s.utf8ByteSize

/-- Whether an owned string is empty: one call of `String.utf8ByteSize`, then `dec s` and one call
of `Nat.decEq`. -/
@[export certilean_test_empty_owned]
def emptyOwned (s : String) : Bool := s.utf8ByteSize == 0

/--
info: array: CertiLeanTest.Certify.StringSizeDrop.sizeOwned.certified.refines covers terminating runs with release-ready arguments
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``sizeOwned

/--
info: contract: the contract module route at the reads of the `Array` table states no total; CertiLeanTest.Certify.StringSizeDrop.emptyOwned.certified.refines holds at the source model with the `Array` calls under the counts, the contracts of the registry comparisons, of the table and of the Nat arithmetic and the read tie (`EndToEnd.CountedContractArrayModuleCallRefines`)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``emptyOwned

/-- info: "certified array" -/
#guard_msgs (drop warning, all) in
#eval importedVerdict ``String.sliceFrom

/-- info: "certified array" -/
#guard_msgs (drop warning, all) in
#eval importedVerdict ``String.isEmpty

/--
info: "certified contract"
-/
#guard_msgs (drop warning, all) in
#eval importedVerdict ``String.Internal.isEmptyImpl

end CertiLeanTest.Certify.StringSizeDrop
