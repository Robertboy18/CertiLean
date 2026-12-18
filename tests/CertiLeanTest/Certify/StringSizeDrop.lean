/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanCertify.Claim
import CertiLeanTest.Certify.Calls

/-!
# `String.utf8ByteSize` on a borrowed and on an owned string

`String.utf8ByteSize` is an operation of the table of the array route
(`Source.Model.ArrayOp.utf8ByteSize`) with the contract row `Contract.stringUtf8ByteSizeEntry`.
On a borrowed string the array route takes a body that reads the size and builds a constructor
from the string and the size: `certifyImported` certifies `String.sliceFrom` (the read and a
`String.Slice` constructor) and `String.isEmpty` (the read and a comparison with zero) on it. On
an owned string the body drops the string after the read (`dec s`, not persistent, which frees
the string when it holds the last reference): `sizeOwned` and `emptyOwned`, whose exported
parameters are owned, and `String.Internal.isEmptyImpl` keep a hole at the read, since no route
of the array table takes a decrement of a string object (the routes with checked drops take
decrements of big numbers only, `State.DropsBig`). A route that frees a string object after the
read changes these three pins. Each pin is one example of the route of every body of its shape.
-/

namespace CertiLeanTest.Certify.StringSizeDrop

open Lean Elab
open CertiLean.Tactic.Certify.Imported (certifyImported)
open CertiLeanTest.Certify.Calls (verdictOf)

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
info: G (residual): callee: the body validator leaves 1 hole in the body of CertiLeanTest.Certify.StringSizeDrop.sizeOwned (witness hole, without node checks): let _x.2 := String.utf8ByteSize s.1; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``sizeOwned

/--
info: G (residual): callee: the body validator leaves 1 hole in the body of CertiLeanTest.Certify.StringSizeDrop.emptyOwned (witness hole, without node checks): let _x.2 := String.utf8ByteSize s.1; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation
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
info: "G (residual): callee: the body validator leaves 1 hole in the body of String.Internal.isEmptyImpl (witness hole, without node checks): let _x.2 := String.utf8ByteSize s.1; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation"
-/
#guard_msgs (drop warning, all) in
#eval importedVerdict ``String.Internal.isEmptyImpl

end CertiLeanTest.Certify.StringSizeDrop
