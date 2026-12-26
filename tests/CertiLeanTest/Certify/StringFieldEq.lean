/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanTest.Certify.Verdict
import CertiLeanTest.Certify.EarlierDecision

/-!
# `certilean` on the derived equality of structures with `String` fields

A derived `DecidableEq` or `BEq` instance of a structure compares its fields one by one; a
`String` field compiles to a call of `String.decEq`, an operation of the table of the array route
whose contract (`Contract.String.DecEq`: the `m_size` words, then the data bytes) holds for
every two string objects of the LP64 layout. The routes that take these bodies are general
theorems over every program and body of their shape; each pin below is one example of one of
them:

* `Mark` has a `String` field and a `Nat` field. `instDecidableEqMark.decEq` compares the strings
  (`String.decEq`) and the numbers (`Nat.decEq`, a comparison of the contract registry):
  `certilean` certifies it on the contract route at the reads of the table at the
  inline-closure header (`EndToEnd.HeaderArrayContractCallRefines`). The instance
  `instDecidableEqMark` projects the fields and calls it: the contract module route at the reads
  at that header certifies it (`EndToEnd.HeaderCountedContractArrayModuleCallRefines`). The
  instance `String.Legacy.instDecidableEqIterator` of the core library has the same shape.
* `Pair` has two `String` fields. `instBEqPair.beq` makes two calls of `String.decEq` and no other
  call: the array route at the inline-closure header certifies it (`EndToEnd.HeaderArrayCallRefines`).
* `Code` has a `UInt16` field beside its `String` field. The counted route handles the
  `sproj` read and the call of `String.decEq` in the same body.
-/

namespace CertiLeanTest.Certify.StringFieldEq

/-- A string with a position: a `String` field and a `Nat` field. -/
structure Mark where
  text : String
  pos : Nat
  deriving DecidableEq

/-- Two strings. -/
structure Pair where
  first : String
  second : String
  deriving BEq

/-- A code with its phrase: a `UInt16` field and a `String` field. -/
structure Code where
  code : UInt16
  phrase : String
  deriving BEq

/--
info: contract: the contract module route at the reads of the `Array` table at the inline-closure header states no total; CertiLeanTest.Certify.StringFieldEq.instDecidableEqMark.certified.refines holds at the source model with the `Array` calls under the counts, the contracts of the registry comparisons, of the table and of the Nat arithmetic and the read tie (`EndToEnd.HeaderCountedContractArrayModuleCallRefines`)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``instDecidableEqMark

/--
info: array: the contract route at the reads of the `Array` table at the inline-closure header states no total; CertiLeanTest.Certify.StringFieldEq.instDecidableEqMark.decEq.certified.refines holds at the source model with the `Array` calls under the contracts of the registry, of the table and of the Nat arithmetic and the array tie (`EndToEnd.HeaderArrayContractCallRefines`)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``instDecidableEqMark.decEq

/--
info: array: the array route at the inline-closure header states no total; CertiLeanTest.Certify.StringFieldEq.instBEqPair.beq.certified.refines holds at the source model with the `Array` calls under the array tie (`EndToEnd.HeaderArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``instBEqPair.beq

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLeanTest.Certify.StringFieldEq.instBEqCode.beq (witness hole, without node checks): let code.3 := sproj[1, 0] x.1; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation
-/
#guard_msgs (drop warning, all) in
certilean_before_passes instBEqCode.beq

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean instBEqCode.beq
example := (instBEqCode.beq.certified.refines :
  ∀ gives, CertiLean.EndToEnd.HeaderRouteModuleCallRefines
    { drops := false, closures := false, tags := true, scalars := true, arrays := true }
    _ _ _ _ _ (.tables gives))

end CertiLeanTest.Certify.StringFieldEq
