/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanCertify.Claim
import CertiLeanTest.Certify.Verdict
import CertiLeanTest.Certify.EarlierDecision

/-!
# The contract route at the reads of the `Array` table, at every registry extern and header row

The contract route at the reads of the `Array` table (`EndToEnd.ArrayContractCallRefines`) takes
a body whose holes call operations of the table and functions of the contract registry: the
comparisons, and the `ofNat` and `ofInt` conversions (`Contract.callsRegistry`), and
whose other calls are functions of `lean.h` with a header row, which its search takes as call
targets (`Verdict.contractArrayOr` at the pass `Verdict.Last.arrays`, after the decision before
the last passes rejects the body). These are examples of the route, whose theorem holds for
every input that meets its premises: `sizeWord` (`Array.size` and `USize.ofNat`), `sizeNext`
(`Array.size`, `UInt64.ofNat` and the header row of `UInt64.add`), `sizeScaled` (`Array.size`,
`UInt32.ofNat` and the header row of `UInt32.mul`) and `smallWord` (`Array.size`, `USize.ofNat` and
the header row of `USize.decLt`). `forcedPlus` reads a forced thunk (`Thunk.get`, an operation of
the table) and adds an integer (`Int.add`). The counted route combines the two tables.
-/

namespace CertiLeanTest.Certify.ContractArrayTable

open CertiLean.CompCert.V318.Concrete.Runtime (Contract.registry Contract.IntArith.family)

/-- The size of an array as a word: one call of `Array.size` and one of `USize.ofNat`. -/
def sizeWord (a : Array Nat) : USize := USize.ofNat a.size

/-- The size of an array as a 64-bit word plus one: `Array.size`, `UInt64.ofNat` and `UInt64.add`. -/
def sizeNext (a : Array Nat) : UInt64 := UInt64.ofNat a.size + 1

/-- The size of a borrowed array as a 32-bit word times a factor: `Array.size`, `UInt32.ofNat` and
`UInt32.mul`. -/
def sizeScaled (a : @& Array Nat) (k : UInt32) : UInt32 := UInt32.ofNat a.size * k

/-- Whether an array has fewer than five elements, compared as words: `Array.size`,
`USize.ofNat` and `USize.decLt`. -/
def smallWord (a : Array Nat) : Bool := USize.ofNat a.size < 5

/-- A forced thunk plus an integer: `Thunk.get` and `Int.add`. -/
def forcedPlus (x : Thunk Int) (y : Int) : Int := x.get + y

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
---
info: array: the contract route at the reads of the `Array` table states no total; CertiLeanTest.Certify.ContractArrayTable.sizeWord.certified.refines holds at the source model with the `Array` calls under the contracts of the registry, of the table and of the Nat arithmetic and the array tie (`EndToEnd.ArrayContractCallRefines`)
-/
#guard_msgs (drop warning, all) in
certilean? sizeWord

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
---
info: array: the contract route at the reads of the `Array` table states no total; CertiLeanTest.Certify.ContractArrayTable.sizeNext.certified.refines holds at the source model with the `Array` calls under the contracts of the registry, of the table and of the Nat arithmetic and the array tie (`EndToEnd.ArrayContractCallRefines`)
-/
#guard_msgs (drop warning, all) in
certilean? sizeNext

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
---
info: array: the contract route at the reads of the `Array` table states no total; CertiLeanTest.Certify.ContractArrayTable.sizeScaled.certified.refines holds at the source model with the `Array` calls under the contracts of the registry, of the table and of the Nat arithmetic and the array tie (`EndToEnd.ArrayContractCallRefines`)
-/
#guard_msgs (drop warning, all) in
certilean? sizeScaled

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
---
info: array: the contract route at the reads of the `Array` table states no total; CertiLeanTest.Certify.ContractArrayTable.smallWord.certified.refines holds at the source model with the `Array` calls under the contracts of the registry, of the table and of the Nat arithmetic and the array tie (`EndToEnd.ArrayContractCallRefines`)
-/
#guard_msgs (drop warning, all) in
certilean? smallWord

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLeanTest.Certify.ContractArrayTable.forcedPlus (witness hole, without node checks): let _x.3 := Thunk.get ◾ x.1; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation; the contract module route fails: array: a `let` of a body of the module that the body drops calls an operation of the `Array` table whose result can be a heap address (`immediateBigLets`)
-/
#guard_msgs (drop warning, all) in
certilean_before_passes forcedPlus

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean forcedPlus
example := (forcedPlus.certified.refines :
  ∀ gives, CertiLean.EndToEnd.HeaderRouteModuleCallRefines
    { drops := true, closures := false, tags := false, scalars := false, arrays := true }
    _ _ _ _ _ (.tables gives) (asked := Contract.registry ++ Contract.IntArith.family.entries))

end CertiLeanTest.Certify.ContractArrayTable
