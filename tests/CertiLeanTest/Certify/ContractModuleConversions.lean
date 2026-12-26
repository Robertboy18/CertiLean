/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanCertify.Claim
import CertiLeanTest.Certify.Verdict

/-!
# The contract module route at the conversions of the registry

A module whose bodies call the `ofNat` or `ofInt` conversions of the contract
registry (`Contract.callsRegistry`) and functions of `lean.h` with a header row, but no
comparison of the registry and no Nat arithmetic, is a candidate of the contract module route
when the call route at the dispatcher may not take it (`ContractModule.candidate` at `registry`,
`Verdict.routeFlagsWithRoots` at the pass `Verdict.Last.registry`), after the decision before the
last passes rejects the body. These are examples of the route, whose theorems hold for every
input that meets their premises: `plusWord` calls its member `scaled` and `USize.ofNat`,
and `sizeTwice` its member `sizeWord`, `Array.size` and `USize.ofNat` (at the reads of the `Array`
table). Every other route leaves each to the residual at the call of its member. `bvPlus` calls its
member `bvWord`, whose body calls `UInt32.ofBitVec`. This conversion releases its argument with the
`lean_dec` of the header, so the counted route certifies `bvPlus` before the last passes.
-/

namespace CertiLeanTest.Certify.ContractModuleConversions

/-- One plus three times a word. -/
def scaled (k : USize) : USize := k * 3 + 1

/-- The word of a natural plus `scaled k`: a call of the member `scaled` and of `USize.ofNat`. -/
def plusWord (k : USize) (n : Nat) : USize := scaled k + USize.ofNat n

/-- The size of an array as a word plus three: `Array.size`, `USize.ofNat` and `USize.add`. -/
def sizeWord (a : Array Nat) : USize := USize.ofNat a.size + 3

/-- `sizeWord` plus the size again: a call of the member `sizeWord`, of `Array.size` and of
`USize.ofNat`. -/
def sizeTwice (a : Array Nat) : USize := sizeWord a + USize.ofNat a.size

/-- The 32-bit word of a bit vector plus one: `UInt32.ofBitVec` and `UInt32.add`. -/
def bvWord (b : BitVec 32) : UInt32 := UInt32.ofBitVec b + 1

/-- `bvWord` times a word: a call of the member `bvWord` and of `UInt32.mul`. -/
def bvPlus (b : BitVec 32) (k : UInt32) : UInt32 := bvWord b * k

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
---
info: contract: calls: the body of CertiLeanTest.Certify.ContractModuleConversions.plusWord has a call of lean_usize_of_nat, a function of lean.h whose body the C file takes from the conversions of `ToClight.ofNatDefinitions`; lean_usize_of_nat has no header row
-/
#guard_msgs (drop warning, all) in
certilean? plusWord

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
---
info: contract: the contract module route at the reads of the `Array` table states no total; CertiLeanTest.Certify.ContractModuleConversions.sizeTwice.certified.refines holds at the source model with the `Array` calls under the counts, the contracts of the registry comparisons, of the table and of the Nat arithmetic and the read tie (`EndToEnd.CountedContractArrayModuleCallRefines`)
-/
#guard_msgs (drop warning, all) in
certilean? sizeTwice

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
---
info: contract: the counted route states no total; CertiLeanTest.Certify.ContractModuleConversions.bvPlus.certified.refines holds under the counts, the contracts of the registry comparisons and of the Nat and the `Int` arithmetic and the tie of the route (`EndToEnd.HeaderRouteModuleCallRefines`, with closed terms `EndToEnd.HeaderRouteTablesModuleCallRefines`, with closures `EndToEnd.HeaderRouteBuiltModuleCallRefines` or `EndToEnd.HeaderRouteClosuresModuleCallRefines`)
-/
#guard_msgs (drop warning, all) in
certilean? bvPlus

end CertiLeanTest.Certify.ContractModuleConversions
