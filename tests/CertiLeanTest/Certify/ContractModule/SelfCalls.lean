/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

/-!
# Self calls on the contract module route

`sumWhile` calls `Nat.decEq`, the inline `lean_nat_dec_eq` of `lean.h`, and itself outside tail
position, and calls no other function of its C file. The contract route of a single declaration does
not take it (`ContractLine.check` rejects a full application of the declaration), and the contract
module route (`Tactic.Certify.ContractModule`) certifies it as the module of its definition alone
(`Module.callsItself`): `sumWhile.certified.refines` is `EndToEnd.ContractModuleCallRefines` over
`[sumWhile]`. `zerosWhile`, the same self call building a list, also allocates a constructor
with a field (`List.cons`) and boxes one with none (`List.nil`, `lean_box(0)`). `sumTo`, a sum
of naturals with the same self call, decrements its `Nat` locals (`dec`, not persistent): the
route certifies it with drops and the Nat arithmetic of `lean.h` (`Nat.add`), at
`EndToEnd.Closing.Input.CountedDropsNatArithModuleCallRefines` over `[sumTo]`.
-/

namespace CertiLean.Tactic.ContractModuleTests

/-- The sum `x + (x - 1) + ... + 1` (modulo `2 ^ 32`) while the natural `n` is not `0`: a call of
`Nat.decEq` and a self call outside tail position. -/
partial def sumWhile (n : Nat) (x : UInt32) : UInt32 :=
  if n == 0 || x == 0 then 0 else sumWhile n (x - 1) + x

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean sumWhile

/-- `sumWhile.certified.refines` is the claim of the route under the LP64 header, over the module of
`sumWhile` alone. -/
example :
    CertiLean.EndToEnd.ContractModuleCallRefines sumWhile.certified.program
      (List.map CertiLean.EndToEnd.Closing.Input.declaration [sumWhile.certified.input])
      sumWhile.certified.function sumWhile.certified.declaration sumWhile.certified.code :=
  sumWhile.certified.refines

/-- The list of `x` zeros while the natural `n` is not `0`: a call of `Nat.decEq`, a self call
outside tail position, `List.cons` and `List.nil`. -/
partial def zerosWhile (n : Nat) (x : UInt32) : List Nat :=
  if n == 0 || x == 0 then [] else 0 :: zerosWhile n (x - 1)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean zerosWhile

/-- `zerosWhile.certified.refines` is the claim of the route under the LP64 header, over the module
of `zerosWhile` alone. -/
example :
    CertiLean.EndToEnd.ContractModuleCallRefines zerosWhile.certified.program
      (List.map CertiLean.EndToEnd.Closing.Input.declaration [zerosWhile.certified.input])
      zerosWhile.certified.function zerosWhile.certified.declaration zerosWhile.certified.code :=
  zerosWhile.certified.refines

/-- The sum `0 + 1 + ... + n`: a call of `Nat.decEq`, a self call outside tail position and
decrements of `Nat` locals. -/
def sumTo : Nat → Nat
  | 0 => 0
  | n + 1 => sumTo n + (n + 1)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean sumTo

/-- The claim of `sumTo` at its module, from arguments that are big numbers. -/
example :
    CertiLean.EndToEnd.Closing.Input.CountedDropsNatArithModuleCallRefines sumTo.certified.program
      (List.map CertiLean.EndToEnd.Closing.Input.declaration [sumTo.certified.input])
      sumTo.certified.function sumTo.certified.declaration sumTo.certified.code :=
  sumTo.certified.refines

end CertiLean.Tactic.ContractModuleTests
