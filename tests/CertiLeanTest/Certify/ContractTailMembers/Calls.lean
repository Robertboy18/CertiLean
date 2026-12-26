/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import CertiLeanTest.Certify.EarlierDecision

/-!
# Self calls in tail position after a call of another member

`toDigitsCore` is `Nat.toDigitsCore` word for word: it calls itself in tail position and calls
`digitChar`, so from this root, which makes self calls in tail position, the module has two
members. The self tail module route does not take it (its witness has a hole that is no self
call in tail position), and the contract module route takes the module
(`ContractModule.tailModule`), as it takes `halves`, whose member `half` is kept out of line by
`noinline`: both are certified, `EndToEnd.DeepSetsNatArithModuleCallRefines`, examples of the
route. `countDown` has the same shape but compares and subtracts `Int`s, which that route does not
take with self calls in tail position: the self tail module route rejects it, and the counted route
(`Tactic.Certify.CountedRoute`), one of the last passes, takes both and certifies it over the values
of its closed `Int`s.

`gcdHalves` makes the self calls itself, calls `half` and calls `Nat.gcd`, an operation of the table
of `ContractTailMembers.NatCalls`: it has the claim of the modules there,
`Closing.Input.CountedDropsNatCallModuleCallRefines`.
-/

namespace CertiLeanTest.Certify.ContractTailMembers

open CertiLean.CompCert.V318.Concrete.Runtime (Contract.registry Contract.NatArith.family Contract.IntArith.family)

/-- `Nat.digitChar` word for word. -/
def digitChar (n : Nat) : Char :=
  if n = 0 then '0' else
  if n = 1 then '1' else
  if n = 2 then '2' else
  if n = 3 then '3' else
  if n = 4 then '4' else
  if n = 5 then '5' else
  if n = 6 then '6' else
  if n = 7 then '7' else
  if n = 8 then '8' else
  if n = 9 then '9' else
  if n = 0xa then 'a' else
  if n = 0xb then 'b' else
  if n = 0xc then 'c' else
  if n = 0xd then 'd' else
  if n = 0xe then 'e' else
  if n = 0xf then 'f' else
  '*'

/-- `Nat.toDigitsCore` word for word. -/
def toDigitsCore (base : Nat) : Nat → Nat → List Char → List Char
  | 0,      _, ds => ds
  | fuel+1, n, ds =>
    let d  := digitChar <| n % base;
    let n' := n / base;
    if n' = 0 then d::ds
    else toDigitsCore base fuel n' (d::ds)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean toDigitsCore

example := (toDigitsCore.certified.refines :
  CertiLean.EndToEnd.DeepSetsNatArithModuleCallRefines _ _ _ _ _ _)

/-- Halves a number; `noinline` keeps it a member of the module of `halves`. -/
@[noinline] def half (n : Nat) : Nat := n / 2

/-- The halves of a number down to `1`, each call of `half` in front of the self call. -/
def halves : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | fuel+1, n, acc => if n = 0 then acc else halves fuel (half n) (n :: acc)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean halves

example := (halves.certified.refines :
  CertiLean.EndToEnd.DeepSetsNatArithModuleCallRefines _ _ _ _ _ _)

/-- A loop that counts an `Int` down: it calls `digitChar` and calls itself in tail position, and
compares and subtracts `Int`s. -/
def countDown : Nat → Int → List Char → List Char
  | 0, _, ds => ds
  | fuel+1, i, ds => if i < 0 then ds else countDown fuel (i - 1) (digitChar (fuel % 10) :: ds)

/-- error: certilean: G (residual): callee: the self tail module route does not take the module of CertiLeanTest.Certify.ContractTailMembers.countDown, which has a self call in tail position: a body under a hole of the witness value (hole) is not a self call in tail position that the emitter writes in place with the parameters assigned in order (`selfTailCheck`) or through temporaries (`selfTailBufferedCheck`) -/
#guard_msgs (drop warning, all) in
certilean_before_passes countDown

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean countDown

example := (countDown.certified.refines : ∀ value, _ →
  CertiLean.EndToEnd.HeaderRouteTablesModuleCallRefines _ _ _ _ _ value _ _ _ _
    (asked := Contract.registry ++ Contract.NatArith.family.entries ++ Contract.IntArith.family.entries))

/-- Halves the sum of an accumulator and `Nat.gcd k 12` down to `k = 0`, calling `half` in front
of the self call. -/
def gcdHalves : Nat → Nat → Nat
  | 0, acc => acc
  | k+1, acc => gcdHalves k (half (acc + Nat.gcd k 12))

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean gcdHalves

example := (gcdHalves.certified.refines :
  CertiLean.EndToEnd.Closing.Input.CountedDropsNatCallModuleCallRefines _ _ _ _ _)

end CertiLeanTest.Certify.ContractTailMembers
