/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import CertiLeanTest.Certify.EarlierDecision

/-!
# Self calls in tail position beside calls of the exported `Nat` runtime functions

`gcdSum` sums `Nat.gcd k 12` in its local loop `go`: `Nat.gcd` is an operation of the table of the
exported `Nat` runtime functions (`Source.Model.NatCallOp`), so the module of `gcdSum` (its body
and `gcdSum.go`) is taken with the calls of the table: every member is certified at
`tails = true` under `BodyProfile.natCallAt`, and `f.certified.refines` is
`Closing.Input.CountedDropsNatCallModuleCallRefines`, from
`Closing.Input.CalleeEntryReady.countedDropsNatCallModuleTailsCallRefines_linked`, which holds for
every module whose bodies pass the kernel checks of the route; `gcdSum` is one example.
`gcdSum.go` from its own root is a module of one definition, which the route takes the same way,
with the same claim, and so is `clzShiftMod`, the shape of `BitVec.clzAuxRec` over `Nat` with the
bit test written as a shift and the reduction `% 2 ^ w` written out. `logs` calls `Nat.log2` in a
loop that builds a list. The counted route certifies the loop with the table of number operations.
-/

namespace CertiLeanTest.Certify.ContractTailMembers

open CertiLean.CompCert.V318.Concrete.Runtime (Contract.registry Contract.NatArith.family)

/-- The sum of `Nat.gcd k 12` for `k` below `n`. -/
def gcdSum (n : Nat) : Nat := go n 0
where
  go : Nat → Nat → Nat
  | 0, acc => acc
  | k+1, acc => go k (acc + Nat.gcd k 12)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean gcdSum

example := (gcdSum.certified.refines :
  CertiLean.EndToEnd.Closing.Input.CountedDropsNatCallModuleCallRefines _ _ _ _ _)

/-- Recover the exact registered statement using only release facts
from the original reached heap, even across calls of the Nat table. -/
example : type_of% @gcdSum.certified.refines_reached_assumed :=
  CertiLean.EndToEnd.CountedReachedRuns.mono gcdSum.certified.refines_numbers
    (fun _ _ _ => trivial)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean gcdSum.go

example := (gcdSum.go.certified.refines :
  CertiLean.EndToEnd.Closing.Input.CountedDropsNatCallModuleCallRefines _ _ _ _ _)

/-- The count of leading zeros of the low `w` bits of `x` from bit `n` down, the shape of
`BitVec.clzAuxRec` with `x.testBit i` written `(x >>> i) % 2 == 1` and the `% 2 ^ w` of
`BitVec.ofNat` written out: `Nat.pow` is an operation of the table. -/
def clzShiftMod (x : Nat) (w : Nat) (n : Nat) : Nat :=
  match n with
  | 0 => if (x >>> 0) % 2 == 1 then (w - 1) % 2 ^ w else w % 2 ^ w
  | n' + 1 => if (x >>> n) % 2 == 1 then (w - 1 - n) % 2 ^ w else clzShiftMod x w n'

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean clzShiftMod

example := (clzShiftMod.certified.refines :
  CertiLean.EndToEnd.Closing.Input.CountedDropsNatCallModuleCallRefines _ _ _ _ _)

/-- The list of `Nat.log2 k` for `k` below `n`. -/
def logs (n : Nat) : List Nat := loop n []
where
  loop : Nat → List Nat → List Nat
  | 0, acc => acc
  | k+1, acc => loop k (Nat.log2 k :: acc)

/-- error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLeanTest.Certify.ContractTailMembers.logs (witness value (hole), without node checks): let _x.12 := CertiLeanTest.Certify.ContractTailMembers.logs.loop n.10 _uniq.11; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation; the contract module route fails: the witness value (call 2 (cases [rc (leaf), value (call 4 (rc (hole)))])) of the member CertiLeanTest.Certify.ContractTailMembers.logs.loop has holes under the contract profile -/
#guard_msgs (drop warning, all) in
certilean_before_passes logs

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean logs
example := (logs.certified.refines :
  ∀ gives, CertiLean.EndToEnd.HeaderRouteModuleCallRefines
    { drops := true, closures := false, tags := true, scalars := false, arrays := false }
    _ _ _ _ _ (.tables gives) (asked := Contract.registry ++ Contract.NatArith.family.entries))

end CertiLeanTest.Certify.ContractTailMembers
