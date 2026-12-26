/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Certify
import CertiLeanTest.Certify.EarlierDecision

/-!
# Modules of several members with self calls in tail position over the Nat arithmetic

`nextPowerOfTwo` calls its local function `go`, which compares by `Nat.decLt`, multiplies by
`Nat.mul` and calls itself in tail position; the compiler splits `go` into `go` and
`go._redArg`, so the module of `nextPowerOfTwo.go` has two members, and the self call of
`go._redArg` is a C jump that is no call target of the contract module route. The route
certifies every member at `tails = true` over the function map
`Closing.Input.contractModuleFunctionsNat` of the module: the search leaves a `hole` at each self
call in tail position, and `BodyProfile.checkSelfTails` certifies it. `f.certified.refines` is
`Closing.Input.CountedDropsNatArithModuleCallRefines`, from
`Closing.Input.CalleeEntryReady.countedDropsNatArithModuleTailsCallRefines_linked`, which holds
for every module whose bodies pass the kernel checks of the route; `nextPowerOfTwo.go` is one
example. The module of `nextPowerOfTwo` has its body and `go._redArg`, and the same claim holds.

`replicateTR` and `range` are `List.replicateTR` and `List.range` word for word: their local loops
build a list with self calls in tail position, `replicateTR.loop` through its `_redArg` member.
Their `let`s fail `countedBigLetsModule` (the loop passes the big local `n - 1` to its self call)
and their modules pass `deepSetsModule` at the lists of `deepSetsOf`, so `f.certified.refines` is
`EndToEnd.DeepSetsNatArithModuleCallRefines`, from
`Closing.Input.CalleeEntryReady.deepSetsNatArithModuleTailsCallRefinesOver_linked`, which holds for
every module whose bodies pass the kernel checks of the route; these are examples. The module of
`replicateTR` has three members: its body, `replicateTR._redArg` and `replicateTR.loop._redArg`.
`range'TR` is `List.range'TR` word for word, whose loop `go` subtracts the step in tail position.

`names` stays rejected: its loop calls `Nat.repr` (through `toString`), a function of another
module, and the witness of `names.loop` has a hole from that call on, under the contract profile.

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

`gcdSum` sums `Nat.gcd k 12` in its local loop `go`: `Nat.gcd` is an operation of the table of the
exported `Nat` runtime functions (`Source.Model.NatCallOp`), so the module of `gcdSum` (its body
and `gcdSum.go`) is taken with the calls of the table: every member is certified at
`tails = true` under `BodyProfile.natCallAt`, and `f.certified.refines` is
`Closing.Input.CountedDropsNatCallModuleCallRefines`, from
`Closing.Input.CalleeEntryReady.countedDropsNatCallModuleTailsCallRefines_linked`, which holds for
every module whose bodies pass the kernel checks of the route; `gcdSum` is one example, and so is
`gcdHalves`, a root that makes the self calls itself and calls `half`. `gcdSum.go` from its own
root is a module of one definition, which the route takes the same way, with the same claim, and
so is `clzShiftMod`, the shape of `BitVec.clzAuxRec` over `Nat` with the bit test written as a
shift and the reduction `% 2 ^ w` written out. `logs` calls `Nat.log2` in a loop that builds a
list. The counted route certifies the loop with the table of number operations.
-/

namespace CertiLeanTest.Certify.ContractTailMembers

universe u

/-- `Nat.nextPowerOfTwo` word for word. -/
def nextPowerOfTwo (n : Nat) : Nat :=
  go 1 (by decide)
where
  go (power : Nat) (h : power > 0) : Nat :=
    if power < n then
      go (power * 2) (Nat.mul_pos h (by decide))
    else
      power
  termination_by n - power
  decreasing_by simp_wf; apply Nat.nextPowerOfTwo_dec <;> assumption

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean nextPowerOfTwo.go

example := (nextPowerOfTwo.go.certified.refines :
  CertiLean.EndToEnd.Closing.Input.CountedDropsNatArithModuleCallRefines _ _ _ _ _)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean nextPowerOfTwo

example := (nextPowerOfTwo.certified.refines :
  CertiLean.EndToEnd.Closing.Input.CountedDropsNatArithModuleCallRefines _ _ _ _ _)

/-- `List.replicateTR` word for word. -/
def replicateTR {α : Type u} (n : Nat) (a : α) : List α :=
  let rec loop : Nat → List α → List α
    | 0, as => as
    | n+1, as => loop n (a::as)
  loop n []

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean replicateTR.loop

example := (replicateTR.loop.certified.refines :
  CertiLean.EndToEnd.DeepSetsNatArithModuleCallRefines _ _ _ _ _ _)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean replicateTR

example := (replicateTR.certified.refines :
  CertiLean.EndToEnd.DeepSetsNatArithModuleCallRefines _ _ _ _ _ _)

/-- `List.range` word for word. -/
def range (n : Nat) : List Nat :=
  loop n []
where
  loop : Nat → List Nat → List Nat
  | 0,   acc => acc
  | n+1, acc => loop n (n::acc)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean range

example := (range.certified.refines :
  CertiLean.EndToEnd.DeepSetsNatArithModuleCallRefines _ _ _ _ _ _)

/-- The field-tracking module also supplies the original reached claim. -/
example : type_of% @range.certified.refines_reached_assumed :=
  CertiLean.EndToEnd.CountedReachedRuns.mono range.certified.refines_numbers
    (fun _ _ _ => trivial)

/-- `List.range'TR` word for word. -/
def range'TR (s n : Nat) (step : Nat := 1) : List Nat := go n (s + step * n) [] where
  go : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | n+1, e, acc => go n (e-step) ((e-step) :: acc)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean range'TR

example := (range'TR.certified.refines :
  CertiLean.EndToEnd.DeepSetsNatArithModuleCallRefines _ _ _ _ _ _)

/-- A loop that converts each number below `n` to a string. -/
def names (n : Nat) : List String :=
  loop n []
where
  loop : Nat → List String → List String
  | 0,   acc => acc
  | n+1, acc => loop n (toString n :: acc)

/-- error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLeanTest.Certify.ContractTailMembers.names (witness value (hole), without node checks): let _x.12 := CertiLeanTest.Certify.ContractTailMembers.names.loop n.10 _uniq.11; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation; the contract module route fails: the witness value (call 2 (cases [rc (leaf), value (call 4 (rc (rc (hole))))])) of the member CertiLeanTest.Certify.ContractTailMembers.names.loop has holes under the contract profile -/
#guard_msgs (drop warning, all) in
certilean names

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
  CertiLean.EndToEnd.HeaderRouteTablesModuleCallRefines _ _ _ _ _ value _ _ _ _)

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
    _ _ _ _ _ (.tables gives))

end CertiLeanTest.Certify.ContractTailMembers
