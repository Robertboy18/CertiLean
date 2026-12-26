/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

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

`ContractTailMembers.Calls` has the modules whose members call another member in front of the self
call, and `ContractTailMembers.NatCalls` those that call the exported `Nat` runtime functions.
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

end CertiLeanTest.Certify.ContractTailMembers
