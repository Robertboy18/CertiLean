/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

/-!
# Tests for the contract module route of `certilean`

The contract module route (`Tactic.Certify.ContractModule`) takes a body of the line route whose
module calls a comparison of the contract registry (`CertiLean.Runtime.Contract`) from a body
that calls another function of its C file: every body of the module passes
`ContractLine.check [] []`, and the module is certified at once, each member's body by one kernel
evaluation of `BodyModule.validate` under the contract profile. The callees are certified first, as
`certify` decides a module's functions.

* `Times`, a record of five integers with a derived `DecidableEq`, as `Std.Async.System.CPUTimes`:
  `instDecidableEqTimes.decEq` calls `Int.decEq`, the inline `lean_int_dec_eq` of
  `lean.h`, five times and is certified on the contract route of a single declaration;
  `instDecidableEqTimes` calls it and is certified with it as one module at the inline-closure
  header, since `decEq` projects the fields: `instDecidableEqTimes.certified.refines` is
  `EndToEnd.HeaderContractModuleCallRefines`, from
  `Closing.Input.CalleeEntryReady.contractModuleCallRefinesTied_linked`.
* `sameTwice` calls `sameInt` twice, which calls `Int.decEq` and projects nothing: its claim is
  `EndToEnd.ContractModuleCallRefines` under the LP64 header, from
  `Closing.Input.CalleeEntryReady.contractModuleCallRefines_linked`, whose premise `lines` over
  the bodies of the module is `Closing.Input.contractModuleLines`.
* A member module with a `Times`-shaped member: `sameTimes` compares two `Times`, a call of the
  member `instDecidableEqTimes.decEq`, and is certified with it at the inline-closure header.
* The negative: `timesLong` calls `instDecidableEqTimes.decEq` and `isLong`, whose body calls
  `String.length` (`lean_string_length`), an operation of the `Array` table with no header row:
  `isLong` alone is certified on the contract route at the reads of the table
  (`EndToEnd.ArrayContractCallRefines`), but the contract profile has no row for it. Every body of
  the module of `timesLong` passes the line check, so the route tries the module at the
  inline-closure header and does not take it; `timesLong` stays not certified at G (residual),
  and its rejection keeps the route's error (`ContractModule.keptFailure`): the witness of the
  member `isLong` has holes under the contract profile. `intLong`, the same with two integers,
  is decided under the LP64 header: its rejection by the contract route of a single declaration
  keeps the module route's error (`ContractModule.rejection`).
* A self call: `sumWhile` calls `Nat.decEq`, the inline `lean_nat_dec_eq` of `lean.h`, and itself
  outside tail position, and calls no other function of its C file. The contract route of a single
  declaration does not take it (`ContractLine.check` rejects a full application of the
  declaration), and this route certifies it as the module of its definition alone
  (`Module.callsItself`): `sumWhile.certified.refines` is `EndToEnd.ContractModuleCallRefines` over
  `[sumWhile]`. `zerosWhile`, the same self call building a list, also allocates a constructor
  with a field (`List.cons`) and boxes one with none (`List.nil`, `lean_box(0)`). `sumTo`, a sum
  of naturals with the same self call, decrements its `Nat` locals (`dec`, not persistent): the
  route certifies it with drops and the Nat arithmetic of `lean.h` (`Nat.add`), at
  `EndToEnd.Closing.Input.CountedDropsNatArithModuleCallRefines` over `[sumTo]`.
-/

namespace CertiLean.Tactic.ContractModuleTests

/-- A record of five integers with a derived `DecidableEq`, as `Std.Async.System.CPUTimes`. -/
structure Times where
  /-- The first integer. -/
  user : Int
  /-- The second integer. -/
  nice : Int
  /-- The third integer. -/
  system : Int
  /-- The fourth integer. -/
  idle : Int
  /-- The fifth integer. -/
  interrupt : Int
  deriving DecidableEq

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean instDecidableEqTimes.decEq

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean instDecidableEqTimes

/-- `instDecidableEqTimes.certified.refines` is the claim of the route at the inline-closure header,
over the module of `instDecidableEqTimes` and its member `instDecidableEqTimes.decEq`. -/
example :
    CertiLean.EndToEnd.HeaderContractModuleCallRefines instDecidableEqTimes.certified.program
      (List.map CertiLean.EndToEnd.Closing.Input.declaration
        [instDecidableEqTimes.certified.input,
          instDecidableEqTimes.certified.callee.CertiLean.Tactic.ContractModuleTests.instDecidableEqTimes.decEq.input])
      instDecidableEqTimes.certified.function instDecidableEqTimes.certified.declaration
      instDecidableEqTimes.certified.code :=
  instDecidableEqTimes.certified.refines

/-- Whether two integers are equal, in a function of its own: a call of `Int.decEq`. -/
@[noinline] def sameInt (a b : Int) : Bool := decide (a = b)

/-- Two calls of `sameInt`. -/
def sameTwice (a b c : Int) : Bool := sameInt a b && sameInt b c

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean sameInt

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean sameTwice

/-- `sameTwice.certified.refines` is the claim of the route under the LP64 header, over the module
of `sameTwice` and its member `sameInt`. -/
example :
    CertiLean.EndToEnd.ContractModuleCallRefines sameTwice.certified.program
      (List.map CertiLean.EndToEnd.Closing.Input.declaration
        [sameTwice.certified.input,
          sameTwice.certified.callee.CertiLean.Tactic.ContractModuleTests.sameInt.input])
      sameTwice.certified.function sameTwice.certified.declaration sameTwice.certified.code :=
  sameTwice.certified.refines

/-- Whether two `Times` are equal: a call of the member `instDecidableEqTimes.decEq`. -/
def sameTimes (a b : Times) : Bool := decide (a = b)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean sameTimes

/-- `sameTimes.certified.refines` is the claim of the route at the inline-closure header, over the
module of `sameTimes` and its `Times`-shaped member `instDecidableEqTimes.decEq`. -/
example :
    CertiLean.EndToEnd.HeaderContractModuleCallRefines sameTimes.certified.program
      (List.map CertiLean.EndToEnd.Closing.Input.declaration
        [sameTimes.certified.input,
          sameTimes.certified.callee.CertiLean.Tactic.ContractModuleTests.instDecidableEqTimes.decEq.input])
      sameTimes.certified.function sameTimes.certified.declaration sameTimes.certified.code :=
  sameTimes.certified.refines

/-- Whether a string has more than three characters: a call of `String.length`
(`lean_string_length`), an operation of the `Array` table with no header row. -/
@[noinline] def isLong (s : String) : Bool := s.length > 3

/-- A comparison of two `Times` (a call of the member `instDecidableEqTimes.decEq`) and a call of
`isLong`. -/
def timesLong (a b : Times) (s : String) : Bool := decide (a = b) && isLong s

-- The rejection without the shaped routes, with the error of the contract module route at the
-- inline-closure header (`ContractModule.keptFailure`), which names the member `isLong`.
/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLean.Tactic.ContractModuleTests.timesLong (witness hole, without node checks): let _x.25 := CertiLean.Tactic.ContractModuleTests.instDecidableEqTimes.decEq a.22 b.23; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation; the contract module route fails: the witness value (hole) of the member CertiLean.Tactic.ContractModuleTests.isLong has holes under the contract profile
-/
#guard_msgs (drop warning, all) in
certilean timesLong

/-- A comparison of two integers (a call of `Int.decEq`) and a call of `isLong`. -/
def intLong (a b : Int) (s : String) : Bool := decide (a = b) && isLong s

-- Under the LP64 header: the rejection of the contract route of a single declaration, with the
-- error of the contract module route (`ContractModule.rejection`), which names the member `isLong`.
/--
error: certilean: S (selection): callee: the contract route: the witness call 1 (cases [leaf, hole]) has holes under the contract profile; the contract module route fails: the witness value (hole) of the member CertiLean.Tactic.ContractModuleTests.isLong has holes under the contract profile
-/
#guard_msgs (drop warning, all) in
certilean intLong

-- `isLong` alone: the contract route at the reads of the `Array` table takes its call of
-- `String.length` (`lean_string_length`) and its comparison.
/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean isLong

/-- The claim of `isLong`: the generated function, which calls the external `lean_string_length`,
refines its body at the source model with the `Array` calls under the contracts and the joint
tie, at every entry world and entry heap. -/
example : CertiLean.EndToEnd.ArrayContractCallRefines isLong.certified.program
    isLong.certified.function isLong.certified.declaration isLong.certified.code :=
  isLong.certified.refines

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
