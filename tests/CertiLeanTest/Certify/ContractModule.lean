/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

/-!
# Tests for the contract module route of `certilean`

The contract module route (`Tactic.Certify.ContractModule`) takes a body of the line route whose
module calls a comparison of the contract registry (`CertiLean.Simulation.Contract`) from a body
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
* Modules that read the `Array` table: `isLong` calls `String.length` (`lean_string_length`), an
  operation of that table with no header row, and is certified alone on the contract route at the
  reads of the table (`EndToEnd.ArrayContractCallRefines`). `timesLong` calls
  `instDecidableEqTimes.decEq` and `isLong`, and `intLong`, the same with two integers, calls
  `Int.decEq` and `isLong`: the contract module route at the reads of the table certifies both.

`ContractModule.SelfCalls` has the modules of one definition that calls itself.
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

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean instDecidableEqTimes.decEq
#assert_axioms instDecidableEqTimes.decEq.certified.refines instDecidableEqTimes.decEq.certified.total

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean instDecidableEqTimes
#assert_axioms instDecidableEqTimes.certified.refines instDecidableEqTimes.certified.total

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

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean sameInt
#assert_axioms sameInt.certified.refines sameInt.certified.total_numbers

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

-- Certified by the contract module route at the reads of the `Array` table: the module of
-- `timesLong`, `instDecidableEqTimes.decEq` and `isLong` calls `String.length`, an operation of the
-- table, and has no count steps.
/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean timesLong

/-- A comparison of two integers (a call of `Int.decEq`) and a call of `isLong`. -/
def intLong (a b : Int) (s : String) : Bool := decide (a = b) && isLong s

-- Certified by the contract module route at the reads of the `Array` table, like `timesLong`:
-- the module of `intLong` and `isLong` calls `String.length` and `Int.decEq`.
/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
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

end CertiLean.Tactic.ContractModuleTests
