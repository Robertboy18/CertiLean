/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Codegen.Certify

/-!
# Tests for the contract module route of `certify_codegen`

The contract module route (`Tactic.Codegen.ContractModule`) takes a body of the line route whose
module calls a comparison of the contract registry (`LeanCodegen.Runtime.Contract`) from a body
that calls another function of its C file: every body of the module passes
`ContractLine.check [] []`, and the module is certified at once, each member's body by one kernel
evaluation of `BodyModule.validate` under the contract profile. The callees are certified first, as
`certify` decides a module's functions.

* `Times`, a record of five integers with a derived `DecidableEq`, as `Std.Async.System.CPUTimes`:
  `instDecidableEqTimes.decEq` calls `Int.decEq`, the inline `lean_int_dec_eq` of
  `lean.h`, five times and is certified on the contract route of a single declaration;
  `instDecidableEqTimes` calls it and is certified with it as one module at the inline-closure
  header, since `decEq` projects the fields: `instDecidableEqTimes.codegen.refines` is
  `EndToEnd.HeaderContractModuleCallRefines`, from
  `Closing.Input.CalleeEntryReady.contractModuleCallRefinesTied_linked`.
* `sameTwice` calls `sameInt` twice, which calls `Int.decEq` and projects nothing: its claim is
  `EndToEnd.ContractModuleCallRefines` under the LP64 header, from
  `Closing.Input.CalleeEntryReady.contractModuleCallRefines_linked`, whose premise `lines` over
  the bodies of the module is `Closing.Input.contractModuleLines`.
* A member module with a `Times`-shaped member: `sameTimes` compares two `Times`, a call of the
  member `instDecidableEqTimes.decEq`, and is certified with it at the inline-closure header.
* The negative: `timesLong` calls `instDecidableEqTimes.decEq` and `isLong`, whose body calls
  `String.length`, an extern without a contract or a header row. Every body of its module passes
  the line check, so the route tries the module at the inline-closure header and does not take
  it; `timesLong` stays not certified at G (residual), and its rejection keeps the route's error
  (`ContractModule.keptFailure`): the witness of the member `isLong` has holes under the contract
  profile. `intLong`, the same with two integers, is decided under the LP64 header: its rejection
  by the contract route of a single declaration keeps the module route's error
  (`ContractModule.rejection`).
-/

namespace LeanCodegen.Tactic.ContractModuleTests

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
certify_codegen instDecidableEqTimes.decEq

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen instDecidableEqTimes

/-- `instDecidableEqTimes.codegen.refines` is the claim of the route at the inline-closure header,
over the module of `instDecidableEqTimes` and its member `instDecidableEqTimes.decEq`. -/
example :
    LeanCodegen.EndToEnd.HeaderContractModuleCallRefines instDecidableEqTimes.codegen.program
      (List.map LeanCodegen.EndToEnd.Closing.Input.declaration
        [instDecidableEqTimes.codegen.input,
          instDecidableEqTimes.codegen.callee.LeanCodegen.Tactic.ContractModuleTests.instDecidableEqTimes.decEq.input])
      instDecidableEqTimes.codegen.function instDecidableEqTimes.codegen.declaration
      instDecidableEqTimes.codegen.code :=
  instDecidableEqTimes.codegen.refines

/-- Whether two integers are equal, in a function of its own: a call of `Int.decEq`. -/
@[noinline] def sameInt (a b : Int) : Bool := decide (a = b)

/-- Two calls of `sameInt`. -/
def sameTwice (a b c : Int) : Bool := sameInt a b && sameInt b c

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen sameInt

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen sameTwice

/-- `sameTwice.codegen.refines` is the claim of the route under the LP64 header, over the module
of `sameTwice` and its member `sameInt`. -/
example :
    LeanCodegen.EndToEnd.ContractModuleCallRefines sameTwice.codegen.program
      (List.map LeanCodegen.EndToEnd.Closing.Input.declaration
        [sameTwice.codegen.input,
          sameTwice.codegen.callee.LeanCodegen.Tactic.ContractModuleTests.sameInt.input])
      sameTwice.codegen.function sameTwice.codegen.declaration sameTwice.codegen.code :=
  sameTwice.codegen.refines

/-- Whether two `Times` are equal: a call of the member `instDecidableEqTimes.decEq`. -/
def sameTimes (a b : Times) : Bool := decide (a = b)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen sameTimes

/-- `sameTimes.codegen.refines` is the claim of the route at the inline-closure header, over the
module of `sameTimes` and its `Times`-shaped member `instDecidableEqTimes.decEq`. -/
example :
    LeanCodegen.EndToEnd.HeaderContractModuleCallRefines sameTimes.codegen.program
      (List.map LeanCodegen.EndToEnd.Closing.Input.declaration
        [sameTimes.codegen.input,
          sameTimes.codegen.callee.LeanCodegen.Tactic.ContractModuleTests.instDecidableEqTimes.decEq.input])
      sameTimes.codegen.function sameTimes.codegen.declaration sameTimes.codegen.code :=
  sameTimes.codegen.refines

/-- Whether a string has more than three characters: a call of `String.length`, which has no
contract and no header row. -/
@[noinline] def isLong (s : String) : Bool := s.length > 3

/-- A comparison of two `Times` (a call of the member `instDecidableEqTimes.decEq`) and a call of
`isLong`. -/
def timesLong (a b : Times) (s : String) : Bool := decide (a = b) && isLong s

-- The rejection without the shaped routes, with the error of the contract module route at the
-- inline-closure header (`ContractModule.keptFailure`), which names the member `isLong`.
/--
error: certify_codegen: G (residual): callee: the body validator leaves 1 hole in the body of LeanCodegen.Tactic.ContractModuleTests.timesLong (witness hole, without node checks): let _x.25 := LeanCodegen.Tactic.ContractModuleTests.instDecidableEqTimes.decEq a.22 b.23; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation; the contract module route fails: the witness value (hole) of the member LeanCodegen.Tactic.ContractModuleTests.isLong has holes under the contract profile
-/
#guard_msgs (drop warning, all) in
certify_codegen timesLong

/-- A comparison of two integers (a call of `Int.decEq`) and a call of `isLong`. -/
def intLong (a b : Int) (s : String) : Bool := decide (a = b) && isLong s

-- Under the LP64 header: the rejection of the contract route of a single declaration, with the
-- error of the contract module route (`ContractModule.rejection`), which names the member `isLong`.
/--
error: certify_codegen: S (selection): callee: the contract route: the witness call 1 (cases [leaf, hole]) has holes under the contract profile; the contract module route fails: the witness value (hole) of the member LeanCodegen.Tactic.ContractModuleTests.isLong has holes under the contract profile
-/
#guard_msgs (drop warning, all) in
certify_codegen intLong

end LeanCodegen.Tactic.ContractModuleTests
