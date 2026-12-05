/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Codegen.Certify

/-!
# Header calls next to once reads and ground statics

The callee and line routes of `certify_codegen` take as call targets the functions of `lean.h`
with header rows that the selected body and the bodies it reaches call (`Calls.lineHeaders`, over
`Calls.reach`), not those that any body of the recording calls. A body with header calls is
also tried on the ground and once routes, which search it with the header targets at the function
map of the header links (`Statics.HeaderCalls`), and state their claims with the calls of the
links closed (`Closing.Input.CalleeEntryReady.groundLinkedCallRefines`,
`Closing.Input.CalleeEntryReady.onceCellsLinkedCallRefines`).

* `sizeOrClosed` is `RandomSeed16.sample21` of the corpus, and `sizeSum` a body with one closed
  term of `USize`: each body reads a closed term through `lean_usize_once`, and the initializers
  of the closed terms call `USize.add` and `USize.lor`, whose header rows hold on 64-bit targets
  only (the premise `System.Platform.numBits = 64`). Those initializers are bodies of the
  recording that the selected body does not reach, so they give it no header node, and the once
  route certifies it as a body without header calls: `refines` under `OnceStatics.Warm`,
  `refines_cold` under `OnceInitRefines`, and no `links`.
* `int32AddOnce` calls `Int32.add`, a function of `lean.h` with a header row, and reads the closed
  term of `15 : Int32` through `lean_uint32_once`; `describeWord` calls `UInt32.decEq`, which has a
  header row, and reads the ground statics of the strings `"zero"` and `"other"`. Each body has
  both features: certify states `links`, and `refines` on the once route (`OnceCallRefines` under
  `OnceStatics.Warm`) and on the ground route (`GroundCallRefines` under `GroundStatics.Placed`),
  each proved by the linked theorem of its route. At `int32AddOnce` it also states the cold claim
  `refines_cold` over the links (`OnceColdCallRefines` under `OnceInitRefines`,
  `Closing.Input.CalleeEntryReady.onceColdReadsCallRefines`).
-/

namespace LeanCodegenTest.Codegen.HeaderOnce

/-- As `RandomSeed16.sample21`: a closed term of `USize` whose initializers call `USize.add` and
`USize.lor`. -/
def sizeOrClosed (_x0 : Option UInt32) (_x1 : UInt32) : USize := ((1 + 4294967295) ||| 7)

/-- A closed term of `USize` whose initializer calls `USize.add`. -/
def sizeSum (_x : UInt32) : USize := 1 + 4294967295

/-- A call of `Int32.add` and a read of the closed term of `15 : Int32`. -/
def int32AddOnce (x : Int32) : Int32 := x + 15

/-- A call of `UInt32.decEq` and reads of the ground statics of two strings. -/
def describeWord (n : UInt32) : String := if n == 0 then "zero" else "other"

end LeanCodegenTest.Codegen.HeaderOnce

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
set_option maxHeartbeats 400000 in
certify_codegen LeanCodegenTest.Codegen.HeaderOnce.sizeOrClosed

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
set_option maxHeartbeats 400000 in
certify_codegen LeanCodegenTest.Codegen.HeaderOnce.sizeSum

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
set_option maxHeartbeats 400000 in
certify_codegen LeanCodegenTest.Codegen.HeaderOnce.int32AddOnce

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
set_option maxHeartbeats 400000 in
certify_codegen LeanCodegenTest.Codegen.HeaderOnce.describeWord

open Lean in
run_meta do
  let env ← getEnv
  let ns := `LeanCodegenTest.Codegen.HeaderOnce
  -- The two bodies of the once route: the warm and the cold claim, and no header links.
  for f in [`sizeOrClosed, `sizeSum] do
    for part in [`cells, `refines, `refines_cold] do
      unless env.contains (ns ++ f ++ `codegen ++ part) do
        throwError "certify did not state {ns ++ f ++ `codegen ++ part}"
    if env.contains (ns ++ f ++ `codegen ++ `links) then
      throwError "certify took a header node of an initializer that {ns ++ f} does not reach"
  -- The two bodies with header calls and reads: the links, and the body certified at the function
  -- map of the links, which the claims of the linked theorems of the routes take
  -- (`Closing.Input.CalleeEntryReady.onceCellsLinkedCallRefines`, `groundLinkedCallRefines`).
  for (f, part) in [(`int32AddOnce, `cells), (`describeWord, `statics)] do
    for part in [part, `links, `refines] do
      unless env.contains (ns ++ f ++ `codegen ++ part) do
        throwError "certify did not state {ns ++ f ++ `codegen ++ part}"
    let some bodyReady := env.find? (ns ++ f ++ `codegen ++ `body_ready) | unreachable!
    unless bodyReady.type.getUsedConstants.contains (ns ++ f ++ `codegen ++ `links) do
      throwError "the body of {ns ++ f} is not certified at the function map of its links"
  -- The cold claim of the once body with header calls, its body after the read certified at the
  -- function map of the links.
  unless env.contains (ns ++ `int32AddOnce ++ `codegen ++ `refines_cold) do
    throwError "certify did not state the cold claim of {ns ++ `int32AddOnce}"
  let some coldReady := env.find? (ns ++ `int32AddOnce ++ `codegen ++ `body_ready_cold) |
    throwError "certify did not state {ns ++ `int32AddOnce ++ `codegen ++ `body_ready_cold}"
  unless coldReady.type.getUsedConstants.contains (ns ++ `int32AddOnce ++ `codegen ++ `links) do
    throwError "the cold body of {ns ++ `int32AddOnce} is not certified at the function map of \
      its links"
