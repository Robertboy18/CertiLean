/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanCertify.Extern
import CertiLeanTest.Certify.LinkedCut

/-!
# The report lists the calls of the C file of the certificate

`recordedCallees` reads the calls of a function off the C file of one recording. This file can
have less than the code of the module, when it leaves out the initializers of closed terms, and
more, when certify linked functions of other modules into it.

* A linked function is not among the functions of other modules, and what its body calls is
  listed.
* What only an initializer calls that the recording leaves out is in no list, and neither is the
  closed term.
* The calls of two files together have those of each.
-/

namespace CertiLeanTest.RecordedCallees

open Lean CertiLean.Tactic CertiLean.Tactic.LinkedCutTests CertiLean.Tactic.Certify CertiLeanCertify

/-- Reads a closed term whose initializer calls `Int8.ofInt` and `externalOf`, and calls
`logTwo`. -/
@[noinline] def reads (x : UInt8) : (Int8 × UInt32) × UInt8 :=
  ((Int8.ofInt (Int.ofNat "ab".length), DecideTests.Linked.externalOf 5),
    DecideTests.Linked.logTwo x)

/-- What `implementationCallees` gives. -/
abbrev Calls := Array (Name × Option String) × Array Name × Except String HeaderCalls

/-- Three of the lists in `calls`: the external C functions, the functions of other modules, and
the functions of `lean.h` that the function section calls. -/
def lists (calls : Calls) : Except String (List Name × List Name × List String) :=
  return (calls.1.toList.map (·.1), calls.2.1.toList, (← calls.2.2).functionSection.toList)

/-- The calls of `reads` by its code in this module. -/
def ofModule : Elab.Term.TermElabM Calls :=
  implementationCallees ``reads

/-- The calls of `reads` by the C file of its recording with the functions of other modules linked
and room for `limit` declarations, and whether this file leaves the initializers out. -/
def ofFile (limit : Nat) : Elab.Term.TermElabM (Bool × Calls) := withoutModifyingEnv do
  let (_, recording) ← linkAndRecord ``reads limit
  return (recording.isCut, ← recordedCallees ``reads recording)

/--
info: Except.ok ([`Int.ofNat, `Int8.ofInt],
 [`CertiLean.Tactic.DecideTests.Linked.externalOf, `CertiLean.Tactic.DecideTests.Linked.logTwo],
 ["lean_unsigned_to_nat", "lean_obj_once_cold", "lean_uint32_once_cold", "lean_box_uint32", "lean_uint8_once_cold",
  "lean_box", "lean_alloc_ctor", "lean_ctor_set"])
-/
#guard_msgs (whitespace := lax) in
#eval return lists (← ofModule)

-- With the initializers: `external` and `UInt8.log2` are calls of the two linked functions.
/--
info: (false,
 Except.ok ([`Int.ofNat, `Int8.ofInt, `CertiLean.Tactic.DecideTests.Linked.external, `UInt8.log2],
  [],
  ["lean_unsigned_to_nat", "lean_obj_once_cold", "lean_uint32_once_cold", "lean_box_uint32", "lean_uint8_once_cold",
   "lean_box", "lean_alloc_ctor", "lean_ctor_set"]))
-/
#guard_msgs (whitespace := lax) in
#eval return ((← ofFile 96).1, lists (← ofFile 96).2)

-- Without them: only the call of the linked `logTwo` stays.
/--
info: (true, Except.ok ([`UInt8.log2], [], ["lean_obj_once_cold", "lean_box", "lean_alloc_ctor", "lean_ctor_set"]))
-/
#guard_msgs (whitespace := lax) in
#eval return ((← ofFile 0).1, lists (← ofFile 0).2)

-- Both files: the claims about the code without the linked bodies are about the first one.
/--
info: Except.ok ([`Int.ofNat, `Int8.ofInt, `UInt8.log2],
 [`CertiLean.Tactic.DecideTests.Linked.externalOf, `CertiLean.Tactic.DecideTests.Linked.logTwo],
 ["lean_unsigned_to_nat", "lean_obj_once_cold", "lean_uint32_once_cold", "lean_box_uint32", "lean_uint8_once_cold",
  "lean_box", "lean_alloc_ctor", "lean_ctor_set"])
-/
#guard_msgs (whitespace := lax) in
#eval return lists (joinCallees (← ofModule) (← ofFile 0).2)

-- A function that one function section calls is not one of the initializer alone.
/--
info: Except.ok (["f", "g"], ["h"])
-/
#guard_msgs (whitespace := lax) in
#eval show Except String (List String × List String) from do
  let calls ← (joinCallees (#[], #[], .ok { functionSection := #["f"], initializer := #["g"] })
    (#[], #[], .ok { functionSection := #["g"], initializer := #["f", "h"] })).2.2
  return (calls.functionSection.toList, calls.initializer.toList)

end CertiLeanTest.RecordedCallees
