/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanTest.Certify.Verdict
import CertiLean.Tactic.Certify.Info

/-!
# Tests for the call route of `certilean`

`certilean` states `f.certified.total`, Lean source → C correctness (`Source.Claim.TotalCorrect` over
`Source.Claim.clightSystem`, for every runtime interface), for scalar bodies that call other
functions of the C file (`Tactic.Certify.CallRoute.certifyCalls`). It builds the `CallsReturn`
derivation of the generated body node by node from the recorded program
(`Tactic.Certify.Calls.callsReturn`), discharges `CallTarget` from that program, certifies each
callee first, in the order of the calls, as `f.certified.callee.<callee>.computes`, and composes
`computes_of_callsReturn` and `totalCorrect_of_computes_silent` (at `runtime.silent`).

* `callSame` calls `same` (a chain of two generated functions): `same.certified.total` by the
  call-free route, and `callSame.certified.total` by the call route;
* `usePick` calls `pick` twice, with a `Bool`, a byte and a literal as arguments;
* `flipTwice` calls `flip` on an enumeration;
* `addOne` calls `lean_uint32_add`, whose body the C file takes from `lean.h`
  (`UIntHeaderClight.definitions`): the call route takes the call by the header row
  `Tactic.Header.UInt32.computes_add`, and `addOne.certified.total` is total correctness;
* `xorBranches` is `x ^^^ x` behind two `if`s whose branches are `x`, which the compiler folds to
  one call of `lean_uint32_xor`: the returned value is `x ^^^ x`, not `xorBranches x` by
  `Eq.refl`, and the call route proves the equation of the two by `simp`
  (`Tactic.Certify.Calls.returnEquation`);
* `notContinuation` (`b &&& 0xC0 != 0x80`) branches on a comparison that the arguments do not
  decide: the call route certifies it with a `total`, and its `Computes` proof splits on the
  comparison (`Tactic.Certify.conditionSplit?`);
* `nextTwice` calls `next`, whose body is a `switch`: the `Computes` theorem of the callee `next`
  runs the case that the switch selects on each shade (`CallsReturn.switch`), and the call route
  certifies `nextTwice` with a `total` at every runtime interface; `nextTwice_returnsAtCalls` is
  `EndToEnd.ReturnsAtCalls` from it (`EndToEnd.ReturnsAtCalls.of_totalCorrect`);
* `log2Of` calls the extern `lean_uint32_log2`, whose loop the C file takes from `lean.h`: the
  call route takes it by the header row `UInt32.computes_log2`;
* `mixOf` calls the extern `lean_uint64_mix_hash`, which has no header row but a contract: the
  table route certifies it, with no total correctness theorem;
* negative test: `externalOf` calls the extern `lean_certify_test_external`, which has no header
  row, no contract and no body in the C file.

`Calls.Literals` has the 64-bit and `USize` literals of the call route, `Calls.PowerOfTwo` the products
and quotients that the compiler writes as shifts, and `Calls.Comparisons` the chains of comparisons and
the holes that other routes leave at calls.
-/

namespace CertiLeanTest.Certify.Calls

open CertiLean CertiLean.Source.Claim CertiLean.EndToEnd

/-! ## A chain: `callSame` calls `same` -/

/-- The identity of `UInt32`, kept as a function of its own in the C file. -/
@[noinline] def same (x : UInt32) : UInt32 := x

/-- `same x`, a call of the internal function `same`. -/
def callSame (x : UInt32) : UInt32 := same x

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean same

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean callSame

-- The body checker links the same callee in the same program as the source theorem below.
example := (callSame.certified.refines : ModuleCallRefines callSame.certified.program
  ([callSame.certified.input, callSame.certified.callee.CertiLeanTest.Certify.Calls.same.input].map
    Closing.Input.declaration)
  callSame.certified.function callSame.certified.declaration callSame.certified.code)

/-- Lean source → C correctness for `same`, by the call-free route. -/
example (runtime : CompCert.V318.Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem same.certified.program runtime same.certified.function)
      (clightCallInputs same.certified.program runtime fun a : UInt32 =>
        List.map scalarValue [.uint32 a])
      (clightOutputs same.certified.program runtime (fun b => scalarValue (.uint32 b))
        uint32Value_injective)
      (fun a => same a) :=
  same.certified.total runtime

/-- The callee certificate of `same` in the program of `callSame`: its function in that
program computes `same a` from `a`, for every runtime interface. -/
example (runtime : CompCert.V318.Concrete.Runtime.Interface) (a : UInt32) :
    Runtime.Header.Inline.Computes callSame.certified.program runtime
      callSame.certified.callee.CertiLeanTest.Certify.Calls.same.input.function
      (List.map scalarValue [.uint32 a]) (scalarValue (.uint32 (same a))) :=
  callSame.certified.callee.CertiLeanTest.Certify.Calls.same.computes runtime a

/-- Lean source → C correctness for `callSame`, whose body calls `same`: in every runtime interface,
every execution of a call of its Clight function on the word of `x` with a call continuation
ends, and it returns the word of `callSame x`. -/
example (runtime : CompCert.V318.Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem callSame.certified.program runtime callSame.certified.function)
      (clightCallInputs callSame.certified.program runtime fun a : UInt32 =>
        List.map scalarValue [.uint32 a])
      (clightOutputs callSame.certified.program runtime (fun b => scalarValue (.uint32 b))
        uint32Value_injective)
      (fun a => callSame a) :=
  callSame.certified.total runtime

/-- info: 'CertiLeanTest.Certify.Calls.callSame.certified.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms callSame.certified.total

/-! ## Bytes, Booleans, literals and enumerations -/

/-- The first byte if `b` holds, the second otherwise. -/
@[noinline] def pick (b : Bool) (x y : UInt8) : UInt8 := if b then x else y

/-- Two nested calls of `pick`, one with the literal `7`. -/
def usePick (b : Bool) (x : UInt8) : UInt8 := pick b x (pick b 7 x)

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean usePick

/-- Lean source → C correctness for `usePick`: the arguments of the calls are a `Bool`, a byte and a
literal, each cast to its parameter type. -/
example (runtime : CompCert.V318.Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem usePick.certified.program runtime usePick.certified.function)
      (clightCallInputs usePick.certified.program runtime fun a : Bool × UInt8 =>
        List.map scalarValue [.uint8 a.1.toUInt8, .uint8 a.2])
      (clightOutputs usePick.certified.program runtime (fun b => scalarValue (.uint8 b))
        uint8Value_injective)
      (fun a => usePick a.1 a.2) :=
  usePick.certified.total runtime

/-- info: 'CertiLeanTest.Certify.Calls.usePick.certified.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms usePick.certified.total

/-- Two modes, which Lean represents by their constructor indices as `UInt8`. -/
inductive Mode where
  | dark
  | light

/-- The other mode. -/
@[noinline] def flip : Mode → Mode
  | .dark => .light
  | .light => .dark

/-- `flip (flip m)`. -/
def flipTwice (m : Mode) : Mode := flip (flip m)

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean flipTwice

/-- info: 'CertiLeanTest.Certify.Calls.flipTwice.certified.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms flipTwice.certified.total

/-! ## The line route after the call route -/

/-- Whether the byte `b` is no continuation byte of UTF-8. -/
def notContinuation (b : UInt8) : Bool := b &&& 0xC0 != 0x80

-- The call route certifies `notContinuation`: the arguments do not decide its branch, and the
-- `Computes` proof splits on the comparison `b &&& 0xC0 = 0x80` of the condition
-- (`Tactic.Certify.conditionSplit?`).
/--
info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound]
---
info: calls: a total over every runtime interface
-/
#guard_msgs (drop warning, all) in
certilean? notContinuation

/--
info: 'CertiLeanTest.Certify.Calls.notContinuation.certified.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms notContinuation.certified.total

/-! ## Negative tests -/

/-- Three shades. -/
inductive Shade where
  | red
  | green
  | blue

/-- The next shade, compiled to a `switch`: the `Computes` theorem of `next` as a callee runs the
case that the switch selects (`CallsReturn.switch`). -/
@[noinline] def next : Shade → Shade
  | .red => .green
  | .green => .blue
  | .blue => .red

/-- `next (next s)`: the call route certifies it with a `total` at every runtime interface. -/
def nextTwice (s : Shade) : Shade := next (next s)

/--
info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound]
---
info: calls: a total over every runtime interface
-/
#guard_msgs (drop warning, all) in
certilean? nextTwice

/-- info: 'CertiLeanTest.Certify.Calls.nextTwice.certified.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nextTwice.certified.total

/-- `nextTwice.certified.total` from every memory and call continuation at every runtime interface,
for every shade: the result is `nextTwice s`, the Lean definition applied
(`EndToEnd.ReturnsAtCalls.of_totalCorrect`). -/
theorem nextTwice_returnsAtCalls (runtime : CertiLean.CompCert.V318.Concrete.Runtime.Interface)
    (s : Shade) :
    ReturnsAtCalls nextTwice.certified.program runtime nextTwice.certified.function
      [.uint8 s.ctorIdx.toUInt8] (.uint8 (nextTwice s).ctorIdx.toUInt8) :=
  ReturnsAtCalls.of_totalCorrect (nextTwice.certified.total runtime) s

/-- The floor of the binary logarithm, the extern `lean_uint32_log2`, whose loop the C file takes
from `lean.h` (the header row `UInt32.computes_log2`). -/
def log2Of (x : UInt32) : UInt32 := x.log2

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean log2Of

/-- Lean source → C correctness for `log2Of`: the call route takes its call of `lean_uint32_log2` by the
header row `Tactic.Header.UInt32.computes_log2`. -/
example (runtime : CompCert.V318.Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem log2Of.certified.program runtime log2Of.certified.function)
      (clightCallInputs log2Of.certified.program runtime fun a : UInt32 =>
        List.map scalarValue [.uint32 a])
      (clightOutputs log2Of.certified.program runtime (fun b => scalarValue (.uint32 b))
        uint32Value_injective)
      (fun a => log2Of a) :=
  log2Of.certified.total runtime

/-- The hash mix of `x` with itself, the extern `lean_uint64_mix_hash`, which has no header row: the
table route takes it by its contract. -/
def mixOf (x : UInt64) : UInt64 := mixHash x x

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean mixOf

/-- An external C function. -/
@[extern "lean_certify_test_external"]
opaque external : UInt32 → UInt32

/-- A call of `external`, whose C function has no header row and no contract. -/
def externalOf (x : UInt32) : UInt32 := external x

/-- error: certilean: S (selection): no fragment accepts the body of CertiLeanTest.Certify.Calls.externalOf:
  return: the body starts with let _x.3 := CertiLeanTest.Certify.Calls.external x.2, not a return
  straightLine: let _x.3 := CertiLeanTest.Certify.Calls.external x.2 is not an erased value, a small natural literal or a scalar literal
  casesLine: let _x.3 := CertiLeanTest.Certify.Calls.external x.2 is not an erased value, a small natural literal or a scalar literal
  calls: the body of CertiLeanTest.Certify.Calls.externalOf has a call of lean_certify_test_external, which the C file declares as an external function: its calls in `clightModel program runtime` step through the external calls of the runtime interface, so that its result is not determined for every runtime interface; lean_certify_test_external has no header row -/
#guard_msgs (drop warning, all) in
certilean externalOf

/-- `x + 1`, a call of `lean_uint32_add`, whose body the C file takes from `lean.h`. -/
def addOne (x : UInt32) : UInt32 := x + 1

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean addOne

-- Check the generated call separately from the equation for its source result.
example := (addOne.certified.refines : CallRefines addOne.certified.program
  addOne.certified.function addOne.certified.declaration addOne.certified.code)

/-- Lean source → C correctness for `addOne`: the call route takes its call of `lean_uint32_add` by the
header row `Tactic.Header.UInt32.computes_add`. -/
example (runtime : CompCert.V318.Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem addOne.certified.program runtime addOne.certified.function)
      (clightCallInputs addOne.certified.program runtime fun a : UInt32 =>
        List.map scalarValue [.uint32 a])
      (clightOutputs addOne.certified.program runtime (fun b => scalarValue (.uint32 b))
        uint32Value_injective)
      (fun a => addOne a) :=
  addOne.certified.total runtime

/-! ## A body the compiler simplifies -/

/-- `x ^^^ x` behind two `if`s whose branches are `x`. -/
def xorBranches (x : UInt32) : UInt32 := x ^^^ (if x == 1 then (if x == 7 then x else x) else x)

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean xorBranches

/-- The `computes` certificate of `xorBranches` on the call route: its Clight function computes
the word of `xorBranches a` from the word of `a`, for every runtime interface, though the C file
computes `a ^^^ a`. -/
example (runtime : CompCert.V318.Concrete.Runtime.Interface) (a : UInt32) :
    Runtime.Header.Inline.Computes xorBranches.certified.program runtime
      xorBranches.certified.function (List.map scalarValue [.uint32 a])
      (scalarValue (.uint32 (xorBranches a))) :=
  xorBranches.certified.computes runtime a

/-- Lean source → C correctness for `xorBranches`. -/
example (runtime : CompCert.V318.Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem xorBranches.certified.program runtime xorBranches.certified.function)
      (clightCallInputs xorBranches.certified.program runtime fun a : UInt32 =>
        List.map scalarValue [.uint32 a])
      (clightOutputs xorBranches.certified.program runtime (fun b => scalarValue (.uint32 b))
        uint32Value_injective)
      (fun a => xorBranches a) :=
  xorBranches.certified.total runtime

/-- info: 'CertiLeanTest.Certify.Calls.xorBranches.certified.computes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms xorBranches.certified.computes

/-- info: 'CertiLeanTest.Certify.Calls.xorBranches.certified.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms xorBranches.certified.total

section LongComparison

open Lean Meta CertiLean.Tactic.Certify CertiLean.Tactic.Certify.Calls

/-- Nine operations in a row. -/
def ninth (x : UInt32) : UInt32 :=
  ((((((((x + 1) ^^^ 2) + 3) * 5) ^^^ 5) + 6) * 7) ^^^ 8) + 9

/-- `ninth` with the factor `3` for `5`. -/
def other (x : UInt32) : UInt32 :=
  ((((((((x + 1) ^^^ 2) + 3) * 3) ^^^ 5) + 6) * 7) ^^^ 8) + 9

-- The two bodies are not equal, and each operation around the factor multiplies the work of `isDefEq`
-- that finds it out. A comparison above its limit is an ordinary error of `returnEquation`, which `try`
-- catches, and not one of the runtime, which ends the whole route. With `certified.sharedHeartbeats`
-- the limit is the smaller one, here that of the command.
/-- error: `Eq.refl` is not decided -/
#guard_msgs (substring := true) in
set_option certified.sharedHeartbeats true in
set_option maxHeartbeats 5000 in
run_meta withLocalDeclD `x (mkConst ``UInt32) fun x => do
  let body := (← getConstInfoDefn ``other).value.beta #[x]
  try discard <| returnEquation body (mkApp (mkConst ``ninth) x)
  catch error => throwError "{(← error.toMessageData.toString).takeWhile (· != ':')}"

end LongComparison

end CertiLeanTest.Certify.Calls

-- The interactive command displays the actual claims and axioms in one message.
-- Check the command independently of the pinned output above.
namespace Info

def increment (x : UInt32) : UInt32 := x + 2

/--
info: Info.increment
Level 1 · Optimized Lean → C   proved by increment.certified.refines
  Runtime and scope   EndToEnd.dispatcher
Level 2 · Lean source → C   proved by increment.certified.total
  Runtime   every runtime interface
  Inputs   scalar
  Result   scalar
Level 3 · Lean source → assembly   not run (requires a separate compilation proof)
C computation   increment.certified.computes
Return   increment.certified.returns
Axioms   propext, Classical.choice, Quot.sound
-/
#guard_msgs (drop warning, all) in
#certilean increment

end Info
