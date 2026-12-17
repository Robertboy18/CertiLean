/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

/-!
# Tests for the call route of `certilean`

`certilean` states `f.certified.total`, level (3) at Clight (`Source.Claim.TotalCorrect` over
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
  `Tactic.Header.UInt32.computes_add`, and `addOne.certified.total` is level (3);
* `xorBranches` is `x ^^^ x` behind two `if`s whose branches are `x`, which the compiler folds to
  one call of `lean_uint32_xor`: the returned value is `x ^^^ x`, not `xorBranches x` by
  `Eq.refl`, and the call route proves the equation of the two by `simp`
  (`Tactic.Certify.Calls.returnEquation`);
* `addFive64`, `addLong64` and `addHuge64` call `lean_uint64_add` on a literal, which the C
  file writes as an `int`, a `long` and an `unsigned long long` constant cast to `uint64_t`, and
  `usePick64` passes the literal `3000000000` to `pick64`: the call route reads each as a
  literal of `UInt64` (`Tactic.Certify.Calls.literalLong?`), and their totals are level (3);
  `usePickSize`, the same with `USize` and the literal `7`, is level (3) too: the Clight value
  of a `USize` term goes through `USize.toUInt64`, which the kernel does not reduce on a literal
  (the width `System.Platform.numBits` is opaque), so the call route reads a literal below
  `2 ^ 32` as the `USize` numeral and transports the arguments along `USize.toUInt64_ofNat`,
  which holds on both platform widths (`Tactic.Certify.Calls.argumentsTo`); the call route does
  not take `usePickSizeHuge`, with the literal `5000000000`: its `USize` value is the literal
  modulo `2 ^ System.Platform.numBits`, which is the literal only on the 64-bit platform (the
  line route certifies it after the call route, with the `total` of the module route in
  `GeneratedRuntime base program EndToEnd.dispatcherIds` for every `base`);
* `orSize` returns the `USize` literal `201` where its body is `200 ||| 1`, which no simproc
  computes (the width is opaque): the call route proves the equation as one of natural numbers
  (`Tactic.Certify.Calls.usizeLemmas`), and `orSize.certified.total` is level (3);
* `notContinuation` (`b &&& 0xC0 != 0x80`) branches on a comparison that the arguments do not
  decide: the call route certifies it with a `total`, and its `Computes` proof splits on the
  comparison (`Tactic.Certify.conditionSplit?`);
* `nextTwice` calls `next`, whose body is a `switch`: the `Computes` theorem of the callee `next`
  runs the case that the switch selects on each shade (`CallsReturn.switch`), and the call route
  certifies `nextTwice` with a `total` at every runtime interface; `nextTwice_returnsAtCalls` is
  `EndToEnd.ReturnsAtCalls` from it (`EndToEnd.ReturnsAtCalls.of_totalCorrect`);
* `log2Of` calls the extern `lean_uint32_log2`, whose loop the C file takes from `lean.h`: the
  call route takes it by the header row `UInt32.computes_log2`;
* `letterLike`, a copy of `Lean.isLetterLike`, is a chain of `&&` and `||` of comparisons of the
  code point, which the compiler joins in join points: the call route splits on the comparisons,
  rewrites each by the truth values of the comparisons before it, and closes the branches that
  these exclude by `False.elim`, also by two bounds on the code point
  (`Tactic.Certify.Truths.assume`); `fieldByte` compares `Char.ofUInt8 b`, whose code point is
  `b.toUInt32`; `identMark` compares by `==`, which is `decide` of `=`; `identRest`, as
  `Lean.isIdRest`, splits on the `Bool` results of the calls of `letterLike` and `subscriptAlnum`
  (`Tactic.Certify.Context.boolTruth?`); their totals are level (3);
* `subscriptRest` returns the result of the call of `subscriptAlnum` after a call of
  `lowSubscript`, whose comparisons begin the body of `subscriptAlnum`: the call route proves
  that the result of the call is its body rewritten by the truth values of the branch
  (`Tactic.Certify.Context.callEquation?`);
* negative test: `mixOf` calls the extern `lean_uint64_mix_hash`, which has no header row and no
  body in the C file;
* the call route does not take `byteSubscript`, which returns the result of the call of
  `lowSubscript` at `Char.ofUInt8 b`, a byte that the C file converts to a code point; the joined
  module route (the join route with call `let`s, at callees of the same C file) certifies it;
* `pickSubscript`, `lowOrOther` and `wideMask` are bodies of the callee route whose search
  leaves a hole at a call (of `lowSubscript`, or of `wideMask._redArg`, the body without the
  unused parameter, with two join points): they go on to the call route
  (`Tactic.Certify.certifyRecordedCostingWith`), which certifies them, and their totals are
  level (3);
* the call route does not take `byteRest`, which calls `subscriptAlnum` at
  `Char.ofUInt8 c.toUInt8`; after it, the joined module route with `byteRest` of the line route
  (`Tactic.Certify.JoinedModule.certify`), for a module with a member whose body declares a join
  point, certifies it.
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

/-- Level 3 at Clight for `same`, by the call-free route. -/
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

/-- Level 3 at Clight for `callSame`, whose body calls `same`: in every runtime interface,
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

/-- Level 3 at Clight for `usePick`: the arguments of the calls are a `Bool`, a byte and a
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

/-- Logs the fragment of the certificate of `f` and the runtime interfaces of its `total`, or the
first line of the reason of its missing `total`, or the phase and reason of its rejection; the
environment stays as before. -/
def verdictOf (f : Lean.Name) : Lean.Elab.Command.CommandElabM Unit := do
  let saved ← Lean.getEnv
  let result ← Lean.Elab.Command.liftTermElabM (Tactic.Certify.certifyDeclaration f).run
  Lean.setEnv saved
  match result with
  | .ok certified =>
    let reason := if certified.total?.isSome then
        s!"a total over {(certified.totalScope?.map (·.runtime.text)).getD "?"}"
      else ((certified.totalReason?.getD "").splitOn "\n").headD ""
    Lean.logInfo m!"{certified.fragment}: {reason}"
  | .error rejection => Lean.logInfo m!"{rejection.phase}: {rejection.reason}"

/-- Whether the byte `b` is no continuation byte of UTF-8. -/
def notContinuation (b : UInt8) : Bool := b &&& 0xC0 != 0x80

-- The call route certifies `notContinuation`: the arguments do not decide its branch, and the
-- `Computes` proof splits on the comparison `b &&& 0xC0 = 0x80` of the condition
-- (`Tactic.Certify.conditionSplit?`).
/-- info: calls: a total over every runtime interface -/
#guard_msgs (drop warning, all) in
#eval verdictOf ``notContinuation

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean notContinuation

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

/-- info: calls: a total over every runtime interface -/
#guard_msgs (drop warning, all) in
#eval verdictOf ``nextTwice

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean nextTwice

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

/-- Level 3 at Clight for `log2Of`: the call route takes its call of `lean_uint32_log2` by the
header row `Tactic.Header.UInt32.computes_log2`. -/
example (runtime : CompCert.V318.Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem log2Of.certified.program runtime log2Of.certified.function)
      (clightCallInputs log2Of.certified.program runtime fun a : UInt32 =>
        List.map scalarValue [.uint32 a])
      (clightOutputs log2Of.certified.program runtime (fun b => scalarValue (.uint32 b))
        uint32Value_injective)
      (fun a => log2Of a) :=
  log2Of.certified.total runtime

/-- The hash mix of `x` with itself, the extern `lean_uint64_mix_hash`, which has no header row. -/
def mixOf (x : UInt64) : UInt64 := mixHash x x

/-- error: certilean: S (selection): no fragment accepts the body of CertiLeanTest.Certify.Calls.mixOf:
  return: the body starts with let _x.2 := mixHash x.1 x.1, not a return
  straightLine: let _x.2 := mixHash x.1 x.1 is not an erased value, a small natural literal or a scalar literal
  casesLine: let _x.2 := mixHash x.1 x.1 is not an erased value, a small natural literal or a scalar literal
  calls: the body of CertiLeanTest.Certify.Calls.mixOf has a call of lean_uint64_mix_hash, which the C file declares as an external function: its calls in `clightModel program runtime` step through the external calls of the runtime interface, so that its result is not determined for every runtime interface; lean_uint64_mix_hash has no header row -/
#guard_msgs (drop warning, all) in
certilean mixOf

/-- `x + 1`, a call of `lean_uint32_add`, whose body the C file takes from `lean.h`. -/
def addOne (x : UInt32) : UInt32 := x + 1

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean addOne

/-- Level 3 at Clight for `addOne`: the call route takes its call of `lean_uint32_add` by the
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

/-- The `refines` certificate of `xorBranches` on the call route: its Clight function computes
the word of `xorBranches a` from the word of `a`, for every runtime interface, though the C file
computes `a ^^^ a`. -/
example (runtime : CompCert.V318.Concrete.Runtime.Interface) (a : UInt32) :
    Runtime.Header.Inline.Computes xorBranches.certified.program runtime
      xorBranches.certified.function (List.map scalarValue [.uint32 a])
      (scalarValue (.uint32 (xorBranches a))) :=
  xorBranches.certified.computes runtime a

/-- Level 3 at Clight for `xorBranches`. -/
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

/-! ## `UInt64` literals -/

/-- `x + 5` on `UInt64`: the C file passes the `int` constant `5`, cast to `uint64_t`, to
`lean_uint64_add`. -/
def addFive64 (x : UInt64) : UInt64 := x + 5

/-- `x + 3000000000` on `UInt64`: the C file writes the literal as a `long` constant. -/
def addLong64 (x : UInt64) : UInt64 := x + 3000000000

/-- `x + 10000000000000000000` on `UInt64`: the C file writes the literal, above `2 ^ 63`, as an
`unsigned long long` constant. -/
def addHuge64 (x : UInt64) : UInt64 := x + 10000000000000000000

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean addFive64

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean addLong64

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean addHuge64

/-- Level 3 at Clight for `addFive64`: the call route takes its call of `lean_uint64_add` by the
header row of `UInt64.add`, with the literal `5 : UInt64` as its second argument. -/
example (runtime : CompCert.V318.Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem addFive64.certified.program runtime addFive64.certified.function)
      (clightCallInputs addFive64.certified.program runtime fun a : UInt64 =>
        List.map scalarValue [.uint64 a])
      (clightOutputs addFive64.certified.program runtime (fun b => scalarValue (.uint64 b))
        fun _ _ h => by cases h; rfl)
      (fun a => addFive64 a) :=
  addFive64.certified.total runtime

/-- The first word if `b` holds, the second otherwise. -/
@[noinline] def pick64 (b : Bool) (x y : UInt64) : UInt64 := if b then x else y

/-- Two nested calls of `pick64`, one with the literal `3000000000`. -/
def usePick64 (b : Bool) (x : UInt64) : UInt64 := pick64 b x (pick64 b 3000000000 x)

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pick64

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean usePick64

/-- info: 'CertiLeanTest.Certify.Calls.usePick64.certified.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms usePick64.certified.total

/-- The first `USize` if `b` holds, the second otherwise. -/
@[noinline] def pickSize (b : Bool) (x y : USize) : USize := if b then x else y

/-- Two nested calls of `pickSize`, one with the literal `7`. -/
def usePickSize (b : Bool) (x : USize) : USize := pickSize b x (pickSize b 7 x)

/-- Two nested calls of `pickSize`, one with the literal `5000000000`, which is not below
`2 ^ 32`. -/
def usePickSizeHuge (b : Bool) (x : USize) : USize := pickSize b x (pickSize b 5000000000 x)

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pickSize

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean usePickSize

/-- Level 3 at Clight for `usePickSize`, on both platform widths: the second argument of the inner
call is the literal `7 : USize`. -/
example (runtime : CompCert.V318.Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem usePickSize.certified.program runtime usePickSize.certified.function)
      (clightCallInputs usePickSize.certified.program runtime fun a : Bool × USize =>
        List.map scalarValue [.uint8 a.1.toUInt8, .usize a.2.toUInt64])
      (clightOutputs usePickSize.certified.program runtime (fun b => scalarValue (.usize b.toUInt64))
        usizeValue_injective)
      (fun a => usePickSize a.1 a.2) :=
  usePickSize.certified.total runtime

/-- info: 'CertiLeanTest.Certify.Calls.usePickSize.certified.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms usePickSize.certified.total

-- The line route certifies `usePickSizeHuge` after the call route, with the `total` of the module
-- route.
/-- info: line: a total over GeneratedRuntime -/
#guard_msgs (drop warning, all) in
#eval verdictOf ``usePickSizeHuge

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean usePickSizeHuge

/-- `200 ||| 1` of `USize` in both branches of a comparison that is always false. -/
def orSize (x : UInt64) : USize :=
  if x < x then (if x < x then 1 else 1) else 200 ||| 1

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean orSize

/-- info: 'CertiLeanTest.Certify.Calls.orSize.certified.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms orSize.certified.total

/-! ## Chains of comparisons, joined in join points -/

/-- Whether the code point of `c` is in one of eight ranges, three of them with holes: a copy of
`Lean.isLetterLike`. The compiler joins the `&&` and `||` of its comparisons in join points, and
the C file jumps to them with the truth value computed so far. -/
def letterLike (c : Char) : Bool :=
  (0x3b1  ≤ c.val && c.val ≤ 0x3c9 && c.val ≠ 0x3bb) ||
  (0x391  ≤ c.val && c.val ≤ 0x3A9 && c.val ≠ 0x3A0 && c.val ≠ 0x3A3) ||
  (0x3ca  ≤ c.val && c.val ≤ 0x3fb) ||
  (0x1f00 ≤ c.val && c.val ≤ 0x1ffe) ||
  (0x2100 ≤ c.val && c.val ≤ 0x214f) ||
  (0x1d49c ≤ c.val && c.val ≤ 0x1d59f) ||
  (0x00c0 ≤ c.val && c.val ≤ 0x00ff && c.val ≠ 0x00d7 && c.val ≠ 0x00f7) ||
  (0x0100 ≤ c.val && c.val ≤ 0x017f)

-- The call route certifies `letterLike`: it splits on the comparisons, rewrites each by the truth
-- values of the comparisons before it, and closes by `False.elim` each branch that these exclude,
-- by `simp` (`c.val = 0x3bb` with `¬ 0x3b1 ≤ c.val`) or by two bounds on `c.val.toNat`
-- (`0x3c9 < c.val` with `c.val ≤ 0x3A9`) (`Tactic.Certify.Truths.assume`).
/-- info: calls: a total over every runtime interface -/
#guard_msgs (drop warning, all) in
#eval verdictOf ``letterLike

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean letterLike

/-- Level 3 at Clight for `letterLike`. -/
example (runtime : CompCert.V318.Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem letterLike.certified.program runtime letterLike.certified.function)
      (clightCallInputs letterLike.certified.program runtime fun a : Char =>
        List.map scalarValue [.uint32 a.val])
      (clightOutputs letterLike.certified.program runtime (fun b => scalarValue (.uint8 b.toUInt8))
        boolValue_injective)
      (fun a => letterLike a) :=
  letterLike.certified.total runtime

/-- info: 'CertiLeanTest.Certify.Calls.letterLike.certified.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms letterLike.certified.total

/-- Whether the byte `b`, as a character, is visible or a space or a tab: a copy of the field
content class of the HTTP parser of `Std`, on the character `Char.ofUInt8 b`. -/
def fieldByte (b : UInt8) : Bool :=
  let c := Char.ofUInt8 b
  (c ≥ '!' ∧ c ≤ '~') || (c matches ' ' | '\t')

-- The call route certifies `fieldByte`: the code point `(Char.ofUInt8 b).val` of its comparisons
-- is the word `b.toUInt32` that the C file compares (`Tactic.Certify.Truths.start`).
/-- info: calls: a total over every runtime interface -/
#guard_msgs (drop warning, all) in
#eval verdictOf ``fieldByte

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean fieldByte

/-- info: 'CertiLeanTest.Certify.Calls.fieldByte.certified.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fieldByte.certified.total

/-- Whether `c` is a letter, a digit or one of four marks: the comparisons of `Char.isAlphanum`,
then four comparisons by `=` and `==`, as in `Lean.isIdRest`. -/
def identMark (c : Char) : Bool := c.isAlphanum || c = '_' || c = '\'' || c == '!' || c == '?'

-- The call route certifies `identMark`: `c == '!'` is `decide (c = '!')`, which the truth value of
-- the comparison `c.val = 33` of the C file decides (`Tactic.Certify.conditionLemmas`).
/-- info: calls: a total over every runtime interface -/
#guard_msgs (drop warning, all) in
#eval verdictOf ``identMark

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean identMark

/-- info: 'CertiLeanTest.Certify.Calls.identMark.certified.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms identMark.certified.total

/-- Whether the code point of `c` is a subscript letter or digit: a copy of
`Lean.isSubScriptAlnum`. -/
def subscriptAlnum (c : Char) : Bool :=
  (0x2080 ≤ c.val && c.val ≤ 0x2089) ||
  (0x2090 ≤ c.val && c.val ≤ 0x209c) ||
  (0x1d62 ≤ c.val && c.val ≤ 0x1d6a) ||
  c.val == 0x2c7c

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean subscriptAlnum

/-- The comparisons of `Char.isAlphanum`, then the calls of `letterLike` and `subscriptAlnum`, as
in `Lean.isIdRest`. -/
def identRest (c : Char) : Bool := c.isAlphanum || letterLike c || subscriptAlnum c

-- The call route certifies `identRest`: the C file tests the byte of the result of the call of
-- `letterLike`, and the route splits on that `Bool`; in each branch its truth value also holds
-- for the body of `letterLike`, which the return equation unfolds, rewritten by the truth values
-- before it (`Tactic.Certify.Context.boolTruth?`).
/-- info: calls: a total over every runtime interface -/
#guard_msgs (drop warning, all) in
#eval verdictOf ``identRest

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean identRest

/-- info: 'CertiLeanTest.Certify.Calls.identRest.certified.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms identRest.certified.total

/-- Whether the code point of `c` is a subscript digit: the first two comparisons of
`subscriptAlnum`. -/
def lowSubscript (c : Char) : Bool := 0x2080 ≤ c.val && c.val ≤ 0x2089

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean lowSubscript

/-- The comparisons of `Char.isAlphanum`, then the calls of `lowSubscript` and `subscriptAlnum`. -/
def subscriptRest (c : Char) : Bool := c.isAlphanum || lowSubscript c || subscriptAlnum c

-- The call route certifies `subscriptRest`. In the branch where `lowSubscript c` is `false`, that
-- truth value rewrites the first comparisons of the body of `subscriptAlnum` in the body that the
-- return equation unfolds, while the C file returns the result of the call of `subscriptAlnum`
-- itself: the route proves that this result is the body of `subscriptAlnum` rewritten by the same
-- truth values (`Tactic.Certify.Context.callEquation?`).
/-- info: calls: a total over every runtime interface -/
#guard_msgs (drop warning, all) in
#eval verdictOf ``subscriptRest

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean subscriptRest

/-- info: 'CertiLeanTest.Certify.Calls.subscriptRest.certified.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms subscriptRest.certified.total

/-- The comparisons of `Char.isAlphanum`, then the call of `lowSubscript` at the character of the
byte `b`. -/
def byteSubscript (c : Char) (b : UInt8) : Bool := c.isAlphanum || lowSubscript (Char.ofUInt8 b)

/-- Logs the phase of the rejection of `f` and the first line of the reason of the call route in
it, or the fragment of the certificate of `f`; the environment stays as before. -/
def callsReasonOf (f : Lean.Name) : Lean.Elab.Command.CommandElabM Unit := do
  let saved ← Lean.getEnv
  let result ← Lean.Elab.Command.liftTermElabM (Tactic.Certify.certifyDeclaration f).run
  Lean.setEnv saved
  match result with
  | .ok certified => Lean.logInfo m!"{certified.fragment}: certified"
  | .error rejection =>
    let line := (rejection.reason.splitOn "\n").find? (·.startsWith "  calls:")
    Lean.logInfo m!"{rejection.phase}: calls:{((line.getD "").splitOn "  calls:").getD 1 ""}"

-- The call route does not take `byteSubscript`, which returns the result of the call of
-- `lowSubscript` at `Char.ofUInt8 b`, while the C file calls it at the code point
-- `UInt8.toUInt32 b`: that route stops at the first comparison of `Char.isAlphanum`. The joined
-- module route (the join route with call `let`s, at callees of the same C file) certifies it.
/-- info: joinCalls: certified -/
#guard_msgs (drop warning, all) in
#eval callsReasonOf ``byteSubscript

/-! ## Holes of the search at calls

The search of the callee route has no case for the call of a function of the C file: a body whose
search leaves a hole at such a call goes on to the call route. -/

/-- Whether the code point of `c` is a subscript digit, by a `match` on the code point. -/
def matchLow (c : Char) : Bool := match c.val with
  | 0x2080 => true
  | v => 0x2081 ≤ v && v ≤ 0x2089

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean matchLow

/-- The result of the call of `subscriptAlnum` or of `matchLow`, by the result of the call of
`lowSubscript`. -/
def pickSubscript (c : Char) : Bool := if lowSubscript c then subscriptAlnum c else matchLow c

-- The search of the callee route leaves a hole at the call of `lowSubscript`; the call route
-- certifies the body.
/-- info: calls: a total over every runtime interface -/
#guard_msgs (drop warning, all) in
#eval verdictOf ``pickSubscript

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pickSubscript

/-- info: 'CertiLeanTest.Certify.Calls.pickSubscript.certified.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pickSubscript.certified.total

/-- The result of the call of `lowSubscript`, or the negation of the result of the call of
`subscriptAlnum`. -/
def lowOrOther (c : Char) : Bool := lowSubscript c || !subscriptAlnum c

/-- info: calls: a total over every runtime interface -/
#guard_msgs (drop warning, all) in
#eval verdictOf ``lowOrOther

/-- A disjunction of two words chosen by comparisons of `x`; the parameter `b` is unused, so the
compiled body is the call of `wideMask._redArg` on `x`. -/
def wideMask (_b : Bool) (x : UInt16) : UInt64 :=
  (if x < 100 then 200 else 0xFFFFFFFFFFFFFFFF) ||| (if x < 7 then 1 else 0)

-- The search of the callee route leaves a hole at the call of `wideMask._redArg`; the call route
-- certifies the body, with the body of `wideMask._redArg` as its callee.
/-- info: calls: a total over every runtime interface -/
#guard_msgs (drop warning, all) in
#eval verdictOf ``wideMask

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean wideMask

/-- info: 'CertiLeanTest.Certify.Calls.wideMask.certified.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wideMask.certified.total

/-- The result of the call of `lowSubscript`, or of the call of `subscriptAlnum` at the character
of the low byte of `c`. -/
def byteRest (c : Char) : Bool := lowSubscript c || subscriptAlnum (Char.ofUInt8 c.toUInt8)

-- The call route does not take `byteRest` (the call at a character of a byte, as in
-- `byteSubscript`); after it, the joined module route with `byteRest` of the line route certifies
-- the module of `byteRest`.
/-- info: line: certified -/
#guard_msgs (drop warning, all) in
#eval callsReasonOf ``byteRest

end CertiLeanTest.Certify.Calls
