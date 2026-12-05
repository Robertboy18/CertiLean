/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Codegen.Certify

/-!
# Tests for the call route of `certify_codegen`

`certify_codegen` states `f.codegen.total`, level (3) at Clight (`Source.Claim.TotalCorrect` over
`Source.Claim.clightSystem`, for every runtime interface), for scalar bodies that call other
functions of the C file (`Tactic.Codegen.CallRoute.certifyCalls`). It builds the `CallsReturn`
derivation of the generated body node by node from the recorded program
(`Tactic.Codegen.Calls.callsReturn`), discharges `CallTarget` from that program, certifies each
callee first, in the order of the calls, as `f.codegen.callee.<callee>.computes`, and composes
`computes_of_callsReturn` and `totalCorrect_of_computes_silent` (at `runtime.silent`).

* `callSame` calls `same` (a chain of two generated functions): `same.codegen.total` by the
  call-free route, and `callSame.codegen.total` by the call route;
* `usePick` calls `pick` twice, with a `Bool`, a byte and a literal as arguments;
* `flipTwice` calls `flip` on an enumeration;
* `addOne` calls `lean_uint32_add`, whose body the C file takes from `lean.h`
  (`UIntHeaderClight.definitions`): the call route takes the call by the header row
  `Tactic.Header.UInt32.computes_add`, and `addOne.codegen.total` is level (3);
* `xorBranches` is `x ^^^ x` behind two `if`s whose branches are `x`, which the compiler folds to
  one call of `lean_uint32_xor`: the returned value is `x ^^^ x`, not `xorBranches x` by
  `Eq.refl`, and the call route proves the equation of the two by `simp`
  (`Tactic.Codegen.Calls.returnEquation`);
* `addFive64`, `addLong64` and `addHuge64` call `lean_uint64_add` on a literal, which the C
  file writes as an `int`, a `long` and an `unsigned long long` constant cast to `uint64_t`, and
  `usePick64` passes the literal `3000000000` to `pick64`: the call route reads each as a
  literal of `UInt64` (`Tactic.Codegen.Calls.literalLong?`), and their totals are level (3);
  `usePickSize`, the same with `USize` and the literal `7`, is level (3) too: the Clight value
  of a `USize` term goes through `USize.toUInt64`, which the kernel does not reduce on a literal
  (the width `System.Platform.numBits` is opaque), so the call route reads a literal below
  `2 ^ 32` as the `USize` numeral and transports the arguments along `USize.toUInt64_ofNat`,
  which holds on both platform widths (`Tactic.Codegen.Calls.argumentsTo`); the call route does
  not take `usePickSizeHuge`, with the literal `5000000000`: its `USize` value is the literal
  modulo `2 ^ System.Platform.numBits`, which is the literal only on the 64-bit platform (the
  line route certifies it after the call route, with the `total` of the module route in
  `GeneratedRuntime base program EndToEnd.dispatcherIds` for every `base`);
* `orSize` returns the `USize` literal `201` where its body is `200 ||| 1`, which no simproc
  computes (the width is opaque): the call route proves the equation as one of natural numbers
  (`Tactic.Codegen.Calls.usizeLemmas`), and `orSize.codegen.total` is level (3);
* `notContinuation` (`b &&& 0xC0 != 0x80`) branches on a comparison that the arguments do not
  decide: the call route certifies it with a `total`, and its `Computes` proof splits on the
  comparison (`Tactic.Codegen.conditionSplit?`);
* `nextTwice` calls `next`, whose `switch` the call route does not take, so that the call route
  leaves the residual `nextTwice.codegen.residual` open (the `Computes` theorem of `next` in the
  program of `nextTwice`); the line route certifies `nextTwice` after the call route, with the
  `total` of the module route in `GeneratedRuntime base program EndToEnd.dispatcherIds` for every
  `base`, and, without `nextTwice.codegen.returns`, states `nextTwice.codegen.returnsAtCalls`
  (`EndToEnd.ReturnsAtCalls` from every memory and call continuation, at every runtime that meets
  the helper contracts, `GeneratedRuntime.IncludesOn (fun _ => True)`, and so at
  `EndToEnd.dispatcher`,
  `EndToEnd.ReturnsAtCalls.of_totalCorrect`, `EndToEnd.ReturnsAtCalls.of_generatedRuntime`);
* `log2Of` calls the extern `lean_uint32_log2`, whose loop the C file takes from `lean.h`: the
  call route takes it by the header row `UInt32.computes_log2`;
* negative test: `mixOf` calls the extern `lean_uint64_mix_hash`, which has no header row and no
  body in the C file.
-/

namespace LeanCodegenTest.Codegen.Calls

open LeanCodegen LeanCodegen.Source.Claim LeanCodegen.EndToEnd

/-! ## A chain: `callSame` calls `same` -/

/-- The identity of `UInt32`, kept as a function of its own in the C file. -/
@[noinline] def same (x : UInt32) : UInt32 := x

/-- `same x`, a call of the internal function `same`. -/
def callSame (x : UInt32) : UInt32 := same x

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen same

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen callSame

/-- Level 3 at Clight for `same`, by the call-free route. -/
example (runtime : CompCert.V318.Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem same.codegen.program runtime same.codegen.function)
      (clightCallInputs same.codegen.program runtime fun a : UInt32 =>
        List.map scalarValue [.uint32 a])
      (clightOutputs same.codegen.program runtime (fun b => scalarValue (.uint32 b))
        uint32Value_injective)
      (fun a => same a) :=
  same.codegen.total runtime

/-- The callee certificate of `same` in the program of `callSame`: its function in that
program computes `same a` from `a`, for every runtime interface. -/
example (runtime : CompCert.V318.Concrete.Runtime.Interface) (a : UInt32) :
    Runtime.Header.Inline.Computes callSame.codegen.program runtime
      callSame.codegen.callee.LeanCodegenTest.Codegen.Calls.same.input.function
      (List.map scalarValue [.uint32 a]) (scalarValue (.uint32 (same a))) :=
  callSame.codegen.callee.LeanCodegenTest.Codegen.Calls.same.computes runtime a

/-- Level 3 at Clight for `callSame`, whose body calls `same`: in every runtime interface,
every execution of a call of its Clight function on the word of `x` with a call continuation
ends, and it returns the word of `callSame x`. -/
example (runtime : CompCert.V318.Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem callSame.codegen.program runtime callSame.codegen.function)
      (clightCallInputs callSame.codegen.program runtime fun a : UInt32 =>
        List.map scalarValue [.uint32 a])
      (clightOutputs callSame.codegen.program runtime (fun b => scalarValue (.uint32 b))
        uint32Value_injective)
      (fun a => callSame a) :=
  callSame.codegen.total runtime

/-- info: 'LeanCodegenTest.Codegen.Calls.callSame.codegen.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms callSame.codegen.total

/-! ## Bytes, Booleans, literals and enumerations -/

/-- The first byte if `b` holds, the second otherwise. -/
@[noinline] def pick (b : Bool) (x y : UInt8) : UInt8 := if b then x else y

/-- Two nested calls of `pick`, one with the literal `7`. -/
def usePick (b : Bool) (x : UInt8) : UInt8 := pick b x (pick b 7 x)

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen usePick

/-- Level 3 at Clight for `usePick`: the arguments of the calls are a `Bool`, a byte and a
literal, each cast to its parameter type. -/
example (runtime : CompCert.V318.Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem usePick.codegen.program runtime usePick.codegen.function)
      (clightCallInputs usePick.codegen.program runtime fun a : Bool × UInt8 =>
        List.map scalarValue [.uint8 a.1.toUInt8, .uint8 a.2])
      (clightOutputs usePick.codegen.program runtime (fun b => scalarValue (.uint8 b))
        uint8Value_injective)
      (fun a => usePick a.1 a.2) :=
  usePick.codegen.total runtime

/-- info: 'LeanCodegenTest.Codegen.Calls.usePick.codegen.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms usePick.codegen.total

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
certify_codegen flipTwice

/-- info: 'LeanCodegenTest.Codegen.Calls.flipTwice.codegen.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms flipTwice.codegen.total

/-! ## The line route after the call route -/

/-- Logs the fragment of the certificate of `f` and the runtime interfaces of its `total`, or the
first line of the reason of its missing `total`, or the phase and reason of its rejection; the
environment stays as before. -/
def verdictOf (f : Lean.Name) : Lean.Elab.Command.CommandElabM Unit := do
  let saved ← Lean.getEnv
  let result ← Lean.Elab.Command.liftTermElabM (Tactic.Codegen.certifyDeclaration f).run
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
-- (`Tactic.Codegen.conditionSplit?`).
/-- info: calls: a total over every runtime interface -/
#guard_msgs (drop warning, all) in
#eval verdictOf ``notContinuation

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen notContinuation

/--
info: 'LeanCodegenTest.Codegen.Calls.notContinuation.codegen.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms notContinuation.codegen.total

/-! ## Negative tests -/

/-- Three shades. -/
inductive Shade where
  | red
  | green
  | blue

/-- The next shade, compiled to a `switch`, which the call route does not take. -/
@[noinline] def next : Shade → Shade
  | .red => .green
  | .green => .blue
  | .blue => .red

/-- `next (next s)`: the callee `next` is not certified, so that the call route leaves
`nextTwice.codegen.residual` open; the line route certifies `nextTwice` after the call route,
with the `total` of the module route. -/
def nextTwice (s : Shade) : Shade := next (next s)

/-- info: line: a total over GeneratedRuntime -/
#guard_msgs (drop warning, all) in
#eval verdictOf ``nextTwice

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen nextTwice

/--
info: 'LeanCodegenTest.Codegen.Calls.nextTwice.codegen.returnsAtCalls' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nextTwice.codegen.returnsAtCalls

-- `nextTwice.codegen.returnsAtCalls` at every runtime that meets the helper contracts of the
-- generated runtime (`GeneratedRuntime.IncludesOn (fun _ => True)`), for every shade and every
-- memory: the result is `nextTwice s`, the Lean definition applied (a call continuation only,
-- `ReturnsAtCalls`).
example (runtime : LeanCodegen.CompCert.V318.Concrete.Runtime.Interface)
    (includes : LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedRuntime.IncludesOn
      (fun _ => True) runtime nextTwice.codegen.program dispatcherIds) (s : Shade) :
    ReturnsAtCalls nextTwice.codegen.program runtime nextTwice.codegen.function
      [.uint8 s.ctorIdx.toUInt8] (.uint8 (nextTwice s).ctorIdx.toUInt8) :=
  nextTwice.codegen.returnsAtCalls runtime includes s

-- The dispatcher runtime meets them (`GeneratedRuntime.IncludesOn.generatedRuntime` at the empty
-- interface, `dispatcher_eq_generatedRuntime`).
example (s : Shade) :
    ReturnsAtCalls nextTwice.codegen.program (dispatcher nextTwice.codegen.program)
      nextTwice.codegen.function [.uint8 s.ctorIdx.toUInt8]
      (.uint8 (nextTwice s).ctorIdx.toUInt8) :=
  nextTwice.codegen.returnsAtCalls _
    (LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedRuntime.IncludesOn.generatedRuntime
      (E := fun _ => True) LeanCodegen.CompCert.V318.Concrete.Runtime.Interface.empty _ _) s

/-- The floor of the binary logarithm, the extern `lean_uint32_log2`, whose loop the C file takes
from `lean.h` (the header row `UInt32.computes_log2`). -/
def log2Of (x : UInt32) : UInt32 := x.log2

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen log2Of

/-- Level 3 at Clight for `log2Of`: the call route takes its call of `lean_uint32_log2` by the
header row `Tactic.Header.UInt32.computes_log2`. -/
example (runtime : CompCert.V318.Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem log2Of.codegen.program runtime log2Of.codegen.function)
      (clightCallInputs log2Of.codegen.program runtime fun a : UInt32 =>
        List.map scalarValue [.uint32 a])
      (clightOutputs log2Of.codegen.program runtime (fun b => scalarValue (.uint32 b))
        uint32Value_injective)
      (fun a => log2Of a) :=
  log2Of.codegen.total runtime

/-- The hash mix of `x` with itself, the extern `lean_uint64_mix_hash`, which has no header row. -/
def mixOf (x : UInt64) : UInt64 := mixHash x x

/-- error: certify_codegen: S (selection): no fragment accepts the body of LeanCodegenTest.Codegen.Calls.mixOf:
  return: the body starts with let _x.2 := mixHash x.1 x.1, not a return
  straightLine: let _x.2 := mixHash x.1 x.1 is not an erased value, a small natural literal or a scalar literal
  casesLine: let _x.2 := mixHash x.1 x.1 is not an erased value, a small natural literal or a scalar literal
  calls: the body of LeanCodegenTest.Codegen.Calls.mixOf has a call of lean_uint64_mix_hash, which the C file declares as an external function: its calls in `clightModel program runtime` step through the external calls of the runtime interface, so that its result is not determined for every runtime interface; lean_uint64_mix_hash has no header row -/
#guard_msgs (drop warning, all) in
certify_codegen mixOf

/-- `x + 1`, a call of `lean_uint32_add`, whose body the C file takes from `lean.h`. -/
def addOne (x : UInt32) : UInt32 := x + 1

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen addOne

/-- Level 3 at Clight for `addOne`: the call route takes its call of `lean_uint32_add` by the
header row `Tactic.Header.UInt32.computes_add`. -/
example (runtime : CompCert.V318.Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem addOne.codegen.program runtime addOne.codegen.function)
      (clightCallInputs addOne.codegen.program runtime fun a : UInt32 =>
        List.map scalarValue [.uint32 a])
      (clightOutputs addOne.codegen.program runtime (fun b => scalarValue (.uint32 b))
        uint32Value_injective)
      (fun a => addOne a) :=
  addOne.codegen.total runtime

/-! ## A body the compiler simplifies -/

/-- `x ^^^ x` behind two `if`s whose branches are `x`. -/
def xorBranches (x : UInt32) : UInt32 := x ^^^ (if x == 1 then (if x == 7 then x else x) else x)

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen xorBranches

/-- The `refines` certificate of `xorBranches` on the call route: its Clight function computes
the word of `xorBranches a` from the word of `a`, for every runtime interface, though the C file
computes `a ^^^ a`. -/
example (runtime : CompCert.V318.Concrete.Runtime.Interface) (a : UInt32) :
    Runtime.Header.Inline.Computes xorBranches.codegen.program runtime
      xorBranches.codegen.function (List.map scalarValue [.uint32 a])
      (scalarValue (.uint32 (xorBranches a))) :=
  xorBranches.codegen.computes runtime a

/-- Level 3 at Clight for `xorBranches`. -/
example (runtime : CompCert.V318.Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem xorBranches.codegen.program runtime xorBranches.codegen.function)
      (clightCallInputs xorBranches.codegen.program runtime fun a : UInt32 =>
        List.map scalarValue [.uint32 a])
      (clightOutputs xorBranches.codegen.program runtime (fun b => scalarValue (.uint32 b))
        uint32Value_injective)
      (fun a => xorBranches a) :=
  xorBranches.codegen.total runtime

/-- info: 'LeanCodegenTest.Codegen.Calls.xorBranches.codegen.computes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms xorBranches.codegen.computes

/-- info: 'LeanCodegenTest.Codegen.Calls.xorBranches.codegen.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms xorBranches.codegen.total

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
certify_codegen addFive64

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen addLong64

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen addHuge64

/-- Level 3 at Clight for `addFive64`: the call route takes its call of `lean_uint64_add` by the
header row of `UInt64.add`, with the literal `5 : UInt64` as its second argument. -/
example (runtime : CompCert.V318.Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem addFive64.codegen.program runtime addFive64.codegen.function)
      (clightCallInputs addFive64.codegen.program runtime fun a : UInt64 =>
        List.map scalarValue [.uint64 a])
      (clightOutputs addFive64.codegen.program runtime (fun b => scalarValue (.uint64 b))
        fun _ _ h => by cases h; rfl)
      (fun a => addFive64 a) :=
  addFive64.codegen.total runtime

/-- The first word if `b` holds, the second otherwise. -/
@[noinline] def pick64 (b : Bool) (x y : UInt64) : UInt64 := if b then x else y

/-- Two nested calls of `pick64`, one with the literal `3000000000`. -/
def usePick64 (b : Bool) (x : UInt64) : UInt64 := pick64 b x (pick64 b 3000000000 x)

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen pick64

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen usePick64

/-- info: 'LeanCodegenTest.Codegen.Calls.usePick64.codegen.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms usePick64.codegen.total

/-- The first `USize` if `b` holds, the second otherwise. -/
@[noinline] def pickSize (b : Bool) (x y : USize) : USize := if b then x else y

/-- Two nested calls of `pickSize`, one with the literal `7`. -/
def usePickSize (b : Bool) (x : USize) : USize := pickSize b x (pickSize b 7 x)

/-- Two nested calls of `pickSize`, one with the literal `5000000000`, which is not below
`2 ^ 32`. -/
def usePickSizeHuge (b : Bool) (x : USize) : USize := pickSize b x (pickSize b 5000000000 x)

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen pickSize

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen usePickSize

/-- Level 3 at Clight for `usePickSize`, on both platform widths: the second argument of the inner
call is the literal `7 : USize`. -/
example (runtime : CompCert.V318.Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem usePickSize.codegen.program runtime usePickSize.codegen.function)
      (clightCallInputs usePickSize.codegen.program runtime fun a : Bool × USize =>
        List.map scalarValue [.uint8 a.1.toUInt8, .usize a.2.toUInt64])
      (clightOutputs usePickSize.codegen.program runtime (fun b => scalarValue (.usize b.toUInt64))
        usizeValue_injective)
      (fun a => usePickSize a.1 a.2) :=
  usePickSize.codegen.total runtime

/-- info: 'LeanCodegenTest.Codegen.Calls.usePickSize.codegen.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms usePickSize.codegen.total

-- The line route certifies `usePickSizeHuge` after the call route, with the `total` of the module
-- route.
/-- info: line: a total over GeneratedRuntime -/
#guard_msgs (drop warning, all) in
#eval verdictOf ``usePickSizeHuge

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen usePickSizeHuge

/-- `200 ||| 1` of `USize` in both branches of a comparison that is always false. -/
def orSize (x : UInt64) : USize :=
  if x < x then (if x < x then 1 else 1) else 200 ||| 1

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen orSize

/-- info: 'LeanCodegenTest.Codegen.Calls.orSize.codegen.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms orSize.codegen.total

end LeanCodegenTest.Codegen.Calls
