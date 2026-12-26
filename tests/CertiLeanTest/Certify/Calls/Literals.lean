/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanTest.Certify.Verdict

/-!
# `UInt64` and `USize` literals on the call route

* `addFive64`, `addLong64` and `addHuge64` call `lean_uint64_add` on a literal, which the C
  file writes as an `int`, a `long` and an `unsigned long long` constant cast to `uint64_t`, and
  `usePick64` passes the literal `3000000000` to `pick64`: the call route reads each as a
  literal of `UInt64` (`Tactic.Certify.Calls.literalLong?`), and their totals are total correctness;
  `usePickSize`, the same with `USize` and the literal `7`, is total correctness too: the Clight value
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
  (`Tactic.Certify.Calls.usizeLemmas`), and `orSize.certified.total` is total correctness.
-/

namespace CertiLeanTest.Certify.Calls

open CertiLean CertiLean.Source.Claim CertiLean.EndToEnd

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

/-- Lean source → C correctness for `addFive64`: the call route takes its call of `lean_uint64_add` by the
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

/-- Lean source → C correctness for `usePickSize`, on both platform widths: the second argument of the inner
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
/--
info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound]
---
info: line: a total over GeneratedRuntime
-/
#guard_msgs (drop warning, all) in
certilean? usePickSizeHuge

/-- `200 ||| 1` of `USize` in both branches of a comparison that is always false. -/
def orSize (x : UInt64) : USize :=
  if x < x then (if x < x then 1 else 1) else 200 ||| 1

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean orSize

/-- info: 'CertiLeanTest.Certify.Calls.orSize.certified.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms orSize.certified.total

end CertiLeanTest.Certify.Calls
