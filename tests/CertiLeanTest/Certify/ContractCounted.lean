/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

/-!
# The contract route with count steps

`least` compares its arguments with `Nat.decLe` (a comparison of the contract registry, the inline
`lean_nat_dec_le` of `lean.h`) and increments the argument it returns (a nonpersistent `inc`): the
body of `Nat.min`, in a function of its own. It is certified on the contract route with count steps:
`least.certified.refines` is its `EndToEnd.CountedContractCallRefines`, from
`Closing.Input.CalleeEntryReady.countedContractCallRefines_linked` at the body certified by
`BodyModule.validateAt` at `counted = true`. `dropLeft`, whose borrowed arguments need no count
step, `clampInt`, with two calls of `Int.decLe`, and `Offset.least`, on a structure of one `Nat`
field, are certified the same way. `bump`, with a call of `Nat.add` (the Nat arithmetic of
`lean.h`, whose slow path may allocate an MPZ object) beside its increment, is certified with
`EndToEnd.CountedNatArithCallRefines`, from
`Closing.Input.CalleeEntryReady.countedNatArithCallRefines_linked`.

`leastOwned` and `Offset.leastOwned`, the bodies of `least` and `Offset.least` with owned
arguments (the shapes of `Nat.min` and `String.Pos.Raw.min`), release the argument they drop with a
`dec` that is not persistent. They are certified on the contract route before a covered run:
`leastOwned.certified.refines` is its `EndToEnd.CoveredContractCallRefines`, from
`Closing.Input.CalleeEntryReady.coveredContractCallRefines` at the check `checkCoveredContract` of
its call of `Nat.decLe` and the covered run after it. So is `dropLeftOwned`, the body of `dropLeft`
with owned arguments, whose second arm returns the `Nat` literal `0`: the covered run takes a `Nat`
literal below `UInt32.size` (`CoveredRunReady.natural`). So is `asciiOwned`, whose head converts a
character with `UInt32.toNat` and lets the `Nat` literal `128` before its call of `Nat.decLt`
(`CoveredContractReady.natural`). So is `clampOwned`, whose second comparison is in an arm
of the first one's `cases`, after the release of an argument: the route takes `dec`s and `cases`
before its comparisons (`CoveredContractReady.decCall` and `CoveredContractReady.scalarIf`).
So is `clampIntOwned`, the same body at `Int`: at the inline-closure header of the covered run the
`lean_scalar_to_int` of `Int.decLe` calls the header's internal `lean_unbox`
(`Contract.NatComparison.UnboxMember.internal`). So is `leastSome`, whose arms put the argument they
return in an `Option`: the route takes a constructor whose fields are owned locals that it consumes
(`CoveredContractReady.constructor`), and so is `someBelow`, whose second arm returns `none`.
`leastTwice`, whose first arm puts the same argument in both fields of a pair, is not: its second
field needs an increment, which the route does not take.
`bleSome` calls `Nat.ble`, whose C function is that of `Nat.decLe` (`Source.canonical`), and drops
a `String` beside its two naturals; `sliceIf`, the body of `String.slice?`, compares two positions
of a string, an order that compiles to `Nat.ble` of their byte indices. Both are certified on the
contract route before a covered run, whose check of a call `let` takes a name whose canonical name
is a comparison of the registry (`BodyModule.contractCall`, `comparisonCall_pure_of_canonical`).
Each is one example, an instance of a theorem for all programs.
-/

namespace CertiLean.Tactic.ContractCountedTests

/-- The smaller of two naturals, in a function of its own: a call of `Nat.decLe` and an increment
of the argument it returns. -/
@[noinline] def least (n m : Nat) : Nat := if n ≤ m then n else m

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean least

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms least.certified.refines least.certified.total

/-- The right argument when the left one is at most it, and zero otherwise: the body releases the
arguments it drops. -/
@[noinline] def dropLeft (n m : Nat) : Nat := if n ≤ m then m else 0

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean dropLeft

example : EndToEnd.CountedContractCallRefines least.certified.program least.certified.function
    least.certified.declaration least.certified.code := least.certified.refines

example : EndToEnd.CountedContractCallRefines dropLeft.certified.program dropLeft.certified.function
    dropLeft.certified.declaration dropLeft.certified.code := dropLeft.certified.refines

/-- An integer clamped to the interval from `lo` to `hi`: two calls of `Int.decLe` and the
increment of the bound or value it returns, the shape of a bounded clip. -/
@[noinline] def clampInt (lo hi v : Int) : Int := if lo ≤ v then (if v ≤ hi then v else hi) else lo

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean clampInt

example : EndToEnd.CountedContractCallRefines clampInt.certified.program clampInt.certified.function
    clampInt.certified.declaration clampInt.certified.code := clampInt.certified.refines

/-- A byte offset: a structure of one `Nat` field, which the compiler represents by the field. -/
structure Offset where
  /-- The number of bytes. -/
  bytes : Nat

/-- The smaller of two offsets, the shape of `String.Pos.Raw.min`. -/
@[noinline] def Offset.least (a b : Offset) : Offset := if a.bytes ≤ b.bytes then a else b

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Offset.least

example : EndToEnd.CountedContractCallRefines Offset.least.certified.program
    Offset.least.certified.function Offset.least.certified.declaration Offset.least.certified.code :=
  Offset.least.certified.refines

/-- A natural incremented when two fixed-width arguments have given values, and kept otherwise: a
call of `Nat.add` and an increment of the argument it returns. -/
@[noinline] def bump (x0 : UInt16) (x1 : UInt64) (x2 : Nat) : Nat :=
  if x1 == 200 then (if x0 == 65535 then x2 + 1 else x2) else 1

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean bump

example : EndToEnd.CountedNatArithCallRefines bump.certified.program bump.certified.function
    bump.certified.declaration bump.certified.code := bump.certified.refines

/-- `dropLeft` with owned parameters: an exported function takes its arguments owned, so the body
releases the arguments it drops with a `dec` that is not persistent. -/
@[export certilean_test_drop_left_owned, noinline]
def dropLeftOwned (n m : Nat) : Nat := if n ≤ m then m else 0

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean dropLeftOwned

example : EndToEnd.CoveredContractCallRefines dropLeftOwned.certified.program
    dropLeftOwned.certified.function dropLeftOwned.certified.declaration dropLeftOwned.certified.code 0 :=
  dropLeftOwned.certified.refines

/-- `least` with owned parameters: the body releases the argument it does not return. -/
@[export certilean_test_least_owned, noinline]
def leastOwned (n m : Nat) : Nat := if n ≤ m then n else m

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean leastOwned

example : EndToEnd.CoveredContractCallRefines leastOwned.certified.program
    leastOwned.certified.function leastOwned.certified.declaration leastOwned.certified.code 0 :=
  leastOwned.certified.refines

/-- `Offset.least` with owned parameters. -/
@[export certilean_test_offset_least_owned, noinline]
def Offset.leastOwned (a b : Offset) : Offset := if a.bytes ≤ b.bytes then a else b

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Offset.leastOwned

example : EndToEnd.CoveredContractCallRefines Offset.leastOwned.certified.program
    Offset.leastOwned.certified.function Offset.leastOwned.certified.declaration
    Offset.leastOwned.certified.code 0 :=
  Offset.leastOwned.certified.refines

/-- Whether a character is ASCII: the conversion
`UInt32.toNat` of the character, the `Nat` literal `128`, a call of `Nat.decLt` and the release of
the converted natural. -/
@[export certilean_test_ascii_owned, noinline]
def asciiOwned (c : Char) : Bool := c.toNat < 128

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean asciiOwned

example : EndToEnd.CoveredContractCallRefines asciiOwned.certified.program
    asciiOwned.certified.function asciiOwned.certified.declaration asciiOwned.certified.code 0 :=
  asciiOwned.certified.refines

/-- The natural `v` clamped to `lo` and `hi`, with owned parameters: its second comparison is in an
arm of the first one's `cases`, after the release of an argument. -/
@[export certilean_test_clamp_owned, noinline]
def clampOwned (lo hi v : Nat) : Nat :=
  if lo ≤ v then (if v ≤ hi then v else hi) else lo

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean clampOwned

example : EndToEnd.CoveredContractCallRefines clampOwned.certified.program
    clampOwned.certified.function clampOwned.certified.declaration clampOwned.certified.code 0 :=
  clampOwned.certified.refines

/-- `clampInt` with owned parameters. -/
@[export certilean_test_clamp_int_owned, noinline]
def clampIntOwned (lo hi v : Int) : Int :=
  if lo ≤ v then (if v ≤ hi then v else hi) else lo

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean clampIntOwned

example : EndToEnd.CoveredContractCallRefines clampIntOwned.certified.program
    clampIntOwned.certified.function clampIntOwned.certified.declaration
    clampIntOwned.certified.code 0 :=
  clampIntOwned.certified.refines

/-- The smaller of two naturals in an `Option`: the arms allocate a constructor. -/
@[export certilean_test_least_some, noinline]
def leastSome (n m : Nat) : Option Nat := if n ≤ m then some n else some m

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean leastSome

example : EndToEnd.CoveredContractCallRefines leastSome.certified.program
    leastSome.certified.function leastSome.certified.declaration leastSome.certified.code 0 :=
  leastSome.certified.refines

/-- The natural `n` in an `Option` when it is at most `bound`, and `none` otherwise. -/
@[export certilean_test_some_below, noinline]
def someBelow (bound n : Nat) : Option Nat := if n ≤ bound then some n else none

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean someBelow

example : EndToEnd.CoveredContractCallRefines someBelow.certified.program
    someBelow.certified.function someBelow.certified.declaration someBelow.certified.code 0 :=
  someBelow.certified.refines

/-- The smaller of two naturals twice in a pair, or `none`. -/
@[export certilean_test_least_twice, noinline]
def leastTwice (n m : Nat) : Option (Nat × Nat) := if n ≤ m then some (n, n) else none

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean leastTwice

/-- The string with two naturals in an `Option` when `Nat.ble` orders them, and `none` otherwise:
the call of `Nat.ble`, then the release of the three arguments in the second arm. -/
def bleSome (s : String) (a b : Nat) : Option (String × Nat × Nat) :=
  if Nat.ble a b then some (s, a, b) else none

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean bleSome

example : EndToEnd.CoveredContractCallRefines bleSome.certified.program
    bleSome.certified.function bleSome.certified.declaration bleSome.certified.code 0 :=
  bleSome.certified.refines

/-- The body of `String.slice?`: the slice between two positions of a string when they are in
order, and `none` otherwise. -/
def sliceIf (s : String) (startInclusive endExclusive : s.Pos) : Option String.Slice :=
  if h : startInclusive ≤ endExclusive then some (s.slice startInclusive endExclusive h) else none

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean sliceIf

example : EndToEnd.CoveredContractCallRefines sliceIf.certified.program
    sliceIf.certified.function sliceIf.certified.declaration sliceIf.certified.code 0 :=
  sliceIf.certified.refines

end CertiLean.Tactic.ContractCountedTests
