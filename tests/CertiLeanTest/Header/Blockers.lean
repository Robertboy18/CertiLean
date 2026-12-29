/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Blockers

/-!
# Tests of the call targets of the line route in `certify --blockers`

`CertiLeanCertify.Blockers.headerRowFunctions` takes the disjuncts of `Header.ExternLink` that a
header node can take: it has the functions of the header rows, such as `UInt8.add`, the narrow
conversions `UInt8.toNat`, `UInt16.toNat` and `UInt32.toNat` with their aliases `UIntN.toBitVec`,
which have conversion bodies (`Clight1Literal.uintToNatFunctions`), `USize.toNat` with its alias
`USize.toBitVec`, whose function is the header's `lean_usize_to_nat`
(`Clight1Literal.usizeToNatFunctions`), and `UInt64.toNat` with its alias `UInt64.toBitVec`, whose
function is the body of `lean_uint64_to_nat` that the lowered file defines
(`Clight1Literal.uint64ToNatFunctions`, `UIntHeaderClight.uint64ToNatDefinition`); it does not
have `Nat.add`, a function of the runtime with no header row. The walk of `blockers?` over
the impure LCNF bodies of this module, compiled at their definitions
(`compiler.postponeCompile false`), gives no blocker for `natOfByte`, `natOfWord`, `natOfSize` and
`natOfWide`, whose bodies call `UInt8.toNat`, `UInt32.toNat`, `USize.toNat` and `UInt64.toNat`,
gives the class `contractCall` to the calls of `Nat.add` and `Nat.mul` in the bodies of `sumOf`
and `productOf`, whose `lean_nat_add` and `lean_nat_mul` the contract route takes, and gives the
class `contractCall` to the call of `Nat.pow` in the body of `powerOf`. The same check covers a direct
row, its local caller, and a runtime helper. `writeAt` keeps a missing extern in view.

A call of a comparison of the contract registry has the class `contractCall`, not `externCall`:
the call of `Int.decEq` in the body of `intEqual`, and the five in the derived `decEq` of `Times`,
a record of five integers with a derived `DecidableEq`, as `Std.Async.System.CPUTimes`; the
instance `instDecidableEqTimes` calls that `decEq`, and its call has the class `contractCallee`,
followed by the five calls of the callee's body.

A call of `Int.ofNat`, whose C function `lean_nat_to_int` the contract route takes
(`Calls.natToIntCallee?`), has the class `contractCall` too: the call in the body of `intOfNat`,
and so has a call of `Nat.add`, whose C function `lean_nat_add` the contract route takes at the
lowered slice of the Nat arithmetic (`Calls.natArithCall?`): the call in the body of `sumOf`.
So has a call of the `Int` arithmetic, whose C functions `lean_int_add`, `lean_int_sub`,
`lean_int_mul` and `lean_int_neg` the contract route takes (`Calls.intArithCall?`): the calls of
`Int.mul`, `Int.sub` and `Int.add` in the body of `intAffine` (whose decrements of the two
temporaries, by one reference, have no class) and of `Int.neg` in `intNeg`.

A `let` of a natural literal at least `UInt32.size` has the class `bigNatLiteral`: the literal
`2 ^ 40` in the body of `plusBig`. Its `Nat.add` has class `contractCall`, and the decrement of
the literal after the call has no class. The literal `7` in `plusSmall` has no class. The
checks are `#guard_msgs` of `#eval`s, evaluated when this module is elaborated.
-/

namespace CertiLeanTest.Header.Blockers

open Lean CertiLeanCertify.Blockers

set_option compiler.postponeCompile false in
/-- The natural number of a byte. -/
def natOfByte (x : UInt8) : Nat := x.toNat

set_option compiler.postponeCompile false in
/-- The natural number of a word, through its bit vector. -/
def natOfWord (x : UInt32) : Nat := x.toBitVec.toNat

set_option compiler.postponeCompile false in
/-- The natural number of a `USize`. -/
def natOfSize (x : USize) : Nat := x.toNat

set_option compiler.postponeCompile false in
/-- The natural number of a `UInt64`. -/
def natOfWide (x : UInt64) : Nat := x.toNat

set_option compiler.postponeCompile false in
/-- The sum of two natural numbers, a call of the runtime's `lean_nat_add`. -/
def sumOf (x y : Nat) : Nat := x + y

set_option compiler.postponeCompile false in
/-- The product of two natural numbers, a call of the runtime's `lean_nat_mul`, which the contract
route takes. -/
def productOf (x y : Nat) : Nat := x * y

set_option compiler.postponeCompile false in
/-- The power of two natural numbers, a call of the runtime's `lean_nat_pow`, in the runtime
contract family for exported natural operations. -/
def powerOf (x y : Nat) : Nat := x ^ y

set_option compiler.postponeCompile false in
/-- A direct row for a scalar array, also reachable through a local call. -/
@[noinline] def byteCount (a : @& ByteArray) : Nat := a.size

set_option compiler.postponeCompile false in
/-- A local function calling a registered extern through a second function. -/
def viaCount (a : @& ByteArray) : Nat := byteCount a

set_option compiler.postponeCompile false in
/-- The runtime contract for the slow branch names this wrapper as a caller. -/
def magnitude (x : @& Int) : Nat := x.natAbs

set_option compiler.postponeCompile false in
/-- No header, contract or helper is registered for this byte store. -/
def writeAt (a : ByteArray) (i : @& Nat) (x : UInt8) := a.set! i x

set_option compiler.postponeCompile false in
/-- Whether two integers are equal: a call of `Int.decEq`, a comparison of the contract
registry. -/
def intEqual (x y : Int) : Bool := decide (x = y)

set_option compiler.postponeCompile false in
/-- The integer of a natural number: a call of `Int.ofNat`, whose C function `lean_nat_to_int` the
contract route takes. -/
def intOfNat (n : Nat) : Int := Int.ofNat n

set_option compiler.postponeCompile false in
/-- `a * x - b + x`: calls of `Int.mul`, `Int.sub` and `Int.add`, whose C functions the contract
route takes. -/
def intAffine (a b x : Int) : Int := a * x - b + x

set_option compiler.postponeCompile false in
/-- The negation of an integer: a call of `Int.neg`, whose C function `lean_int_neg` the contract
route takes. -/
def intNeg (x : Int) : Int := -x

set_option compiler.postponeCompile false in
/-- A natural number plus `2 ^ 40`, a literal at least `UInt32.size`. -/
def plusBig (x : Nat) : Nat := x + 1099511627776

set_option compiler.postponeCompile false in
/-- A natural number plus `7`, a literal below `UInt32.size`. -/
def plusSmall (x : Nat) : Nat := x + 7

set_option compiler.postponeCompile false in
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

/-- The classes and texts of the blockers of the declaration `name` of this module (`blockers?`),
with the header rows of this module's environment. -/
def blockersOf (name : Name) : CoreM (Option (List (String × String))) := do
  let env ← getEnv
  let scope := Scope.of env env (Compiler.LCNF.impureExt.getState env)
  return (blockers? scope name).map (·.toList.map fun blocker => (blocker.kind.text, blocker.node))

/-- info: true -/
#guard_msgs in
#eval show CoreM Bool from do
  let functions := headerRowFunctions (← getEnv)
  return [``UInt8.add, ``UInt8.toNat, ``UInt16.toNat, ``UInt32.toNat, ``UInt8.toBitVec,
    ``UInt16.toBitVec, ``UInt32.toBitVec, ``USize.toNat, ``USize.toBitVec, ``UInt64.toNat,
    ``UInt64.toBitVec].all functions.contains

/-- info: false -/
#guard_msgs in
#eval show CoreM Bool from do
  let functions := headerRowFunctions (← getEnv)
  return functions.contains ``Nat.add

/-- info: some [] -/
#guard_msgs in
#eval blockersOf ``natOfByte

/-- info: some [] -/
#guard_msgs in
#eval blockersOf ``natOfWord

/-- info: some [] -/
#guard_msgs in
#eval blockersOf ``natOfSize

/-- info: some [] -/
#guard_msgs in
#eval blockersOf ``natOfWide

/-- info: some [("contractCall", "let _x.1 := Nat.add x y")] -/
#guard_msgs in
#eval blockersOf ``sumOf

/-- info: some [("contractCall", "let _x.1 := Nat.mul x y")] -/
#guard_msgs in
#eval blockersOf ``productOf

/-- info: some [("contractCall", "let _x.1 := Nat.pow x y")] -/
#guard_msgs in
#eval blockersOf ``powerOf

/-- info: some [("contractCall", "let _x.1 := ByteArray.size a")] -/
#guard_msgs in
#eval blockersOf ``byteCount

/--
info: some
  [("contractCallee", "let _x.1 := CertiLeanTest.Header.Blockers.byteCount a"),
    ("contractCall", "let _x.1 := ByteArray.size a")]
-/
#guard_msgs in
#eval blockersOf ``viaCount

/-- info: some [("contractCall", "let _x.1 := Int.natAbs x")] -/
#guard_msgs in
#eval blockersOf ``magnitude

/-- info: some [("externCall", "let _x.1 := ByteArray.set! a i x")] -/
#guard_msgs in
#eval blockersOf ``writeAt

/-- info: some [("contractCall", "let _x.1 := Int.decEq x y")] -/
#guard_msgs in
#eval blockersOf ``intEqual

/-- info: some [("contractCall", "let _x.1 := Int.ofNat n")] -/
#guard_msgs in
#eval blockersOf ``intOfNat

/--
info: some
  [("contractCall", "let _x.1 := Int.mul a x"), ("contractCall", "let _x.2 := Int.sub _x.1 b"),
    ("contractCall", "let _x.3 := Int.add _x.2 x")]
-/
#guard_msgs in
#eval blockersOf ``intAffine

/-- info: some [("contractCall", "let _x.1 := Int.neg x")] -/
#guard_msgs in
#eval blockersOf ``intNeg

/--
info: some [("bigNatLiteral", "let _x.1 := 1099511627776"), ("contractCall", "let _x.2 := Nat.add x _x.1")]
-/
#guard_msgs in
#eval blockersOf ``plusBig

/-- info: some [("contractCall", "let _x.2 := Nat.add x _x.1")] -/
#guard_msgs in
#eval blockersOf ``plusSmall

/--
info: some
  [("contractCall", "let _x.13 := Int.decEq user.3 user.8"), ("contractCall", "let _x.14 := Int.decEq nice.4 nice.9"),
    ("contractCall", "let _x.15 := Int.decEq system.5 system.10"),
    ("contractCall", "let _x.16 := Int.decEq idle.6 idle.11"),
    ("contractCall", "let _x.17 := Int.decEq interrupt.7 interrupt.12")]
-/
#guard_msgs in
#eval blockersOf ``instDecidableEqTimes.decEq

/--
info: some
  [("contractCallee", "let _x.3 := CertiLeanTest.Header.Blockers.instDecidableEqTimes.decEq x.1 x.2"),
    ("contractCall", "let _x.13 := Int.decEq user.3 user.8"), ("contractCall", "let _x.14 := Int.decEq nice.4 nice.9"),
    ("contractCall", "let _x.15 := Int.decEq system.5 system.10"),
    ("contractCall", "let _x.16 := Int.decEq idle.6 idle.11"),
    ("contractCall", "let _x.17 := Int.decEq interrupt.7 interrupt.12")]
-/
#guard_msgs in
#eval blockersOf ``instDecidableEqTimes

end CertiLeanTest.Header.Blockers
