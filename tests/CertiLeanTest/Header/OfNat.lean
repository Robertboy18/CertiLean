/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

/-!
# Tests for the contract route of the `ofNat` and `ofInt` conversions

The C of a function that converts a `Nat` to a word with `UInt8.ofNat`, `UInt16.ofNat`,
`UInt32.ofNat`, `UInt64.ofNat` or `USize.ofNat` (`Nat.toUInt8`, …, `Nat.toUSize`) calls the inline
`lean_uint8_of_nat`, …, `lean_usize_of_nat` of `lean.h` (lean.h:2252, 2290, 2327, 2365, 2443),
whose scalar branch calls `lean_is_scalar` and `lean_unbox` and whose big branch calls the runtime
function `lean_uintN_of_big_nat`. The signed conversions `Int8.ofNat`, …, `ISize.ofNat`
(`Nat.toInt8`, …, `Nat.toISize`) call `lean_int8_of_nat`, …, `lean_isize_of_nat` (lean.h:2512,
2653, 2793, 2933, 3075), whose scalar branch stores the signed cast of `lean_unbox(a)` in a local
`res` and returns it cast back to the unsigned word, and whose big branch calls
`lean_intN_of_big_int`. The lowering defines their bodies (`ToClight.ofNatBodies`,
`ToClight.intOfNatBodies`), and `certilean` certifies such functions on the contract route
(the fragment `contract`): for `toByte` (`n.toUInt8`), `toHalf`, `toWord`, `toWide`, `toSize`,
`toInt8` (`n.toInt8`), `toInt16`, `toInt32`, `toInt64` and `toISize` the generated theorem
`f.certified.refines` is `EndToEnd.ContractCallRefines` over the generated program, function,
declaration and body: compiler IR → C refinement under the contract scope, for the runtime
`EndToEnd.contractRuntime` at every entry world and entry heap, from every call world that
extends the entry world where the ghost `MpzGhost.withWord` reads each MPZ object of the source
heap (`MpzTied`). The program is assembled with the LP64 header, whose `lean_unbox` is the external
function that the lowered bodies call (`Contract.OfNat.Slice`).

A call steps in the source model only on a tagged `n < 2 ^ 63` (`Source.Model.Prim.uintOfNat`),
to `n` modulo the width (for a signed conversion, the word with the bits of the signed result); an
`n` at or above `2 ^ 63` is an MPZ object, on which the source model has no step (the last
examples), so the claims say nothing about the big branch, which no theorem models. `sameByte`
(`if n == m then n.toUInt8 else 0`) calls `Nat.decEq` and `UInt8.ofNat`: the lowered unit defines
`lean_nat_dec_eq` and `lean_uint8_of_nat`, which share one adapted `lean_is_scalar`. `byteBoth`
(`if n.toUInt8 == 0 then m.toInt8 else n.toInt8`) calls `UInt8.ofNat`, `UInt8.decEq` and
`Int8.ofNat`: the lowered unit defines `lean_uint8_of_nat` and `lean_int8_of_nat`, which share the
slice of the kind `uint8`.

The conversions of an `Int` `Int8.ofInt`, …, `ISize.ofInt` (`Int.toInt8`, …, `Int.toISize`) call
`lean_int8_of_int`, …, `lean_isize_of_int` (lean.h:2500, 2641, 2781, 2921, 3063), whose scalar
branch stores the signed cast of `lean_scalar_to_int64(a)` (lean.h:1961, the sign-extended
payload) in `res`, and whose big branch calls `lean_intN_of_big_int`. The lowering defines their
bodies and that of `lean_scalar_to_int64` (`ToClight.ofIntBodies`,
`ToClight.scalarToInt64Bodies`), and `certilean` certifies `fromInt8` (`i.toInt8`),
`fromInt16`, `fromInt32`, `fromInt64` and `fromISize` on the contract route with the same claim
(`Contract.OfNat.OfIntSlice`). A call steps in the source model only on a small `Int`
(`Source.Model.IntSmall`, `-2 ^ 31 ≤ i < 2 ^ 31`) tagged with its payload
(`Source.Model.Prim.intOfInt`), to `i` modulo the width; a larger `Int` is an MPZ object, on which
the source model has no step. `minInt8` (`if i < j then i.toInt8 else j.toInt8`) calls
`Int.decLt` and `Int8.ofInt`: the lowered unit defines `lean_int_dec_lt` with `lean_scalar_to_int`
and `lean_int8_of_int` with `lean_scalar_to_int64`, which share one adapted `lean_is_scalar`.
`byteOfBoth` (`if n.toUInt8 == 0 then i.toInt8 else n.toInt8`) calls `UInt8.ofNat`,
`UInt8.decEq`, `Int8.ofInt` and `Int8.ofNat`.
-/

open CertiLean CertiLean.Source CertiLean.Source.Model

namespace CertiLeanTest.Header.OfNat

/-- `n` as a `UInt8`, `n` modulo `2 ^ 8`. -/
def toByte (n : Nat) : UInt8 := n.toUInt8

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean toByte

#assert_axioms toByte.certified.refines toByte.certified.total

/-- The claim of `toByte`: its Clight function refines its body under the contracts. -/
theorem toByte_contractCallRefines :
    CertiLean.EndToEnd.ContractCallRefines toByte.certified.program toByte.certified.function
      toByte.certified.declaration toByte.certified.code :=
  toByte.certified.refines

/-- The program of `toByte` is assembled with the LP64 header. -/
example : toByte.certified.input.inlineClosure = false := rfl

/-- `n` as a `UInt16`, through the `(int16_t)` cast of `lean_uint16_of_nat`. -/
def toHalf (n : Nat) : UInt16 := n.toUInt16

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean toHalf

#assert_axioms toHalf.certified.refines toHalf.certified.total

/-- The claim of `toHalf`: its Clight function refines its body under the contracts. -/
theorem toHalf_contractCallRefines :
    CertiLean.EndToEnd.ContractCallRefines toHalf.certified.program toHalf.certified.function
      toHalf.certified.declaration toHalf.certified.code :=
  toHalf.certified.refines

/-- `n` as a `UInt32`. -/
def toWord (n : Nat) : UInt32 := n.toUInt32

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean toWord

#assert_axioms toWord.certified.refines toWord.certified.total

/-- The claim of `toWord`: its Clight function refines its body under the contracts. -/
theorem toWord_contractCallRefines :
    CertiLean.EndToEnd.ContractCallRefines toWord.certified.program toWord.certified.function
      toWord.certified.declaration toWord.certified.code :=
  toWord.certified.refines

/-- `n` as a `UInt64`. -/
def toWide (n : Nat) : UInt64 := n.toUInt64

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean toWide

#assert_axioms toWide.certified.refines toWide.certified.total

/-- The claim of `toWide`: its Clight function refines its body under the contracts. -/
theorem toWide_contractCallRefines :
    CertiLean.EndToEnd.ContractCallRefines toWide.certified.program toWide.certified.function
      toWide.certified.declaration toWide.certified.code :=
  toWide.certified.refines

/-- `n` as a `USize`, a 64-bit `size_t` on LP64, through `lean_usize_of_nat`, which does not
cast. -/
def toSize (n : Nat) : USize := n.toUSize

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean toSize
#assert_axioms toSize.certified.refines toSize.certified.total

/-- The claim of `toSize`: its Clight function refines its body under the contracts. -/
theorem toSize_contractCallRefines :
    CertiLean.EndToEnd.ContractCallRefines toSize.certified.program toSize.certified.function
      toSize.certified.declaration toSize.certified.code :=
  toSize.certified.refines

/-- A `Nat` comparison and an `ofNat` conversion in one body. -/
def sameByte (n m : Nat) : UInt8 := if n == m then n.toUInt8 else 0

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean sameByte

/-- The claim of `sameByte`: its Clight function refines its body under the contracts. -/
theorem sameByte_contractCallRefines :
    CertiLean.EndToEnd.ContractCallRefines sameByte.certified.program sameByte.certified.function
      sameByte.certified.declaration sameByte.certified.code :=
  sameByte.certified.refines

/-- `n` as an `Int8`, through the `(int8_t)` cast of `lean_int8_of_nat` and the `(uint8_t)` cast
of its result. -/
def toInt8 (n : Nat) : Int8 := n.toInt8

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean toInt8

#assert_axioms toInt8.certified.refines toInt8.certified.total

/-- The claim of `toInt8`: its Clight function refines its body under the contracts. -/
theorem toInt8_contractCallRefines :
    CertiLean.EndToEnd.ContractCallRefines toInt8.certified.program toInt8.certified.function
      toInt8.certified.declaration toInt8.certified.code :=
  toInt8.certified.refines

/-- `n` as an `Int16`. -/
def toInt16 (n : Nat) : Int16 := n.toInt16

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean toInt16

#assert_axioms toInt16.certified.refines toInt16.certified.total

/-- The claim of `toInt16`: its Clight function refines its body under the contracts. -/
theorem toInt16_contractCallRefines :
    CertiLean.EndToEnd.ContractCallRefines toInt16.certified.program toInt16.certified.function
      toInt16.certified.declaration toInt16.certified.code :=
  toInt16.certified.refines

/-- `n` as an `Int32`. -/
def toInt32 (n : Nat) : Int32 := n.toInt32

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean toInt32

#assert_axioms toInt32.certified.refines toInt32.certified.total

/-- The claim of `toInt32`: its Clight function refines its body under the contracts. -/
theorem toInt32_contractCallRefines :
    CertiLean.EndToEnd.ContractCallRefines toInt32.certified.program toInt32.certified.function
      toInt32.certified.declaration toInt32.certified.code :=
  toInt32.certified.refines

/-- `n` as an `Int64`. -/
def toInt64 (n : Nat) : Int64 := n.toInt64

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean toInt64

#assert_axioms toInt64.certified.refines toInt64.certified.total

/-- The claim of `toInt64`: its Clight function refines its body under the contracts. -/
theorem toInt64_contractCallRefines :
    CertiLean.EndToEnd.ContractCallRefines toInt64.certified.program toInt64.certified.function
      toInt64.certified.declaration toInt64.certified.code :=
  toInt64.certified.refines

/-- `n` as an `ISize`, a 64-bit `ptrdiff_t` on LP64. -/
def toISize (n : Nat) : ISize := n.toISize

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean toISize
#assert_axioms toISize.certified.refines toISize.certified.total

/-- The claim of `toISize`: its Clight function refines its body under the contracts. -/
theorem toISize_contractCallRefines :
    CertiLean.EndToEnd.ContractCallRefines toISize.certified.program toISize.certified.function
      toISize.certified.declaration toISize.certified.code :=
  toISize.certified.refines

/-- An unsigned and a signed `ofNat` conversion of one kind in one body. -/
def byteBoth (n m : Nat) : Int8 := if n.toUInt8 == 0 then m.toInt8 else n.toInt8

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean byteBoth

/-- The claim of `byteBoth`: its Clight function refines its body under the contracts. -/
theorem byteBoth_contractCallRefines :
    CertiLean.EndToEnd.ContractCallRefines byteBoth.certified.program byteBoth.certified.function
      byteBoth.certified.declaration byteBoth.certified.code :=
  byteBoth.certified.refines

/-- `i` as an `Int8`, through the `(int8_t)` cast of `lean_scalar_to_int64(a)` in
`lean_int8_of_int` and the `(uint8_t)` cast of its result. -/
def fromInt8 (i : Int) : Int8 := i.toInt8

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean fromInt8

#assert_axioms fromInt8.certified.refines fromInt8.certified.total

/-- The claim of `fromInt8`: its Clight function refines its body under the contracts. -/
theorem fromInt8_contractCallRefines :
    CertiLean.EndToEnd.ContractCallRefines fromInt8.certified.program fromInt8.certified.function
      fromInt8.certified.declaration fromInt8.certified.code :=
  fromInt8.certified.refines

/-- The program of `fromInt8` is assembled with the LP64 header. -/
example : fromInt8.certified.input.inlineClosure = false := rfl

/-- `i` as an `Int16`. -/
def fromInt16 (i : Int) : Int16 := i.toInt16

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean fromInt16

#assert_axioms fromInt16.certified.refines fromInt16.certified.total

/-- The claim of `fromInt16`: its Clight function refines its body under the contracts. -/
theorem fromInt16_contractCallRefines :
    CertiLean.EndToEnd.ContractCallRefines fromInt16.certified.program fromInt16.certified.function
      fromInt16.certified.declaration fromInt16.certified.code :=
  fromInt16.certified.refines

/-- `i` as an `Int32`. -/
def fromInt32 (i : Int) : Int32 := i.toInt32

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean fromInt32

#assert_axioms fromInt32.certified.refines fromInt32.certified.total

/-- The claim of `fromInt32`: its Clight function refines its body under the contracts. -/
theorem fromInt32_contractCallRefines :
    CertiLean.EndToEnd.ContractCallRefines fromInt32.certified.program fromInt32.certified.function
      fromInt32.certified.declaration fromInt32.certified.code :=
  fromInt32.certified.refines

/-- `i` as an `Int64`, through `lean_int64_of_int`, which does not cast the `int64_t` of
`lean_scalar_to_int64`. -/
def fromInt64 (i : Int) : Int64 := i.toInt64

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean fromInt64

#assert_axioms fromInt64.certified.refines fromInt64.certified.total

/-- The claim of `fromInt64`: its Clight function refines its body under the contracts. -/
theorem fromInt64_contractCallRefines :
    CertiLean.EndToEnd.ContractCallRefines fromInt64.certified.program fromInt64.certified.function
      fromInt64.certified.declaration fromInt64.certified.code :=
  fromInt64.certified.refines

/-- `i` as an `ISize`, a 64-bit `ptrdiff_t` on LP64. -/
def fromISize (i : Int) : ISize := i.toISize

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean fromISize
#assert_axioms fromISize.certified.refines fromISize.certified.total

/-- The claim of `fromISize`: its Clight function refines its body under the contracts. -/
theorem fromISize_contractCallRefines :
    CertiLean.EndToEnd.ContractCallRefines fromISize.certified.program fromISize.certified.function
      fromISize.certified.declaration fromISize.certified.code :=
  fromISize.certified.refines

/-- An `Int` comparison and two `ofInt` conversions in one body. -/
def minInt8 (i j : Int) : Int8 := if i < j then i.toInt8 else j.toInt8

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean minInt8

/-- The claim of `minInt8`: its Clight function refines its body under the contracts. -/
theorem minInt8_contractCallRefines :
    CertiLean.EndToEnd.ContractCallRefines minInt8.certified.program minInt8.certified.function
      minInt8.certified.declaration minInt8.certified.code :=
  minInt8.certified.refines

/-- An unsigned and a signed `ofNat` conversion and an `ofInt` conversion of one kind in one
body. -/
def byteOfBoth (n : Nat) (i : Int) : Int8 := if n.toUInt8 == 0 then i.toInt8 else n.toInt8

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean byteOfBoth

/-- The claim of `byteOfBoth`: its Clight function refines its body under the contracts. -/
theorem byteOfBoth_contractCallRefines :
    CertiLean.EndToEnd.ContractCallRefines byteOfBoth.certified.program
      byteOfBoth.certified.function byteOfBoth.certified.declaration byteOfBoth.certified.code :=
  byteOfBoth.certified.refines

/-- The domain premise of `Prim.uintOfNat` is satisfiable: `UInt8.ofNat` on the tagged `300`
steps to the word `300 % 2 ^ 8 = 44`. -/
example {s : Runtime.State} : Prim ``UInt8.ofNat [.tagged 300] s s (.scalar (.uint8 44)) :=
  .uintOfNat (kind := .uint8) (signed := false) rfl (by decide)

/-- The signed conversion has the same domain: `Int8.ofNat` on the tagged `200` steps to the word
`200`, the bits of the `Int8` `-56`. -/
example {s : Runtime.State} : Prim ``Int8.ofNat [.tagged 200] s s (.scalar (.uint8 200)) :=
  .uintOfNat (kind := .uint8) (signed := true) rfl (by decide)

/-- `USize.ofNat` on the largest `Nat` below the small-`Nat` bound, `2 ^ 63 - 1`, steps to that
word. -/
example {s : Runtime.State} :
    Prim ``USize.ofNat [.tagged 9223372036854775807] s s
      (.scalar (.usize 9223372036854775807)) :=
  .uintOfNat (kind := .usize) (signed := false) rfl (by decide)

/-- The readback answers `UInt16.ofNat 65537` with the word `1`, at every state. -/
example (s : rt.State) : prim? ``UInt16.ofNat [.tagged 65537] s = some (s, .scalar (.uint16 1)) :=
  rfl

/-- The readback answers `Int16.ofNat 40000` with the word `40000`, the bits of the `Int16`
`-25536`, at every state. -/
example (s : rt.State) :
    prim? ``Int16.ofNat [.tagged 40000] s = some (s, .scalar (.uint16 40000)) :=
  rfl

/-- The readback answers no `UInt64.ofNat` call on `2 ^ 63`, which is not below the small-`Nat`
bound: the big branch is not modeled. -/
example (s : rt.State) : prim? ``UInt64.ofNat [.tagged 9223372036854775808] s = none := rfl

/-- Nor an `ISize.ofNat` call on `2 ^ 63`. -/
example (s : rt.State) : prim? ``ISize.ofNat [.tagged 9223372036854775808] s = none := rfl

/-- The domain premise of `Prim.intOfInt` is satisfiable: `Int8.ofInt` on the small `Int` `-56`,
tagged with its payload `2 ^ 32 - 56`, steps to the word `200`, the bits of the `Int8` `-56`. -/
example {s : Runtime.State} :
    Prim ``Int8.ofInt [.tagged (intPayload (-56))] s s (.scalar (.uint8 200)) :=
  .intOfInt (kind := .uint8) rfl (by decide)

/-- The readback answers `ISize.ofInt (-1)`, the payload `2 ^ 32 - 1`, with the word
`2 ^ 64 - 1`, the bits of the `ISize` `-1`, at every state. -/
example (s : rt.State) :
    prim? ``ISize.ofInt [.tagged 4294967295] s = some (s, .scalar (.usize 18446744073709551615)) :=
  rfl

/-- The readback answers no `Int64.ofInt` call on the tag `2 ^ 32`, which is the payload of no
small `Int`: the big branch is not modeled. -/
example (s : rt.State) : prim? ``Int64.ofInt [.tagged 4294967296] s = none := rfl

/-- `UInt32.ofNat` has no primitive step on `2 ^ 63` (`Prim.uintOfNat_inv`). -/
example {s s' : Runtime.State} {r : Runtime.Value} :
    ¬Prim ``UInt32.ofNat [.tagged 9223372036854775808] s s' r := fun h => by
  obtain ⟨n, small, arguments, -, -⟩ :=
    Prim.uintOfNat_inv (kind := .uint32) (signed := false) rfl h
  injection arguments with head
  injection head with same
  subst same
  exact absurd small (by decide)

end CertiLeanTest.Header.OfNat
