/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Codegen.Certify

/-!
# Tests for the contract route of the `ofNat` and `ofInt` conversions

The C of a function that converts a `Nat` to a word with `UInt8.ofNat`, `UInt16.ofNat`,
`UInt32.ofNat`, `UInt64.ofNat` or `USize.ofNat` (`Nat.toUInt8`, …, `Nat.toUSize`) calls the inline
`lean_uint8_of_nat`, …, `lean_usize_of_nat` of `lean.h` (lean.h:2154, 2192, 2229, 2267, 2313),
whose scalar branch calls `lean_is_scalar` and `lean_unbox` and whose big branch calls the runtime
function `lean_uintN_of_big_nat`. The signed conversions `Int8.ofNat`, …, `ISize.ofNat`
(`Nat.toInt8`, …, `Nat.toISize`) call `lean_int8_of_nat`, …, `lean_isize_of_nat` (lean.h:2382,
2523, 2663, 2803, 2945), whose scalar branch stores the signed cast of `lean_unbox(a)` in a local
`res` and returns it cast back to the unsigned word, and whose big branch calls
`lean_intN_of_big_int`. The lowering defines their bodies (`ToClight.ofNatBodies`,
`ToClight.intOfNatBodies`), and `certify_codegen` certifies such functions on the contract route
(the fragment `contract`): for `toByte` (`n.toUInt8`), `toHalf`, `toWord`, `toWide`, `toSize`,
`toInt8` (`n.toInt8`), `toInt16`, `toInt32`, `toInt64` and `toISize` the generated theorem
`f.codegen.refines` is `EndToEnd.ContractCallRefines` over the generated program, function,
declaration and body: claim level 1 under the contract scope, for the runtime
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
`lean_int8_of_int`, …, `lean_isize_of_int` (lean.h:2370, 2511, 2651, 2791, 2933), whose scalar
branch stores the signed cast of `lean_scalar_to_int64(a)` (lean.h:1863, the sign-extended
payload) in `res`, and whose big branch calls `lean_intN_of_big_int`. The lowering defines their
bodies and that of `lean_scalar_to_int64` (`ToClight.ofIntBodies`,
`ToClight.scalarToInt64Bodies`), and `certify_codegen` certifies `fromInt8` (`i.toInt8`),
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

open LeanCodegen LeanCodegen.Source LeanCodegen.Source.Model

namespace LeanCodegenTest.Header.OfNat

/-- `n` as a `UInt8`, `n` modulo `2 ^ 8`. -/
def toByte (n : Nat) : UInt8 := n.toUInt8

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen toByte

/-- The claim of `toByte`: its Clight function refines its body under the contracts. -/
theorem toByte_contractCallRefines :
    LeanCodegen.EndToEnd.ContractCallRefines toByte.codegen.program toByte.codegen.function
      toByte.codegen.declaration toByte.codegen.code :=
  toByte.codegen.refines

/-- The program of `toByte` is assembled with the LP64 header. -/
example : toByte.codegen.input.inlineClosure = false := rfl

/-- `n` as a `UInt16`, through the `(int16_t)` cast of `lean_uint16_of_nat`. -/
def toHalf (n : Nat) : UInt16 := n.toUInt16

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen toHalf

/-- The claim of `toHalf`: its Clight function refines its body under the contracts. -/
theorem toHalf_contractCallRefines :
    LeanCodegen.EndToEnd.ContractCallRefines toHalf.codegen.program toHalf.codegen.function
      toHalf.codegen.declaration toHalf.codegen.code :=
  toHalf.codegen.refines

/-- `n` as a `UInt32`. -/
def toWord (n : Nat) : UInt32 := n.toUInt32

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen toWord

/-- The claim of `toWord`: its Clight function refines its body under the contracts. -/
theorem toWord_contractCallRefines :
    LeanCodegen.EndToEnd.ContractCallRefines toWord.codegen.program toWord.codegen.function
      toWord.codegen.declaration toWord.codegen.code :=
  toWord.codegen.refines

/-- `n` as a `UInt64`. -/
def toWide (n : Nat) : UInt64 := n.toUInt64

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen toWide

/-- The claim of `toWide`: its Clight function refines its body under the contracts. -/
theorem toWide_contractCallRefines :
    LeanCodegen.EndToEnd.ContractCallRefines toWide.codegen.program toWide.codegen.function
      toWide.codegen.declaration toWide.codegen.code :=
  toWide.codegen.refines

/-- `n` as a `USize`, a 64-bit `size_t` on LP64, through `lean_usize_of_nat`, which does not
cast. -/
def toSize (n : Nat) : USize := n.toUSize

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen toSize

/-- The claim of `toSize`: its Clight function refines its body under the contracts. -/
theorem toSize_contractCallRefines :
    LeanCodegen.EndToEnd.ContractCallRefines toSize.codegen.program toSize.codegen.function
      toSize.codegen.declaration toSize.codegen.code :=
  toSize.codegen.refines

/-- A `Nat` comparison and an `ofNat` conversion in one body. -/
def sameByte (n m : Nat) : UInt8 := if n == m then n.toUInt8 else 0

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen sameByte

/-- The claim of `sameByte`: its Clight function refines its body under the contracts. -/
theorem sameByte_contractCallRefines :
    LeanCodegen.EndToEnd.ContractCallRefines sameByte.codegen.program sameByte.codegen.function
      sameByte.codegen.declaration sameByte.codegen.code :=
  sameByte.codegen.refines

/-- `n` as an `Int8`, through the `(int8_t)` cast of `lean_int8_of_nat` and the `(uint8_t)` cast
of its result. -/
def toInt8 (n : Nat) : Int8 := n.toInt8

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen toInt8

/-- The claim of `toInt8`: its Clight function refines its body under the contracts. -/
theorem toInt8_contractCallRefines :
    LeanCodegen.EndToEnd.ContractCallRefines toInt8.codegen.program toInt8.codegen.function
      toInt8.codegen.declaration toInt8.codegen.code :=
  toInt8.codegen.refines

/-- `n` as an `Int16`. -/
def toInt16 (n : Nat) : Int16 := n.toInt16

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen toInt16

/-- The claim of `toInt16`: its Clight function refines its body under the contracts. -/
theorem toInt16_contractCallRefines :
    LeanCodegen.EndToEnd.ContractCallRefines toInt16.codegen.program toInt16.codegen.function
      toInt16.codegen.declaration toInt16.codegen.code :=
  toInt16.codegen.refines

/-- `n` as an `Int32`. -/
def toInt32 (n : Nat) : Int32 := n.toInt32

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen toInt32

/-- The claim of `toInt32`: its Clight function refines its body under the contracts. -/
theorem toInt32_contractCallRefines :
    LeanCodegen.EndToEnd.ContractCallRefines toInt32.codegen.program toInt32.codegen.function
      toInt32.codegen.declaration toInt32.codegen.code :=
  toInt32.codegen.refines

/-- `n` as an `Int64`. -/
def toInt64 (n : Nat) : Int64 := n.toInt64

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen toInt64

/-- The claim of `toInt64`: its Clight function refines its body under the contracts. -/
theorem toInt64_contractCallRefines :
    LeanCodegen.EndToEnd.ContractCallRefines toInt64.codegen.program toInt64.codegen.function
      toInt64.codegen.declaration toInt64.codegen.code :=
  toInt64.codegen.refines

/-- `n` as an `ISize`, a 64-bit `ptrdiff_t` on LP64. -/
def toISize (n : Nat) : ISize := n.toISize

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen toISize

/-- The claim of `toISize`: its Clight function refines its body under the contracts. -/
theorem toISize_contractCallRefines :
    LeanCodegen.EndToEnd.ContractCallRefines toISize.codegen.program toISize.codegen.function
      toISize.codegen.declaration toISize.codegen.code :=
  toISize.codegen.refines

/-- An unsigned and a signed `ofNat` conversion of one kind in one body. -/
def byteBoth (n m : Nat) : Int8 := if n.toUInt8 == 0 then m.toInt8 else n.toInt8

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen byteBoth

/-- The claim of `byteBoth`: its Clight function refines its body under the contracts. -/
theorem byteBoth_contractCallRefines :
    LeanCodegen.EndToEnd.ContractCallRefines byteBoth.codegen.program byteBoth.codegen.function
      byteBoth.codegen.declaration byteBoth.codegen.code :=
  byteBoth.codegen.refines

/-- `i` as an `Int8`, through the `(int8_t)` cast of `lean_scalar_to_int64(a)` in
`lean_int8_of_int` and the `(uint8_t)` cast of its result. -/
def fromInt8 (i : Int) : Int8 := i.toInt8

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen fromInt8

/-- The claim of `fromInt8`: its Clight function refines its body under the contracts. -/
theorem fromInt8_contractCallRefines :
    LeanCodegen.EndToEnd.ContractCallRefines fromInt8.codegen.program fromInt8.codegen.function
      fromInt8.codegen.declaration fromInt8.codegen.code :=
  fromInt8.codegen.refines

/-- The program of `fromInt8` is assembled with the LP64 header. -/
example : fromInt8.codegen.input.inlineClosure = false := rfl

/-- `i` as an `Int16`. -/
def fromInt16 (i : Int) : Int16 := i.toInt16

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen fromInt16

/-- The claim of `fromInt16`: its Clight function refines its body under the contracts. -/
theorem fromInt16_contractCallRefines :
    LeanCodegen.EndToEnd.ContractCallRefines fromInt16.codegen.program fromInt16.codegen.function
      fromInt16.codegen.declaration fromInt16.codegen.code :=
  fromInt16.codegen.refines

/-- `i` as an `Int32`. -/
def fromInt32 (i : Int) : Int32 := i.toInt32

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen fromInt32

/-- The claim of `fromInt32`: its Clight function refines its body under the contracts. -/
theorem fromInt32_contractCallRefines :
    LeanCodegen.EndToEnd.ContractCallRefines fromInt32.codegen.program fromInt32.codegen.function
      fromInt32.codegen.declaration fromInt32.codegen.code :=
  fromInt32.codegen.refines

/-- `i` as an `Int64`, through `lean_int64_of_int`, which does not cast the `int64_t` of
`lean_scalar_to_int64`. -/
def fromInt64 (i : Int) : Int64 := i.toInt64

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen fromInt64

/-- The claim of `fromInt64`: its Clight function refines its body under the contracts. -/
theorem fromInt64_contractCallRefines :
    LeanCodegen.EndToEnd.ContractCallRefines fromInt64.codegen.program fromInt64.codegen.function
      fromInt64.codegen.declaration fromInt64.codegen.code :=
  fromInt64.codegen.refines

/-- `i` as an `ISize`, a 64-bit `ptrdiff_t` on LP64. -/
def fromISize (i : Int) : ISize := i.toISize

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen fromISize

/-- The claim of `fromISize`: its Clight function refines its body under the contracts. -/
theorem fromISize_contractCallRefines :
    LeanCodegen.EndToEnd.ContractCallRefines fromISize.codegen.program fromISize.codegen.function
      fromISize.codegen.declaration fromISize.codegen.code :=
  fromISize.codegen.refines

/-- An `Int` comparison and two `ofInt` conversions in one body. -/
def minInt8 (i j : Int) : Int8 := if i < j then i.toInt8 else j.toInt8

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen minInt8

/-- The claim of `minInt8`: its Clight function refines its body under the contracts. -/
theorem minInt8_contractCallRefines :
    LeanCodegen.EndToEnd.ContractCallRefines minInt8.codegen.program minInt8.codegen.function
      minInt8.codegen.declaration minInt8.codegen.code :=
  minInt8.codegen.refines

/-- An unsigned and a signed `ofNat` conversion and an `ofInt` conversion of one kind in one
body. -/
def byteOfBoth (n : Nat) (i : Int) : Int8 := if n.toUInt8 == 0 then i.toInt8 else n.toInt8

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen byteOfBoth

/-- The claim of `byteOfBoth`: its Clight function refines its body under the contracts. -/
theorem byteOfBoth_contractCallRefines :
    LeanCodegen.EndToEnd.ContractCallRefines byteOfBoth.codegen.program
      byteOfBoth.codegen.function byteOfBoth.codegen.declaration byteOfBoth.codegen.code :=
  byteOfBoth.codegen.refines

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

end LeanCodegenTest.Header.OfNat
