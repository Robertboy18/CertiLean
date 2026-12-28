/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

/-!
# Tests for `certilean` on calls of the rows of the header table

The bodies Lean 4.35 compiles for the functions below call one function of `lean.h` with a row
of `Source.rowTable`: each is a body of the validator route whose call target is that function,
linked to its table body (`f.certified.links`, `Header.HeaderLink`), and each is certified. One per
kind of row: `UInt8.add` (a `UInt8` result), `UInt16.mul` (`UInt16`), `Int32.neg` (a signed row,
whose words are `UInt32`), `UInt64.xor` (`UInt64`), `Int16.land` (a signed bitwise row, with the
temporaries `lhs` and `rhs`, whose words are `UInt16`), `UInt64.toUInt32` (a narrowing),
`UInt32.toUSize` (a `USize` result), `Bool.toUInt64` (a `Bool` argument), `UInt16.decLt` (a
`Bool` result), `Int8.decLe` (a signed comparison, with two temporaries), `USize.xor` (a row of
64-bit targets only, whose source row has no result unless `System.Platform.numBits = 64`) and
`ISize.decLt` (a signed comparison of 64-bit targets only, with the body of `Int64.decLt`).

The conversions: `UInt8.toNat`, `Char.toNat` (a call of `UInt32.toNat`), `UInt16.toFin` (a call
of `UInt16.toBitVec`) and `UInt8.toBitVec` call `lean_uint8_to_nat`, `lean_uint32_to_nat` or
`lean_uint16_to_nat`, whose functions are those of `UIntHeaderClight.toNatDefinitions`, linked
as conversions (`Header.ExternLink`, `Clight1Literal.callsRefine_uintToNat`), and each is
certified; `natOfChar`, total with a `Nat` result, also with its total correctness
(`natOfChar.certified.total`). `natOfSize` calls `USize.toNat`, whose function is the header's
`lean_usize_to_nat` (`Clight1Literal.usizeToNatFunctions`), linked as a conversion
(`Clight1Literal.callsRefine_usizeToNat`, for the small branch only: the source step has the
premise `n.toNat < smallNatBound lean64`), and is certified. `natOrByte` has a conversion and a
`Nat` literal in one body: the literal calls the header's `lean_unsigned_to_nat`
(`Concrete.Runtime.Clight1Literal.literalUnsignedToNat_internalSteps`, no header row and no link),
the conversion is linked as above, and the body is certified with its total correctness
(`natOrByte.certified.total`). `sevenOf` compares a converted byte with `Nat.decEq`, a comparison of
the contract registry: the body is certified on the contract route
(`Closing.Input.CalleeEntryReady.contractCallRefines_linked`, `EndToEnd.ContractCallRefines`),
whose calls of the conversion refine under the memory-reading invariant `MpzTied`
(`Header.callsRefineAt_externLinks`).
`bumpNat` (a call of the module's `bumpByte`) is certified on the module route and `labelNat` (a
string literal) on the ground route; both routes link the conversion by `Header.ExternLink`.
`keepOrNat` and `pickToNat` (an increment of a borrowed parameter beside a conversion, the second
also with the row `lean_uint16_dec_lt`) and `keepOrBump` (the same with a call of `bumpByte`) are
certified on the counted route, whose calls of the conversion are counted runs
(`Header.countedCallsRefine_externLinks`).

`natOfWide` calls `UInt64.toNat`, whose function is the body of `lean_uint64_to_nat` that the
lowered file takes from `UIntHeaderClight.uint64ToNatDefinition` (`ToClight.headerBodies`), linked
as a conversion (`Clight1Literal.callsRefine_uint64ToNat`, for the small branch only, as for
`natOfSize`). The separate total correctness theorems cover the entire input types of both functions.

The sum of two converted bytes, `natSum`, calls `Nat.add`, which has no header row: the contract
route certifies it with the two conversions as header links and the lowered `lean_nat_add` as a
call target (`EndToEnd.NatArithCallRefines`). The negative test: `ownToNat` calls `UInt64.toNat` in a file without the table body of
`lean_uint64_to_nat`, which the file defines as `ownToNat` itself (`@[export lean_uint64_to_nat]`):
the lowered function at the symbol is not the table body, so the call has no link, and the body is
rejected in G with the hole.
-/

namespace CertiLeanTest.Header.RowCalls

/-- The sum of two bytes, as an `Option`: a call of `lean_uint8_add`. -/
def addByte (x y : UInt8) : Option UInt8 := some (x + y)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean addByte

example : addByte.certified.links.map Prod.fst = [``UInt8.add] := rfl

/-- `addByte.certified.refines` is `LineCalleeReady.callRefines_linked` over the links. -/
example :
    CertiLean.EndToEnd.CallRefines addByte.certified.program addByte.certified.function
      addByte.certified.declaration addByte.certified.code :=
  CertiLean.EndToEnd.Closing.Input.LineCalleeReady.callRefines_linked addByte.certified.ready
    addByte.certified.links
    (fun link member => by
      simp only [addByte.certified.links, List.mem_singleton] at member
      subst member
      apply Or.inl
      exact CertiLean.CompCert.V318.Concrete.Runtime.Header.HeaderLink.of_headerFunctions
        CertiLean.EmitC.LP64ClightContext.sourceIdentifier_injective rfl)
    addByte.certified.body_ready

/-- The product of two `UInt16`, as an `Option`: a call of `lean_uint16_mul`. -/
def mulHalf (x y : UInt16) : Option UInt16 := some (x * y)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean mulHalf

example : mulHalf.certified.links.map Prod.fst = [``UInt16.mul] := rfl

/-- The negation of an `Int32`, as an `Option`: a call of `lean_int32_neg`. -/
def negWord (x : Int32) : Option Int32 := some (-x)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean negWord

example : negWord.certified.links.map Prod.fst = [``Int32.neg] := rfl

/-- The exclusive or of two `UInt64`, as an `Option`: a call of `lean_uint64_xor`. -/
def xorWide (x y : UInt64) : Option UInt64 := some (x ^^^ y)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean xorWide

example : xorWide.certified.links.map Prod.fst = [``UInt64.xor] := rfl

/-- The bitwise and of two `Int16`, as an `Option`: a call of `lean_int16_land`. -/
def andSigned (x y : Int16) : Option Int16 := some (x &&& y)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean andSigned

example : andSigned.certified.links.map Prod.fst = [``Int16.land] := rfl

/-- The low 32 bits of a `UInt64`, as an `Option`: a call of `lean_uint64_to_uint32`. -/
def narrowWide (x : UInt64) : Option UInt32 := some x.toUInt32

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean narrowWide

example : narrowWide.certified.links.map Prod.fst = [``UInt64.toUInt32] := rfl

/-- A `UInt32` as a `USize`, as an `Option`: a call of `lean_uint32_to_usize`. -/
def sizeOfWord (x : UInt32) : Option USize := some x.toUSize

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean sizeOfWord

example : sizeOfWord.certified.links.map Prod.fst = [``UInt32.toUSize] := rfl

/-- A `Bool` as a `UInt64`, as an `Option`: a call of `lean_bool_to_uint64`. -/
def wideOfBool (b : Bool) : Option UInt64 := some b.toUInt64

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean wideOfBool

example : wideOfBool.certified.links.map Prod.fst = [``Bool.toUInt64] := rfl

/-- Whether a `UInt16` is below another, as an `Option`: a call of `lean_uint16_dec_lt`. -/
def ltHalf (x y : UInt16) : Option Bool := some (decide (x < y))

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean ltHalf

example : ltHalf.certified.links.map Prod.fst = [``UInt16.decLt] := rfl

/-- Whether an `Int8` is at most another, as an `Option`: a call of `lean_int8_dec_le`, a signed
comparison whose body compares the sign extensions in two temporaries. -/
def leSigned (x y : Int8) : Option Bool := some (decide (x ≤ y))

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean leSigned

example : leSigned.certified.links.map Prod.fst = [``Int8.decLe] := rfl

/-- The exclusive or of two `USize`, as an `Option`: a call of `lean_usize_xor`, a row of 64-bit
targets only (`System.Platform.numBits = 64`). -/
def xorSize (x y : USize) : Option USize := some (x ^^^ y)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean xorSize

example : xorSize.certified.links.map Prod.fst = [``USize.xor] := rfl

/-- Whether one `ISize` is below another, as an `Option`: a call of `lean_isize_dec_lt`, a signed
comparison of 64-bit targets only. -/
def ltSize (x y : ISize) : Option Bool := some (decide (x < y))

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean ltSize

example : ltSize.certified.links.map Prod.fst = [``ISize.decLt] := rfl

/-- A byte as a natural number, as an `Option`: a call of `lean_uint8_to_nat`, linked as a
conversion. -/
def natOfByte (x : UInt8) : Option Nat := some x.toNat

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean natOfByte

example : natOfByte.certified.links.map Prod.fst = [``UInt8.toNat] := rfl

/-- A character as a natural number: a call of `lean_uint32_to_nat`. -/
def natOfChar (c : Char) : Nat := c.toNat

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean natOfChar

example : natOfChar.certified.links.map Prod.fst = [``UInt32.toNat] := rfl

/-- A `USize` as a natural number: a call of `lean_usize_to_nat`, the header's function, linked as
a conversion (`Clight1Literal.callsRefine_usizeToNat`), whose source step is the small branch only
(`n.toNat < smallNatBound lean64`, `Source.Model.Prim.usizeToNat`). -/
def natOfSize (x : USize) : Nat := x.toNat

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean natOfSize

example : natOfSize.certified.links.map Prod.fst = [``USize.toNat] := rfl

/-- The claim of `natOfSize`: its Clight function refines its body over the link of `USize.toNat`
(`Header.ExternLink`, the header's `lean_usize_to_nat`). The source model steps `USize.toNat` only
on a word below `2 ^ 63`, so the claim is silent about the larger words. -/
example :
    CertiLean.EndToEnd.CallRefines natOfSize.certified.program natOfSize.certified.function
      natOfSize.certified.declaration natOfSize.certified.code :=
  natOfSize.certified.refines

/-- The source claim covers every size, including a result stored in an allocated integer. -/
example (x : USize) :
    CertiLean.EmitC.WidenCall.Computes natOfSize.certified.input
      .usize x.toUInt64 (fun n => n) (fun _ _ h => h) (natOfSize x) :=
  natOfSize.certified.total x

/-- The natural number of a `UInt64`: a call of `lean_uint64_to_nat`, whose function is the table
body that the lowered file defines (`UIntHeaderClight.uint64ToNatDefinition`, the form of
`lean_usize_to_nat` whose large branch calls `lean_big_uint64_to_nat`), linked as a conversion for
its small branch (`Clight1Literal.callsRefine_uint64ToNat`). -/
def natOfWide (x : UInt64) : Nat := x.toNat

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean natOfWide

example : natOfWide.certified.links.map Prod.fst = [``UInt64.toNat] := rfl

/-- The claim of `natOfWide`: its Clight function refines its body over the link of `UInt64.toNat`
(`Header.ExternLink`, the body of `lean_uint64_to_nat` of the lowered file). The source model
steps `UInt64.toNat` only on a word below `2 ^ 63`, so the claim is silent about the larger words,
whose branch calls `lean_big_uint64_to_nat`. -/
example :
    CertiLean.EndToEnd.CallRefines natOfWide.certified.program natOfWide.certified.function
      natOfWide.certified.declaration natOfWide.certified.code :=
  natOfWide.certified.refines

/-- Linking the allocator gives the exact natural result on both sides of the tagged limit. -/
example (x : UInt64) :
    CertiLean.EmitC.WidenCall.Computes (CertiLean.EmitC.WidenCall.withAllocator natOfWide.certified.input rfl)
      .uint64 x (fun n => n) (fun _ _ h => h) (natOfWide x) :=
  natOfWide.certified.total x

/-- A byte as a natural number on `true`, `300` on `false`: a `cases` block on a `Bool`, a call of
`lean_uint8_to_nat`, linked as a conversion, and the literal `300`, a call of the header's
`lean_unsigned_to_nat`. -/
def natOrByte (b : Bool) (x : UInt8) : Nat := if b then x.toNat else 300

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean natOrByte

example : natOrByte.certified.links.map Prod.fst = [``UInt8.toNat] := rfl

open CertiLean CertiLean.Source.Claim CertiLean.EndToEnd in
/-- Lean source → C correctness for `natOrByte`: at every runtime interface, every execution of a call of its
Clight function on a `Bool` and a byte ends, and every outcome is the tagged word of the value of
`natOrByte`. -/
example (runtime : CompCert.V318.Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem natOrByte.certified.program runtime natOrByte.certified.function)
      (clightCallInputs natOrByte.certified.program runtime fun a : Bool × UInt8 =>
        List.map scalarValue [.uint8 a.1.toUInt8, .uint8 a.2])
      (clightValueOutputs natOrByte.certified.program runtime
        (MemRep.nat.holds CompCert.V318.Concrete.Memory.empty)
        (MemRep.nat.functional CompCert.V318.Concrete.Memory.empty))
      (fun a => natOrByte a.1 a.2) :=
  natOrByte.certified.total runtime

/-- Whether a byte is `7`, as a natural number: a call of `lean_uint8_to_nat`, linked as a
conversion, and of `Nat.decEq` on the converted byte and the literal `7`. -/
def sevenOf (x : UInt8) : Nat := if x.toNat == 7 then 7 else 8

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean sevenOf

example : sevenOf.certified.links.map Prod.fst = [``UInt8.toNat] := rfl

/-- The claim of `sevenOf`: its Clight function refines its body under the contracts (compiler IR → C refinement
under the contract scope). -/
example :
    CertiLean.EndToEnd.ContractCallRefines sevenOf.certified.program sevenOf.certified.function
      sevenOf.certified.declaration sevenOf.certified.code :=
  sevenOf.certified.refines

/-- The successor of a byte, wrapping: a definition of the module that `bumpNat` calls. -/
@[noinline] def bumpByte (x : UInt8) : UInt8 := x + 1

/-- The successor of a byte as a natural number: a call of the module's `bumpByte` and of
`lean_uint8_to_nat`, linked as a conversion. The body is certified on the module route, whose header
calls refine through `Header.callsRefine_externLinks`. -/
def bumpNat (x : UInt8) : Nat := (bumpByte x).toNat

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean bumpNat

/-- The claim of `bumpNat`: its Clight function refines its body over the module's declarations
`bumpNat` and `bumpByte`. -/
example :
    CertiLean.EndToEnd.ModuleCallRefines bumpNat.certified.program
      (List.map CertiLean.EndToEnd.Closing.Input.declaration
        [bumpNat.certified.input,
          bumpNat.certified.callee.CertiLeanTest.Header.RowCalls.bumpByte.input])
      bumpNat.certified.function bumpNat.certified.declaration bumpNat.certified.code :=
  bumpNat.certified.refines

/-- A string literal beside a converted byte: a static string and a call of `lean_uint8_to_nat`,
linked as a conversion. The body is certified on the ground route, whose header calls refine through
`Header.callsRefine_externLinks`. -/
def labelNat (x : UInt8) : String × Nat := ("abc", x.toNat)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean labelNat

/-- The claim of `labelNat`, at every address of its statics. -/
example (address : Lean.Name → CertiLean.CompCert.V318.Concrete.Runtime.SourceAddress) :
    CertiLean.EndToEnd.GroundCallRefines labelNat.certified.program
      { pointers := labelNat.certified.statics, address := address } labelNat.certified.function
      labelNat.certified.declaration labelNat.certified.code :=
  labelNat.certified.refines address

/-- `a` on `true`, else a byte as a natural number, for a borrowed `a`: an increment of `a` and a
call of `lean_uint8_to_nat`, linked as a conversion. The body is certified on the counted route,
whose calls of the conversion are counted runs (`Header.countedCallsRefine_externLinks`). -/
def keepOrNat (a : @& Nat) (b : Bool) (x : UInt8) : Nat := if b then a else x.toNat

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean keepOrNat

example : keepOrNat.certified.links.map Prod.fst = [``UInt8.toNat] := rfl

/-- The claim of `keepOrNat`: `EntryCountedRefines` at headroom 0 (compiler IR → C refinement, with
`CountsReady 0` at the entry). -/
example :
    CertiLean.EndToEnd.EntryCountedRefines keepOrNat.certified.program keepOrNat.certified.function
      keepOrNat.certified.declaration keepOrNat.certified.code 0 :=
  keepOrNat.certified.refines

/-- `a` when `x < y`, else `x` as a natural number, for a borrowed `a`: a call of the row
`lean_uint16_dec_lt`, an increment of `a` and a call of `lean_uint16_to_nat`, linked as a
conversion, on the counted route. -/
def pickToNat (a : @& Nat) (x y : UInt16) : Nat := if x < y then a else x.toNat

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pickToNat

example : pickToNat.certified.links.map Prod.fst = [``UInt16.decLt, ``UInt16.toNat] := rfl

/-- The claim of `pickToNat`: `EntryCountedRefines` at headroom 0. -/
example :
    CertiLean.EndToEnd.EntryCountedRefines pickToNat.certified.program pickToNat.certified.function
      pickToNat.certified.declaration pickToNat.certified.code 0 :=
  pickToNat.certified.refines

/-- `a` on `true`, else the successor of a byte as a natural number, for a borrowed `a`: an
increment of `a`, a call of the module's `bumpByte` and of `lean_uint8_to_nat`, linked as a
conversion, on the counted route over the module (`Closing.moduleEntryCountedRefines_linked`); the
links are those of the module, the row `lean_uint8_add` of `bumpByte` first. -/
def keepOrBump (a : @& Nat) (b : Bool) (x : UInt8) : Nat := if b then a else (bumpByte x).toNat

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean keepOrBump

example : keepOrBump.certified.links.map Prod.fst = [``UInt8.add, ``UInt8.toNat] := rfl

/-- The claim of `keepOrBump`: `ModuleEntryCountedRefines` at headroom 0 over the module of
`keepOrBump` and `bumpByte`. -/
example :
    CertiLean.EndToEnd.ModuleEntryCountedRefines keepOrBump.certified.program
      ([keepOrBump.certified.input,
        keepOrBump.certified.callee.CertiLeanTest.Header.RowCalls.bumpByte.input].map
        CertiLean.EndToEnd.Closing.Input.declaration)
      keepOrBump.certified.function keepOrBump.certified.declaration keepOrBump.certified.code 0 :=
  keepOrBump.certified.refines

/-- A `UInt16` as a `Fin UInt16.size`: a call of `UInt16.toBitVec`, whose extern is
`lean_uint16_to_nat`. -/
def finOfHalf (x : UInt16) : Fin UInt16.size := x.toFin

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean finOfHalf

example : finOfHalf.certified.links.map Prod.fst = [``UInt16.toBitVec] := rfl

/-- A byte as a `BitVec 8`: a call of `UInt8.toBitVec`, whose extern is `lean_uint8_to_nat`. -/
def bitsOfByte (x : UInt8) : BitVec 8 := x.toBitVec

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean bitsOfByte

example : bitsOfByte.certified.links.map Prod.fst = [``UInt8.toBitVec] := rfl

/-- The sum of two bytes as a natural number: two calls of `lean_uint8_to_nat` and a call of
`Nat.add`, which has no header row. -/
def natSum (x y : UInt8) : Nat := x.toNat + y.toNat

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean natSum

/-- The claim of `natSum` is the contract claim with the Nat arithmetic contracts. -/
example : CertiLean.EndToEnd.NatArithCallRefines natSum.certified.program natSum.certified.function
    natSum.certified.declaration natSum.certified.code :=
  natSum.certified.refines

/-- The natural number of a `UInt64`, exported as `lean_uint64_to_nat`: the lowered file of this
body defines `lean_uint64_to_nat` by this function, so it has no table body of that symbol
(`ToClight.headerBodies` adds none for a symbol that the file defines), the lookup of the call of
`UInt64.toNat` finds a function other than the table body, and no conversion node takes the
call (`Calls.conversionNodes`). -/
@[export lean_uint64_to_nat]
def ownToNat (x : UInt64) : Nat := x.toNat

/-- certilean: G (residual): callee: the body validator leaves 1 hole in the body of
CertiLeanTest.Header.RowCalls.ownToNat (witness hole -/
#guard_msgs (whitespace := lax, drop warning, error, substring := true) in
certilean ownToNat

/-- A rejection adds nothing. -/
example : True := by
  run_tac do
    let env ← Lean.getEnv
    for f in [``ownToNat] do
      if env.contains (f ++ `certified.refines) then
        throwError "{f}.certified.refines was added"
  trivial

end CertiLeanTest.Header.RowCalls
