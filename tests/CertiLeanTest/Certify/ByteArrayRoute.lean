/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Certify

/-!
# Byte array reads and writes

The C of a function that reads a byte array calls `lean_byte_array_size` (`ByteArray.size`),
`lean_byte_array_fget` (`ByteArray.get`), `lean_string_validate_utf8` (`ByteArray.validateUTF8`),
`lean_byte_array_hash` (`ByteArray.hash`),
`lean_sarray_dec_eq` (`ByteArray.decEq`) or `lean_byte_array_dec_lt` (`ByteArray.decidableLT`),
runtime functions. `certilean` certifies `byteAt` (`a.get i h`,
the shape of `ByteArray.Iterator.curr'`, whose proof argument the C call drops), `byteCount`
(`a.size`), `isUtf8` (`a.validateUTF8`), `hashBytes` (`a.hash`), and `sameBytes` and `belowBytes` (the bodies of the
instances `ByteArray.instDecidableEq` and `ByteArray.instDecidableLT`) on the array route at the
reads of a byte array: the generated theorem `f.certified.refines` is `EndToEnd.ByteArrayCallRefines` over the generated
program, function, declaration and body, at the source model with the calls of the table of the
reads (`Source.Model.ByteArrayOp.table`), under the MPZ tie at every ghost of the route and the
byte array tie (`PayloadTie ByteArrayHeld`), by
`Closing.Input.CalleeEntryReady.byteArrayCallRefines`.
They are examples of the route: every body whose holes all read a byte array takes it, in every
program whose definitions at the C names of the reads are none or their external functions
(`ByteArrayCall.Externals`). The write route also checks `copyInto` with its size read. The
subsequent `set!` in `afterWrite` stays unsupported.
-/

namespace CertiLeanTest.Certify.ByteArrayRoute

/-- The byte at a position of a byte array below its size: its compiled body is the call of
`ByteArray.get` with the erased proof. -/
def byteAt (a : @& ByteArray) (i : Nat) (h : i < a.size) : UInt8 := a.get i h

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean byteAt

/-- The claim of `byteAt`: at the source model with the reads of a byte array, under the MPZ tie
at every ghost of the route and the byte array tie, in the generated program, whose definitions
at `lean_byte_array_size`, `lean_byte_array_fget` and `lean_string_validate_utf8` are none or
their external functions (`ByteArrayCall.Externals`). -/
theorem byteAt_byteArrayCallRefines :
    CertiLean.EndToEnd.ByteArrayCallRefines byteAt.certified.program byteAt.certified.function
      byteAt.certified.declaration byteAt.certified.code :=
  byteAt.certified.refines

/-- The size of a byte array: its compiled body is the call of `ByteArray.size`. -/
def byteCount (a : @& ByteArray) : Nat := a.size

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean byteCount

/-- The claim of `byteCount`, on the route of `byteAt`. -/
theorem sizeOf_byteArrayCallRefines :
    CertiLean.EndToEnd.ByteArrayCallRefines byteCount.certified.program byteCount.certified.function
      byteCount.certified.declaration byteCount.certified.code :=
  byteCount.certified.refines

open CertiLean.EmitC in
/-- The total claim relates the represented byte array to the Lean count. -/
example (xs : ByteArray) :
    ObjectMeasure.Returned.Computes byteCount.certified.input ⟨1, [0], rfl, by decide, rfl⟩
      ((ObjectMeasure.Returned.inspect byteCount.certified.function 0 []).get (by decide +kernel))
      .bytes xs id Function.injective_id (byteCount xs) :=
  byteCount.certified.total xs

/-- Whether a byte array is valid UTF-8: its compiled body is the call of
`ByteArray.validateUTF8`, whose `Bool` result is a `uint8_t` in C. -/
def isUtf8 (a : @& ByteArray) : Bool := a.validateUTF8

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean isUtf8

/-- The claim of `isUtf8`, on the route of `byteAt`. -/
theorem isUtf8_byteArrayCallRefines :
    CertiLean.EndToEnd.ByteArrayCallRefines isUtf8.certified.program isUtf8.certified.function
      isUtf8.certified.declaration isUtf8.certified.code :=
  isUtf8.certified.refines

/-- The borrowed argument and the unboxed `uint64_t` result must pass the whole route. -/
def hashBytes (a : @& ByteArray) : UInt64 := a.hash

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean hashBytes

/-- The certificate uses the byte-array runtime contract for every argument. -/
example : CertiLean.EndToEnd.ByteArrayCallRefines hashBytes.certified.program
    hashBytes.certified.function hashBytes.certified.declaration hashBytes.certified.code :=
  hashBytes.certified.refines

/-- No indexed call has the one-argument signature of `lean_byte_array_hash`. -/
example (bytes : List UInt8) (i : Nat) (is : List Nat) :
    CertiLean.CompCert.V318.Concrete.Runtime.Contract.byteArrayHashRead bytes (i :: is) = none := rfl

/-- Whether two byte arrays are equal: its compiled body is the call of `ByteArray.decEq`, whose
`Decidable` result is a `uint8_t` in C. -/
def sameBytes (a b : @& ByteArray) : Decidable (a = b) := ByteArray.decEq a b

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean sameBytes

/-- The claim of `sameBytes`, on the route of `byteAt`. -/
theorem sameBytes_byteArrayCallRefines :
    CertiLean.EndToEnd.ByteArrayCallRefines sameBytes.certified.program
      sameBytes.certified.function sameBytes.certified.declaration sameBytes.certified.code :=
  sameBytes.certified.refines

/-- Whether a byte array is below another in the order of `ByteArray`: its compiled body is the
call of `ByteArray.decidableLT`. -/
def belowBytes (a b : @& ByteArray) : Decidable (a < b) := ByteArray.decidableLT a b

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean belowBytes

/-- The claim of `belowBytes`, on the route of `byteAt`. -/
theorem belowBytes_byteArrayCallRefines :
    CertiLean.EndToEnd.ByteArrayCallRefines belowBytes.certified.program
      belowBytes.certified.function belowBytes.certified.declaration belowBytes.certified.code :=
  belowBytes.certified.refines

/-- A push with a dynamic destination and byte. -/
def appendByte (dst : ByteArray) (b : UInt8) : ByteArray := dst.push b

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean appendByte

/-- Check that the published theorem uses the byte write table. -/
example :
    CertiLean.EndToEnd.ByteWriteRefines appendByte.certified.program appendByte.certified.function
      appendByte.certified.declaration appendByte.certified.code :=
  appendByte.certified.refines

/-- The slice uses all six parameters, including both offsets and the capacity policy. -/
def copyVars (src : @& ByteArray) (i : Nat) (dst : ByteArray) (j n : Nat)
    (policy : Bool) : ByteArray :=
  src.copySlice i dst j n policy

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean copyVars

/-- The copy has the same write invariant as the push. -/
example :
    CertiLean.EndToEnd.ByteWriteRefines copyVars.certified.program copyVars.certified.function
      copyVars.certified.declaration copyVars.certified.code :=
  copyVars.certified.refines

/-- A read of the source size followed by a slice copy. -/
def copyInto (src dst : ByteArray) : ByteArray := src.copySlice 0 dst 0 src.size

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean copyInto

/-- The copy uses the actual destination and the source length read by the body. -/
example : CertiLean.EndToEnd.ByteWriteRefines copyInto.certified.program
    copyInto.certified.function copyInto.certified.declaration copyInto.certified.code :=
  copyInto.certified.refines

/-- Accepting a slice must still leave a hole for an unsupported write after it. -/
def afterWrite (src : @& ByteArray) (dst : ByteArray) (i : Nat) (x : UInt8) : ByteArray :=
  (src.copySlice 0 dst 0 src.size).set! i x

/--
error: certilean: G (residual): callee: the array route with byte array writes: the
search with node checks under BodyProfile.byteWrite leaves 1 hole (witness value (arrayCall
(value (arrayCall (hole))))): let _x.9 := ByteArray.set! _uniq.8 i.3 x.4
-/
#guard_msgs (drop warning, all) in
certilean afterWrite

/-- Compare any two borrowed slices, including slices of a common backing array. -/
def sameSlice (a b : @& ByteSlice) : Bool := ByteSlice.beq a b

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean sameSlice

/-- A slice comparison uses the byte read table and its unchanged memory invariant. -/
example : CertiLean.EndToEnd.ByteArrayCallRefines sameSlice.certified.program
    sameSlice.certified.function sameSlice.certified.declaration sameSlice.certified.code :=
  sameSlice.certified.refines

open CertiLean.Source.Model CertiLean.CompCert.V318.Concrete.Runtime.Contract
  CertiLean.Tactic.Certify.ByteArrayCall in
#assert_axioms SliceRead.At.allocate SliceRead.At.unique SliceRead.bytes SliceRead.Step.beq
  SliceRead.Step.unique Slice.Holds.read_eq Slice.compare_eq Slice.model_spec sliceHolds sliceCompare

#assert_axioms CertiLean.Source.Model.ByteArrayOp.ScanStep.allocate

end CertiLeanTest.Certify.ByteArrayRoute
