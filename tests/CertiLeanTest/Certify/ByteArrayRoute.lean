/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Certify

/-!
# Tests for the route of the reads of a byte array

The C of a function that reads a byte array calls `lean_byte_array_size` (`ByteArray.size`),
`lean_byte_array_fget` (`ByteArray.get`), `lean_string_validate_utf8` (`ByteArray.validateUTF8`),
`lean_sarray_dec_eq` (`ByteArray.decEq`) or `lean_byte_array_dec_lt` (`ByteArray.decidableLT`),
runtime functions. `certilean` certifies `byteAt` (`a.get i h`,
the shape of `ByteArray.Iterator.curr'`, whose proof argument the C call drops), `byteCount`
(`a.size`), `isUtf8` (`a.validateUTF8`), and `sameBytes` and `belowBytes` (the bodies of the
instances `ByteArray.instDecidableEq` and `ByteArray.instDecidableLT`) on the array route at the
reads of a byte array: the generated theorem `f.certified.refines` is `EndToEnd.ByteArrayCallRefines` over the generated
program, function, declaration and body, at the source model with the calls of the table of the
reads (`Source.Model.ByteArrayOp.table`), under the MPZ tie at every ghost of the route and the
byte array tie (`PayloadTie ByteArrayHeld`), by
`Closing.Input.CalleeEntryReady.byteArrayCallRefines`.
They are examples of the route: every body whose holes all read a byte array takes it, in every
program whose definitions at the C names of the reads are none or their external functions
(`ByteArrayCall.Externals`). `copyInto` calls `ByteArray.copySlice`, which has no model: it stays
rejected.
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

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean byteCount

/-- The claim of `byteCount`, on the route of `byteAt`. -/
theorem sizeOf_byteArrayCallRefines :
    CertiLean.EndToEnd.ByteArrayCallRefines byteCount.certified.program byteCount.certified.function
      byteCount.certified.declaration byteCount.certified.code :=
  byteCount.certified.refines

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

/-- A copy of a byte array into another: its compiled body calls `ByteArray.copySlice`, which has
no model. -/
def copyInto (src dst : ByteArray) : ByteArray := src.copySlice 0 dst 0 src.size

/--
error: certilean: G (residual): callee: the array route with the calls of the exported `Nat` runtime functions: the search with node checks under BodyProfile.byteArrayCall leaves 1 hole (witness value (arrayCall (value (hole)))): let _x.6 := ByteArray.copySlice src.1 _uniq.3 dst.2 _uniq.3 _uniq.4 _uniq.5
-/
#guard_msgs (drop warning, all) in
certilean copyInto

end CertiLeanTest.Certify.ByteArrayRoute
