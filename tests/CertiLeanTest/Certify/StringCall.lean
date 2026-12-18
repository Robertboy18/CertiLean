/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanCertify.Claim
import CertiLeanTest.Certify.Calls

/-!
# Calls of string externs

`String.utf8ByteSize`, `String.decEq`, `String.Pos.Raw.get`, `String.extract`,
`String.Pos.Raw.extract`, `String.Pos.Raw.next`, `String.Pos.Raw.prev`, `String.getUTF8Byte`,
`String.decodeChar`, `String.Pos.next`, `String.Pos.Raw.atEnd`, `String.length`,
`String.Pos.Raw.next'` and `String.Pos.Raw.get'` are operations of the table of the array route
(`Source.Model.ArrayOp.utf8ByteSize`, `Source.Model.ArrayOp.decEq`,
`Source.Model.ArrayOp.utf8Get`, `Source.Model.ArrayOp.extract`,
`Source.Model.ArrayOp.rawExtract`, `Source.Model.ArrayOp.utf8Next`,
`Source.Model.ArrayOp.utf8Prev`, `Source.Model.ArrayOp.utf8Byte`,
`Source.Model.ArrayOp.decodeChar`, `Source.Model.ArrayOp.posNext`,
`Source.Model.ArrayOp.atEnd`, `Source.Model.ArrayOp.length`,
`Source.Model.ArrayOp.rawNextFast`, `Source.Model.ArrayOp.rawGetFast`), so `certilean`
certifies `byteSize`, `sameText`, `charAt`, `slice`, `sub`, `nextPos`, `prevPos`, `byteAt`,
`decodedAt`, `posChar`, `posNext`, `atEndOf`, `textLength`, `nextFast` and `charFast` on that route,
at a runtime that includes the contracts of `lean_string_utf8_byte_size`,
`lean_string_dec_eq`, `lean_string_utf8_get`, `lean_string_utf8_extract_fast`,
`lean_string_utf8_extract`, `lean_string_utf8_next`, `lean_string_utf8_prev`,
`lean_string_get_byte_fast`, `lean_string_utf8_get_fast`, `lean_string_utf8_next_fast`,
`lean_string_utf8_at_end` and `lean_string_length` (`Runtime.Contract.StringByteSize`,
`Runtime.Contract.StringDecEq`, `Runtime.Contract.StringGet`, `Runtime.Contract.StringExtract`,
`Runtime.Contract.StringPosition`, `Runtime.Contract.StringByte`). `posChar` is
`String.Pos.get`, whose body is one call of `String.decodeChar`. The source model has no rule
for `String.append`, which has no contract, so a body that calls it keeps a hole at the call and
`certilean` stops before the kernel evaluation. `byteAfter` reads the byte after a
position: its body calls its copy `byteAfter._redArg`, another member of the module, which adds
one to the position (`Nat.add`) and calls `String.getUTF8Byte`, an operation of the `Array`
table: the contract module route at the reads of the table certifies it, with the Nat arithmetic
and the read tie (`EndToEnd.CountedContractArrayModuleCallRefines`). `sliceChar`
(`String.Slice.Pos.get`), whose copy adds the start of the slice to the position (`Nat.add`)
before it calls `String.decodeChar`, takes a structure argument: the contract module route at the
reads at the inline-closure header certifies it
(`EndToEnd.HeaderCountedContractArrayModuleCallRefines`). `emptyText` compares the UTF-8 size of a
string with zero (`Nat.decEq`) and `fewer` the size of an array with a bound (`Nat.decLt`): the
array route stops at their comparisons, and their programs define the C function of no operation of
the table other than the reads (`ArrayCall.keptOp`), so `certilean` certifies them on the
contract route at the reads of the table (`EndToEnd.ArrayContractCallRefines`); certify adds that
claim from the memories reached from the initial memory (`ArrayContractCallRefines.reachedRuns`),
which the report states with no premise (`CertiLeanCertify.claimForm?`). The same route takes the `Nat`
arithmetic of `Contract.NatArith.family` beside the reads: `bytesLeft` subtracts an index from
the UTF-8 size of a string (`Nat.sub`) and `sizeAfter` adds the size to a position (`Nat.add`);
`sizeMod` takes the size modulo a bound: `Nat.mod` is not selected on this route (its call on a
big number and zero returns that number with one more reference, a count step), so `sizeMod` is
certified on the contract module route below. `Cursor.left` projects the string and the offset of a
structure and subtracts the offset from the UTF-8 size of the string: it is a body of the
inline-closure header, whose profile takes the projections, and `certilean` certifies it on
the contract route at the reads at that header (`EndToEnd.HeaderArrayContractCallRefines`), over
the data runtime layers of the generated main. `charNext` reads the character after a byte index
(`String.Pos.Raw.get` at `Nat.add`), and its body drops the result of the addition after the read:
`certilean` certifies it on the contract module route with checked drops at the reads of
the table (`EndToEnd.CountedContractArrayModuleCallRefines`), from big arguments under the counts
and the read tie, whose premises the report states (`CertiLeanCertify.claimForm?`). That route
is one theorem for every module of this shape and every base runtime with the adapted
`lean_is_scalar`
(`Closing.Input.CalleeEntryReady.countedContractArrayModuleCallRefinesOver_linked`); `charNext` is
one example of it. Beside it `certilean` adds `charNext.certified.refines_reached`, the run
from every memory reached from the initial memory by emitted closure placements
(`EndToEnd.CountedReachedRuns.of_array`): there the counts and the read tie hold, since such a
source heap holds no array, string or thunk object, so the report states only the big arguments,
and the read tie and the counts only from any other memory; so for every function of this route.
The body of `charNext` drops and passes to a call of the module no parameter
(`EndToEnd.bigArgumentsFree`), so there the big arguments ask nothing and the report states no
premise (`EndToEnd.CountedReachedRuns.of_free`); so for `Cursor.next` and `Cursor.sizeMod`.
`Cursor.next` reads the character after the offset of a cursor, a body of the
inline-closure header with the same drop: the same theorem at the data runtime layers of that
header certifies it (`EndToEnd.HeaderCountedContractArrayModuleCallRefines`). `sizeMod` has no
drop: its count step is the call of `Nat.mod`, and the same theorem with `Nat.mod` selected
certifies it (`EndToEnd.CountedContractArrayModuleCallRefines`): the route takes a module with
count steps with drops or without them. `Cursor.sizeMod` projects the string and the offset of a
cursor and takes the UTF-8 size modulo the offset: a body of the inline-closure header with the
count step of `Nat.mod`, which the contract route at that header does not take; the contract
module route takes it there (`EndToEnd.HeaderCountedContractArrayModuleCallRefines`).
`Cursor.offMod` projects the offset and calls `Nat.mod` without a read of the table, so neither
route takes it and it stays rejected at the projection. `iterChar` is
`String.Legacy.Iterator.curr'`, whose body projects the string and the position of an iterator
and calls `String.Pos.Raw.get'`: a body of the inline-closure header, which the array module route at
that header certifies (`EndToEnd.HeaderArrayModuleCallRefines`). These pins record
the verdict of each call; a route for `String.append` or for the reads in another member of the
module changes its pin.
-/

namespace CertiLeanTest.Certify.StringCall

open CertiLeanTest.Certify.Calls (verdictOf)

/-- The UTF-8 size of a string: one call of `String.utf8ByteSize`. -/
def byteSize (s : String) : Nat := s.utf8ByteSize

/-- The equality of two strings: one call of `String.decEq`. -/
def sameText (a b : String) : Bool := decide (a = b)

/-- The character at a byte position of a string: one call of `String.Pos.Raw.get`. -/
def charAt (s : String) (p : String.Pos.Raw) : Char := String.Pos.Raw.get s p

/-- The bytes of a string between two of its positions: one call of `String.extract`. -/
def slice (s : String) (b e : s.Pos) : String := s.extract b e

/-- The bytes of a string between two raw byte indices: one call of `String.Pos.Raw.extract`. -/
def sub (s : String) (b e : String.Pos.Raw) : String := String.Pos.Raw.extract s b e

/-- The concatenation of two strings: one call of `String.append`. -/
def joined (a b : String) : String := a ++ b

/-- The position after the character at a byte position of a string: one call of
`String.Pos.Raw.next`. -/
def nextPos (s : String) (p : String.Pos.Raw) : String.Pos.Raw := String.Pos.Raw.next s p

/-- The position before the character at a byte position of a string: one call of
`String.Pos.Raw.prev`. -/
def prevPos (s : String) (p : String.Pos.Raw) : String.Pos.Raw := String.Pos.Raw.prev s p

/-- The byte at a position before the end of a string: one call of `String.getUTF8Byte`. -/
def byteAt (s : String) (p : String.Pos.Raw) (h : p < s.rawEndPos) : UInt8 := s.getUTF8Byte p h

/-- The byte after a position of a string: `Nat.add` and one call of `String.getUTF8Byte`. -/
def byteAfter (s : String) (p : String.Pos.Raw)
    (h : (⟨p.byteIdx + 1⟩ : String.Pos.Raw) < s.rawEndPos) : UInt8 :=
  s.getUTF8Byte ⟨p.byteIdx + 1⟩ h

/-- The character decoded at a byte position of a string: one call of `String.decodeChar`. -/
def decodedAt (s : String) (n : Nat) (h : (s.toByteArray.utf8DecodeChar? n).isSome) : Char :=
  s.decodeChar n h

/-- The character at a position of a string that is not its end: `String.Pos.get`, whose body
is one call of `String.decodeChar`. -/
def posChar (s : String) (p : s.Pos) (h : p ≠ s.endPos) : Char := p.get h

/-- The position after the character at a position of a string that is not its end: one call of
`String.Pos.next`. -/
def posNext (s : String) (p : s.Pos) (h : p ≠ s.endPos) : s.Pos := p.next h

/-- Whether a byte position is at or past the end of a string: one call of
`String.Pos.Raw.atEnd`. -/
def atEndOf (s : String) (p : String.Pos.Raw) : Bool := p.atEnd s

/-- The number of characters of a string: one call of `String.length`. -/
def textLength (s : String) : Nat := s.length

/-- The position after the character at a byte position of a string before its end: one call of
`String.Pos.Raw.next'`. -/
def nextFast (s : String) (p : String.Pos.Raw) (h : ¬ p.atEnd s) : String.Pos.Raw :=
  String.Pos.Raw.next' s p h

/-- The character at a byte position of a string before its end: one call of
`String.Pos.Raw.get'`. -/
def charFast (s : String) (p : String.Pos.Raw) (h : ¬ p.atEnd s) : Char :=
  String.Pos.Raw.get' s p h

/-- The character at the position of an iterator that has a next character:
`String.Legacy.Iterator.curr'`, whose body projects the string and the position and calls
`String.Pos.Raw.get'`. -/
def iterChar (it : String.Legacy.Iterator) (h : it.hasNext) : Char := it.curr' h

/-- The character at a position of a slice that is not its end: `String.Slice.Pos.get`, whose
body adds the start of the slice to the position (`Nat.add`) and calls `String.decodeChar`. -/
def sliceChar (s : String.Slice) (p : s.Pos) (h : p ≠ s.endPos) : Char := p.get h

/-- Whether a string is empty: one call of `String.utf8ByteSize` and one of `Nat.decEq`. -/
def emptyText (s : String) : Bool := decide (s.utf8ByteSize = 0)

/-- Whether an array has fewer elements than a bound: one call of `Array.size` and one of
`Nat.decLt`. -/
def fewer (a : Array Nat) (n : Nat) : Bool := decide (a.size < n)

/-- The bytes of a string after a byte index: one call of `String.utf8ByteSize` and one of
`Nat.sub`. -/
def bytesLeft (s : String) (i : Nat) : Nat := s.utf8ByteSize - i

/-- A byte index past the end of a string: one call of `String.utf8ByteSize` and one of
`Nat.add`. -/
def sizeAfter (p : Nat) (s : String) : Nat := p + s.utf8ByteSize

/-- The UTF-8 size of a string modulo a bound: one call of `String.utf8ByteSize` and one of
`Nat.mod`. -/
def sizeMod (s : String) (n : Nat) : Nat := s.utf8ByteSize % n

/-- The character after a byte index of a string: one call of `Nat.add`, whose result the body
drops after the read, and one of `String.Pos.Raw.get`. -/
def charNext (s : String) (i : Nat) : Char := String.Pos.Raw.get s ⟨i + 1⟩

/-- A string with a byte offset in it. -/
structure Cursor where
  /-- The string. -/
  text : String
  /-- The byte offset. -/
  offset : Nat

/-- The bytes of the string of a cursor after its offset: two projections, one call of
`String.utf8ByteSize` and one of `Nat.sub`. -/
def Cursor.left (c : Cursor) : Nat := c.text.utf8ByteSize - c.offset

/-- The character after the offset of a cursor: two projections, one call of `Nat.add`, whose
result the body drops after the read, and one of `String.Pos.Raw.get`. -/
def Cursor.next (c : Cursor) : Char := String.Pos.Raw.get c.text ⟨c.offset + 1⟩

/-- The UTF-8 size of the string of a cursor modulo its offset: two projections, one call of
`String.utf8ByteSize` and one of `Nat.mod`, a count step. -/
def Cursor.sizeMod (c : Cursor) : Nat := c.text.utf8ByteSize % c.offset

/-- The offset of a cursor modulo a bound: one projection and one call of `Nat.mod`, with no read
of the table. -/
def Cursor.offMod (c : Cursor) (n : Nat) : Nat := c.offset % n

/--
info: array: the array route states no total; CertiLeanTest.Certify.StringCall.byteSize.certified.refines holds at the source model with the `Array` calls under the array tie (`EndToEnd.ArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``byteSize

/--
info: array: the array route states no total; CertiLeanTest.Certify.StringCall.sameText.certified.refines holds at the source model with the `Array` calls under the array tie (`EndToEnd.ArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``sameText

/--
info: G (residual): callee: the body validator leaves 1 hole in the body of CertiLeanTest.Certify.StringCall.joined (witness hole, without node checks): let _x.3 := String.append a.1 b.2; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``joined

/--
info: array: the array route states no total; CertiLeanTest.Certify.StringCall.charAt.certified.refines holds at the source model with the `Array` calls under the array tie (`EndToEnd.ArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``charAt

/--
info: array: the array route states no total; CertiLeanTest.Certify.StringCall.slice.certified.refines holds at the source model with the `Array` calls under the array tie (`EndToEnd.ArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``slice

/--
info: array: the array route states no total; CertiLeanTest.Certify.StringCall.sub.certified.refines holds at the source model with the `Array` calls under the array tie (`EndToEnd.ArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``sub

/--
info: array: the array route states no total; CertiLeanTest.Certify.StringCall.nextPos.certified.refines holds at the source model with the `Array` calls under the array tie (`EndToEnd.ArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``nextPos

/--
info: array: the array route states no total; CertiLeanTest.Certify.StringCall.prevPos.certified.refines holds at the source model with the `Array` calls under the array tie (`EndToEnd.ArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``prevPos

/--
info: array: the array route states no total; CertiLeanTest.Certify.StringCall.byteAt.certified.refines holds at the source model with the `Array` calls under the array tie (`EndToEnd.ArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``byteAt

/--
info: contract: the contract module route at the reads of the `Array` table states no total; CertiLeanTest.Certify.StringCall.byteAfter.certified.refines holds at the source model with the `Array` calls under the counts, the contracts of the registry comparisons, of the table and of the Nat arithmetic and the read tie (`EndToEnd.CountedContractArrayModuleCallRefines`)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``byteAfter

/--
info: array: the array route states no total; CertiLeanTest.Certify.StringCall.decodedAt.certified.refines holds at the source model with the `Array` calls under the array tie (`EndToEnd.ArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``decodedAt

/--
info: array: the array route states no total; CertiLeanTest.Certify.StringCall.posChar.certified.refines holds at the source model with the `Array` calls under the array tie (`EndToEnd.ArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``posChar

/--
info: array: the array route states no total; CertiLeanTest.Certify.StringCall.posNext.certified.refines holds at the source model with the `Array` calls under the array tie (`EndToEnd.ArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``posNext

/--
info: array: the array route states no total; CertiLeanTest.Certify.StringCall.atEndOf.certified.refines holds at the source model with the `Array` calls under the array tie (`EndToEnd.ArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``atEndOf

/--
info: array: the array route states no total; CertiLeanTest.Certify.StringCall.textLength.certified.refines holds at the source model with the `Array` calls under the array tie (`EndToEnd.ArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``textLength

/--
info: array: the array route states no total; CertiLeanTest.Certify.StringCall.nextFast.certified.refines holds at the source model with the `Array` calls under the array tie (`EndToEnd.ArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``nextFast

/--
info: array: the array route states no total; CertiLeanTest.Certify.StringCall.charFast.certified.refines holds at the source model with the `Array` calls under the array tie (`EndToEnd.ArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``charFast

/--
info: array: the array module route at the inline-closure header states no total; CertiLeanTest.Certify.StringCall.iterChar.certified.refines holds at the source model with the `Array` calls under the calls of the module and the array tie (`EndToEnd.HeaderArrayModuleCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``iterChar

/--
info: contract: the contract module route at the reads of the `Array` table at the inline-closure header states no total; CertiLeanTest.Certify.StringCall.sliceChar.certified.refines holds at the source model with the `Array` calls under the counts, the contracts of the registry comparisons, of the table and of the Nat arithmetic and the read tie (`EndToEnd.HeaderCountedContractArrayModuleCallRefines`)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``sliceChar

/--
info: array: the contract route at the reads of the `Array` table states no total; CertiLeanTest.Certify.StringCall.emptyText.certified.refines holds at the source model with the `Array` calls under the contracts of the registry, of the table and of the Nat arithmetic and the array tie (`EndToEnd.ArrayContractCallRefines`)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``emptyText

/--
info: array: the contract route at the reads of the `Array` table states no total; CertiLeanTest.Certify.StringCall.fewer.certified.refines holds at the source model with the `Array` calls under the contracts of the registry, of the table and of the Nat arithmetic and the array tie (`EndToEnd.ArrayContractCallRefines`)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``fewer

/--
info: array: the contract route at the reads of the `Array` table states no total; CertiLeanTest.Certify.StringCall.bytesLeft.certified.refines holds at the source model with the `Array` calls under the contracts of the registry, of the table and of the Nat arithmetic and the array tie (`EndToEnd.ArrayContractCallRefines`)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``bytesLeft

/--
info: array: the contract route at the reads of the `Array` table states no total; CertiLeanTest.Certify.StringCall.sizeAfter.certified.refines holds at the source model with the `Array` calls under the contracts of the registry, of the table and of the Nat arithmetic and the array tie (`EndToEnd.ArrayContractCallRefines`)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``sizeAfter

/--
info: contract: the contract module route at the reads of the `Array` table states no total; CertiLeanTest.Certify.StringCall.sizeMod.certified.refines holds at the source model with the `Array` calls under the counts, the contracts of the registry comparisons, of the table and of the Nat arithmetic and the read tie (`EndToEnd.CountedContractArrayModuleCallRefines`)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``sizeMod

/--
info: array: the contract route at the reads of the `Array` table at the inline-closure header states no total; CertiLeanTest.Certify.StringCall.Cursor.left.certified.refines holds at the source model with the `Array` calls under the contracts of the registry, of the table and of the Nat arithmetic and the array tie (`EndToEnd.HeaderArrayContractCallRefines`)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``Cursor.left

/--
info: contract: the contract module route at the reads of the `Array` table states no total; CertiLeanTest.Certify.StringCall.charNext.certified.refines holds at the source model with the `Array` calls under the counts, the contracts of the registry comparisons, of the table and of the Nat arithmetic and the read tie (`EndToEnd.CountedContractArrayModuleCallRefines`)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``charNext

/--
info: contract: the contract module route at the reads of the `Array` table at the inline-closure header states no total; CertiLeanTest.Certify.StringCall.Cursor.next.certified.refines holds at the source model with the `Array` calls under the counts, the contracts of the registry comparisons, of the table and of the Nat arithmetic and the read tie (`EndToEnd.HeaderCountedContractArrayModuleCallRefines`)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``Cursor.next

/--
info: contract: the contract module route at the reads of the `Array` table at the inline-closure header states no total; CertiLeanTest.Certify.StringCall.Cursor.sizeMod.certified.refines holds at the source model with the `Array` calls under the counts, the contracts of the registry comparisons, of the table and of the Nat arithmetic and the read tie (`EndToEnd.HeaderCountedContractArrayModuleCallRefines`)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``Cursor.sizeMod

/--
info: G (residual): callee: the body validator leaves 1 hole in the body of CertiLeanTest.Certify.StringCall.Cursor.offMod (witness hole): let offset.3 := proj[1] c.1; the search has no case for this node, and the search with node checks leaves a hole at it or above it; the residual CertiLeanTest.Certify.StringCall.Cursor.offMod.certified.residual is open: ∀ (hole : Lean.Compiler.LCNF.Code Lean.Compiler.LCNF.Purity.impure), hole ∈ Cursor.offMod.certified.holes → CertiLean.CompCert.V318.Concrete.Runtime.CalleeBodyReady Cursor.offMod.certified.input.programCertificate Cursor.offMod.certified.program (CertiLean.EndToEnd.dispatcher Cursor.offMod.certified.program) CertiLean.EndToEnd.dispatcherIds [Cursor.offMod.certified.declaration] (CertiLean.Source.Model.prims.withPartialApply (CertiLean.GlobalInfo.ofDecls [Cursor.offMod.certified.declaration])) Cursor.offMod.certified.input.functions (Cursor.offMod.certified.ready.callee Cursor.offMod.certified.program (CertiLean.EndToEnd.dispatcher Cursor.offMod.certified.program)) hole
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``Cursor.offMod

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean byteSize

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean nextPos

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean prevPos

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean byteAt

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean decodedAt

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean posChar

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean emptyText

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean fewer

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean bytesLeft

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean sizeAfter

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Cursor.left

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean charNext

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Cursor.next

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean sizeMod

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Cursor.sizeMod

/--
info: "#[] | EndToEnd.dispatcher with the assumed big-number, Nat arithmetic, Array, String and Thunk contracts, at in-place pushes only, from every memory reached from the initial memory by emitted closure placements and constructor objects (ClosureEntryReached; the initial memory of every closing input is one, ClosureEntryReached.of_found at Closing.Input.emptyInitialWorld); from any other memory, under CountsReady entry and ArrayCall.ReadTie caller (with the string and thunk ties if ArrayCall.StringsDefined program)"
-/
#guard_msgs in
#eval show Lean.CoreM String from do
  let env ← Lean.getEnv
  return s!"{(CertiLeanCertify.claimPremises env ``emptyText.certified.refines).getD #[]} | \
    {CertiLeanCertify.claimScope env ``emptyText.certified.refines}"

/--
info: "#[] | EndToEnd.dispatcher with the assumed big-number, Nat arithmetic, Array, String and Thunk contracts, at in-place pushes only, from every memory reached from the initial memory by emitted closure placements and constructor objects (ClosureEntryReached; the initial memory of every closing input is one, ClosureEntryReached.of_found at Closing.Input.emptyInitialWorld); from any other memory, under CountsReady entry and ArrayCall.ReadTie caller (with the string and thunk ties if ArrayCall.StringsDefined program)"
-/
#guard_msgs in
#eval show Lean.CoreM String from do
  let env ← Lean.getEnv
  return s!"{(CertiLeanCertify.claimPremises env ``charNext.certified.refines).getD #[]} | \
    {CertiLeanCertify.claimScope env ``charNext.certified.refines}"

/--
info: "#[] | generated-main data runtime with the assumed big-number, Nat arithmetic, Array, String and Thunk contracts, at in-place pushes only, from every memory reached from the initial memory by emitted closure placements and constructor objects (ClosureEntryReached; the initial memory of every closing input is one, ClosureEntryReached.of_found at Closing.Input.emptyInitialWorld); from any other memory, under CountsReady entry and ArrayCall.ReadTie caller (with the string and thunk ties if ArrayCall.StringsDefined program)"
-/
#guard_msgs in
#eval show Lean.CoreM String from do
  let env ← Lean.getEnv
  return s!"{(CertiLeanCertify.claimPremises env ``Cursor.next.certified.refines).getD #[]} | \
    {CertiLeanCertify.claimScope env ``Cursor.next.certified.refines}"

/--
info: "#[] | generated-main data runtime with the assumed big-number, Nat arithmetic, Array, String and Thunk contracts, at in-place pushes only, from every memory reached from the initial memory by emitted closure placements and constructor objects (ClosureEntryReached; the initial memory of every closing input is one, ClosureEntryReached.of_found at Closing.Input.emptyInitialWorld); from any other memory, under CountsReady entry and ArrayCall.ReadTie caller (with the string and thunk ties if ArrayCall.StringsDefined program)"
-/
#guard_msgs in
#eval show Lean.CoreM String from do
  let env ← Lean.getEnv
  return s!"{(CertiLeanCertify.claimPremises env ``Cursor.sizeMod.certified.refines).getD #[]} | \
    {CertiLeanCertify.claimScope env ``Cursor.sizeMod.certified.refines}"

/-! The reached memories of an `Array` reached claim are claim data (`claimReached?`): the
reached predicate and the premises at every other memory, the read tie among them. The plain and
JSON reports print these fields, and the scope sentence ends with the same premises. -/

/--
info: "ClosureEntryReached | CountsReady entry, ArrayCall.ReadTie caller (with the string and thunk ties if ArrayCall.StringsDefined program) | {\"otherMemoryPremises\":[\"CountsReady entry\",\"ArrayCall.ReadTie caller (with the string and thunk ties if ArrayCall.StringsDefined program)\"],\"reachedScope\":\"ClosureEntryReached\"} | true"
-/
#guard_msgs in
#eval show Lean.CoreM String from do
  let env ← Lean.getEnv
  let principal := ``charNext.certified.refines
  let report := fun generated => CertiLeanCertify.claimReportWithReached env
    (CertiLeanCertify.claimTheorem env principal (some generated))
  let ((some _, _), none) := report #[] | return "wrong primary claim"
  let ((some premises, scope), some r) := report #[``charNext.certified.refines_reached]
    | return "no reached memories"
  unless premises.isEmpty do return "unexpected premises at the reached memories"
  let under := " under " ++ " and ".intercalate r.others.toList
  return s!"{r.predicate} | {", ".intercalate r.others.toList} | \
    {(Lean.Json.mkObj (CertiLeanCertify.reachedFields (some r))).compress} | \
    {scope.endsWith under}"

/--
info: "ClosureEntryReached | CountsReady entry, ArrayCall.ReadTie caller (with the string and thunk ties if ArrayCall.StringsDefined program) | {\"otherMemoryPremises\":[\"CountsReady entry\",\"ArrayCall.ReadTie caller (with the string and thunk ties if ArrayCall.StringsDefined program)\"],\"reachedScope\":\"ClosureEntryReached\"} | true"
-/
#guard_msgs in
#eval show Lean.CoreM String from do
  let env ← Lean.getEnv
  let some r := CertiLeanCertify.claimReached? env ``Cursor.next.certified.refines
    | return "no reached memories"
  let under := " under " ++ " and ".intercalate r.others.toList
  return s!"{r.predicate} | {", ".intercalate r.others.toList} | \
    {(Lean.Json.mkObj (CertiLeanCertify.reachedFields (some r))).compress} | \
    {(CertiLeanCertify.claimScope env ``Cursor.next.certified.refines).endsWith under}"

/-- The program of `byteSize` defines the C function of an operation on strings, so its claim
takes the string tie of the caller world (`ArrayCall.StringsDefined`). -/
example : CertiLean.Tactic.Certify.ArrayCall.StringsDefined byteSize.certified.program := by
  rw [CertiLean.Tactic.Certify.ArrayCall.StringsDefined,
    CertiLean.Tactic.Certify.ArrayCall.definesOps_iff]
  decide +kernel

/-- The program of `byteSize` defines the C function of no operation of the table that changes the
state (`ArrayCall.keptOp`), so the premise `changes` of `TableCallsRefineAt.of_kept` holds there. -/
example : CertiLean.Tactic.Certify.ArrayCall.definesOps
    (fun op => !CertiLean.Tactic.Certify.ArrayCall.keptOp op) byteSize.certified.program =
      false := by
  decide +kernel

end CertiLeanTest.Certify.StringCall
