/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanTest.Certify.StringCall.Basic
import CertiLeanTest.Certify.StringCall.Positions
import CertiLeanTest.Certify.StringCall.Arithmetic
import CertiLeanTest.Certify.StringCall.Cursor
import CertiLeanTest.Certify.StringCall.Memcmp
import CertiLeanTest.Certify.StringCall.Internal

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
(`bigArgumentsTypedAt` at no source type), so there the big arguments ask nothing and the report states no
premise (`EndToEnd.CountedReachedRuns.of_repsNil`); so for `Cursor.next` and `Cursor.sizeMod`.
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
that header certifies (`EndToEnd.HeaderArrayModuleCallRefines`). `sameBytes`, `bytesBefore` and
`bytesOrder` compare the bytes of two strings from two positions with one call of
`String.Slice.Pattern.Internal.memcmpStr`, `memcmpStrLt` or `memcmpStrCompare`, operations of the
table (`Source.Model.ArrayOp.memcmp`, `Source.Model.ArrayOp.memcmpLt`,
`Source.Model.ArrayOp.memcmpCompare`) at the contracts of `lean_string_memcmp`,
`lean_string_memcmp_lt` and `lean_string_memcmp_compare` (`Runtime.Contract.StringMemcmp`), so
`certilean` certifies them on the array route. `internalLength`, `internalChar`, `internalNext`,
`internalAtEnd`, `internalByte` and `internalSub` call the opaque externs `String.Internal.length`,
`String.Internal.get`, `String.Internal.next`, `String.Internal.atEnd`,
`String.Internal.getUTF8Byte` and `String.Internal.extract`, whose C functions are those of
`String.length`, `String.Pos.Raw.get`, `String.Pos.Raw.next`, `String.Pos.Raw.atEnd`,
`String.getUTF8Byte` and `String.Pos.Raw.extract`: they are operations of the table with the steps
of those functions (`Source.Model.ArrayOp.internalLength`, …), so `certilean` certifies them on
the array route at the same contracts. These pins record
the verdict of each call; a route for `String.append` or for the reads in another member of the
module changes its pin.
-/

namespace CertiLeanTest.Certify.StringCall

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
