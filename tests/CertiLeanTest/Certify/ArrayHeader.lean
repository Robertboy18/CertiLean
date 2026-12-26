/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanTest.Certify.EarlierDecision
import CertiLeanTest.Certify.Verdict

/-!
# Projections before `Array` calls

A body that projects a field of a structure and calls an operation of the `Array` table on it
needs the projection facts of the generated-main inline header, which `BodyProfile.array` lacks.
`certilean` evaluates such a body under `Config.lp64InlineClosure`
(`ArrayHeader.candidate`) and the array route certifies it under `BodyProfile.headerArray`, at the
runtime `EndToEnd.headerArrayRuntime` and the generated-main projection identifiers: the claim is
`EndToEnd.HeaderArrayCallRefines` (`Closing.Input.CalleeEntryReady.arrayCallRunAt` at every
ghost), for every such body, not these examples.

`Table.width` projects the array of a structure and takes its size (the shape of
`Std.DHashMap.Internal.Raw.numBuckets`); `Cursor.curr` projects a string and a position and reads
the character there (the shape of `String.Iterator.curr`).

`Words.add` pushes a `UInt64` into a projected array: its box allocates
(`lean_box_uint64`), which the line check does not take, so the array route rejects it. The counted
route certifies it, and the other two pushes of this file on an array that the body does not own.

A body with a type parameter compiles to a wrapper that calls `f._redArg` with the other
arguments, a module of two declarations: `certilean` evaluates such a module under
`Config.lp64InlineClosure` when the body of a member projects before an `Array` call
(`ArrayModule.headerCandidate`), and the array module route certifies every member under
`BodyProfile.headerArray`: the claim is `EndToEnd.HeaderArrayModuleCallRefines`
(`Closing.arrayMembersCallRunAt` at every ghost), or `EndToEnd.HeaderCountedArrayModuleCallRefines`
with count steps or owned reads (`Closing.countedArrayMembersCallRunAt`), for every such module.
`Index.size` has the shape of `Std.DHashMap.Raw.Internal.numBuckets` and
`Std.Http.Internal.IndexMultiMap.size`; `Index.get` reads an element (`Array.getInternal`, an owned
read); `Index.push` pushes into an array the body does not own, which only the counted route takes.
-/

namespace CertiLeanTest.Certify.ArrayHeader

/-- A count and an array of slots (the shape of `Std.DHashMap.Internal.Raw`). -/
structure Table where
  count : Nat
  slots : Array Nat

/-- The number of slots of a table: a projection, then `Array.size`. -/
def Table.width (t : Table) : Nat := t.slots.size

/-- A string and a byte position in it (the shape of `String.Iterator`). -/
structure Cursor where
  text : String
  pos : String.Pos.Raw

/-- The character at the cursor: two projections, then `String.Pos.Raw.get`. -/
def Cursor.curr (c : Cursor) : Char := String.Pos.Raw.get c.text c.pos

/--
info: array: the array route at the inline-closure header states no total; CertiLeanTest.Certify.ArrayHeader.Cursor.curr.certified.refines holds at the source model with the `Array` calls under the array tie (`EndToEnd.HeaderArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``Cursor.curr

/-- `t.slots` with `0` pushed: a projection before `Array.push`, on an array the body does not own.
The dispatcher leaves the projection open because the owned push fails the read-only check; the
counted route certifies the body. -/
def Table.pushZero (t : Table) : Array Nat := t.slots.push 0

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLeanTest.Certify.ArrayHeader.Table.pushZero (witness hole): let slots.2 := proj[1] t.1; the search has no case for this node, and the search with node checks leaves a hole at it or above it; the residual CertiLeanTest.Certify.ArrayHeader.Table.pushZero.certified.residual is open: ∀ (hole : Lean.Compiler.LCNF.Code Lean.Compiler.LCNF.Purity.impure), hole ∈ Table.pushZero.certified.holes → CertiLean.CompCert.V318.Concrete.Runtime.CalleeBodyReady Table.pushZero.certified.input.programCertificate Table.pushZero.certified.program (CertiLean.EndToEnd.dispatcher Table.pushZero.certified.program) CertiLean.EndToEnd.dispatcherIds [Table.pushZero.certified.declaration] (CertiLean.Source.Model.prims.withPartialApply (CertiLean.GlobalInfo.ofDecls [Table.pushZero.certified.declaration])) Table.pushZero.certified.input.functions (Table.pushZero.certified.ready.callee Table.pushZero.certified.program (CertiLean.EndToEnd.dispatcher Table.pushZero.certified.program)) hole
-/
#guard_msgs (drop warning, all) in
certilean_before_passes Table.pushZero

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (drop warning, all) in
certilean Table.pushZero

example := (Table.pushZero.certified.refines :
  ∀ gives, CertiLean.EndToEnd.HeaderRouteModuleCallRefines _ _ _ _ _ _ (.tables gives))

/-- A string and two byte positions in it (the shape of `Substring.Raw`). -/
structure Span where
  str : String
  start : String.Pos.Raw
  stop : String.Pos.Raw

/-- The bytes of the span: three projections, then `String.Pos.Raw.extract` (the shape of
`Substring.Raw.toString`). -/
def Span.toString : Span → String
  | ⟨s, b, e⟩ => b.extract s e

/--
info: array: the array route at the inline-closure header states no total; CertiLeanTest.Certify.ArrayHeader.Span.toString.certified.refines holds at the source model with the `Array` calls under the array tie (`EndToEnd.HeaderArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``Span.toString

/-- The first character of the span: a position sum, then `String.Pos.Raw.get` (the shape of
`Substring.Raw.front`). -/
def Span.front (s : Span) : Char := ((0 : String.Pos.Raw).offsetBy s.start).get s.str

/--
info: array: the array route at the inline-closure header states no total; CertiLeanTest.Certify.ArrayHeader.Span.front.certified.refines holds at the source model with the `Array` calls under the array tie (`EndToEnd.HeaderArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``Span.front

/-- An array of entries and a count. -/
structure Entries where
  entries : Array Nat
  count : Nat

/-- Entries and a tag. -/
structure Trailer where
  headers : Entries
  tag : Nat

/-- The number of entries of a trailer: two projections, then `Array.size` (the shape of
`Std.Http.Trailer.size`). -/
def Trailer.size (t : Trailer) : Nat := t.headers.entries.size

/--
info: array: the array route at the inline-closure header states no total; CertiLeanTest.Certify.ArrayHeader.Trailer.size.certified.refines holds at the source model with the `Array` calls under the array tie (`EndToEnd.HeaderArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``Trailer.size

/-- A count and an array of `UInt64` words. -/
structure Words where
  count : Nat
  words : Array UInt64

/-- The words with `a` pushed: a projection, then the box of a `UInt64` before `Array.push`. -/
def Words.add (w : Words) (a : UInt64) : Array UInt64 := w.words.push a

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLeanTest.Certify.ArrayHeader.Words.add (witness value (rc (rc (value (hole)))), without node checks): let _x.5 := Array.push ◾ _uniq.3 _uniq.4; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation
-/
#guard_msgs (drop warning, all) in
certilean_before_passes Words.add

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (drop warning, all) in
certilean Words.add

example := (Words.add.certified.refines :
  ∀ gives, CertiLean.EndToEnd.HeaderRouteModuleCallRefines _ _ _ _ _ _ (.tables gives))

/-- An array of entries and a tag, over a type of entries. -/
structure Index (α : Type) where
  entries : Array α
  tag : Nat

/-- The number of entries of an index: a wrapper of `Index.size._redArg`, which projects the array
and takes its size. -/
def Index.size {α : Type} (t : Index α) : Nat := t.entries.size

/-- The entry at a bounded index: a wrapper of `Index.get._redArg`, which projects the array and
reads the entry with `Array.getInternal`, an owned read, so the route is counted. -/
def Index.get {α : Type} (t : Index α) (i : Fin t.entries.size) : α := t.entries[i]

/-- The entries with `a` pushed: a wrapper of `Index.push._redArg`, which projects the array and
pushes into it, an array the body does not own. No search has a case for that push, so the earlier
routes leave the residual hole at the call of `Index.push._redArg`; the counted route certifies the
module. -/
def Index.push {α : Type} (t : Index α) (a : α) : Array α := t.entries.push a

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLeanTest.Certify.ArrayHeader.Index.push (witness hole, without node checks): let _x.8 := CertiLeanTest.Certify.ArrayHeader.Index.push._redArg t.6 a.7; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation
-/
#guard_msgs (drop warning, all) in
certilean_before_passes Index.push

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (drop warning, all) in
certilean Index.push

example := (Index.push.certified.refines :
  ∀ gives, CertiLean.EndToEnd.HeaderRouteModuleCallRefines _ _ _ _ _ _ (.tables gives))

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
---
info: array: the array route at the inline-closure header states no total; CertiLeanTest.Certify.ArrayHeader.Table.width.certified.refines holds at the source model with the `Array` calls under the array tie (`EndToEnd.HeaderArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
certilean? Table.width

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
---
info: array: the array module route at the inline-closure header states no total; CertiLeanTest.Certify.ArrayHeader.Index.size.certified.refines holds at the source model with the `Array` calls under the calls of the module and the array tie (`EndToEnd.HeaderArrayModuleCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
certilean? Index.size

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
---
info: array: the array module route at the inline-closure header states no total; CertiLeanTest.Certify.ArrayHeader.Index.get.certified.refines holds at the source model with the `Array` calls under the calls of the module, the array tie and the counts (`EndToEnd.HeaderCountedArrayModuleCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
certilean? Index.get

/-- The claim of `Table.width`: the generated function refines its body at the source model with
the `Array` calls under the array tie, at every ghost, at the runtime of the inline-closure
header. -/
example : CertiLean.EndToEnd.HeaderArrayCallRefines Table.width.certified.program
    Table.width.certified.function Table.width.certified.declaration Table.width.certified.code :=
  Table.width.certified.refines

/-- The claim of `Index.size`: at a module of declarations, the claim of the array module route at
the inline-closure header. -/
example : ∃ P, CertiLean.EndToEnd.HeaderArrayModuleCallRefines Index.size.certified.program P
    Index.size.certified.function Index.size.certified.declaration Index.size.certified.code :=
  ⟨_, Index.size.certified.refines⟩

/-- The claim of `Index.get`: at a module of declarations, the counted claim of the array module
route at the inline-closure header. -/
example : ∃ P, CertiLean.EndToEnd.HeaderCountedArrayModuleCallRefines Index.get.certified.program P
    Index.get.certified.function Index.get.certified.declaration Index.get.certified.code :=
  ⟨_, Index.get.certified.refines⟩

end CertiLeanTest.Certify.ArrayHeader
