/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanTest.Certify.Verdict

/-!
# A projection before an `Array` call: the certificates that other tests read

`Table.width` projects the array of a structure and takes its size (the shape of
`Std.DHashMap.Internal.Raw.numBuckets`); `Cursor.curr` projects a string and a position and reads
the character there (the shape of `String.Iterator.curr`). `ArrayHeader` says how `certilean` takes
such bodies, and has the other tests of them.

`ArgumentsArray` tests what the report reads of both claims, and imports them from here. A command
`certilean` there would elaborate the source of this module again, with every certificate in it.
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
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
---
info: array: the array route at the inline-closure header states no total; CertiLeanTest.Certify.ArrayHeader.Cursor.curr.certified.refines holds at the source model with the `Array` calls under the array tie (`EndToEnd.HeaderArrayCallRefines`), whose `Array.push` steps only in place (count one, size < capacity)
-/
#guard_msgs (drop warning, all) in
certilean? Cursor.curr

/--
info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound]
---
info: array: a total over generated runtime with selected MPZ contract outcomes
-/
#guard_msgs (drop warning, all) in
certilean? Table.width

/-- The claim of `Table.width`: the generated function refines its body at the source model with
the `Array` calls under the array tie, at every ghost, at the runtime of the inline-closure
header. -/
example : CertiLean.EndToEnd.HeaderArrayCallRefines Table.width.certified.program
    Table.width.certified.function Table.width.certified.declaration Table.width.certified.code :=
  Table.width.certified.refines

open CertiLean.EmitC in
/-- The result measures the slots, independently of the first field. -/
example (t : Table) :
    ObjectMeasure.Returned.Computes Table.width.certified.input ⟨1, [0], rfl, by decide, rfl⟩
      ((ObjectMeasure.Returned.inspect Table.width.certified.function 0 [1]).get (by decide +kernel))
      .array t.slots.size id Function.injective_id t.width :=
  Table.width.certified.total t

end CertiLeanTest.Certify.ArrayHeader
