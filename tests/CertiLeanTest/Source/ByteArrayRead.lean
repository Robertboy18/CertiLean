/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Body.ByteArrayCheck

/-!
# Examples of the steps of the reads of a byte array

The step of each operation of `ByteArrayOp.table` is inhabited on the object that `ByteArray.mk`
allocates for the bytes `[1, 2, 3]`: `ByteArray.size` steps to the tagged `3` and
`ByteArray.get` at the index `1` to the byte `2`, for every value of the erased proof, at every
state. At the index `3` there is no step. The names of the table are outside the primitives and
the other tables (`ByteArrayOp.name_outside`). The body check finds the read by its name
(`ByteArrayOp.ofName?`) and finds no read at `ByteArray.copySlice`; `ByteArray.get` returns a
`UInt8` scalar (`ByteArrayOp.resultScalar`).
-/

open Lean CertiLean.Runtime CertiLean.Source.Model

/-- `ByteArray.size` of the bytes `[1, 2, 3]` steps to the tagged `3`. -/
example (s : State) :
    ByteArrayOp.Step .size [.heap s.next] (s.allocate (byteArrayObject [1, 2, 3])).1
      (s.allocate (byteArrayObject [1, 2, 3])).1 (.tagged 3) :=
  ByteArrayOp.Step.size_allocate s (by decide)

/-- `ByteArray.get` of the bytes `[1, 2, 3]` at the index `1` steps to the byte `2`. -/
example (s : State) (p : Value) :
    ByteArrayOp.Step .get [.heap s.next, .tagged 1, p] (s.allocate (byteArrayObject [1, 2, 3])).1
      (s.allocate (byteArrayObject [1, 2, 3])).1 (.scalar (.uint8 2)) :=
  ByteArrayOp.Step.get_allocate s (bytes := [1, 2, 3]) (by decide) (i := 1) (by decide) p

/-- `ByteArray.get` of the bytes `[1, 2, 3]` at the index `3` has no step. -/
example (s s' : State) (p r : Value) :
    ¬ByteArrayOp.Step .get [.heap s.next, .tagged 3, p] (s.allocate (byteArrayObject [1, 2, 3])).1
      s' r := by
  rintro ⟨a, o, n, c, bytes, i, q, byte, same, found, payload, -, got, -, -⟩
  obtain ⟨rfl, rfl, rfl⟩ : a = s.next ∧ i = 3 ∧ q = p := by simpa using same.symm
  rw [State.allocate_lookup] at found
  obtain rfl := Option.some.inj found
  obtain rfl : bytes = [1, 2, 3] := (Payload.scalarArray.inj payload).2.2.2.symm
  simp at got

/-- The table's step is `ByteArrayOp.Step`. The C call of `ByteArray.get` drops the erased proof,
and the names are those of the core. -/
example : ByteArrayOp.table.Step = ByteArrayOp.Step ∧
    ByteArrayOp.table.dropped .get = [false, false, true] ∧
    ByteArrayOp.name .size = ``ByteArray.size ∧ ByteArrayOp.symbol .get = "lean_byte_array_fget" :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- `ByteArray.get` is not a primitive and not an operation of the `Array` or the `Nat` table. -/
example : ``ByteArray.get ∉ CertiLean.Source.primNames ∧
    ``ByteArray.get ∉ ArrayOp.all.map ArrayOp.name ∧
      ``ByteArray.get ∉ NatCallOp.all.map NatCallOp.name :=
  ⟨(ByteArrayOp.name_outside .get).1, (ByteArrayOp.name_outside .get).2.1,
    (ByteArrayOp.name_outside .get).2.2.1⟩

/-- The body check finds `ByteArray.get` and `ByteArray.size` by name and no read at
`ByteArray.copySlice`; the result of `ByteArray.get` is the scalar `UInt8`, that of
`ByteArray.size` a `lean_object *`. -/
example : ByteArrayOp.ofName? ``ByteArray.get = some .get ∧
    ByteArrayOp.ofName? ``ByteArray.size = some .size ∧
    ByteArrayOp.ofName? ``ByteArray.copySlice = none ∧
    ByteArrayOp.resultScalar .get = some ``UInt8 ∧ ByteArrayOp.resultScalar .size = none := by
  decide +kernel
