/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Program.Ground.Represents

/-!
# The object layout of Lean values, as a specification

`GroundLayout α` says, for a value `a : α`, which `GroundValue` a static object graph of `a` is
in Lean 4.37's object layout, in an object position (a field of type `lean_object*`, or the
pointer global of a ground constant): `GroundLayout.layout a`. `GroundScalar α` says how a value
of a scalar type is stored in the scalar area of a constructor: its size in bytes and its value as
a natural number.

The ground route (`Tactic.Certify.Ground`) uses these classes to check, in the kernel, that the
value it reads from the C of a ground constant `x : α` is `GroundLayout.layout x`: the theorem
`x.certified.groundLayout : GroundLayout.layout x = V` is `rfl`, which the kernel checks by
unfolding `x`, the instance and the value `V`. So the claim is about the Lean definition `x`, up
to the instances of this file, which are the trusted specification of Lean 4.37's layout and are
not proved against Lean's compiler (`ctorLayoutExt`, `lean_box`). An instance that a user writes
for their type is part of that specification too.

**The trust point.** `V` is the value that the reader reads from the C of the recording, which
the bridge check of `certify_ground` compares with the C that Lean 4.37's `EmitC` prints for the
module: the data that the real compiler emits. So, for each ground constant that
`certify_ground` certifies, `x.certified.groundLayout` pins the instance against that data on the
value of `x`, and an instance that disagrees with the compiler on `x` makes `certify_ground` fail
(`CertiLeanTest.Program.GroundLayout`, `swapped`); it cannot make it prove a false equation. What
stays trusted is that `layout` is the encoding of the value: that the instance agrees with the
compiler on the values of `α` that no certified constant has, and that it maps different values
to different layouts (for an instance that maps two values to one layout, `x.certified.ground` does
not say which of them the static object graph holds).

The instances, with what Lean 4.37 stores for them (the tests in
`tests/CertiLeanTest/Program/GroundLayout.lean` check them on ground constants):

* `Nat`: `lean_box(n)`, `.boxed n` (a simple ground declaration has no natural number of `2 ^ 31`
  or more);
* `String`: a string object, `.string s`;
* `Bool` and `Unit`: `lean_box` of the constructor index;
* `UInt8` and `UInt16` in an object position: `lean_box` of the number;
* `UInt64` in an object position: a constructor with tag 0, no object field and one scalar word
  (`lean_box_uint64`);
* `Fin n`: the natural number of its value, `.boxed i.val` (`⟨3, h⟩` is a simple ground
  expression, and so is a numeral `(3 : Fin 5)`: Lean 4.37's constant folder folds its `3 % 5`,
  which Lean 4.35 computed at initialization);
* `Prod`, `Option` and `List`: constructors with the index of the constructor as the tag and
  the fields as object fields, and `lean_box(0)` for `none` and `[]`;
* `Array`: an array object (`lean_array_object`) whose elements are the values of the elements,
  `.array`.

There is no instance for `Char` and `UInt32` in an object position (`lean_box_uint32`), nor for
`Int` (a numeral, `Int.ofNat 7` or a negative number): in Lean 4.37 no simple ground declaration
has them there (`Option Char`, `Char × Nat`, `UInt32 × Nat`, `Int × Nat` are not simple ground),
so an instance would be checked by no constant.

A constant of type `Nat`, `UInt8`, ..., `UInt64` or `Bool` is not a simple ground declaration
(Lean 4.37 has no static object for it), so these instances apply to the fields of constructors.

`GroundScalar` has instances for `UInt8`, `UInt16`, `UInt32`, `UInt64`, `Bool` and `Char` (4
bytes, the code point).
`scalarArea fields` is the scalar area of a constructor whose scalar fields, in declaration order,
have the sizes and values `fields`: Lean 4.37 places the fields of 8 bytes first, then those of 4,
2 and 1 bytes, each group in declaration order, and the area is a list of little-endian 64-bit
words, the last one padded with zero bytes. An instance for a structure of scalars is then, for
example, `⟨fun c => .constructor 0 [] (scalarArea [scalarField c.r, scalarField c.g])⟩`.
-/

@[expose] public section

namespace CertiLean.EmitC.ToClight

/-- The value of a value of type `α` in Lean 4.37's object layout, in an object position.

An instance is trusted: it is the specification of Lean 4.37's layout of `α`, not proved against
Lean's compiler. `certify_ground` checks it in the kernel, for each ground constant `x : α` it
certifies, against the value it reads from the C that Lean's `EmitC` prints for `x`
(`x.certified.groundLayout`), and fails when they differ. Trusted beyond that: the layout of the
values that no certified constant has, and that different values have different layouts. -/
class GroundLayout (α : Type) where
  /-- The value of `a` in the object layout. -/
  layout : α → GroundValue

/-- How a value of the scalar type `α` is stored in the scalar area of a constructor.

An instance is trusted, as a `GroundLayout` instance is: it is the specification of how Lean 4.37
stores a field of type `α` (its size and its bytes), not proved against Lean's compiler, and it is
checked against the C that Lean's `EmitC` prints only through the `GroundLayout` instances that
use it, on the constants that `certify_ground` certifies. -/
class GroundScalar (α : Type) where
  /-- The size of the field in bytes: 1, 2, 4 or 8. -/
  size : Nat
  /-- The value of the field, as a natural number below `256 ^ size`. -/
  scalar : α → Nat

export GroundLayout (layout)

/-- The size and the value of the scalar field `a`. -/
def scalarField {α : Type} [GroundScalar α] (a : α) : Nat × Nat :=
  (GroundScalar.size α, GroundScalar.scalar a)

/-- The `size` little-endian bytes of `value`. -/
def scalarBytes (size value : Nat) : List Nat :=
  (List.range size).map fun index => value / 256 ^ index % 256

/-- The number whose little-endian bytes are `bytes`. -/
def wordOfBytes (bytes : List Nat) : Nat :=
  bytes.foldr (fun byte rest => byte + 256 * rest) 0

/-- The little-endian 64-bit words of `bytes`, the last one padded with zero bytes. -/
def wordsOfBytes (bytes : List Nat) : List Nat :=
  (List.range ((bytes.length + 7) / 8)).map fun index =>
    wordOfBytes ((bytes.drop (8 * index)).take 8)

/--
The words of the scalar area of a constructor whose scalar fields, in declaration order, have the
sizes and values `fields`: the fields of 8 bytes first, then those of 4, 2 and 1 bytes, each group
in declaration order, as little-endian 64-bit words. A field of another size is left out.
-/
def scalarArea (fields : List (Nat × Nat)) : List Nat :=
  wordsOfBytes <| [8, 4, 2, 1].flatMap fun size =>
    (fields.filter (·.1 == size)).flatMap fun field => scalarBytes size field.2

/-- A `UInt8` field: 1 byte, its value. -/
instance : GroundScalar UInt8 := ⟨1, UInt8.toNat⟩

/-- A `UInt16` field: 2 bytes, its value. -/
instance : GroundScalar UInt16 := ⟨2, UInt16.toNat⟩

/-- A `UInt32` field: 4 bytes, its value. -/
instance : GroundScalar UInt32 := ⟨4, UInt32.toNat⟩

/-- A `UInt64` field: 8 bytes, its value. -/
instance : GroundScalar UInt64 := ⟨8, UInt64.toNat⟩

/-- A `Bool` field: 1 byte, `0` for `false` and `1` for `true`. -/
instance : GroundScalar Bool := ⟨1, Bool.toNat⟩

/-- A `Char` field: 4 bytes, its code point. -/
instance : GroundScalar Char := ⟨4, Char.toNat⟩

/-- A natural number `n` in an object position: the boxed scalar `lean_box(n)`. -/
instance : GroundLayout Nat := ⟨.boxed⟩

/-- A string in an object position: a string object with its literal. -/
instance : GroundLayout String := ⟨.string⟩

/-- A `Bool` in an object position: `lean_box` of its constructor index, `0` for `false` and `1` for
`true`. -/
instance : GroundLayout Bool := ⟨fun b => .boxed b.toNat⟩

/-- `()` in an object position: `lean_box(0)`. -/
instance : GroundLayout Unit := ⟨fun _ => .boxed 0⟩

/-- A `UInt8` in an object position: `lean_box` of its value. -/
instance : GroundLayout UInt8 := ⟨fun n => .boxed n.toNat⟩

/-- A `UInt16` in an object position: `lean_box` of its value. -/
instance : GroundLayout UInt16 := ⟨fun n => .boxed n.toNat⟩

/-- A `UInt64` in an object position: a constructor with tag 0, no object field and its value as the
one scalar word (`lean_box_uint64`). -/
instance : GroundLayout UInt64 := ⟨fun n => .constructor 0 [] [n.toNat]⟩

/-- An `i : Fin n` in an object position: `lean_box` of `i.val`, as for a natural number. -/
instance {n : Nat} : GroundLayout (Fin n) := ⟨fun i => .boxed i.val⟩

/-- A pair in an object position: a constructor with tag 0 and the layouts of its two components as
object fields. -/
instance {α β : Type} [GroundLayout α] [GroundLayout β] : GroundLayout (α × β) :=
  ⟨fun pair => .constructor 0 [layout pair.1, layout pair.2] []⟩

/-- An `Option` in an object position: `lean_box(0)` for `none`, and for `some a` a constructor with
tag 1 and the layout of `a` as its object field. -/
instance {α : Type} [GroundLayout α] : GroundLayout (Option α) :=
  ⟨fun | none => .boxed 0 | some a => .constructor 1 [layout a] []⟩

/-- A list in an object position: `lean_box(0)` for `[]`, and for `a :: as` a constructor with tag 1
and the layouts of `a` and `as` as object fields. -/
instance {α : Type} [GroundLayout α] : GroundLayout (List α) :=
  ⟨fun as => as.foldr (fun a rest => .constructor 1 [layout a, rest] []) (.boxed 0)⟩

/-- An array in an object position: an array object whose elements are the layouts of its
elements. -/
instance {α : Type} [GroundLayout α] : GroundLayout (Array α) :=
  ⟨fun as => .array (as.toList.map layout)⟩

end CertiLean.EmitC.ToClight
