/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.ToClight.Objects

/-!
# Ground statics: strings, constructors, closures, arrays and byte arrays

Lean 4.35's `emitGroundDecl` prints a ground string as a static `lean_string_object` whose
flexible array member `m_data` is initialized by a string literal:

```c
static const lean_string_object v = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0,
  .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "hello"};
```

Initializing a flexible array member is a GNU extension (ISO C11 6.7.2.1p18 and its EXAMPLE 2,
constraint 6.7.9p2), and CompCert 3.18's front end and `clightgen` reject it. The lowering accepts
it: under GNU C the object is the structure with `m_data` sized to the literal, and its bytes on
the LP64 target are the little-endian fields of `lean.h` at their offsets (`m_header` at 0, with
`m_rc` in bytes 0-3 and the bit fields `m_cs_sz`, `m_other`, `m_tag` in bytes 4-5, 6 and 7;
`m_size`, `m_capacity` and `m_length` at 8, 16 and 24), followed at offset 32 by the UTF-8 bytes
of the literal and its terminating zero (`StringObject.bytes`, of length
`32 + (utf8ByteSize + 1)`).

`StringObject.ofInitializer?` reads the fields from the Surface initializer when each value fits
its field, so no field value is truncated; `groundInitializer?` gives a `lean_string_object`
definition the byte initializers of those bytes (`groundInitializer?_eq_some`).

The other static objects of `emitGroundDecl` (`lean_ctor_object`, `lean_closure_object`,
`lean_array_object`, `lean_sarray_object`) and the pointers `<cName> = (const lean_object*)&v`
contain addresses. `GroundObject.ofInitializer?` reads such an object from its Surface
initializer, evaluating the constant expressions of its fields with `constantWord`, and
`GroundObject.initializers` gives the Clight initializers that CompCert 3.18's `clightgen` gives
for the same C on the LP64 target: two `Init_int32` for the header
(`m_rc`, then the 32-bit carrier of the bit fields `m_cs_sz`, `m_other`, `m_tag`), `Init_int64`
for each `size_t` field and number, `Init_addrof` for each address and for `m_fun`,
`Init_int16` for `m_arity` and `m_num_fixed`, the `Init_space 4` of the padding before the
`m_objs` of a closure, `Init_int8` for each byte of a byte array and the `Init_space` of its tail
padding. `objectInitializer?` gives these initializers to a definition of one of the four object
types and the initializer of the address or number to a pointer definition.
-/

namespace CertiLean.EmitC.ToClight

open CertiLean.CompCert.V318

/-- The `width` bytes of an unsigned value `value` in little-endian order. -/
def littleEndianBytes : Nat → Nat → List UInt8
  | 0, _ => []
  | width + 1, value => UInt8.ofNat value :: littleEndianBytes width (value / 256)

/-- The field values of a static `lean_string_object` and the string of its `m_data`. -/
structure StringObject where
  /-- `m_header.m_rc`. -/
  referenceCount : Nat
  /-- `m_header.m_cs_sz`. -/
  compactSize : Nat
  /-- `m_header.m_other`. -/
  other : Nat
  /-- `m_header.m_tag`. -/
  tag : Nat
  /-- `m_size`. -/
  size : Nat
  /-- `m_capacity`. -/
  capacity : Nat
  /-- `m_length`. -/
  length : Nat
  /-- The string literal that initializes the flexible array member `m_data`. -/
  data : String

/-- Whether every field value fits its field: `int` (nonnegative), 16, 8 and 8 bits, and `size_t`. -/
def StringObject.fits (object : StringObject) : Bool :=
  decide (object.referenceCount < 2 ^ 31) && decide (object.compactSize < 2 ^ 16) &&
    decide (object.other < 2 ^ 8) && decide (object.tag < 2 ^ 8) &&
    decide (object.size < 2 ^ 64) && decide (object.capacity < 2 ^ 64) &&
    decide (object.length < 2 ^ 64)

section ByteComparisons

attribute [local instance high] Utf8.decEq
attribute [-instance] String.instLinearOrderPackage

set_option backward.match.sparseCases false in
/--
The fields of the initializer that `emitGroundDecl` prints for a `lean_string_object`, when each
value fits its field (`StringObject.fits`).
-/
def StringObject.ofInitializer? : Surface.Initializer → Option StringObject
  | .list [.designated "m_header" (.list [
        .designated "m_rc" (.expression (.integer referenceCount _ _)),
        .designated "m_cs_sz" (.expression (.integer compactSize _ _)),
        .designated "m_other" (.expression (.integer other _ _)),
        .designated "m_tag" (.expression (.integer tag _ _))]),
      .designated "m_size" (.expression (.integer size _ _)),
      .designated "m_capacity" (.expression (.integer capacity _ _)),
      .designated "m_length" (.expression (.integer length _ _)),
      .designated "m_data" (.expression (.string data _))] =>
      let object : StringObject :=
        { referenceCount, compactSize, other, tag, size, capacity, length, data }
      if object.fits then some object else none
  | _ => none

end ByteComparisons

/--
The bytes of the static `lean_string_object` on the LP64 target: the little-endian fields of
`lean.h` at their offsets, then from offset 32 the flexible array member sized to the literal,
the UTF-8 bytes of `data` and a terminating zero.
-/
def StringObject.bytes (object : StringObject) : List UInt8 :=
  littleEndianBytes 4 object.referenceCount ++ littleEndianBytes 2 object.compactSize ++
    littleEndianBytes 1 object.other ++ littleEndianBytes 1 object.tag ++
    littleEndianBytes 8 object.size ++ littleEndianBytes 8 object.capacity ++
    littleEndianBytes 8 object.length ++ object.data.toUTF8.data.toList ++ [0]

/-- The `int8` initializers of the bytes `StringObject.bytes`. -/
def StringObject.initializers (object : StringObject) : List Clight.InitData :=
  object.bytes.map fun byte => .int8 (UInt32.ofNat byte.toNat)

/--
The initializers of a ground static: for a `lean_string_object` definition whose initializer
`StringObject.ofInitializer?` reads, the byte initializers `StringObject.initializers`.
-/
def groundInitializer? (definition : Surface.GlobalDefinition) :
    Option (List Clight.InitData) :=
  if definition.type = .named "lean_string_object" then
    (definition.initializer.bind StringObject.ofInitializer?).map StringObject.initializers
  else
    none

/--
`groundInitializer? definition` is `some initializers` exactly when `definition` has the type
`lean_string_object` and an initializer that `StringObject.ofInitializer?` reads as an object
`object` with `initializers = object.initializers`.
-/
theorem groundInitializer?_eq_some {definition : Surface.GlobalDefinition}
    {initializers : List Clight.InitData} :
    groundInitializer? definition = some initializers ↔
      definition.type = .named "lean_string_object" ∧
        ∃ initializer object, definition.initializer = some initializer ∧
          StringObject.ofInitializer? initializer = some object ∧
          initializers = object.initializers := by
  unfold groundInitializer?
  split
  · rename_i type_eq
    cases initializer_eq : definition.initializer with
    | none => simp [type_eq]
    | some initializer =>
        cases read : StringObject.ofInitializer? initializer with
        | none => simp [type_eq, read]
        | some object =>
            simp only [type_eq, Option.bind_some, read, Option.map_some, Option.some.injEq,
              true_and]
            constructor
            · intro initializers_eq
              exact ⟨initializer, object, rfl, read, initializers_eq.symm⟩
            · rintro ⟨_, object', rfl, read', initializers_eq⟩
              rw [read] at read'
              cases read'
              exact initializers_eq.symm
  · rename_i type_ne
    simp [type_ne]

/-! ### Static objects with addresses -/

/-- A pointer-sized word of a static object: a number below `2 ^ 64` or the address of `name`. -/
inductive GroundWord where
  | number (value : Nat)
  | address (name : String)
  deriving Repr

/--
`left ||| right` by structural recursion on the fuel `fuel`: the recursion of `Nat.bitwise or`, one bit of each number
per step, which is well-founded on the numbers. It equals `left ||| right` once `left ≤ fuel` (`orBitsFuel_eq`).
-/
def orBitsFuel : Nat → Nat → Nat → Nat
  | 0, _, right => right
  | fuel + 1, left, right =>
      if left = 0 then
        right
      else if right = 0 then
        left
      else
        let rest := orBitsFuel fuel (left / 2) (right / 2)
        if left % 2 = 1 || right % 2 = 1 then rest + rest + 1 else rest + rest

/-- The bitwise or of two numbers by structural recursion (`orBits_eq`). -/
def orBits (left right : Nat) : Nat :=
  orBitsFuel left left right

/-- `orBitsFuel` is the bitwise or once the fuel bounds the left number. -/
theorem orBitsFuel_eq :
    ∀ (fuel left right : Nat), left ≤ fuel → orBitsFuel fuel left right = left ||| right
  | 0, left, right, bound => by
      have : left = 0 := by omega
      subst this
      simp [orBitsFuel]
  | fuel + 1, left, right, bound => by
      show _ = Nat.bitwise or left right
      rw [Nat.bitwise]
      by_cases leftZero : left = 0
      · simp [orBitsFuel, leftZero]
      by_cases rightZero : right = 0
      · simp [orBitsFuel, leftZero, rightZero]
      simp only [orBitsFuel, leftZero, rightZero, ↓reduceIte]
      rw [orBitsFuel_eq fuel (left / 2) (right / 2) (by omega)]
      rfl

/-- `orBits` is the bitwise or. -/
theorem orBits_eq (left right : Nat) : orBits left right = left ||| right :=
  orBitsFuel_eq left left right (Nat.le_refl left)

set_option backward.match.sparseCases false in
/--
The `size_t` result of the binary operation `operation` on the numbers `left` and `right`:
addition, multiplication, left shift and bitwise or (the structural `orBits`, `orBits_eq`), when the exact
result is below `2 ^ 64`, so no `size_t` arithmetic wraps.
-/
def foldNumbers (operation : Surface.BinaryOperation) :
    Option GroundWord → Option GroundWord → Option GroundWord
  | some (.number left), some (.number right) =>
      let result? : Option Nat :=
        match operation with
        | .add => some (left + right)
        | .multiply => some (left * right)
        | .shiftLeft => if right < 64 then some (left * 2 ^ right) else none
        | .bitwiseOr => some (orBits left right)
        | _ => none
      match result? with
      | some result => if result < 2 ^ 64 then some (.number result) else none
      | none => none
  | _, _ => none

section ByteComparisons

attribute [local instance high] Utf8.decEq
attribute [-instance] String.instLinearOrderPackage

set_option backward.match.sparseCases false in
/--
The value of a constant expression of a static object initializer, with `sizeOf` the `sizeof`
of types: an integer literal below `2 ^ 64`, `sizeof(T)`, the `size_t` operations of
`foldNumbers`, a cast to a pointer type or (of a number) to `size_t`, `&name` of a global, and
`LEAN_SCALAR_PTR_LITERAL(b1, ..., b8)` of eight bytes, which `lean.h:3504` defines as the
little-endian word of the bytes on a 64-bit target.
-/
def constantWord (sizeOf : Surface.CType → Option Nat) : Surface.Expr → Option GroundWord
  | .integer value _ _ => if value < 2 ^ 64 then some (.number value) else none
  | .parenthesized value => constantWord sizeOf value
  | .cast (.pointer _) value => constantWord sizeOf value
  | .cast .size value =>
      match constantWord sizeOf value with
      | some (.number value) => some (.number value)
      | _ => none
  | .addressOf (.global name _) _ => some (.address name)
  | .sizeOf type .size => (sizeOf type).map .number
  | .binary operation left right .size =>
      foldNumbers operation (constantWord sizeOf left) (constantWord sizeOf right)
  | .binaryCompact operation left right .size =>
      foldNumbers operation (constantWord sizeOf left) (constantWord sizeOf right)
  | .call (.global "LEAN_SCALAR_PTR_LITERAL" _)
      [.integer b1 _ _, .integer b2 _ _, .integer b3 _ _, .integer b4 _ _,
        .integer b5 _ _, .integer b6 _ _, .integer b7 _ _, .integer b8 _ _] _ =>
      let bytes := [b1, b2, b3, b4, b5, b6, b7, b8]
      if bytes.all (· < 256) then
        some (.number (bytes.foldr (fun byte word => byte + 256 * word) 0))
      else
        none
  | _ => none

set_option backward.match.sparseCases false in
/--
`sizeof` on the LP64 target for the types of the constant expressions of static objects:
`size_t` and pointers have 8 bytes, and an object structure of `Objects.typeNames` has the size
that CompCert's layout functions give its composite (`Objects.compositeSize?`), with composite
names given by `identifier`.
-/
def surfaceSizeOf (identifier : String → Clight.Ident) : Surface.CType → Option Nat
  | .size => some 8
  | .pointer _ => some 8
  | .named name =>
      if Objects.typeNames.contains name then
        (Objects.compositeSize? identifier (identifier name)).map Int.toNat
      else
        none
  | _ => none

end ByteComparisons

/-- The `Init_int64` of a number, the `Init_addrof` at offset 0 of an address. -/
def GroundWord.initializer (identifier : String → Clight.Ident) : GroundWord → Clight.InitData
  | .number value => .int64 (UInt64.ofNat value)
  | .address name => .addressOf (identifier name) 0

/-- The header fields `m_rc`, `m_cs_sz`, `m_other` and `m_tag` of a static object. -/
structure ObjectHeader where
  /-- `m_rc`. -/
  referenceCount : Nat
  /-- `m_cs_sz`. -/
  compactSize : Nat
  /-- `m_other`. -/
  other : Nat
  /-- `m_tag`. -/
  tag : Nat
  deriving Repr

/-- Whether every field fits its field: `int` (nonnegative) and the bit fields of 16, 8 and 8 bits. -/
def ObjectHeader.fits (header : ObjectHeader) : Bool :=
  decide (header.referenceCount < 2 ^ 31) && decide (header.compactSize < 2 ^ 16) &&
    decide (header.other < 2 ^ 8) && decide (header.tag < 2 ^ 8)

/--
The header as CompCert lays it out: `Init_int32` of `m_rc`, then `Init_int32` of the carrier of
the bit fields, `m_cs_sz` in bits 0-15, `m_other` in bits 16-23 and `m_tag` in bits 24-31.
-/
def ObjectHeader.initializers (header : ObjectHeader) : List Clight.InitData :=
  [.int32 (UInt32.ofNat header.referenceCount),
    .int32 (UInt32.ofNat (header.compactSize + 2 ^ 16 * header.other + 2 ^ 24 * header.tag))]

/-- A static object of `emitGroundDecl` other than a string. -/
inductive GroundObject where
  /-- A `lean_ctor_object`: the header and the words of `m_objs`. -/
  | constructor (header : ObjectHeader) (objects : List GroundWord)
  /--
  A `lean_closure_object`: the header, the function `m_fun`, `m_arity`, `m_num_fixed` and the
  words of `m_objs`.
  -/
  | closure (header : ObjectHeader) (function : String) (arity fixed : Nat)
      (objects : List GroundWord)
  /-- A `lean_array_object`: the header, `m_size`, `m_capacity` and the words of `m_data`. -/
  | array (header : ObjectHeader) (size capacity : Nat) (elements : List GroundWord)
  /-- A `lean_sarray_object`: the header, `m_size`, `m_capacity` and the bytes of `m_data`. -/
  | byteArray (header : ObjectHeader) (size capacity : Nat) (bytes : List Nat)
  deriving Repr

/-- The `Init_space` up to the next multiple of 8 after `count` bytes, none at a multiple of 8. -/
def tailPadding (count : Nat) : List Clight.InitData :=
  if count % 8 = 0 then [] else [.space (Int.ofNat (8 - count % 8))]

/--
The Clight initializers of a static object on the LP64 target, at the offsets of the composites
of `Objects`: the header at 0, then `m_objs` at 8 for a constructor; `m_fun` at 8, `m_arity` at
16, `m_num_fixed` at 18, 4 bytes of padding and `m_objs` at 24 for a closure; `m_size` at 8,
`m_capacity` at 16 and `m_data` at 24 for an array, and for a byte array the bytes of `m_data`
and the tail padding to a multiple of 8, the alignment of the structure.
-/
def GroundObject.initializers (identifier : String → Clight.Ident) :
    GroundObject → List Clight.InitData
  | .constructor header objects =>
      header.initializers ++ objects.map (·.initializer identifier)
  | .closure header function arity fixed objects =>
      header.initializers ++
        [.addressOf (identifier function) 0, .int16 (UInt32.ofNat arity),
          .int16 (UInt32.ofNat fixed), .space 4] ++
        objects.map (·.initializer identifier)
  | .array header size capacity elements =>
      header.initializers ++ [.int64 (UInt64.ofNat size), .int64 (UInt64.ofNat capacity)] ++
        elements.map (·.initializer identifier)
  | .byteArray header size capacity bytes =>
      header.initializers ++ [.int64 (UInt64.ofNat size), .int64 (UInt64.ofNat capacity)] ++
        bytes.map (fun byte => .int8 (UInt32.ofNat byte)) ++ tailPadding bytes.length

set_option backward.match.sparseCases false in
/-- The elements of a brace-enclosed initializer list, in any layout. -/
def listItems? : Surface.Initializer → Option (List Surface.Initializer)
  | .list items => some items
  | .listWith _ items => some items
  | _ => none

set_option backward.match.sparseCases false in
/-- The word of an expression initializer (`constantWord`). -/
def expressionWord? (sizeOf : Surface.CType → Option Nat) :
    Surface.Initializer → Option GroundWord
  | .expression value => constantWord sizeOf value
  | _ => none

set_option backward.match.sparseCases false in
/-- The number of an expression initializer whose word is a number. -/
def expressionNumber? (sizeOf : Surface.CType → Option Nat)
    (initializer : Surface.Initializer) : Option Nat :=
  match expressionWord? sizeOf initializer with
  | some (.number value) => some value
  | _ => none

/-- The words of the elements of a brace-enclosed initializer list. -/
def listWords? (sizeOf : Surface.CType → Option Nat) (initializer : Surface.Initializer) :
    Option (List GroundWord) :=
  (listItems? initializer).bind (·.mapM (expressionWord? sizeOf))

section ByteComparisons

attribute [local instance high] Utf8.decEq
attribute [-instance] String.instLinearOrderPackage

set_option backward.match.sparseCases false in
/-- The header `{.m_rc = .., .m_cs_sz = .., .m_other = .., .m_tag = ..}`, when it fits. -/
def ObjectHeader.ofInitializer? (sizeOf : Surface.CType → Option Nat) :
    Surface.Initializer → Option ObjectHeader
  | .list [.designated "m_rc" referenceCount, .designated "m_cs_sz" compactSize,
      .designated "m_other" other, .designated "m_tag" tag] => do
      let header : ObjectHeader := {
        referenceCount := ← expressionNumber? sizeOf referenceCount
        compactSize := ← expressionNumber? sizeOf compactSize
        other := ← expressionNumber? sizeOf other
        tag := ← expressionNumber? sizeOf tag }
      if header.fits then some header else none
  | _ => none

end ByteComparisons

/-- `m_size` and `m_capacity` of an array or byte array. -/
def arrayCounts? (sizeOf : Surface.CType → Option Nat)
    (size capacity : Surface.Initializer) : Option (Nat × Nat) := do
  let size ← expressionNumber? sizeOf size
  let capacity ← expressionNumber? sizeOf capacity
  some (size, capacity)

section ByteComparisons

attribute [local instance high] Utf8.decEq
attribute [-instance] String.instLinearOrderPackage

set_option backward.match.sparseCases false in
/--
The static object of type `type` with the designated initializer `initializer`, as
`emitGroundDecl` prints it: its fields in the order of `lean.h`. The function `m_fun` of a
closure is the cast `(void*)f` of a function name `f`; its value is the address of `f` (a
function designator decays to its address, C11 6.3.2.1:4), and the cast is a constant only for a
function (C11 6.6:9). The bytes of a byte array are below 256.
-/
def GroundObject.ofInitializer? (sizeOf : Surface.CType → Option Nat) (type : String)
    (initializer : Surface.Initializer) : Option GroundObject :=
  match type, listItems? initializer with
  | "lean_ctor_object", some [.designated "m_header" header, .designated "m_objs" objects] => do
      some (.constructor (← ObjectHeader.ofInitializer? sizeOf header)
        (← listWords? sizeOf objects))
  | "lean_closure_object", some [.designated "m_header" header,
      .designated "m_fun" (.expression (.cast (.pointer .void) (.global function _))),
      .designated "m_arity" arity, .designated "m_num_fixed" fixed,
      .designated "m_objs" objects] => do
      let header ← ObjectHeader.ofInitializer? sizeOf header
      let arity ← expressionNumber? sizeOf arity
      let fixed ← expressionNumber? sizeOf fixed
      let objects ← listWords? sizeOf objects
      if arity < 2 ^ 16 && fixed < 2 ^ 16 then
        some (.closure header function arity fixed objects)
      else
        none
  | "lean_array_object", some [.designated "m_header" header, .designated "m_size" size,
      .designated "m_capacity" capacity, .designated "m_data" elements] => do
      let (size, capacity) ← arrayCounts? sizeOf size capacity
      some (.array (← ObjectHeader.ofInitializer? sizeOf header) size capacity
        (← listWords? sizeOf elements))
  | "lean_sarray_object", some [.designated "m_header" header, .designated "m_size" size,
      .designated "m_capacity" capacity, .designated "m_data" bytes] => do
      let (size, capacity) ← arrayCounts? sizeOf size capacity
      let bytes ← (← listItems? bytes).mapM (expressionNumber? sizeOf)
      if bytes.all (· < 256) then
        some (.byteArray (← ObjectHeader.ofInitializer? sizeOf header) size capacity bytes)
      else
        none
  | _, _ => none

end ByteComparisons

set_option backward.match.sparseCases false in
/--
The initializers of a static object or of a pointer to one, with composite and global names
given by `identifier`: for a definition of an object type with an initializer that
`GroundObject.ofInitializer?` reads, `GroundObject.initializers`; for a definition of a pointer
type initialized by a constant expression (`constantWord`), the initializer of its word.
-/
def objectInitializer? (identifier : String → Clight.Ident)
    (definition : Surface.GlobalDefinition) : Option (List Clight.InitData) :=
  match definition.type, definition.initializer with
  | .named type, some initializer =>
      (GroundObject.ofInitializer? (surfaceSizeOf identifier) type initializer).map
        (·.initializers identifier)
  | .pointer _, some (.expression value) =>
      (constantWord (surfaceSizeOf identifier) value).map fun word =>
        [word.initializer identifier]
  | _, _ => none

/--
The initializers `objectInitializer?` gives are those of a static object or the one initializer
of a word.
-/
theorem objectInitializer?_eq_some {identifier : String → Clight.Ident}
    {definition : Surface.GlobalDefinition} {initializers : List Clight.InitData}
    (initializer_eq : objectInitializer? identifier definition = some initializers) :
    (∃ object : GroundObject, initializers = object.initializers identifier) ∨
      ∃ word : GroundWord, initializers = [word.initializer identifier] := by
  unfold objectInitializer? at initializer_eq
  split at initializer_eq
  · obtain ⟨object, -, rfl⟩ := Option.map_eq_some_iff.mp initializer_eq
    exact .inl ⟨object, rfl⟩
  · obtain ⟨word, -, rfl⟩ := Option.map_eq_some_iff.mp initializer_eq
    exact .inr ⟨word, rfl⟩
  · cases initializer_eq

end CertiLean.EmitC.ToClight

/- Realized here, once, for the modules that use them (each would otherwise realize its own copy): the equation
lemmas of the definitions below (`eq_<n>`, with the `else_eq` lemmas of their `_sparseCasesOn_<n>` definitions). -/
attribute [local simp] CertiLean.EmitC.ToClight.GroundObject.initializers
  CertiLean.EmitC.ToClight.GroundWord.initializer CertiLean.EmitC.ToClight.ObjectHeader.initializers
