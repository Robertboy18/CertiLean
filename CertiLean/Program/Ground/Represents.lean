/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Program.Ground.ArrayObject
import CertiLean.Program.Ground.ByteArrayObject
import CertiLean.Program.Ground.ClosureObject
import CertiLean.ToClight.ObjectSizes

/-!
# Ground constants in the initial memory of a certified program

A data-only simple ground declaration `x` of Lean 4.35 is printed as static objects: strings
(`lean_string_object`), constructors (`lean_ctor_object`) whose object fields are boxed
scalars `lean_box(n)` or addresses `&l_y_value` of other statics, and arrays
(`lean_array_object`) whose elements are such words, closures (`lean_closure_object`) whose fixed
arguments are such words, byte arrays (`lean_sarray_object`), and the pointer
`l_x = (const lean_object*)&l_x_value`. `GroundValue` is the value such a graph of statics denotes
in Lean's object layout: a boxed scalar, a string, a constructor with its tag, its object fields
and the words of its `size_t` fields and scalar area (`ctorLayoutExt`), an array with its
elements, a closure with the C name of its code, its arity and its fixed arguments, or a byte
array with its bytes.

`GroundRepresents memory environment word value` says that the 64-bit word `word` represents
`value` in `memory`, the code of a closure being the block of its symbol in `environment`: an odd
word `2 * n + 1` for the boxed scalar `n`; for a string, a pointer to offset 0 of
a valid block that holds the bytes of a `lean_string_object` with `m_rc = 0`, the string tag, and
`m_size`, `m_capacity` and `m_length` of the literal; for a constructor, a pointer to offset 0 of
a valid block that holds `m_rc = 0`, the carrier of `m_cs_sz`, `m_other` (the number of object
fields) and `m_tag` (the tag), each object field at offset `8 + 8 * i` representing the field
value, and the scalar words after the object fields; for an array, a pointer to offset 0 of a valid
block that holds `m_rc = 0`, a carrier with `m_other = 0` and the array tag, `m_size` and
`m_capacity` the number of elements, and each element at offset `24 + 8 * i` representing its
value; for a closure, a pointer to offset 0 of a valid block that holds `m_rc = 0`, a carrier with
`m_other = 0` and the closure tag, the pointer to offset 0 of the block of the symbol of its code at
offset 8, `m_arity` and `m_num_fixed` as unsigned 16-bit integers at offsets 16 and 18, and each
fixed argument at offset `24 + 8 * i` representing its value; for a byte array, a pointer to
offset 0 of a valid block that holds `m_rc = 0`, a carrier with `m_other = 1` (the size of an
element) and the scalar array tag, `m_size` and `m_capacity` the number of bytes, and byte `i` at
offset `24 + i` as an unsigned 8-bit integer.

`groundValue? items fuel name` reads the value of the static `name` from the items `items`,
following addresses at most `fuel` times; `pointerGroundValue?` reads it from the pointer `l_x`.
The theorems prove, for every program, every static and every list of items of the certified
translation unit (all of them, or those at given indices, so that a read need not search the
whole unit): in the initial memory of an LP64 complete-program certificate, the block of a
static that `groundValue?` reads from those items holds a
representation of the value it reads (`Certificate.groundValue?_represents`), and the block of a
pointer `l_x` that `pointerGroundValue?` reads holds a word that represents it
(`Certificate.pointerGroundValue?_represents`).

What is proved is about the C that the certificate lowers: the reader runs on the certified
translation unit itself. What is not proved here: that the value `groundValue?` reads is the
value of the Lean term `x`. That is the meaning of Lean's `SimpleGroundExpr` of `x`
(`detectSimpleGround`, the layout of `ctorLayoutExt`), which the transparent emitter prints
(`Direct.groundValueItems`, checked against Lean's `EmitC` by `check_bridge`); the tests in
`CertiLeanTest/Program/Ground.lean` check, on recorded 4.35 output, that the reader gives the
value of the Lean term in that layout. For a type with a `GroundLayout` instance
(`Program.Ground.Layout`, the specification of that layout), the ground route checks it per
constant in the kernel (`x.certified.groundLayout : GroundLayout.layout x = V`, by `rfl`).
-/

namespace CertiLean.EmitC.ToClight

/--
A Lean value as the static objects of Lean 4.35 lay it out: a boxed scalar `lean_box(value)`,
a string with the literal `data`, a constructor with the tag `tag`, the object fields
`objects` and the 64-bit words `scalarWords` of its `size_t` fields and scalar area, an array
with the elements `elements`, or a closure of the C function `function` of arity `arity` with the
fixed arguments `fixed`, or a byte array with the bytes `bytes`.
-/
inductive GroundValue where
  /-- The boxed scalar `lean_box(value)`. -/
  | boxed (value : Nat)
  /-- A string with the literal `data`. -/
  | string (data : String)
  /-- A constructor: its tag, its object fields and the words after its object fields. -/
  | constructor (tag : Nat) (objects : List GroundValue) (scalarWords : List Nat)
  /-- An array with the elements `elements`. -/
  | array (elements : List GroundValue)
  /-- A closure of the C function `function` of arity `arity` with the fixed arguments `fixed`. -/
  | closure (function : String) (arity : Nat) (fixed : List GroundValue)
  /-- A byte array with the bytes `bytes`. -/
  | byteArray (bytes : List Nat)
  deriving Repr

/--
The first global definition named `name` among the items `items`. Names are compared by the bytes
of their UTF-8 encodings, the last byte first: the statics of a module are named after the module
and the declaration that uses them and differ near their end, so in the kernel two different
names differ in one of their last bytes, and the kernel reverses the bytes of each name once.
Compared from the first byte, every comparison would walk the common prefix. The compiled code
runs `findGlobalDefinitionByName?` in place of it.
-/
def findGlobalDefinition? (items : List Surface.ExternalItem) (name : String) :
    Option Surface.GlobalDefinition :=
  items.findSome? fun
    | .globalDefinition definition =>
        if definition.name.toByteArray.data.toList.reverse =
            name.toByteArray.data.toList.reverse then
          some definition
        else
          none
    | _ => none

/-- The definition `findGlobalDefinition?` finds is an item named `name`. -/
theorem findGlobalDefinition?_eq_some {items : List Surface.ExternalItem} {name : String}
    {definition : Surface.GlobalDefinition}
    (found : findGlobalDefinition? items name = some definition) :
    .globalDefinition definition ∈ items ∧ definition.name = name := by
  obtain ⟨item, member, item_eq⟩ := List.exists_of_findSome?_eq_some found
  cases item with
  | globalDefinition candidate =>
      by_cases bytes_eq : candidate.name.toByteArray.data.toList.reverse =
          name.toByteArray.data.toList.reverse
      · simp only [bytes_eq, ↓reduceIte, Option.some.injEq] at item_eq
        subst item_eq
        exact ⟨member, String.toByteArray_inj.mp
          (ByteArray.ext (Array.toList_inj.mp (List.reverse_inj.mp bytes_eq)))⟩
      · simp only [bytes_eq, ↓reduceIte, reduceCtorEq] at item_eq
  | _ => simp at item_eq

/--
`findGlobalDefinition?` with the names compared by `String` equality, which the compiled code runs
in place of `findGlobalDefinition?` (`findGlobalDefinition?_eq_byName`, `@[csimp]`): compiled code
compares two strings in place, where `findGlobalDefinition?` would build the reversed byte lists of
both names again at every comparison. The kernel evaluates `findGlobalDefinition?`.
-/
def findGlobalDefinitionByName? (items : List Surface.ExternalItem) (name : String) :
    Option Surface.GlobalDefinition :=
  items.findSome? fun
    | .globalDefinition definition => if definition.name = name then some definition else none
    | _ => none

/-- `findGlobalDefinition?` is `findGlobalDefinitionByName?`: two names are equal exactly when the
reversed lists of their UTF-8 bytes are. -/
@[csimp] theorem findGlobalDefinition?_eq_byName :
    @findGlobalDefinition? = @findGlobalDefinitionByName? := by
  funext items name
  unfold findGlobalDefinition? findGlobalDefinitionByName?
  congr 1
  funext item
  cases item with
  | globalDefinition definition =>
      dsimp only
      by_cases names_eq : definition.name = name
      · have bytes_eq : definition.name.toByteArray.data.toList.reverse =
            name.toByteArray.data.toList.reverse := by
          rw [names_eq]
        rw [if_pos bytes_eq, if_pos names_eq]
      · have bytes_ne : ¬definition.name.toByteArray.data.toList.reverse =
            name.toByteArray.data.toList.reverse := fun bytes_eq =>
          names_eq (String.toByteArray_inj.mp
            (ByteArray.ext (Array.toList_inj.mp (List.reverse_inj.mp bytes_eq))))
        rw [if_neg bytes_ne, if_neg names_eq]
  | _ => rfl

/--
Whether a string object is a ground string of Lean 4.35: `m_rc = 0`, `m_cs_sz = 0`,
`m_other = 0`, the string tag of `lean.h`, `m_size` and `m_capacity` the UTF-8 size of the
literal with its zero, `m_length` the number of its characters, and the end `32 + m_size` of the
object below `2 ^ 64`.
-/
def StringObject.isGround (object : StringObject) : Bool :=
  object.referenceCount == 0 && object.compactSize == 0 && object.other == 0 &&
    object.tag == LeanHeader.constants.stringTag &&
    object.size == object.data.utf8ByteSize + 1 && object.capacity == object.size &&
    object.length == object.data.length && decide (32 + object.size < 2 ^ 64)

/--
The value of an object field word: the boxed scalar `n` for the odd number `2 * n + 1`, and
`valueOf name` for the address of `name`.
-/
def GroundValue.ofField? (valueOf : String → Option GroundValue) :
    GroundWord → Option GroundValue
  | .number word => if word % 2 = 1 then some (.boxed (word / 2)) else none
  | .address name => valueOf name

/-- The number of a word, none for an address. -/
def GroundWord.number? : GroundWord → Option Nat
  | .number word => some word
  | .address _ => none

/--
The value of the static `name` among the items `items`, following addresses of object fields at
most `fuel` times: for a `lean_string_object` that `StringObject.ofInitializer?` reads as a
ground string, the string; for a `lean_ctor_object` that `GroundObject.ofInitializer?` reads with
`m_rc = 0` and `m_other` object fields, the constructor with tag `m_tag`, the values of its
first `m_other` words and the numbers of the remaining words; for a `lean_array_object` that it
reads with `m_rc = 0`, `m_other = 0`, the array tag, `m_size` the number of words of `m_data` and
`m_capacity = m_size`, the array of the values of those words; for a `lean_closure_object` that it
reads with `m_rc = 0`, `m_other = 0`, the closure tag, `m_num_fixed` the number of words of
`m_objs` and `m_arity` and `m_num_fixed` below `2 ^ 16`, the closure of its code with its arity
and the values of those words; for a `lean_sarray_object` that it reads with `m_rc = 0`,
`m_other = 1`, the scalar array tag, `m_size` the number of bytes of `m_data` and
`m_capacity = m_size`, the byte array of those bytes. Initializers are decoded with the sizes of
`objectSizeOf`, which is `surfaceSizeOf LP64ClightContext.sourceIdentifier`
(`surfaceSizeOf_sourceIdentifier`) without the layout of the object composites.
-/
def groundValue? (items : List Surface.ExternalItem) : Nat → String → Option GroundValue
  | 0, _ => none
  | fuel + 1, name =>
      match findGlobalDefinition? items name with
      | none => none
      | some definition =>
          match definition.initializer with
          | none => none
          | some initializer =>
              if definition.type = .named "lean_string_object" then
                match StringObject.ofInitializer? initializer with
                | some object => if object.isGround then some (.string object.data) else none
                | none => none
              else if definition.type = .named "lean_ctor_object" then
                match GroundObject.ofInitializer? objectSizeOf
                    "lean_ctor_object" initializer with
                | some (.constructor header objects) =>
                    if header.referenceCount = 0 ∧ header.other ≤ objects.length then
                      match (objects.take header.other).mapM
                          (GroundValue.ofField? (groundValue? items fuel)),
                        (objects.drop header.other).mapM GroundWord.number? with
                      | some fields, some scalarWords =>
                          some (.constructor header.tag fields scalarWords)
                      | _, _ => none
                    else
                      none
                | _ => none
              else if definition.type = .named "lean_array_object" then
                match GroundObject.ofInitializer? objectSizeOf
                    "lean_array_object" initializer with
                | some (.array header size capacity elements) =>
                    if header.referenceCount = 0 ∧ header.other = 0 ∧
                        header.tag = LeanHeader.constants.arrayTag ∧ size = elements.length ∧
                        capacity = size then
                      match elements.mapM (GroundValue.ofField? (groundValue? items fuel)) with
                      | some values => some (.array values)
                      | none => none
                    else
                      none
                | _ => none
              else if definition.type = .named "lean_closure_object" then
                match GroundObject.ofInitializer? objectSizeOf
                    "lean_closure_object" initializer with
                | some (.closure header function arity fixed objects) =>
                    if header.referenceCount = 0 ∧ header.other = 0 ∧
                        header.tag = LeanHeader.constants.closureTag ∧ fixed = objects.length ∧
                        arity < 2 ^ 16 ∧ fixed < 2 ^ 16 then
                      match objects.mapM (GroundValue.ofField? (groundValue? items fuel)) with
                      | some values => some (.closure function arity values)
                      | none => none
                    else
                      none
                | _ => none
              else if definition.type = .named "lean_sarray_object" then
                match GroundObject.ofInitializer? objectSizeOf
                    "lean_sarray_object" initializer with
                | some (.byteArray header size capacity bytes) =>
                    if header.referenceCount = 0 ∧ header.other = 1 ∧
                        header.tag = LeanHeader.constants.scalarArrayTag ∧ size = bytes.length ∧
                        capacity = size then
                      some (.byteArray bytes)
                    else
                      none
                | _ => none
              else
                none

/--
The value of the ground constant whose pointer global is `name` among the items `items`: for a
pointer global whose initializer `constantWord` reads (with the sizes of `objectSizeOf`) as the
address of a static, the value of the static (`groundValue?`).
-/
def pointerGroundValue? (items : List Surface.ExternalItem) (fuel : Nat) (name : String) :
    Option GroundValue :=
  match findGlobalDefinition? items name with
  | none => none
  | some definition =>
      match definition.type, definition.initializer with
      | .pointer _, some (.expression value) =>
          match constantWord objectSizeOf value with
          | some (.address target) => groundValue? items fuel target
          | _ => none
      | _, _ => none

/-- An item at one of the indices `indices` of `items` is an item of `items`. -/
theorem mem_of_mem_filterMap_getElem? {α : Type} {items : List α} {indices : List Nat} {item : α}
    (member : item ∈ indices.filterMap fun index => items[index]?) : item ∈ items := by
  obtain ⟨_, -, found⟩ := List.mem_filterMap.mp member
  exact List.mem_of_getElem? found

end CertiLean.EmitC.ToClight

namespace CertiLean.CompCert.V318.Concrete.Global

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Memory
open CertiLean.EmitC
open CertiLean.EmitC.ToClight (GroundValue)

mutual

/--
`GroundRepresents memory environment word value`: the 64-bit word `word` represents the ground
value `value` in `memory`, the code of a closure being the block of its symbol in `environment`.
A boxed scalar `n` is the odd word `2 * n + 1` (`lean_box`). A string is a pointer
to offset 0 of a valid block that holds the bytes `StringObject.bytes` of a ground string object
(`StringObject.isGround`) with the literal. A constructor is a pointer to offset 0 of a valid
block that holds `m_rc = 0` at offset 0, at offset 4 the carrier of `m_cs_sz`, `m_other`, the
number of object fields, and `m_tag`, the tag, then from offset 8 the words of the object fields,
each representing its value, and after them the scalar words. An array is a pointer to offset 0
of a valid block that holds `m_rc = 0` at offset 0, at offset 4 the carrier of `m_cs_sz`,
`m_other = 0` and the array tag, `m_size` and `m_capacity` at offsets 8 and 16, both the number
of elements, and from offset 24 the words of the elements, each representing its value. A closure
is a pointer to offset 0 of a valid block that holds `m_rc = 0` at offset 0, at offset 4 the
carrier of `m_cs_sz`, `m_other = 0` and the closure tag, at offset 8 the pointer to offset 0 of
the block of the symbol of its code in `environment`, at offsets 16 and 18 `m_arity` and
`m_num_fixed`, the number of fixed arguments, as unsigned 16-bit integers, and from offset 24 the
words of the fixed arguments, each representing its value. A byte array is a pointer to offset 0
of a valid block that holds `m_rc = 0` at offset 0, at offset 4 the carrier of `m_cs_sz`,
`m_other = 1` and the scalar array tag, `m_size` and `m_capacity` at offsets 8 and 16, both the
number of bytes, and byte `i` at offset `24 + i` as an unsigned 8-bit integer.
-/
inductive GroundRepresents (memory : State) (environment : Environment) :
    Value → GroundValue → Prop where
  /-- The boxed scalar `lean_box(value)`. -/
  | boxed (value : Nat) :
      GroundRepresents memory environment (.long (UInt64.ofNat (2 * value + 1))) (.boxed value)
  /-- A ground string object. -/
  | string (block : Block) (object : ToClight.StringObject) (valid : memory.validBlock block)
      (ground : object.isGround = true) (bytes : BytesReadback memory block object.bytes) :
      GroundRepresents memory environment (.pointer block (Offset.ofInt 0)) (.string object.data)
  /-- A constructor object. -/
  | constructor (block : Block) (tag compactSize : Nat) (objects : List GroundValue)
      (scalarWords : List Nat) (valid : memory.validBlock block)
      (referenceCount : memory.load .int32 block 0 = some (.int 0))
      (carrier : memory.load .int32 block 4 =
        some (.int (UInt32.ofNat (compactSize + 2 ^ 16 * objects.length + 2 ^ 24 * tag))))
      (fields : FieldsRepresent memory environment block 8 objects)
      (scalars : ∀ index (bound : index < scalarWords.length),
        memory.load .int64 block (8 + 8 * ((objects.length + index : Nat) : Int)) =
          some (.long (UInt64.ofNat scalarWords[index]))) :
      GroundRepresents memory environment (.pointer block (Offset.ofInt 0))
        (.constructor tag objects scalarWords)
  /-- An array object. -/
  | array (block : Block) (compactSize : Nat) (elements : List GroundValue)
      (valid : memory.validBlock block)
      (referenceCount : memory.load .int32 block 0 = some (.int 0))
      (carrier : memory.load .int32 block 4 =
        some (.int (UInt32.ofNat (compactSize + 2 ^ 24 * LeanHeader.constants.arrayTag))))
      (size : memory.load .int64 block 8 = some (.long (UInt64.ofNat elements.length)))
      (capacity : memory.load .int64 block 16 = some (.long (UInt64.ofNat elements.length)))
      (fields : FieldsRepresent memory environment block 24 elements) :
      GroundRepresents memory environment (.pointer block (Offset.ofInt 0)) (.array elements)
  /-- A closure object. -/
  | closure (block target : Block) (compactSize : Nat) (function : String) (arity : Nat)
      (fixed : List GroundValue) (valid : memory.validBlock block)
      (referenceCount : memory.load .int32 block 0 = some (.int 0))
      (carrier : memory.load .int32 block 4 =
        some (.int (UInt32.ofNat (compactSize + 2 ^ 24 * LeanHeader.constants.closureTag))))
      (symbol : environment.findSymbol (LP64ClightContext.sourceIdentifier function) = some target)
      (code : memory.load .int64 block 8 = some (.pointer target (Offset.ofInt 0)))
      (arityField : memory.load .int16Unsigned block 16 = some (.int (UInt32.ofNat arity)))
      (fixedCount : memory.load .int16Unsigned block 18 =
        some (.int (UInt32.ofNat fixed.length)))
      (fields : FieldsRepresent memory environment block 24 fixed) :
      GroundRepresents memory environment (.pointer block (Offset.ofInt 0))
        (.closure function arity fixed)
  /-- A byte array object. -/
  | byteArray (block : Block) (compactSize : Nat) (bytes : List Nat)
      (valid : memory.validBlock block)
      (referenceCount : memory.load .int32 block 0 = some (.int 0))
      (carrier : memory.load .int32 block 4 = some (.int (UInt32.ofNat
        (compactSize + 2 ^ 16 + 2 ^ 24 * LeanHeader.constants.scalarArrayTag))))
      (size : memory.load .int64 block 8 = some (.long (UInt64.ofNat bytes.length)))
      (capacity : memory.load .int64 block 16 = some (.long (UInt64.ofNat bytes.length)))
      (data : ∀ index (bound : index < bytes.length),
        memory.load .int8Unsigned block (24 + (index : Int)) =
          some (.int (UInt32.ofNat bytes[index]))) :
      GroundRepresents memory environment (.pointer block (Offset.ofInt 0)) (.byteArray bytes)

/--
`FieldsRepresent memory environment block offset values`: the 64-bit words of `block` from
`offset` in steps of 8 represent the values `values`, readable.
-/
inductive FieldsRepresent (memory : State) (environment : Environment) :
    Block → Int → List GroundValue → Prop where
  /-- No fields. -/
  | nil (block : Block) (offset : Int) : FieldsRepresent memory environment block offset []
  /-- A field that represents `value`, then the fields of `values`. -/
  | cons (block : Block) (offset : Int) (word : Value) (value : GroundValue)
      (values : List GroundValue) (load : memory.load .int64 block offset = some word)
      (head : GroundRepresents memory environment word value)
      (tail : FieldsRepresent memory environment block (offset + 8) values) :
      FieldsRepresent memory environment block offset (value :: values)

end

/-- A list of words whose numbers `GroundWord.number?` reads is the list of those numbers. -/
theorem mapM_number?_eq_some :
    ∀ {words : List ToClight.GroundWord} {numbers : List Nat},
      words.mapM ToClight.GroundWord.number? = some numbers →
        words = numbers.map ToClight.GroundWord.number
  | [], numbers, mapped => by
      simp only [List.mapM_nil, pure, Option.some.injEq] at mapped
      subst mapped
      rfl
  | word :: words, numbers, mapped => by
      rw [List.mapM_cons] at mapped
      cases word with
      | address name => simp [ToClight.GroundWord.number?] at mapped
      | number value =>
          cases tail_eq : words.mapM ToClight.GroundWord.number? with
          | none => simp [ToClight.GroundWord.number?, tail_eq] at mapped
          | some tail =>
              simp only [ToClight.GroundWord.number?, tail_eq, Option.bind_some, pure, Option.some.injEq, bind] at mapped
              subst mapped
              simp [mapM_number?_eq_some tail_eq]

/-- `mapM` in `Option` keeps the length of the list. -/
theorem length_of_mapM_eq_some {α β : Type} {f : α → Option β} :
    ∀ {inputs : List α} {outputs : List β}, inputs.mapM f = some outputs →
      outputs.length = inputs.length
  | [], outputs, mapped => by
      simp only [List.mapM_nil, pure, Option.some.injEq] at mapped
      subst mapped
      rfl
  | input :: inputs, outputs, mapped => by
      rw [List.mapM_cons] at mapped
      cases head_eq : f input with
      | none => simp [head_eq] at mapped
      | some head =>
          cases tail_eq : inputs.mapM f with
          | none => simp [head_eq, tail_eq] at mapped
          | some tail =>
              simp only [head_eq, tail_eq, Option.bind_some, pure,
                Option.some.injEq, bind] at mapped
              subst mapped
              simp [length_of_mapM_eq_some tail_eq]

/--
Words from `offset` that `GroundWordReadback` reads, whose values `GroundValue.ofField?` reads
with a reader `valueOf` whose values the blocks of their statics represent, represent those
values (`FieldsRepresent`).
-/
theorem fieldsRepresent_of_mapM {memory : State} {environment : Environment} {block : Block}
    {valueOf : String → Option GroundValue}
    (represents : ∀ name value, valueOf name = some value →
      ∃ target, environment.findSymbol (LP64ClightContext.sourceIdentifier name) = some target ∧
        GroundRepresents memory environment (.pointer target (Offset.ofInt 0)) value) :
    ∀ (words : List ToClight.GroundWord) (offset : Int) (fields : List GroundValue),
      (∀ index (bound : index < words.length),
        GroundWordReadback memory environment LP64ClightContext.sourceIdentifier block
          (offset + 8 * (index : Int)) words[index]) →
      words.mapM (GroundValue.ofField? valueOf) = some fields →
        FieldsRepresent memory environment block offset fields
  | [], offset, fields, _, mapped => by
      simp only [List.mapM_nil, pure, Option.some.injEq] at mapped
      subst mapped
      exact .nil block offset
  | word :: words, offset, fields, readback, mapped => by
      rw [List.mapM_cons] at mapped
      cases head_eq : GroundValue.ofField? valueOf word with
      | none => simp [head_eq] at mapped
      | some head =>
          cases tail_eq : words.mapM (GroundValue.ofField? valueOf) with
          | none => simp [head_eq, tail_eq] at mapped
          | some tail =>
              simp only [head_eq, tail_eq, Option.bind_some, pure,
                Option.some.injEq, bind] at mapped
              subst mapped
              have tailRepresents :=
                fieldsRepresent_of_mapM represents words (offset + 8) tail
                  (fun index bound => by
                    have read := readback (index + 1) (by simp; omega)
                    have offset_eq :
                        offset + 8 * ((index + 1 : Nat) : Int) = offset + 8 + 8 * (index : Int) := by
                      omega
                    rw [offset_eq] at read
                    simpa using read)
                  tail_eq
              have headRead := readback 0 (by simp)
              rw [show offset + 8 * ((0 : Nat) : Int) = offset by omega] at headRead
              simp only [List.getElem_cons_zero] at headRead
              cases word with
              | number value =>
                  unfold GroundValue.ofField? at head_eq
                  by_cases odd : value % 2 = 1
                  · simp only [odd, ↓reduceIte, Option.some.injEq] at head_eq
                    subst head_eq
                    have value_eq : 2 * (value / 2) + 1 = value := by omega
                    refine .cons block offset _ _ tail headRead ?_ tailRepresents
                    rw [← value_eq]
                    simpa only [value_eq] using
                      GroundRepresents.boxed (memory := memory) (environment := environment)
                        (value / 2)
                  · simp [odd] at head_eq
              | address name =>
                  obtain ⟨target, symbol, load⟩ := headRead
                  obtain ⟨target', symbol', headRepresents⟩ := represents name head head_eq
                  rw [symbol] at symbol'
                  cases symbol'
                  exact .cons block offset _ _ tail load headRepresents tailRepresents

end CertiLean.CompCert.V318.Concrete.Global

namespace CertiLean.EmitC.Program

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Global
open CertiLean.EmitC
open CertiLean.EmitC.ToClight (GroundValue groundValue? pointerGroundValue?)

/--
The ground statics of Lean 4.35 in the initial memory of an LP64 complete-program certificate:
for every list `candidates` of items of the certified translation unit (the items of the unit,
or those at given indices, `ToClight.mem_of_mem_filterMap_getElem?`) and every static `name`
whose value `groundValue?` reads from `candidates` (a ground string, a constructor whose
object fields are boxed scalars or addresses of such statics, an array or a closure of such
words, or a byte array), the identifier of `name` has a block in the initial memory of the
certified program, and the pointer to offset 0 of that block represents the value
(`GroundRepresents`).
-/
theorem Certificate.groundValue?_represents
    {moduleName : Lean.Name}
    {declarationNames : Array Lean.Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certificate :
      Certificate moduleName declarationNames output
        resolved runtime LP64ClightContext.context header main)
    {memory : Memory.State}
    (initialized : initialMemory certificate.program = some memory)
    {candidates : List Surface.ExternalItem}
    (subset : ∀ item ∈ candidates, item ∈ certificate.surfaceUnit.items) :
    ∀ (fuel : Nat) (name : String) (value : GroundValue),
      groundValue? candidates fuel name = some value →
        ∃ block,
          (ofProgram certificate.program).findSymbol (LP64ClightContext.sourceIdentifier name) =
            some block ∧
          GroundRepresents memory (ofProgram certificate.program)
            (.pointer block (Offset.ofInt 0)) value := by
  intro fuel
  induction fuel with
  | zero =>
      intro name value read
      simp [groundValue?] at read
  | succ fuel inductionHypothesis =>
      intro name value read
      unfold groundValue? at read
      simp only [← ToClight.surfaceSizeOf_sourceIdentifier] at read
      cases found : ToClight.findGlobalDefinition? candidates name with
      | none => simp [found] at read
      | some definition =>
          obtain ⟨member, name_eq⟩ := ToClight.findGlobalDefinition?_eq_some found
          replace member := subset _ member
          subst name_eq
          cases initializer_eq : definition.initializer with
          | none => simp [found, initializer_eq] at read
          | some initializer =>
              simp only [found, initializer_eq] at read
              by_cases string_eq : definition.type = .named "lean_string_object"
              · rw [ite_eq_left string_eq] at read
                cases object_eq : ToClight.StringObject.ofInitializer? initializer with
                | none => simp [object_eq] at read
                | some object =>
                    simp only [object_eq] at read
                    by_cases ground : object.isGround = true
                    · simp only [ground, ↓reduceIte, Option.some.injEq] at read
                      subst read
                      obtain ⟨identifier, block, identifier_eq, symbol, valid, bytes⟩ :=
                        certificate.groundStringObject_bytesReadback initialized member string_eq
                          initializer_eq object_eq
                      cases identifier_eq
                      exact ⟨block, symbol, .string block object valid ground bytes⟩
                    · simp [ground] at read
              · rw [ite_eq_right string_eq] at read
                by_cases constructor_eq : definition.type = .named "lean_ctor_object"
                · rw [ite_eq_left constructor_eq] at read
                  cases object_eq : ToClight.GroundObject.ofInitializer?
                      (ToClight.surfaceSizeOf LP64ClightContext.sourceIdentifier)
                      "lean_ctor_object" initializer with
                  | none => simp [object_eq] at read
                  | some object =>
                      cases object with
                      | closure => simp [object_eq] at read
                      | array => simp [object_eq] at read
                      | byteArray => simp [object_eq] at read
                      | constructor objectHeader objects =>
                          simp only [object_eq] at read
                          by_cases conditions :
                              objectHeader.referenceCount = 0 ∧ objectHeader.other ≤ objects.length
                          · rw [ite_eq_left conditions] at read
                            cases fields_eq : (objects.take objectHeader.other).mapM
                                (GroundValue.ofField?
                                  (groundValue? candidates fuel)) with
                            | none => simp [fields_eq] at read
                            | some fields =>
                                cases scalars_eq :
                                    (objects.drop objectHeader.other).mapM
                                      ToClight.GroundWord.number? with
                                | none => simp [fields_eq, scalars_eq] at read
                                | some scalarWords =>
                                    simp only [fields_eq, scalars_eq, Option.some.injEq] at read
                                    subst read
                                    exact constructorRepresents certificate initialized
                                      inductionHypothesis member constructor_eq initializer_eq
                                      object_eq conditions fields_eq scalars_eq
                          · rw [ite_eq_right conditions] at read
                            cases read
                · rw [ite_eq_right constructor_eq] at read
                  by_cases array_eq : definition.type = .named "lean_array_object"
                  · rw [ite_eq_left array_eq] at read
                    cases object_eq : ToClight.GroundObject.ofInitializer?
                        (ToClight.surfaceSizeOf LP64ClightContext.sourceIdentifier)
                        "lean_array_object" initializer with
                    | none => simp [object_eq] at read
                    | some object =>
                        cases object with
                        | constructor => simp [object_eq] at read
                        | closure => simp [object_eq] at read
                        | byteArray => simp [object_eq] at read
                        | array objectHeader size capacity elements =>
                            simp only [object_eq] at read
                            by_cases conditions : objectHeader.referenceCount = 0 ∧
                                objectHeader.other = 0 ∧
                                objectHeader.tag = LeanHeader.constants.arrayTag ∧
                                size = elements.length ∧ capacity = size
                            · rw [ite_eq_left conditions] at read
                              cases values_eq : elements.mapM
                                  (GroundValue.ofField? (groundValue? candidates fuel)) with
                              | none => simp [values_eq] at read
                              | some values =>
                                  simp only [values_eq, Option.some.injEq] at read
                                  subst read
                                  exact arrayRepresents certificate initialized
                                    inductionHypothesis member array_eq initializer_eq object_eq
                                    conditions values_eq
                            · rw [ite_eq_right conditions] at read
                              cases read
                  · rw [ite_eq_right array_eq] at read
                    by_cases closure_eq : definition.type = .named "lean_closure_object"
                    · rw [ite_eq_left closure_eq] at read
                      cases object_eq : ToClight.GroundObject.ofInitializer?
                          (ToClight.surfaceSizeOf LP64ClightContext.sourceIdentifier)
                          "lean_closure_object" initializer with
                      | none => simp [object_eq] at read
                      | some object =>
                          cases object with
                          | constructor => simp [object_eq] at read
                          | array => simp [object_eq] at read
                          | byteArray => simp [object_eq] at read
                          | closure objectHeader function arity fixed objects =>
                              simp only [object_eq] at read
                              by_cases conditions : objectHeader.referenceCount = 0 ∧
                                  objectHeader.other = 0 ∧
                                  objectHeader.tag = LeanHeader.constants.closureTag ∧
                                  fixed = objects.length ∧ arity < 2 ^ 16 ∧ fixed < 2 ^ 16
                              · rw [ite_eq_left conditions] at read
                                cases values_eq : objects.mapM
                                    (GroundValue.ofField? (groundValue? candidates fuel)) with
                                | none => simp [values_eq] at read
                                | some values =>
                                    simp only [values_eq, Option.some.injEq] at read
                                    subst read
                                    exact closureRepresents certificate initialized
                                      inductionHypothesis member closure_eq initializer_eq
                                      object_eq conditions values_eq
                              · rw [ite_eq_right conditions] at read
                                cases read
                    · rw [ite_eq_right closure_eq] at read
                      by_cases byteArray_eq : definition.type = .named "lean_sarray_object"
                      · rw [ite_eq_left byteArray_eq] at read
                        cases object_eq : ToClight.GroundObject.ofInitializer?
                            (ToClight.surfaceSizeOf LP64ClightContext.sourceIdentifier)
                            "lean_sarray_object" initializer with
                        | none => simp [object_eq] at read
                        | some object =>
                            cases object with
                            | constructor => simp [object_eq] at read
                            | closure => simp [object_eq] at read
                            | array => simp [object_eq] at read
                            | byteArray objectHeader size capacity bytes =>
                                simp only [object_eq] at read
                                by_cases conditions : objectHeader.referenceCount = 0 ∧
                                    objectHeader.other = 1 ∧
                                    objectHeader.tag = LeanHeader.constants.scalarArrayTag ∧
                                    size = bytes.length ∧ capacity = size
                                · rw [ite_eq_left conditions, Option.some.injEq] at read
                                  subst read
                                  obtain ⟨identifier, block, identifier_eq, symbol, valid,
                                      referenceCount, carrier, sized, capacityLoad, data⟩ :=
                                    certificate.groundByteArrayObject_readback initialized member
                                      byteArray_eq initializer_eq object_eq
                                  cases identifier_eq
                                  obtain ⟨referenceCount_eq, other_eq, tag_eq, size_eq,
                                    capacity_eq⟩ := conditions
                                  refine ⟨block, symbol, .byteArray block objectHeader.compactSize
                                    bytes valid ?_ ?_ ?_ ?_ data⟩
                                  · rw [referenceCount_eq] at referenceCount
                                    exact referenceCount
                                  · rw [show objectHeader.carrier = objectHeader.compactSize +
                                        2 ^ 16 + 2 ^ 24 * LeanHeader.constants.scalarArrayTag by
                                      rw [ToClight.ObjectHeader.carrier, other_eq, tag_eq,
                                        Nat.mul_one]] at carrier
                                    exact carrier
                                  · rw [← size_eq]
                                    exact sized
                                  · rw [← size_eq, ← capacity_eq]
                                    exact capacityLoad
                                · rw [ite_eq_right conditions] at read
                                  cases read
                      · rw [ite_eq_right byteArray_eq] at read
                        cases read
where
  /--
  The constructor case of `Certificate.groundValue?_represents`: a constructor static whose
  object fields the induction hypothesis covers represents the constructor value it reads.
  -/
  constructorRepresents
      {moduleName : Lean.Name}
      {declarationNames : Array Lean.Name}
      {output : String}
      {resolved : Resolve.FunctionSection}
      {runtime : Resolve.RuntimeBoundary}
      {header : Program.HeaderBoundary}
      {main : Clight.Ident}
      (certificate :
        Certificate moduleName declarationNames output
          resolved runtime LP64ClightContext.context header main)
      {memory : Memory.State}
      (initialized : initialMemory certificate.program = some memory)
      {candidates : List Surface.ExternalItem} {fuel : Nat}
      (inductionHypothesis : ∀ (name : String) (value : GroundValue),
        groundValue? candidates fuel name = some value →
          ∃ block,
            (ofProgram certificate.program).findSymbol
                (LP64ClightContext.sourceIdentifier name) = some block ∧
              GroundRepresents memory (ofProgram certificate.program)
                (.pointer block (Offset.ofInt 0)) value)
      {definition : Surface.GlobalDefinition} {initializer : Surface.Initializer}
      {objectHeader : ToClight.ObjectHeader} {objects : List ToClight.GroundWord}
      {fields : List GroundValue} {scalarWords : List Nat}
      (member : .globalDefinition definition ∈ certificate.surfaceUnit.items)
      (constructor_eq : definition.type = .named "lean_ctor_object")
      (initializer_eq : definition.initializer = some initializer)
      (object_eq : ToClight.GroundObject.ofInitializer?
          (ToClight.surfaceSizeOf LP64ClightContext.sourceIdentifier) "lean_ctor_object"
          initializer = some (.constructor objectHeader objects))
      (conditions : objectHeader.referenceCount = 0 ∧ objectHeader.other ≤ objects.length)
      (fields_eq : (objects.take objectHeader.other).mapM
          (GroundValue.ofField? (groundValue? candidates fuel)) = some fields)
      (scalars_eq : (objects.drop objectHeader.other).mapM ToClight.GroundWord.number? =
          some scalarWords) :
      ∃ block,
        (ofProgram certificate.program).findSymbol
            (LP64ClightContext.sourceIdentifier definition.name) = some block ∧
          GroundRepresents memory (ofProgram certificate.program) (.pointer block (Offset.ofInt 0))
            (.constructor objectHeader.tag fields scalarWords) := by
    obtain ⟨identifier, block, identifier_eq, symbol, valid, referenceCount, carrier, words⟩ :=
      certificate.groundConstructorObject_readback initialized member constructor_eq
        initializer_eq object_eq
    cases identifier_eq
    obtain ⟨referenceCount_eq, other_le⟩ := conditions
    have fieldsLength : fields.length = objectHeader.other := by
      rw [length_of_mapM_eq_some fields_eq, List.length_take]
      omega
    have objects_eq := mapM_number?_eq_some scalars_eq
    refine ⟨block, symbol, .constructor block objectHeader.tag objectHeader.compactSize fields
      scalarWords valid ?_ ?_ ?_ ?_⟩
    · rw [referenceCount_eq] at referenceCount
      exact referenceCount
    · rw [fieldsLength]
      exact carrier
    · refine fieldsRepresent_of_mapM inductionHypothesis _ 8 fields ?_ fields_eq
      intro index bound
      rw [List.length_take] at bound
      rw [List.getElem_take]
      exact words index (by omega)
    · intro index bound
      have scalarsLength : (objects.drop objectHeader.other).length = scalarWords.length := by
        rw [objects_eq, List.length_map]
      have objectBound : objectHeader.other + index < objects.length := by
        rw [List.length_drop] at scalarsLength
        omega
      have word := words (objectHeader.other + index) objectBound
      have word_eq : objects[objectHeader.other + index] = .number scalarWords[index] := by
        have dropped : (objects.drop objectHeader.other)[index]'(by omega) =
            .number scalarWords[index] := by
          simp only [objects_eq, List.getElem_map]
        rw [List.getElem_drop] at dropped
        exact dropped
      rw [word_eq] at word
      rw [fieldsLength]
      exact word
  /--
  The array case of `Certificate.groundValue?_represents`: an array static whose elements the
  induction hypothesis covers represents the array value it reads.
  -/
  arrayRepresents
      {moduleName : Lean.Name}
      {declarationNames : Array Lean.Name}
      {output : String}
      {resolved : Resolve.FunctionSection}
      {runtime : Resolve.RuntimeBoundary}
      {header : Program.HeaderBoundary}
      {main : Clight.Ident}
      (certificate :
        Certificate moduleName declarationNames output
          resolved runtime LP64ClightContext.context header main)
      {memory : Memory.State}
      (initialized : initialMemory certificate.program = some memory)
      {candidates : List Surface.ExternalItem} {fuel : Nat}
      (inductionHypothesis : ∀ (name : String) (value : GroundValue),
        groundValue? candidates fuel name = some value →
          ∃ block,
            (ofProgram certificate.program).findSymbol
                (LP64ClightContext.sourceIdentifier name) = some block ∧
              GroundRepresents memory (ofProgram certificate.program)
                (.pointer block (Offset.ofInt 0)) value)
      {definition : Surface.GlobalDefinition} {initializer : Surface.Initializer}
      {objectHeader : ToClight.ObjectHeader} {size capacity : Nat}
      {elements : List ToClight.GroundWord} {values : List GroundValue}
      (member : .globalDefinition definition ∈ certificate.surfaceUnit.items)
      (array_eq : definition.type = .named "lean_array_object")
      (initializer_eq : definition.initializer = some initializer)
      (object_eq : ToClight.GroundObject.ofInitializer?
          (ToClight.surfaceSizeOf LP64ClightContext.sourceIdentifier) "lean_array_object"
          initializer = some (.array objectHeader size capacity elements))
      (conditions : objectHeader.referenceCount = 0 ∧ objectHeader.other = 0 ∧
        objectHeader.tag = LeanHeader.constants.arrayTag ∧ size = elements.length ∧
        capacity = size)
      (values_eq : elements.mapM (GroundValue.ofField? (groundValue? candidates fuel)) =
          some values) :
      ∃ block,
        (ofProgram certificate.program).findSymbol
            (LP64ClightContext.sourceIdentifier definition.name) = some block ∧
          GroundRepresents memory (ofProgram certificate.program) (.pointer block (Offset.ofInt 0))
            (.array values) := by
    obtain ⟨identifier, block, identifier_eq, symbol, valid, referenceCount, carrier, sized,
        capacityLoad, words⟩ :=
      certificate.groundArrayObject_readback initialized member array_eq initializer_eq object_eq
    cases identifier_eq
    obtain ⟨referenceCount_eq, other_eq, tag_eq, size_eq, capacity_eq⟩ := conditions
    have valuesLength : values.length = elements.length := length_of_mapM_eq_some values_eq
    refine ⟨block, symbol, .array block objectHeader.compactSize values valid ?_ ?_ ?_ ?_ ?_⟩
    · rw [referenceCount_eq] at referenceCount
      exact referenceCount
    · rw [show objectHeader.carrier =
          objectHeader.compactSize + 2 ^ 24 * LeanHeader.constants.arrayTag by
        rw [ToClight.ObjectHeader.carrier, other_eq, tag_eq, Nat.mul_zero, Nat.add_zero]]
        at carrier
      exact carrier
    · rw [valuesLength, ← size_eq]
      exact sized
    · rw [valuesLength, ← size_eq, ← capacity_eq]
      exact capacityLoad
    · exact fieldsRepresent_of_mapM inductionHypothesis elements 24 values words values_eq
  /--
  The closure case of `Certificate.groundValue?_represents`: a closure static whose fixed
  arguments the induction hypothesis covers represents the closure value it reads.
  -/
  closureRepresents
      {moduleName : Lean.Name}
      {declarationNames : Array Lean.Name}
      {output : String}
      {resolved : Resolve.FunctionSection}
      {runtime : Resolve.RuntimeBoundary}
      {header : Program.HeaderBoundary}
      {main : Clight.Ident}
      (certificate :
        Certificate moduleName declarationNames output
          resolved runtime LP64ClightContext.context header main)
      {memory : Memory.State}
      (initialized : initialMemory certificate.program = some memory)
      {candidates : List Surface.ExternalItem} {fuel : Nat}
      (inductionHypothesis : ∀ (name : String) (value : GroundValue),
        groundValue? candidates fuel name = some value →
          ∃ block,
            (ofProgram certificate.program).findSymbol
                (LP64ClightContext.sourceIdentifier name) = some block ∧
              GroundRepresents memory (ofProgram certificate.program)
                (.pointer block (Offset.ofInt 0)) value)
      {definition : Surface.GlobalDefinition} {initializer : Surface.Initializer}
      {objectHeader : ToClight.ObjectHeader} {function : String} {arity fixed : Nat}
      {objects : List ToClight.GroundWord} {values : List GroundValue}
      (member : .globalDefinition definition ∈ certificate.surfaceUnit.items)
      (closure_eq : definition.type = .named "lean_closure_object")
      (initializer_eq : definition.initializer = some initializer)
      (object_eq : ToClight.GroundObject.ofInitializer?
          (ToClight.surfaceSizeOf LP64ClightContext.sourceIdentifier) "lean_closure_object"
          initializer = some (.closure objectHeader function arity fixed objects))
      (conditions : objectHeader.referenceCount = 0 ∧ objectHeader.other = 0 ∧
        objectHeader.tag = LeanHeader.constants.closureTag ∧ fixed = objects.length ∧
        arity < 2 ^ 16 ∧ fixed < 2 ^ 16)
      (values_eq : objects.mapM (GroundValue.ofField? (groundValue? candidates fuel)) =
          some values) :
      ∃ block,
        (ofProgram certificate.program).findSymbol
            (LP64ClightContext.sourceIdentifier definition.name) = some block ∧
          GroundRepresents memory (ofProgram certificate.program) (.pointer block (Offset.ofInt 0))
            (.closure function arity values) := by
    obtain ⟨referenceCount_eq, other_eq, tag_eq, fixed_eq, arityFits, fixedFits⟩ := conditions
    obtain ⟨identifier, block, target, identifier_eq, symbol, valid, referenceCount, carrier,
        targetSymbol, code, arityField, fixedField, words⟩ :=
      certificate.groundClosureObject_readback initialized member closure_eq initializer_eq
        object_eq arityFits fixedFits
    cases identifier_eq
    have valuesLength : values.length = objects.length := length_of_mapM_eq_some values_eq
    refine ⟨block, symbol, .closure block target objectHeader.compactSize function arity values
      valid ?_ ?_ targetSymbol code arityField ?_ ?_⟩
    · rw [referenceCount_eq] at referenceCount
      exact referenceCount
    · rw [show objectHeader.carrier =
          objectHeader.compactSize + 2 ^ 24 * LeanHeader.constants.closureTag by
        rw [ToClight.ObjectHeader.carrier, other_eq, tag_eq, Nat.mul_zero, Nat.add_zero]]
        at carrier
      exact carrier
    · rw [valuesLength, ← fixed_eq]
      exact fixedField
    · exact fieldsRepresent_of_mapM inductionHypothesis objects 24 values words values_eq

/--
The ground constants of Lean 4.35 in the initial memory of an LP64 complete-program certificate:
for every list `candidates` of items of the certified translation unit and every pointer global
`name` (the pointer `l_x` of a simple ground declaration `x`) whose value `pointerGroundValue?`
reads from `candidates`, the block of `name` holds,
readable as a 64-bit word at offset 0, a pointer that represents the value (`GroundRepresents`).
-/
theorem Certificate.pointerGroundValue?_represents
    {moduleName : Lean.Name}
    {declarationNames : Array Lean.Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certificate :
      Certificate moduleName declarationNames output
        resolved runtime LP64ClightContext.context header main)
    {memory : Memory.State}
    (initialized : initialMemory certificate.program = some memory)
    {candidates : List Surface.ExternalItem}
    (subset : ∀ item ∈ candidates, item ∈ certificate.surfaceUnit.items)
    {fuel : Nat} {name : String} {value : GroundValue}
    (read : pointerGroundValue? candidates fuel name = some value) :
    ∃ block word,
      (ofProgram certificate.program).findSymbol (LP64ClightContext.sourceIdentifier name) =
        some block ∧
      memory.load .int64 block 0 = some word ∧
      GroundRepresents memory (ofProgram certificate.program) word value := by
  unfold pointerGroundValue? at read
  simp only [← ToClight.surfaceSizeOf_sourceIdentifier] at read
  cases found : ToClight.findGlobalDefinition? candidates name with
  | none => simp [found] at read
  | some definition =>
      obtain ⟨member, name_eq⟩ := ToClight.findGlobalDefinition?_eq_some found
      replace member := subset _ member
      subst name_eq
      simp only [found] at read
      split at read
      · rename_i pointee value type_eq initializer_eq
        split at read
        · rename_i target word
          obtain ⟨identifier, block, pointerTarget, identifier_eq, symbol, -, symbolTarget,
              load⟩ :=
            certificate.addressGlobal_load initialized member type_eq initializer_eq word
          cases identifier_eq
          obtain ⟨targetBlock, targetSymbol, represents⟩ :=
            certificate.groundValue?_represents initialized subset fuel target _ read
          rw [symbolTarget] at targetSymbol
          cases targetSymbol
          exact ⟨block, _, symbol, load, represents⟩
        · cases read
      · cases read

end CertiLean.EmitC.Program
