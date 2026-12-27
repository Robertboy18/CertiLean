/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
SPDX-License-Identifier: LGPL-3.0-or-later
This file transcribes definitions of CompCert 3.18 (cfrontend/Ctypes.v),
Copyright Institut National de Recherche en Informatique et en Automatique (INRIA),
which INRIA distributes under the GNU Lesser General Public License 2.1 or later. This
file is distributed under the GNU Lesser General Public License 3.0 or later; see
LICENSES/LGPL-3.0-or-later.txt and NOTICE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Concrete.Value

/-!
# Concrete CompCert 3.18 layouts

Type sizes and alignments from `cfrontend/Ctypes.v` on the LP64 target, and the
struct and union field lookups (offsets and bitfields) that Clight expression
evaluation reads from the checked composite layouts.
-/

@[expose] public section

/-!
## Concrete CompCert 3.18 type layout

This module mirrors the executable type-layout definitions from pinned
CompCert 3.18 `cfrontend/Ctypes.v` for the x86-64 LP64 target. In particular,
64-bit integers, 64-bit floats, and pointers have size and alignment 8.

Composite definitions are processed in dependency order. The resulting
environment stores the computed size, alignment, and rank used by Clight
field access, `sizeof`, `alignof`, and by-copy operations.
-/

namespace CertiLean.CompCert.V318.Concrete

open CertiLean.CompCert.V318

/-- CompCert's access designator for a plain field or packed bitfield. -/
inductive Bitfield where
  | full
  | bits
      (size : Clight.IntSize)
      (signedness : Clight.Signedness)
      (position width : Int)
  deriving DecidableEq

/-- The four access modes computed by CompCert's `Ctypes.access_mode`. -/
inductive AccessMode where
  | byValue (chunk : Clight.MemoryChunk)
  | byReference
  | byCopy
  | byNothing

/-- Checked, layout-enriched representation of a composite definition. -/
structure Composite where
  kind : Clight.StructOrUnion
  members : List Clight.Member
  attr : Clight.Attr
  size : Int
  alignment : Int
  rank : Nat

/-- The observable failure cases of CompCert's composite layout functions. -/
inductive LayoutError where
  | duplicateComposite (name : Clight.Ident)
  | incompleteComposite (name : Clight.Ident)
  | unknownField (name : Clight.Ident)
  | zeroWidthBitfield
  | bitfieldTooWide

/-- A direct functional mirror of CompCert's positive-keyed `PTree`. -/
abbrev CompositeEnvironment :=
  Clight.Ident → Option Composite

namespace CompositeEnvironment

/-- The empty composite environment. -/
def empty : CompositeEnvironment :=
  fun _ => none

/-- Replace the binding at one positive identifier. -/
def set
    (environment : CompositeEnvironment)
    (name : Clight.Ident)
    (composite : Composite) :
    CompositeEnvironment :=
  fun query =>
    if query = name then some composite else environment query

/-- The empty composite environment has no composite for any name. -/
@[simp]
theorem empty_apply (name : Clight.Ident) :
    empty name = none :=
  rfl

end CompositeEnvironment

/-- Top-level attributes of a C type. -/
def attributeOfType : Clight.CType → Clight.Attr
  | .void
  | .function _ _ _ => Clight.noAttr
  | .int _ _ attr
  | .long _ attr
  | .float _ attr
  | .pointer _ attr
  | .array _ _ attr
  | .struct _ attr
  | .union _ attr => attr

/--
Apply CompCert's alignment attribute. `alignAs = some n` denotes alignment
`2 ^ n`, following the `N` exponent stored by `Ctypes.attr_alignas`.
-/
def alignAttribute (attr : Clight.Attr) (naturalAlignment : Int) : Int :=
  match attr.alignAs with
  | some exponent => 2 ^ exponent
  | none => naturalAlignment

/-- Round a nonnegative position upward to an alignment boundary. -/
def align (position amount : Int) : Int :=
  ((position + amount - 1) / amount) * amount

/-- Round a nonnegative position downward to an alignment boundary. -/
def floor (position amount : Int) : Int :=
  (position / amount) * amount

/-- Maximal bit width of a CompCert integer-size class. -/
def bitSizeOfIntSize : Clight.IntSize → Int
  | .i8 => 8
  | .i16 => 16
  | .i32 => 32
  | .ibool => 1

/-- Name carried by either form of composite member. -/
def memberName : Clight.Member → Clight.Ident
  | .plain name _ => name
  | .bitfield name _ _ _ _ _ => name

/--
The value type of a member. CompCert reads a narrow unsigned bitfield using a
signed type when its width is smaller than the declared integer-size class.
-/
def memberType : Clight.Member → Clight.CType
  | .plain _ type => type
  | .bitfield _ size signedness attr width _ =>
      .int size
        (if width < bitSizeOfIntSize size then
          .signed
        else
          signedness)
        attr

/-- Whether a member exists only to induce layout padding. -/
def memberIsPadding : Clight.Member → Bool
  | .plain _ _ => false
  | .bitfield _ _ _ _ _ padding => padding

/-- CompCert's recursive notion of a complete C type. -/
def completeType
    (environment : CompositeEnvironment) :
    Clight.CType → Bool
  | .void
  | .function _ _ _ => false
  | .int _ _ _
  | .long _ _
  | .float _ _
  | .pointer _ _ => true
  | .array element _ _ => completeType environment element
  | .struct name _
  | .union name _ => (environment name).isSome

/-- Every member of a checked composite must have a complete value type. -/
def completeMembers
    (environment : CompositeEnvironment) :
    List Clight.Member → Bool
  | [] => true
  | member :: members =>
      completeType environment (memberType member) &&
        completeMembers environment members

/-- Type alignment on the pinned x86-64 LP64 CompCert target. -/
def alignOf
    (environment : CompositeEnvironment) :
    Clight.CType → Int
  | .void => 1
  | .int .i8 _ attr
  | .int .ibool _ attr =>
      alignAttribute attr 1
  | .int .i16 _ attr =>
      alignAttribute attr 2
  | .int .i32 _ attr =>
      alignAttribute attr 4
  | .long _ attr =>
      alignAttribute attr 8
  | .float .f32 attr =>
      alignAttribute attr 4
  | .float .f64 attr =>
      alignAttribute attr 8
  | .pointer _ attr =>
      alignAttribute attr 8
  | .array element _ attr =>
      alignAttribute attr (alignOf environment element)
  | .function _ _ _ => 1
  | .struct name attr
  | .union name attr =>
      alignAttribute attr
      (match environment name with
      | some composite => composite.alignment
      | none => 1)

/--
Alignment used by CompCert block-copy assignments.

Unlike ordinary type alignment, composite alignment is capped at eight and
array alignment is inherited recursively from its element type. CompCert 3.18
`Ctypes.alignof_blockcopy` writes `Archi.align_int64` for `long` and
`Archi.align_float64` for `double`; both are eight on x86-64 (x86_64/Archi.v:27-28).
-/
def alignOfBlockCopy
    (environment : CompositeEnvironment) :
    Clight.CType → Int
  | .void => 1
  | .int .i8 _ _
  | .int .ibool _ _ => 1
  | .int .i16 _ _ => 2
  | .int .i32 _ _ => 4
  | .long _ _ => 8
  | .float .f32 _ => 4
  | .float .f64 _ => 8
  | .pointer _ _ => 8
  | .array element _ _ =>
      alignOfBlockCopy environment element
  | .function _ _ _ => 1
  | .struct name _
  | .union name _ =>
      match environment name with
      | some composite => min 8 composite.alignment
      | none => 1

/-- Type size on the pinned x86-64 LP64 CompCert target. -/
def sizeOf
    (environment : CompositeEnvironment) :
    Clight.CType → Int
  | .void => 1
  | .int .i8 _ _
  | .int .ibool _ _ => 1
  | .int .i16 _ _ => 2
  | .int .i32 _ _ => 4
  | .long _ _ => 8
  | .float .f32 _ => 4
  | .float .f64 _ => 8
  | .pointer _ _ => 8
  | .array element length _ =>
      sizeOf environment element * max 0 length
  | .function _ _ _ => 1
  | .struct name _
  | .union name _ =>
      match environment name with
      | some composite => composite.size
      | none => 0

/-- Type alignment measured in bits. -/
def bitAlignmentOf
    (environment : CompositeEnvironment)
    (type : Clight.CType) :
    Int :=
  alignOf environment type * 8

/-- Type size measured in bits. -/
def bitSizeOf
    (environment : CompositeEnvironment)
    (type : Clight.CType) :
    Int :=
  sizeOf environment type * 8

/-- Storage-unit alignment and width, in bits, of the carrier of a bitfield of each integer-size class. -/
def bitAlignmentOfIntSize : Clight.IntSize → Int
  | .i8
  | .ibool => 8
  | .i16 => 16
  | .i32 => 32

/-- Bit position immediately after one struct member. -/
def nextField
    (environment : CompositeEnvironment)
    (position : Int) :
    Clight.Member → Int
  | .plain _ type =>
      align position (bitAlignmentOf environment type) +
        bitSizeOf environment type
  | .bitfield _ size _ _ width _ =>
      let storageBits := bitAlignmentOfIntSize size
      if width ≤ 0 then
        align position storageBits
      else
        let current := floor position storageBits
        let next := current + storageBits
        if position + width ≤ next then
          position + width
        else
          next + width

/-- Compute the byte offset and access designator of one member. -/
def layoutField
    (environment : CompositeEnvironment)
    (position : Int) :
    Clight.Member → Except LayoutError (Int × Bitfield)
  | .plain _ type =>
      .ok
        (align position (bitAlignmentOf environment type) / 8,
          .full)
  | .bitfield _ size signedness _ width _ =>
      if width ≤ 0 then
        .error .zeroWidthBitfield
      else if bitSizeOfIntSize size < width then
        .error .bitfieldTooWide
      else
        let storageBits := bitAlignmentOfIntSize size
        let current := floor position storageBits
        let next := current + storageBits
        if position + width ≤ next then
          .ok
            (current / 8,
              .bits size signedness (position - current) width)
        else
          .ok
            (next / 8,
              .bits size signedness 0 width)

/-- Composite alignment is the maximum alignment of non-padding members. -/
def alignOfComposite
    (environment : CompositeEnvironment) :
    List Clight.Member → Int
  | [] => 1
  | member :: members =>
      if memberIsPadding member then
        alignOfComposite environment members
      else
        max
          (alignOf environment (memberType member))
          (alignOfComposite environment members)

/-- Final bit position after laying out all members of a struct. -/
def bitSizeOfStruct
    (environment : CompositeEnvironment) :
    Int → List Clight.Member → Int
  | current, [] => current
  | current, member :: members =>
      bitSizeOfStruct environment
        (nextField environment current member) members

/-- Smallest byte count containing a nonnegative number of bits. -/
def bytesOfBits (bits : Int) : Int :=
  (bits + 7) / 8

/-- Unrounded byte size of a struct member list. -/
def sizeOfStruct
    (environment : CompositeEnvironment)
    (members : List Clight.Member) :
    Int :=
  bytesOfBits (bitSizeOfStruct environment 0 members)

/-- Unrounded byte size of a union member list. -/
def sizeOfUnion
    (environment : CompositeEnvironment) :
    List Clight.Member → Int
  | [] => 0
  | member :: members =>
      max
        (sizeOf environment (memberType member))
        (sizeOfUnion environment members)

/-- Unrounded byte size selected by the composite kind. -/
def sizeOfComposite
    (environment : CompositeEnvironment)
    (kind : Clight.StructOrUnion)
    (members : List Clight.Member) :
    Int :=
  match kind with
  | .struct => sizeOfStruct environment members
  | .union => sizeOfUnion environment members

set_option backward.match.sparseCases false in
/-- Rank used by CompCert to justify nested composite recursion. -/
def rankOfType
    (environment : CompositeEnvironment) :
    Clight.CType → Nat
  | .array element _ _ => rankOfType environment element + 1
  | .struct name _
  | .union name _ =>
      match environment name with
      | some composite => composite.rank + 1
      | none => 0
  | _ => 0

/-- Maximum rank of the member types in a composite. -/
def rankOfMembers
    (environment : CompositeEnvironment) :
    List Clight.Member → Nat
  | [] => 0
  | .plain _ type :: members =>
      Nat.max
        (rankOfType environment type)
        (rankOfMembers environment members)
  | .bitfield _ _ _ _ _ _ :: members =>
      rankOfMembers environment members

/-- Struct field lookup with the exact running bit position. -/
def fieldOffsetFrom
    (environment : CompositeEnvironment)
    (name : Clight.Ident) :
    List Clight.Member → Int →
      Except LayoutError (Int × Bitfield)
  | [], _ => .error (.unknownField name)
  | member :: members, position =>
      if name = memberName member then
        layoutField environment position member
      else
        fieldOffsetFrom environment name members
          (nextField environment position member)

/-- Byte offset and access designator for a struct field. -/
def fieldOffset
    (environment : CompositeEnvironment)
    (name : Clight.Ident)
    (members : List Clight.Member) :
    Except LayoutError (Int × Bitfield) :=
  fieldOffsetFrom environment name members 0

/-- Byte offset and access designator for a union field. -/
def unionFieldOffset
    (environment : CompositeEnvironment)
    (name : Clight.Ident) :
    List Clight.Member → Except LayoutError (Int × Bitfield)
  | [] => .error (.unknownField name)
  | member :: members =>
      if name = memberName member then
        layoutField environment 0 member
      else
        unionFieldOffset environment name members

/-- Load/store discipline selected solely by the C type constructor. -/
def accessMode : Clight.CType → AccessMode
  | .int .i8 .signed _ => .byValue .int8Signed
  | .int .i8 .unsigned _ => .byValue .int8Unsigned
  | .int .i16 .signed _ => .byValue .int16Signed
  | .int .i16 .unsigned _ => .byValue .int16Unsigned
  | .int .i32 _ _ => .byValue .int32
  | .int .ibool _ _ => .byValue .bool
  | .long _ _ => .byValue .int64
  | .float .f32 _ => .byValue .float32
  | .float .f64 _ => .byValue .float64
  | .pointer _ _ => .byValue .int64
  | .array _ _ _
  | .function _ _ _ => .byReference
  | .struct _ _
  | .union _ _ => .byCopy
  | .void => .byNothing

/-- Check and enrich one composite definition. -/
def compositeOfDefinition
    (environment : CompositeEnvironment)
    (definition : Clight.CompositeDefinition) :
    Except LayoutError Composite :=
  match environment definition.name with
  | some _ =>
      .error (.duplicateComposite definition.name)
  | none =>
      if completeMembers environment definition.members then
        let naturalAlignment :=
          alignOfComposite environment definition.members
        let alignment :=
          alignAttribute definition.attr naturalAlignment
        let unroundedSize :=
          sizeOfComposite environment
            definition.kind definition.members
        .ok
          {
            kind := definition.kind
            members := definition.members
            attr := definition.attr
            size := align unroundedSize alignment
            alignment
            rank := rankOfMembers environment definition.members
          }
      else
        .error (.incompleteComposite definition.name)

/-- Process composite definitions sequentially in dependency order. -/
def addCompositeDefinitions :
    CompositeEnvironment →
    List Clight.CompositeDefinition →
    Except LayoutError CompositeEnvironment
  | environment, [] => .ok environment
  | environment, definition :: definitions =>
      match compositeOfDefinition environment definition with
      | .error error => .error error
      | .ok composite =>
          addCompositeDefinitions
            (CompositeEnvironment.set environment
              definition.name composite)
            definitions

/-- Build the checked composite environment of a Clight program. -/
def buildCompositeEnvironment
    (definitions : List Clight.CompositeDefinition) :
    Except LayoutError CompositeEnvironment :=
  addCompositeDefinitions CompositeEnvironment.empty definitions

/-- A composite that `compositeOfDefinition` lays out has the kind, members and attribute of its
definition. -/
theorem compositeOfDefinition_ok_fields
    {environment : CompositeEnvironment} {definition : Clight.CompositeDefinition}
    {composite : Composite}
    (layout : compositeOfDefinition environment definition = .ok composite) :
    composite.kind = definition.kind ∧ composite.members = definition.members ∧
      composite.attr = definition.attr := by
  unfold compositeOfDefinition at layout
  split at layout
  · cases layout
  · split at layout
    · cases layout
      exact ⟨rfl, rfl, rfl⟩
    · cases layout

/--
Every composite of an environment that `addCompositeDefinitions` builds is a composite of the
initial environment or has the name, kind, members and attribute of one of the definitions.
-/
theorem addCompositeDefinitions_lookup :
    ∀ {environment : CompositeEnvironment} {definitions : List Clight.CompositeDefinition}
      {built : CompositeEnvironment} {name : Clight.Ident} {composite : Composite},
      addCompositeDefinitions environment definitions = .ok built →
      built name = some composite →
      environment name = some composite ∨
        ∃ definition ∈ definitions, definition.name = name ∧
          composite.kind = definition.kind ∧ composite.members = definition.members ∧
            composite.attr = definition.attr
  | environment, [], built, name, composite, adding, lookup => by
      cases adding
      exact .inl lookup
  | environment, definition :: definitions, built, name, composite, adding, lookup => by
      unfold addCompositeDefinitions at adding
      split at adding
      · cases adding
      · rename_i laidOut layout
        rcases addCompositeDefinitions_lookup adding lookup with earlier | ⟨later, member, rest⟩
        · by_cases equal : name = definition.name
          · subst equal
            simp only [CompositeEnvironment.set, ite_true, Option.some.injEq] at earlier
            subst earlier
            exact .inr ⟨definition, List.mem_cons_self, rfl,
              compositeOfDefinition_ok_fields layout⟩
          · simp only [CompositeEnvironment.set, equal, ite_false] at earlier
            exact .inl earlier
        · exact .inr ⟨later, List.mem_cons_of_mem _ member, rest⟩

/--
A pointer type has size 8 in every composite environment, whatever its element type and
attributes.
-/
@[simp]
theorem sizeOf_pointer
    (environment : CompositeEnvironment)
    (element : Clight.CType)
    (attr : Clight.Attr) :
    sizeOf environment (.pointer element attr) = 8 :=
  rfl

end CertiLean.CompCert.V318.Concrete

/-!
## Concrete CompCert 3.18 field lookup

This module turns the checked composite layouts into the offset-and-bitfield
lookups consumed by Clight expression semantics. Struct and union lookup are
kept separate because CompCert uses running layout for structs and offset zero
for every union member. Neither lookup checks the kind of the composite: CompCert 3.18's
`eval_Efield_struct` and `eval_Efield_union` (`cfrontend/Clight.v:421`, `:427`) apply
`field_offset` or `union_field_offset` to the members of whatever composite the name denotes,
struct or union.
-/

namespace CertiLean.CompCert.V318.Concrete.FieldLayout

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/--
The field `fieldName` of a `Tstruct compositeName`, CompCert's `eval_Efield_struct`: the struct
layout `fieldOffset` of the members of the composite `compositeName`, whatever its kind.
-/
def structFieldOffset
    (composites : CompositeEnvironment)
    (compositeName fieldName : Clight.Ident) :
    Option (Offset × Bitfield) :=
  match composites compositeName with
  | some composite =>
      match Concrete.fieldOffset composites fieldName composite.members with
      | .ok (offset, bitfield) =>
          some (Offset.ofInt offset, bitfield)
      | .error _ =>
          none
  | none =>
      none

/--
The field `fieldName` of a `Tunion compositeName`, CompCert's `eval_Efield_union`: the union
layout `unionFieldOffset` of the members of the composite `compositeName`, whatever its kind.
-/
def unionFieldOffset
    (composites : CompositeEnvironment)
    (compositeName fieldName : Clight.Ident) :
    Option (Offset × Bitfield) :=
  match composites compositeName with
  | some composite =>
      match
          Concrete.unionFieldOffset composites fieldName
            composite.members with
      | .ok (offset, bitfield) =>
          some (Offset.ofInt offset, bitfield)
      | .error _ =>
          none
  | none =>
      none

end CertiLean.CompCert.V318.Concrete.FieldLayout

/- Realized here, once, for the modules that use them (each would otherwise realize its own copy): the equation
lemmas of the definitions below (`eq_<n>`, with the `else_eq` lemmas of their `_sparseCasesOn_<n>` definitions) and
the `eq_def` lemmas below. -/
attribute [local simp] CertiLean.CompCert.V318.Concrete.FieldLayout.structFieldOffset
  CertiLean.CompCert.V318.Concrete.addCompositeDefinitions
  CertiLean.CompCert.V318.Concrete.buildCompositeEnvironment CertiLean.CompCert.V318.Concrete.fieldOffset
  CertiLean.CompCert.V318.Concrete.fieldOffsetFrom CertiLean.CompCert.V318.Concrete.fieldOffsetFrom.eq_def
  CertiLean.CompCert.V318.Concrete.layoutField CertiLean.CompCert.V318.Concrete.memberName
  CertiLean.CompCert.V318.Concrete.sizeOf CertiLean.CompCert.V318.Concrete.sizeOf.eq_def
