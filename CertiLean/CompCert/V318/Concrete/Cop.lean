/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
SPDX-License-Identifier: LGPL-3.0-or-later
This file transcribes definitions of CompCert 3.18 (cfrontend/Cop.v),
Copyright Institut National de Recherche en Informatique et en Automatique (INRIA),
which INRIA distributes under the GNU Lesser General Public License 2.1 or later. This
file is distributed under the GNU Lesser General Public License 3.0 or later; see
LICENSES/LGPL-3.0-or-later.txt and NOTICE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Concrete.Layout

/-!
# Concrete CompCert 3.18 operators

The executable scalar layer of `clightModel` for the pinned x86-64 LP64 target:
the type classifications of `cfrontend/Cop.v`, the context that scalar operations
read (composite sizes and pointer validity), casts and truth conversion, the usual
binary conversions and arithmetic, pointer arithmetic, shifts and comparisons,
unary operations, the assembled scalar semantics, and the closure properties the
generated-C simulation needs.
-/

@[expose] public section

/-!
## Concrete CompCert 3.18 operator classification

This section transcribes the executable type-classification layer of pinned
CompCert 3.18 `cfrontend/Cop.v` for the x86-64 LP64 target. These functions
select the exact scalar, pointer, aggregate, and failure cases used by casts,
truth tests, unary operations, binary operations, calls, and switches.
-/

namespace CertiLean.CompCert.V318.Concrete

open CertiLean.CompCert.V318

/-- Replace the top-level attributes of a type when it carries attributes. -/
def changeAttributes
    (transform : Clight.Attr → Clight.Attr) :
    Clight.CType → Clight.CType
  | .void => .void
  | .int size signedness attr =>
      .int size signedness (transform attr)
  | .long signedness attr =>
      .long signedness (transform attr)
  | .float size attr =>
      .float size (transform attr)
  | .pointer element attr =>
      .pointer element (transform attr)
  | .array element length attr =>
      .array element length (transform attr)
  | .function arguments result callingConvention =>
      .function arguments result callingConvention
  | .struct name attr =>
      .struct name (transform attr)
  | .union name attr =>
      .union name (transform attr)

/-- Erase the top-level attributes of a type. -/
def removeAttributes (type : Clight.CType) : Clight.CType :=
  changeAttributes (fun _ => Clight.noAttr) type

/--
CompCert's usual unary conversion: promote small integers and decay arrays
and functions to pointers.
-/
def typeConversion : Clight.CType → Clight.CType
  | .int .i8 _ _
  | .int .i16 _ _
  | .int .ibool _ _ =>
      .int .i32 .signed Clight.noAttr
  | .array element _ _ =>
      .pointer element Clight.noAttr
  | type@(.function _ _ _) =>
      .pointer type Clight.noAttr
  | type =>
      removeAttributes type

/-- The 25 cast classes used by CompCert's scalar semantics. -/
inductive CastCase where
  | pointer
  | intToInt (size : Clight.IntSize) (signedness : Clight.Signedness)
  | floatToFloat
  | singleToSingle
  | floatToSingle
  | singleToFloat
  | intToFloat (signedness : Clight.Signedness)
  | intToSingle (signedness : Clight.Signedness)
  | floatToInt (size : Clight.IntSize) (signedness : Clight.Signedness)
  | singleToInt (size : Clight.IntSize) (signedness : Clight.Signedness)
  | longToLong
  | intToLong (signedness : Clight.Signedness)
  | longToInt (size : Clight.IntSize) (signedness : Clight.Signedness)
  | longToFloat (signedness : Clight.Signedness)
  | longToSingle (signedness : Clight.Signedness)
  | floatToLong (signedness : Clight.Signedness)
  | singleToLong (signedness : Clight.Signedness)
  | intToBool
  | longToBool
  | floatToBool
  | singleToBool
  | struct (source target : Clight.Ident)
  | union (source target : Clight.Ident)
  | void
  | default
  deriving Repr

/-- Cast classification specialized from CompCert's target test to LP64. -/
def classifyCast
    (source target : Clight.CType) :
    CastCase :=
  match target, source with
  | .void, _ =>
      .void
  | .int sizeTarget signednessTarget _, .int _ _ _ =>
      if sizeTarget = .ibool then
        .intToBool
      else
        .intToInt sizeTarget signednessTarget
  | .int sizeTarget signednessTarget _, .long _ _ =>
      if sizeTarget = .ibool then
        .longToBool
      else
        .longToInt sizeTarget signednessTarget
  | .int sizeTarget signednessTarget _, .float .f64 _ =>
      if sizeTarget = .ibool then
        .floatToBool
      else
        .floatToInt sizeTarget signednessTarget
  | .int sizeTarget signednessTarget _, .float .f32 _ =>
      if sizeTarget = .ibool then
        .singleToBool
      else
        .singleToInt sizeTarget signednessTarget
  | .int sizeTarget signednessTarget _, .pointer _ _
  | .int sizeTarget signednessTarget _, .array _ _ _
  | .int sizeTarget signednessTarget _, .function _ _ _ =>
      if sizeTarget = .ibool then
        .longToBool
      else
        .longToInt sizeTarget signednessTarget
  | .long _ _, .long _ _ =>
      .pointer
  | .long _ _, .int _ signednessSource _ =>
      .intToLong signednessSource
  | .long signednessTarget _, .float .f64 _ =>
      .floatToLong signednessTarget
  | .long signednessTarget _, .float .f32 _ =>
      .singleToLong signednessTarget
  | .long _ _, .pointer _ _
  | .long _ _, .array _ _ _
  | .long _ _, .function _ _ _ =>
      .pointer
  | .float .f64 _, .int _ signednessSource _ =>
      .intToFloat signednessSource
  | .float .f32 _, .int _ signednessSource _ =>
      .intToSingle signednessSource
  | .float .f64 _, .long signednessSource _ =>
      .longToFloat signednessSource
  | .float .f32 _, .long signednessSource _ =>
      .longToSingle signednessSource
  | .float .f64 _, .float .f64 _ =>
      .floatToFloat
  | .float .f32 _, .float .f32 _ =>
      .singleToSingle
  | .float .f64 _, .float .f32 _ =>
      .singleToFloat
  | .float .f32 _, .float .f64 _ =>
      .floatToSingle
  | .pointer _ _, .int _ signednessSource _ =>
      .intToLong signednessSource
  | .pointer _ _, .long _ _ =>
      .pointer
  | .pointer _ _, .pointer _ _
  | .pointer _ _, .array _ _ _
  | .pointer _ _, .function _ _ _ =>
      .pointer
  | .struct targetName _, .struct sourceName _ =>
      .struct sourceName targetName
  | .union targetName _, .union sourceName _ =>
      .union sourceName targetName
  | _, _ =>
      .default

/-- Classification for interpretation as a C truth value. -/
inductive BoolCase where
  | int
  | long
  | float
  | single
  | default
  deriving Repr

/-- Truth-value classification specialized to LP64 pointers. -/
def classifyBool (type : Clight.CType) : BoolCase :=
  match typeConversion type with
  | .int _ _ _ => .int
  | .pointer _ _ => .long
  | .float .f64 _ => .float
  | .float .f32 _ => .single
  | .long _ _ => .long
  | _ => .default

/-- Classification for arithmetic negation and floating absolute value. -/
inductive NegativeCase where
  | int (signedness : Clight.Signedness)
  | float
  | single
  | long (signedness : Clight.Signedness)
  | default

/-- The negation class of a type: `.int .unsigned` for `unsigned int`, `.int .signed` for every other
`int` type, `.float` for `double`, `.single` for `float`, `.long` with its signedness for `long`,
and `.default` for any other type. -/
def classifyNegative : Clight.CType → NegativeCase
  | .int .i32 .unsigned _ => .int .unsigned
  | .int _ _ _ => .int .signed
  | .float .f64 _ => .float
  | .float .f32 _ => .single
  | .long signedness _ => .long signedness
  | _ => .default

/-- Classification for bitwise complement. -/
inductive NotIntCase where
  | int (signedness : Clight.Signedness)
  | long (signedness : Clight.Signedness)
  | default

/-- The bitwise-complement class of a type: `.int .unsigned` for `unsigned int`, `.int .signed` for
every other `int` type, `.long` with its signedness for `long`, and `.default` for any other type. -/
def classifyNotInt : Clight.CType → NotIntCase
  | .int .i32 .unsigned _ => .int .unsigned
  | .int _ _ _ => .int .signed
  | .long signedness _ => .long signedness
  | _ => .default

/-- Common arithmetic class selected by the usual binary conversions. -/
inductive BinaryArithmeticCase where
  | int (signedness : Clight.Signedness)
  | long (signedness : Clight.Signedness)
  | float
  | single
  | default
  deriving Repr

/-- The class of the usual binary conversions for two operand types: for two `int` types, unsigned
when either is `unsigned int` and signed otherwise; for two `long`s, signed only when both are; for
a `long` and an `int`, the signedness of the `long`; `.single` for two `float`s or a `float` with an
integer, `.float` for any other pair of floats or a `double` with an integer; `.default` for any
other pair. The types are read as given, without `typeConversion`. -/
def classifyBinaryArithmetic
    (left right : Clight.CType) :
    BinaryArithmeticCase :=
  match left, right with
  | .int .i32 .unsigned _, .int _ _ _
  | .int _ _ _, .int .i32 .unsigned _ =>
      .int .unsigned
  | .int _ _ _, .int _ _ _ =>
      .int .signed
  | .long .signed _, .long .signed _ =>
      .long .signed
  | .long _ _, .long _ _ =>
      .long .unsigned
  | .long signedness _, .int _ _ _
  | .int _ _ _, .long signedness _ =>
      .long signedness
  | .float .f32 _, .float .f32 _ =>
      .single
  | .float _ _, .float _ _ =>
      .float
  | .float .f64 _, .int _ _ _
  | .float .f64 _, .long _ _
  | .int _ _ _, .float .f64 _
  | .long _ _, .float .f64 _ =>
      .float
  | .float .f32 _, .int _ _ _
  | .float .f32 _, .long _ _
  | .int _ _ _, .float .f32 _
  | .long _ _, .float .f32 _ =>
      .single
  | _, _ =>
      .default

/-- Static result type selected by a binary arithmetic class. -/
def binaryArithmeticType : BinaryArithmeticCase → Clight.CType
  | .int signedness =>
      .int .i32 signedness Clight.noAttr
  | .long signedness =>
      .long signedness Clight.noAttr
  | .float =>
      .float .f64 Clight.noAttr
  | .single =>
      .float .f32 Clight.noAttr
  | .default =>
      .void

/-- Pointer and scalar cases for addition. -/
inductive AddCase where
  | pointerInt (element : Clight.CType) (signedness : Clight.Signedness)
  | pointerLong (element : Clight.CType)
  | intPointer (signedness : Clight.Signedness) (element : Clight.CType)
  | longPointer (element : Clight.CType)
  | default
  deriving Repr

/-- The addition class of two operand types after `typeConversion`: a pointer plus an `int` (with the
`int` signedness) or plus a `long`, the same two cases with the operands swapped, each with the
pointer element type, and `.default` (arithmetic addition) for any other pair. -/
def classifyAdd (left right : Clight.CType) : AddCase :=
  match typeConversion left, typeConversion right with
  | .pointer element _, .int _ signedness _ =>
      .pointerInt element signedness
  | .pointer element _, .long _ _ =>
      .pointerLong element
  | .int _ signedness _, .pointer element _ =>
      .intPointer signedness element
  | .long _ _, .pointer element _ =>
      .longPointer element
  | _, _ =>
      .default

/-- Pointer and scalar cases for subtraction. -/
inductive SubtractCase where
  | pointerInt (element : Clight.CType) (signedness : Clight.Signedness)
  | pointerPointer (element : Clight.CType)
  | pointerLong (element : Clight.CType)
  | default
  deriving Repr

/-- The subtraction class of two operand types after `typeConversion`: a pointer minus an `int` (with
the `int` signedness), minus a pointer, or minus a `long`, each with the left element type, and
`.default` (arithmetic subtraction) for any other pair. -/
def classifySubtract (left right : Clight.CType) : SubtractCase :=
  match typeConversion left, typeConversion right with
  | .pointer element _, .int _ signedness _ =>
      .pointerInt element signedness
  | .pointer element _, .pointer _ _ =>
      .pointerPointer element
  | .pointer element _, .long _ _ =>
      .pointerLong element
  | _, _ =>
      .default

/-- Independent conversion cases for left and right shift. -/
inductive ShiftCase where
  | intInt (signedness : Clight.Signedness)
  | longLong (signedness : Clight.Signedness)
  | intLong (signedness : Clight.Signedness)
  | longInt (signedness : Clight.Signedness)
  | default

/-- The shift class of two operand types after `typeConversion`: the widths (`int` or `long`) of the
left and the right operand, with the signedness of the left operand (`unsigned` among the `int`
types only for `unsigned int`), and `.default` for any other pair. -/
def classifyShift (left right : Clight.CType) : ShiftCase :=
  match typeConversion left, typeConversion right with
  | .int .i32 .unsigned _, .int _ _ _ =>
      .intInt .unsigned
  | .int _ _ _, .int _ _ _ =>
      .intInt .signed
  | .int .i32 .unsigned _, .long _ _ =>
      .intLong .unsigned
  | .int _ _ _, .long _ _ =>
      .intLong .signed
  | .long signedness _, .int _ _ _ =>
      .longInt signedness
  | .long signedness _, .long _ _ =>
      .longLong signedness
  | _, _ =>
      .default

/-- Pointer and scalar cases for comparisons. -/
inductive CompareCase where
  | pointerPointer
  | pointerInt (signedness : Clight.Signedness)
  | intPointer (signedness : Clight.Signedness)
  | pointerLong
  | longPointer
  | default
  deriving Repr

/-- The comparison class of two operand types after `typeConversion`: two pointers, a pointer and an
`int` (with the `int` signedness) on either side, a pointer and a `long` on either side, and
`.default` (arithmetic comparison) for any other pair. -/
def classifyCompare (left right : Clight.CType) : CompareCase :=
  match typeConversion left, typeConversion right with
  | .pointer _ _, .pointer _ _ =>
      .pointerPointer
  | .pointer _ _, .int _ signedness _ =>
      .pointerInt signedness
  | .int _ signedness _, .pointer _ _ =>
      .intPointer signedness
  | .pointer _ _, .long _ _ =>
      .pointerLong
  | .long _ _, .pointer _ _ =>
      .longPointer
  | _, _ =>
      .default

/-- Successful function classification retains its complete static type. -/
inductive FunctionCase where
  | function
      (arguments : List Clight.CType)
      (result : Clight.CType)
      (callingConvention : Clight.CallingConvention)
  | default

/-- The function class of a callee type: a function type, or a pointer to one, gives its argument
types, result type and calling convention; any other type gives `.default`. -/
def classifyFunction : Clight.CType → FunctionCase
  | .function arguments result callingConvention
  | .pointer (.function arguments result callingConvention) _ =>
      .function arguments result callingConvention
  | _ =>
      .default

/-- Switch discriminants are either 32-bit integers or 64-bit integers. -/
inductive SwitchCase where
  | int
  | long
  | default
  deriving Repr

/-- The switch class of a discriminant type: `.int` for every `int` type, `.long` for `long`, and
`.default` for any other type. -/
def classifySwitch : Clight.CType → SwitchCase
  | .int _ _ _ => .int
  | .long _ _ => .long
  | _ => .default

end CertiLean.CompCert.V318.Concrete

/-!
## Context for concrete CompCert scalar operations

Scalar Clight operations depend on composite sizes and on the current
memory's pointer-validity predicate. This section isolates those two inputs
in `Context`, and defines the six comparisons with the integer, float, and
pointer comparisons built on them.
-/

namespace CertiLean.CompCert.V318.Concrete.Scalar

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/--
The inputs of CompCert's scalar operations besides the operands, their types and
the memory: the composite environment and the pointer-validity test of a memory.

The offset of `validPointer` is an integer rather than a modular word because
CompCert tests `unsigned offset - 1` when recognizing a one-past pointer.
-/
structure Context (Memory : Type) where
  /-- The composite environment, which gives the sizes of struct and union types. -/
  composites : CompositeEnvironment
  /-- Whether an integer offset of a block is a valid pointer in a memory. -/
  validPointer : Memory → Block → Int → Bool

/-- The size in bytes of a type in the composite environment of the context (`Concrete.sizeOf`). -/
def Context.sizeOf
    {Memory : Type}
    (context : Context Memory)
    (type : Clight.CType) :
    Int :=
  Concrete.sizeOf context.composites type

/-- Weak pointer validity: the unsigned value of `offset` in `block` is valid in `memory`, or the
offset one below it is (a one-past-the-end pointer). -/
def Context.weakValidPointer
    {Memory : Type}
    (context : Context Memory)
    (memory : Memory)
    (block : Block)
    (offset : Offset) :
    Bool :=
  let unsignedOffset : Int := Int.ofNat offset.toNat
  context.validPointer memory block unsignedOffset ||
    context.validPointer memory block (unsignedOffset - 1)

/-- The six comparisons used by CompCert integer, float, and pointer values. -/
inductive Comparison where
  | equal
  | notEqual
  | less
  | lessEqual
  | greater
  | greaterEqual
  deriving Repr

/-- The comparison of a Clight binary operation: `some` of the matching `Comparison` for the six
comparison operators, `none` for any other operation. -/
def comparisonOfOperation :
    Clight.BinaryOperation → Option Comparison
  | .equal => some .equal
  | .notEqual => some .notEqual
  | .less => some .less
  | .lessEqual => some .lessEqual
  | .greater => some .greater
  | .greaterEqual => some .greaterEqual
  | _ => none

/-- CompCert `Val.of_bool`. -/
def valueOfBool (value : Bool) : Value :=
  if value then
    .int Word32.one
  else
    .int Word32.zero

/-- The result of a comparison between two pointers known to differ (into different blocks, or null
against a weakly valid pointer): `==` is false, `!=` is true, and the four order comparisons are
`none`. -/
def compareDifferentBlocks : Comparison → Option Bool
  | .equal => some false
  | .notEqual => some true
  | .less
  | .lessEqual
  | .greater
  | .greaterEqual => none

/-- CompCert's comparison of two integer words of one width (`Int.cmp`/`Int.cmpu` at 32 bits,
`Int64.cmp`/`Int64.cmpu` at 64 bits): `signedness` picks the signed or the unsigned order; equality
does not depend on it. -/
def compareWord {Word : Type} {width : Nat} [FixedWord Word width]
    (signedness : Clight.Signedness)
    (comparison : Comparison)
    (left right : Word) :
    Bool :=
  match comparison, signedness with
  | .equal, _ => FixedWord.equal left right
  | .notEqual, _ => !(FixedWord.equal left right)
  | .less, .signed => FixedWord.signedLess left right
  | .less, .unsigned => FixedWord.unsignedLess left right
  | .lessEqual, .signed => FixedWord.signedLessEqual left right
  | .lessEqual, .unsigned => FixedWord.unsignedLessEqual left right
  | .greater, .signed => FixedWord.signedLess right left
  | .greater, .unsigned => FixedWord.unsignedLess right left
  | .greaterEqual, .signed => FixedWord.signedLessEqual right left
  | .greaterEqual, .unsigned => FixedWord.unsignedLessEqual right left

/-- CompCert `Float.cmp` and `Float32.cmp`: the six comparisons of two floats of one format, by the
equality and order tests of the format's model. -/
def compareFloat {Word Model : Type} [FloatModel Model] [FloatFormat Word Model]
    (comparison : Comparison)
    (left right : Word) :
    Bool :=
  match comparison with
  | .equal => FloatFormat.equal left right
  | .notEqual => FloatFormat.notEqual left right
  | .less => FloatFormat.less left right
  | .lessEqual => FloatFormat.lessEqual left right
  | .greater => FloatFormat.greater left right
  | .greaterEqual => FloatFormat.greaterEqual left right

/--
CompCert `Val.cmplu_bool` on the pinned pointer-width-64 target.

This operation compares unsigned long values and pointers, including the
defined null-versus-valid-pointer and same/different-block cases.
-/
def pointerCompare
    {Memory : Type}
    (context : Context Memory)
    (memory : Memory)
    (comparison : Comparison)
    (left right : Value) :
    Option Bool :=
  match left, right with
  | .long leftBits, .long rightBits =>
      some (compareWord .unsigned comparison leftBits rightBits)
  | .long leftBits, .pointer rightBlock rightOffset =>
      if FixedWord.equal leftBits Word64.zero &&
          context.weakValidPointer memory rightBlock rightOffset then
        compareDifferentBlocks comparison
      else
        none
  | .pointer leftBlock leftOffset, .pointer rightBlock rightOffset =>
      if leftBlock = rightBlock then
        if context.weakValidPointer memory leftBlock leftOffset &&
            context.weakValidPointer memory rightBlock rightOffset then
          some
            (compareWord .unsigned comparison leftOffset rightOffset)
        else
          none
      else
        let leftValid :=
          context.validPointer memory leftBlock (Int.ofNat leftOffset.toNat)
        let rightValid :=
          context.validPointer memory rightBlock (Int.ofNat rightOffset.toNat)
        if leftValid && rightValid then
          compareDifferentBlocks comparison
        else
          none
  | .pointer leftBlock leftOffset, .long rightBits =>
      if FixedWord.equal rightBits Word64.zero &&
          context.weakValidPointer memory leftBlock leftOffset then
        compareDifferentBlocks comparison
      else
        none
  | _, _ =>
      none

/-- `valueOfBool true` is the `int` word 1. -/
@[simp]
theorem valueOfBool_true :
    valueOfBool true = .int Word32.one := by
  rfl

/-- `valueOfBool false` is the `int` word 0. -/
@[simp]
theorem valueOfBool_false :
    valueOfBool false = .int Word32.zero := by
  rfl

end CertiLean.CompCert.V318.Concrete.Scalar

/-!
## Concrete CompCert casts and truth conversion

These definitions execute the cast, truth-value, and switch-discriminant
branches selected by the pinned CompCert 3.18 classifications.
-/

namespace CertiLean.CompCert.V318.Concrete.Scalar

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/-- CompCert's cast of `value` from type `source` to type `target` on LP64, by the class
`classifyCast source target`: the integer, long and float conversions on the bits (a float converts
to an integer through the 32- or 64-bit word of the target signedness, `none` outside its range),
truth conversion to `_Bool` (a pointer converts to 1 when `weakValidPointer` holds in `memory` and
fails otherwise), pointers and longs unchanged between long and pointer types, struct and union
pointers unchanged only between types of the same name, and any value unchanged for a `void`
target; `none` for a value of another form than the class expects and for the `.default` class. -/
def cast
    {Memory : Type}
    (context : Context Memory)
    (value : Value)
    (source target : Clight.CType)
    (memory : Memory) :
    Option Value :=
  match classifyCast source target with
  | .pointer =>
      match value with
      | .pointer _ _
      | .long _ =>
          some value
      | _ =>
          none
  | .intToInt size signedness =>
      match value with
      | .int bits => some (.int (Word32.cast size signedness bits))
      | _ => none
  | .floatToFloat =>
      match value with
      | .float _ => some value
      | _ => none
  | .singleToSingle =>
      match value with
      | .single _ => some value
      | _ => none
  | .floatToSingle =>
      match value with
      | .float bits => some (.single (Binary64.toSingle bits))
      | _ => none
  | .singleToFloat =>
      match value with
      | .single bits => some (.float (Binary64.ofSingle bits))
      | _ => none
  | .intToFloat signedness =>
      match value with
      | .int bits => some (.float (FloatFormat.ofWord signedness bits))
      | _ => none
  | .intToSingle signedness =>
      match value with
      | .int bits => some (.single (FloatFormat.ofWord signedness bits))
      | _ => none
  | .floatToInt size signedness =>
      match value with
      | .float bits =>
          (FloatFormat.toWord UInt32 signedness bits).map
            (fun converted =>
              .int (Word32.cast size signedness converted))
      | _ => none
  | .singleToInt size signedness =>
      match value with
      | .single bits =>
          (FloatFormat.toWord UInt32 signedness bits).map
            (fun converted =>
              .int (Word32.cast size signedness converted))
      | _ => none
  | .longToLong =>
      match value with
      | .long _ => some value
      | _ => none
  | .intToLong signedness =>
      match value with
      | .int bits => some (.long (Word32.toLong signedness bits))
      | _ => none
  | .longToInt size signedness =>
      match value with
      | .long bits => some (.int (Word64.toInt size signedness bits))
      | _ => none
  | .longToFloat signedness =>
      match value with
      | .long bits => some (.float (FloatFormat.ofWord signedness bits))
      | _ => none
  | .longToSingle signedness =>
      match value with
      | .long bits => some (.single (FloatFormat.ofWord signedness bits))
      | _ => none
  | .floatToLong signedness =>
      match value with
      | .float bits =>
          (FloatFormat.toWord UInt64 signedness bits).map Value.long
      | _ => none
  | .singleToLong signedness =>
      match value with
      | .single bits =>
          (FloatFormat.toWord UInt64 signedness bits).map Value.long
      | _ => none
  | .intToBool =>
      match value with
      | .int bits =>
          some (valueOfBool (!(FixedWord.equal bits Word32.zero)))
      | _ =>
          none
  | .longToBool =>
      match value with
      | .long bits =>
          some (valueOfBool (!(FixedWord.equal bits Word64.zero)))
      | .pointer block offset =>
          if context.weakValidPointer memory block offset then
            some (valueOfBool true)
          else
            none
      | _ =>
          none
  | .floatToBool =>
      match value with
      | .float bits => some (valueOfBool (FloatFormat.truth bits))
      | _ => none
  | .singleToBool =>
      match value with
      | .single bits => some (valueOfBool (FloatFormat.truth bits))
      | _ => none
  | .struct sourceName targetName =>
      match value with
      | .pointer _ _ =>
          if sourceName = targetName then some value else none
      | _ =>
          none
  | .union sourceName targetName =>
      match value with
      | .pointer _ _ =>
          if sourceName = targetName then some value else none
      | _ =>
          none
  | .void =>
      some value
  | .default =>
      none

/-- The C truth value of `value` at `type`, by `classifyBool type`: an `int` or `long` word is true
when not zero, a `double` or `float` by `FloatFormat.truth` (NaNs true, both zeros false), and a
pointer is true when `weakValidPointer` holds in `memory` and `none` otherwise; `none` for a value
of another form than the class expects and for the `.default` class. -/
def boolValue
    {Memory : Type}
    (context : Context Memory)
    (value : Value)
    (type : Clight.CType)
    (memory : Memory) :
    Option Bool :=
  match classifyBool type with
  | .int =>
      match value with
      | .int bits => some (!(FixedWord.equal bits Word32.zero))
      | _ => none
  | .long =>
      match value with
      | .long bits => some (!(FixedWord.equal bits Word64.zero))
      | .pointer block offset =>
          if context.weakValidPointer memory block offset then
            some true
          else
            none
      | _ => none
  | .float =>
      match value with
      | .float bits => some (FloatFormat.truth bits)
      | _ => none
  | .single =>
      match value with
      | .single bits => some (FloatFormat.truth bits)
      | _ => none
  | .default =>
      none

/-- At a type of the `int` truth class (`classifyBool type = .int`: the `.int` types of every size
and signedness, which `typeConversion` keeps or promotes to `int`), the truth value of the `int`
word `bits` is whether `bits` is not zero, at every context and memory. -/
theorem boolValue_int
    {Memory : Type}
    (context : Context Memory)
    {type : Clight.CType}
    (int : classifyBool type = .int)
    (bits : UInt32)
    (memory : Memory) :
    boolValue context (.int bits) type memory = some (!(FixedWord.equal bits Word32.zero)) := by
  simp only [boolValue, int]

/-- The switch discriminant of `value` at `type`: the unsigned value of an `int` word at an `int`
type or of a `long` word at a `long` type, and `none` otherwise. -/
def switchArgument
    (value : Value)
    (type : Clight.CType) :
    Option Int :=
  match classifySwitch type with
  | .int =>
      match value with
      | .int bits => some (Int.ofNat (FixedWord.unsigned bits))
      | _ => none
  | .long =>
      match value with
      | .long bits => some (Int.ofNat (FixedWord.unsigned bits))
      | _ => none
  | .default =>
      none

end CertiLean.CompCert.V318.Concrete.Scalar

/-!
## Concrete CompCert common arithmetic

This section implements CompCert's usual binary conversions and the numeric
operation selected after both operands have been cast to the common type.
-/

namespace CertiLean.CompCert.V318.Concrete.Scalar

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/-- The usual arithmetic and comparisons of two machine integers of one width, as CompCert's
`Val.add`, `Val.divs`/`divu`, `Val.cmp_bool`/`cmpu_bool` and the rest at `int` and at `long`; `wrap` is
the value constructor of the width (`Value.int` or `Value.long`). Shifts are not here (`shift`). -/
def evaluateWord {W : Type} {width : Nat} [FixedWord W width]
    (wrap : W → Value)
    (operation : Clight.BinaryOperation)
    (signedness : Clight.Signedness)
    (left right : W) :
    Option Value :=
  match operation with
  | .add => some (wrap (FixedWord.add left right))
  | .sub => some (wrap (FixedWord.sub left right))
  | .mul => some (wrap (FixedWord.mul left right))
  | .div => (FixedWord.div? signedness left right).map wrap
  | .mod => (FixedWord.rem? signedness left right).map wrap
  | .and => some (wrap (FixedWord.bitAnd left right))
  | .or => some (wrap (FixedWord.bitOr left right))
  | .xor => some (wrap (FixedWord.bitXor left right))
  | .equal
  | .notEqual
  | .less
  | .lessEqual
  | .greater
  | .greaterEqual =>
      (comparisonOfOperation operation).map
        (fun comparison =>
          valueOfBool
            (compareWord signedness comparison left right))
  | .shiftLeft
  | .shiftRight =>
      none

/-- The arithmetic and comparisons of two floats of one format, as CompCert's `Val.addf`, `subf`,
`mulf`, `divf`, `cmpf_bool` and their `single` forms; `wrap` is the value constructor of the format
(`Value.float` or `Value.single`). -/
def evaluateFloat {Word Model : Type} [FloatModel Model] [FloatFormat Word Model]
    [AndOp Word] [OrOp Word] [XorOp Word] [DecidableEq Word] [OfNat Word 0]
    (wrap : Word → Value)
    (operation : Clight.BinaryOperation)
    (left right : Word) :
    Option Value :=
  match operation with
  | .add => some (wrap (FloatFormat.add left right))
  | .sub => some (wrap (FloatFormat.sub left right))
  | .mul => some (wrap (FloatFormat.mul left right))
  | .div => some (wrap (FloatFormat.div left right))
  | .equal
  | .notEqual
  | .less
  | .lessEqual
  | .greater
  | .greaterEqual =>
      (comparisonOfOperation operation).map
        (fun comparison =>
          valueOfBool (compareFloat comparison left right))
  | .mod
  | .and
  | .or
  | .xor
  | .shiftLeft
  | .shiftRight =>
      none

/-- The usual binary conversions followed by the arithmetic or comparison `operation`: both operands
are cast to the common type `binaryArithmeticType (classifyBinaryArithmetic leftType rightType)`,
then evaluated by `evaluateWord` at `int` or `long` and by `evaluateFloat` at `double` or
`float`; `none` when a cast fails, for the `.default` class, or when the operation fails. -/
def binaryArithmetic
    {Memory : Type}
    (context : Context Memory)
    (operation : Clight.BinaryOperation)
    (left : Value)
    (leftType : Clight.CType)
    (right : Value)
    (rightType : Clight.CType)
    (memory : Memory) :
    Option Value :=
  let classification := classifyBinaryArithmetic leftType rightType
  let commonType := binaryArithmeticType classification
  match cast context left leftType commonType memory,
      cast context right rightType commonType memory with
  | some convertedLeft, some convertedRight =>
      match classification, convertedLeft, convertedRight with
      | .int signedness, .int leftBits, .int rightBits =>
          evaluateWord Value.int operation signedness leftBits rightBits
      | .long signedness, .long leftBits, .long rightBits =>
          evaluateWord Value.long operation signedness leftBits rightBits
      | .float, .float leftBits, .float rightBits =>
          evaluateFloat Value.float operation leftBits rightBits
      | .single, .single leftBits, .single rightBits =>
          evaluateFloat Value.single operation leftBits rightBits
      | _, _, _ =>
          none
  | _, _ =>
      none

end CertiLean.CompCert.V318.Concrete.Scalar

/-!
## Concrete CompCert pointer arithmetic, shifts, and comparisons
-/

namespace CertiLean.CompCert.V318.Concrete.Scalar

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/-- A 32-bit index as a 64-bit pointer offset, sign or zero extended by `signedness`
(`Word32.toLong`). -/
def offsetOfWord32
    (signedness : Clight.Signedness)
    (value : UInt32) :
    Offset :=
  Word32.toLong signedness value

/-- The byte offset of `index` elements of size `size`: `repr size * index` modulo `2 ^ 64`. -/
def scaledOffset
    (size : Int)
    (index : UInt64) :
    Offset :=
  FixedWord.mul (FixedWord.repr size : Word64.Word) index

/-- Pointer plus `int`: the offset of a pointer (or a `long` address) plus the `int` word, extended by
`signedness` and scaled by the size of `element`, modulo `2 ^ 64`; `none` for operands of another
form. -/
def addPointerInt
    {Memory : Type}
    (context : Context Memory)
    (element : Clight.CType)
    (signedness : Clight.Signedness)
    (pointer integer : Value) :
    Option Value :=
  match pointer, integer with
  | .pointer block offset, .int bits =>
      some
        (.pointer block
          (FixedWord.add offset
            (scaledOffset (context.sizeOf element)
              (offsetOfWord32 signedness bits))))
  | .long address, .int bits =>
      some
        (.long
          (FixedWord.add address
            (scaledOffset (context.sizeOf element)
              (Word32.toLong signedness bits))))
  | _, _ =>
      none

/-- Pointer plus `long`: the offset of a pointer (or a `long` address) plus the `long` word scaled by
the size of `element`, modulo `2 ^ 64`; `none` for operands of another form. -/
def addPointerLong
    {Memory : Type}
    (context : Context Memory)
    (element : Clight.CType)
    (pointer integer : Value) :
    Option Value :=
  match pointer, integer with
  | .pointer block offset, .long bits =>
      some
        (.pointer block
          (FixedWord.add offset
            (scaledOffset (context.sizeOf element) bits)))
  | .long address, .long bits =>
      some
        (.long
          (FixedWord.add address
            (scaledOffset (context.sizeOf element) bits)))
  | _, _ =>
      none

/-- Clight `+` at the operand types: the pointer cases of `classifyAdd` by `addPointerInt` and
`addPointerLong` (with the integer operand on either side), and any other pair by
`binaryArithmetic` with `.add`. -/
def add
    {Memory : Type}
    (context : Context Memory)
    (left : Value)
    (leftType : Clight.CType)
    (right : Value)
    (rightType : Clight.CType)
    (memory : Memory) :
    Option Value :=
  match classifyAdd leftType rightType with
  | .pointerInt element signedness =>
      addPointerInt context element signedness left right
  | .pointerLong element =>
      addPointerLong context element left right
  | .intPointer signedness element =>
      addPointerInt context element signedness right left
  | .longPointer element =>
      addPointerLong context element right left
  | .default =>
      binaryArithmetic context .add left leftType right rightType memory

/-- Pointer minus `int`: the offset of a pointer (or a `long` address) minus the `int` word, extended
by `signedness` and scaled by the size of `element`, modulo `2 ^ 64`; `none` for operands of
another form. -/
def subtractPointerInt
    {Memory : Type}
    (context : Context Memory)
    (element : Clight.CType)
    (signedness : Clight.Signedness)
    (pointer integer : Value) :
    Option Value :=
  match pointer, integer with
  | .pointer block offset, .int bits =>
      some
        (.pointer block
          (FixedWord.sub offset
            (scaledOffset (context.sizeOf element)
              (offsetOfWord32 signedness bits))))
  | .long address, .int bits =>
      some
        (.long
          (FixedWord.sub address
            (scaledOffset (context.sizeOf element)
              (Word32.toLong signedness bits))))
  | _, _ =>
      none

/-- Pointer minus `long`: the offset of a pointer (or a `long` address) minus the `long` word scaled
by the size of `element`, modulo `2 ^ 64`; `none` for operands of another form. -/
def subtractPointerLong
    {Memory : Type}
    (context : Context Memory)
    (element : Clight.CType)
    (pointer integer : Value) :
    Option Value :=
  match pointer, integer with
  | .pointer block offset, .long bits =>
      some
        (.pointer block
          (FixedWord.sub offset
            (scaledOffset (context.sizeOf element) bits)))
  | .long address, .long bits =>
      some
        (.long
          (FixedWord.sub address
            (scaledOffset (context.sizeOf element) bits)))
  | _, _ =>
      none

/-- Pointer minus pointer: for two pointers into the same block and an element size `size` with
`0 < size ≤ 2 ^ 63 - 1`, the signed 64-bit quotient of the offset difference by `size`, as a
`long`; `none` otherwise. -/
def subtractPointers
    {Memory : Type}
    (context : Context Memory)
    (element : Clight.CType)
    (left right : Value) :
    Option Value :=
  match left, right with
  | .pointer leftBlock leftOffset, .pointer rightBlock rightOffset =>
      if leftBlock = rightBlock then
        let size := context.sizeOf element
        if 0 < size ∧ size ≤ (2 ^ 63 - 1 : Int) then
          (FixedWord.div? .signed
            (FixedWord.sub leftOffset rightOffset)
            (FixedWord.repr size : Word64.Word)).map Value.long
        else
          none
      else
        none
  | _, _ =>
      none

/-- Clight binary `-` at the operand types: the pointer cases of `classifySubtract` by
`subtractPointerInt`, `subtractPointers` and `subtractPointerLong`, and any other pair by
`binaryArithmetic` with `.sub`. -/
def subtract
    {Memory : Type}
    (context : Context Memory)
    (left : Value)
    (leftType : Clight.CType)
    (right : Value)
    (rightType : Clight.CType)
    (memory : Memory) :
    Option Value :=
  match classifySubtract leftType rightType with
  | .pointerInt element signedness =>
      subtractPointerInt context element signedness left right
  | .pointerPointer element =>
      subtractPointers context element left right
  | .pointerLong element =>
      subtractPointerLong context element left right
  | .default =>
      binaryArithmetic context .sub left leftType right rightType memory

/-- Clight `<<` and `>>` (`operation` is `.shiftLeft` or `.shiftRight`), by `classifyShift`: the
`int` or `long` left operand shifted by the unsigned value of the `int` or `long` right operand,
with an arithmetic right shift for a signed class; `none` when that amount is not below the width
of the left operand, for any other operation, and for operands of another form. -/
def shift
    (operation : Clight.BinaryOperation)
    (left : Value)
    (leftType : Clight.CType)
    (right : Value)
    (rightType : Clight.CType) :
    Option Value :=
  let shiftWord32
      (signedness : Clight.Signedness)
      (value amount : UInt32) :=
    match operation with
    | .shiftLeft => FixedWord.shiftLeft value amount
    | .shiftRight => FixedWord.shiftRight signedness value amount
    | _ => none
  let shiftWord32Long
      (signedness : Clight.Signedness)
      (value : UInt32)
      (amount : UInt64) :=
    match operation with
    | .shiftLeft => FixedWord.shiftLeft value amount
    | .shiftRight => FixedWord.shiftRight signedness value amount
    | _ => none
  let shiftWord64Int
      (signedness : Clight.Signedness)
      (value : UInt64)
      (amount : UInt32) :=
    match operation with
    | .shiftLeft => FixedWord.shiftLeft value amount
    | .shiftRight => FixedWord.shiftRight signedness value amount
    | _ => none
  let shiftWord64
      (signedness : Clight.Signedness)
      (value amount : UInt64) :=
    match operation with
    | .shiftLeft => FixedWord.shiftLeft value amount
    | .shiftRight => FixedWord.shiftRight signedness value amount
    | _ => none
  match classifyShift leftType rightType, left, right with
  | .intInt signedness, .int leftBits, .int rightBits =>
      (shiftWord32 signedness leftBits rightBits).map Value.int
  | .intLong signedness, .int leftBits, .long rightBits =>
      (shiftWord32Long signedness leftBits rightBits).map Value.int
  | .longInt signedness, .long leftBits, .int rightBits =>
      (shiftWord64Int signedness leftBits rightBits).map Value.long
  | .longLong signedness, .long leftBits, .long rightBits =>
      (shiftWord64 signedness leftBits rightBits).map Value.long
  | _, _, _ =>
      none

/-- Clight comparison `comparison` at the operand types, by `classifyCompare`: the pointer cases by
`pointerCompare` (an `int` operand first extended to a `long` by its signedness), as the `int`
word 0 or 1, and any other pair by `binaryArithmetic` with the matching comparison operator. -/
def compare
    {Memory : Type}
    (context : Context Memory)
    (comparison : Comparison)
    (left : Value)
    (leftType : Clight.CType)
    (right : Value)
    (rightType : Clight.CType)
    (memory : Memory) :
    Option Value :=
  let comparePointers (first second : Value) :=
    (pointerCompare context memory comparison first second).map valueOfBool
  match classifyCompare leftType rightType with
  | .pointerPointer =>
      comparePointers left right
  | .pointerInt signedness =>
      match right with
      | .int bits =>
          comparePointers left (.long (Word32.toLong signedness bits))
      | _ =>
          none
  | .intPointer signedness =>
      match left with
      | .int bits =>
          comparePointers (.long (Word32.toLong signedness bits)) right
      | _ =>
          none
  | .pointerLong =>
      match right with
      | .long _
      | .pointer _ _ =>
          comparePointers left right
      | _ =>
          none
  | .longPointer =>
      match left with
      | .long _
      | .pointer _ _ =>
          comparePointers left right
      | _ =>
          none
  | .default =>
      let operation :=
        match comparison with
        | .equal => Clight.BinaryOperation.equal
        | .notEqual => .notEqual
        | .less => .less
        | .lessEqual => .lessEqual
        | .greater => .greater
        | .greaterEqual => .greaterEqual
      binaryArithmetic context operation
        left leftType right rightType memory

end CertiLean.CompCert.V318.Concrete.Scalar

/-!
## Concrete CompCert unary operations
-/

namespace CertiLean.CompCert.V318.Concrete.Scalar

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/-- Clight `!`: the `int` word 1 when `boolValue` of `value` at `type` is false, 0 when it is true,
and `none` when it is `none`. -/
def notBool
    {Memory : Type}
    (context : Context Memory)
    (value : Value)
    (type : Clight.CType)
    (memory : Memory) :
    Option Value :=
  (boolValue context value type memory).map
    (fun truth => valueOfBool (!truth))

/-- Clight `~`: the bitwise complement of an `int` or `long` word at a type of the matching
`classifyNotInt` class, and `none` otherwise. -/
def notInt
    (value : Value)
    (type : Clight.CType) :
    Option Value :=
  match classifyNotInt type, value with
  | .int _, .int bits => some (.int (FixedWord.bitNot bits))
  | .long _, .long bits => some (.long (FixedWord.bitNot bits))
  | _, _ => none

/-- Clight unary `-`: negation modulo `2 ^ 32` or `2 ^ 64` of an `int` or `long` word, and the sign
bit flipped (`FloatFormat.neg`) for a `double` or `float`, at a type of the matching
`classifyNegative` class; `none` otherwise. -/
def negative
    (value : Value)
    (type : Clight.CType) :
    Option Value :=
  match classifyNegative type, value with
  | .int _, .int bits => some (.int (FixedWord.neg bits))
  | .float, .float bits => some (.float (FloatFormat.neg bits))
  | .single, .single bits => some (.single (FloatFormat.neg bits))
  | .long _, .long bits => some (.long (FixedWord.neg bits))
  | _, _ => none

/-- The `absFloat` operation: the binary64 absolute value (`Binary64.abs`) of a `double`, of a `float`
widened by `Binary64.ofSingle`, or of an `int` or `long` converted to `double` by its signedness,
at a type of the matching `classifyNegative` class, always as a `double`; `none` otherwise. -/
def absFloat
    (value : Value)
    (type : Clight.CType) :
    Option Value :=
  match classifyNegative type, value with
  | .int signedness, .int bits =>
      some (.float (Binary64.abs (FloatFormat.ofWord signedness bits)))
  | .float, .float bits =>
      some (.float (Binary64.abs bits))
  | .single, .single bits =>
      some (.float (Binary64.abs (Binary64.ofSingle bits)))
  | .long signedness, .long bits =>
      some (.float (Binary64.abs (FloatFormat.ofWord signedness bits)))
  | _, _ =>
      none

/-- A Clight unary operation on `value` at `type`: `notBool`, `notInt`, `negative` or `absFloat`. -/
def unary
    {Memory : Type}
    (context : Context Memory)
    (operation : Clight.UnaryOperation)
    (value : Value)
    (type : Clight.CType)
    (memory : Memory) :
    Option Value :=
  match operation with
  | .notBool => notBool context value type memory
  | .notInt => notInt value type
  | .neg => negative value type
  | .absFloat => absFloat value type

end CertiLean.CompCert.V318.Concrete.Scalar

/-!
## Concrete CompCert 3.18 scalar semantics

This section defines `binary`, which dispatches each Clight binary operation
to the addition, subtraction, common arithmetic, shift, or comparison semantics
above, for the pinned x86-64 LP64 target.
-/

namespace CertiLean.CompCert.V318.Concrete.Scalar

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/-- A Clight binary operation on `left` at `leftType` and `right` at `rightType`: `+` by `add`,
`-` by `subtract`, `*`, `/`, `%`, `&`, `|` and `^` by `binaryArithmetic`, the shifts by `shift`,
and the six comparisons by `compare`. -/
def binary
    {Memory : Type}
    (context : Context Memory)
    (operation : Clight.BinaryOperation)
    (left : Value)
    (leftType : Clight.CType)
    (right : Value)
    (rightType : Clight.CType)
    (memory : Memory) :
    Option Value :=
  match operation with
  | .add =>
      add context left leftType right rightType memory
  | .sub =>
      subtract context left leftType right rightType memory
  | .mul
  | .div
  | .mod
  | .and
  | .or
  | .xor =>
      binaryArithmetic context operation
        left leftType right rightType memory
  | .shiftLeft
  | .shiftRight =>
      shift operation left leftType right rightType
  | .equal
  | .notEqual
  | .less
  | .lessEqual
  | .greater
  | .greaterEqual =>
      match comparisonOfOperation operation with
      | some comparison =>
          compare context comparison
            left leftType right rightType memory
      | none =>
          none

end CertiLean.CompCert.V318.Concrete.Scalar

/-!
## Properties of the concrete CompCert 3.18 scalar semantics

This section defines `CanonicalFor`, the values a same-type cast keeps, and
proves the closure properties of casts that the IR-to-generated-C simulation
uses: a successful cast yields a canonical value, a canonical value is fixed by
a cast to its type, and so casts are idempotent.
-/

namespace CertiLean.CompCert.V318.Concrete.Scalar

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/--
The concrete values that are stable representations of a Clight target type.

Integer values record the truncation or extension invariant imposed by their
target integer type. The other scalar and aggregate cases record the exact
value constructors accepted by a same-type CompCert cast.
-/
def CanonicalFor :
    Clight.CType → Value → Prop
  | .void, _ =>
      True
  | .int size signedness _, .int bits =>
      Word32.cast size signedness bits = bits
  | .long _ _, .long _ =>
      True
  | .long _ _, .pointer _ _ =>
      True
  | .float .f64 _, .float _ =>
      True
  | .float .f32 _, .single _ =>
      True
  | .pointer _ _, .long _ =>
      True
  | .pointer _ _, .pointer _ _ =>
      True
  | .struct _ _, .pointer _ _ =>
      True
  | .union _ _, .pointer _ _ =>
      True
  | _, _ =>
      False

/--
The CompCert truth conversion returns the original word when that word is
already a canonical `_Bool` representation.
-/
theorem valueOfBool_not_equal_of_bool_canonical
    (bits : UInt32)
    (canonical :
      (if FixedWord.equal bits Word32.zero then
        Word32.zero
      else
        Word32.one) = bits) :
    valueOfBool (!(FixedWord.equal bits Word32.zero)) =
      .int bits := by
  cases equalEquation : FixedWord.equal bits Word32.zero <;>
    simp_all [valueOfBool]

/-- `valueOfBool truth` is canonical for every `_Bool` type, of either signedness and with any
attributes. -/
@[simp]
theorem canonicalFor_valueOfBool
    (signedness : Clight.Signedness)
    (attr : Clight.Attr)
    (truth : Bool) :
    CanonicalFor
      (.int .ibool signedness attr)
      (valueOfBool truth) := by
  cases truth <;>
    simp [CanonicalFor]

/-- A canonical value is fixed by another cast to its represented type. -/
theorem cast_canonical
    {Memory : Type}
    (context : Context Memory)
    {target : Clight.CType}
    {value : Value}
    {memory : Memory}
    (canonical : CanonicalFor target value) :
    cast context value target target memory = some value := by
  cases target with
  | void =>
      simp [cast, classifyCast]
  | int size signedness attr =>
      cases size <;> cases signedness <;> cases value <;>
        simp_all [CanonicalFor, cast, classifyCast, Word32.cast,
          valueOfBool_not_equal_of_bool_canonical]
  | long signedness attr =>
      cases value <;>
        simp_all [CanonicalFor, cast, classifyCast]
  | float size attr =>
      cases size <;> cases value <;>
        simp_all [CanonicalFor, cast, classifyCast]
  | pointer element attr =>
      cases value <;>
        simp_all [CanonicalFor, cast, classifyCast]
  | array element length attr =>
      cases value <;>
        simp_all [CanonicalFor]
  | function arguments result convention =>
      cases value <;>
        simp_all [CanonicalFor]
  | struct name attr =>
      cases value <;>
        simp_all [CanonicalFor, cast, classifyCast]
  | union name attr =>
      cases value <;>
        simp_all [CanonicalFor, cast, classifyCast]

set_option maxHeartbeats 1000000 in
/-- Every successful concrete cast produces a canonical target value. -/
theorem canonical_of_cast
    {Memory : Type}
    (context : Context Memory)
    {value converted : Value}
    {source target : Clight.CType}
    {memory : Memory}
    (convertedEquation :
      cast context value source target memory = some converted) :
    CanonicalFor target converted := by
  cases target with
  | void =>
      simp [CanonicalFor]
  | int size signedness attr =>
      cases size <;> cases signedness <;>
        cases source <;> cases value <;>
        (try cases ‹Clight.FloatSize›) <;>
        simp_all [cast, classifyCast, Word64.toInt]
      all_goals
        first
        | rw [← convertedEquation]
          first
          | exact canonicalFor_valueOfBool _ _ _
          | simp [CanonicalFor, Word32.cast_idempotent]
        | rcases convertedEquation with
            ⟨convertedBits, conversionEquation, valueEquation⟩
          rw [← valueEquation]
          simp [CanonicalFor, Word32.cast_idempotent]
        | rcases convertedEquation with
            ⟨conditionEquation, valueEquation⟩
          rw [← valueEquation]
          simp [CanonicalFor]
  | long signedness attr =>
      cases source <;> cases value <;>
        (try cases ‹Clight.FloatSize›) <;>
        simp_all [cast, classifyCast]
      all_goals
        first
        | rw [← convertedEquation]
          simp [CanonicalFor]
        | rcases convertedEquation with
            ⟨convertedBits, conversionEquation, valueEquation⟩
          rw [← valueEquation]
          simp [CanonicalFor]
  | float size attr =>
      cases size <;> cases source <;> cases value <;>
        (try cases ‹Clight.FloatSize›) <;>
        simp_all [CanonicalFor, cast, classifyCast] <;>
        (try rw [← convertedEquation]) <;>
        (try simp_all)
  | pointer element attr =>
      cases source <;> cases value <;>
        simp_all [CanonicalFor, cast, classifyCast] <;>
        (try rw [← convertedEquation]) <;>
        (try simp_all)
  | array element length attr =>
      cases source <;> cases value <;>
        simp_all [cast, classifyCast]
  | function arguments result convention =>
      cases source <;> cases value <;>
        simp_all [cast, classifyCast]
  | struct name attr =>
      cases source <;> cases value <;>
        simp_all [CanonicalFor, cast, classifyCast]
      all_goals
        rcases convertedEquation with
          ⟨nameEquation, valueEquation⟩
        subst converted
        simp
  | union name attr =>
      cases source <;> cases value <;>
        simp_all [CanonicalFor, cast, classifyCast]
      all_goals
        rcases convertedEquation with
          ⟨nameEquation, valueEquation⟩
        subst converted
        simp

/--
A successful concrete cast produces a value fixed by the same target cast.
-/
theorem cast_idempotent
    {Memory : Type}
    (context : Context Memory)
    {value converted : Value}
    {source target : Clight.CType}
    {memory : Memory}
    (convertedEquation :
      cast context value source target memory = some converted) :
    cast context converted target target memory = some converted :=
  cast_canonical context (canonical_of_cast context convertedEquation)

end CertiLean.CompCert.V318.Concrete.Scalar

/- Realized here, once, for the modules that use them (each would otherwise realize its own copy): the equation
lemmas of the definitions below (`eq_<n>`, with the `else_eq` lemmas of their `_sparseCasesOn_<n>` definitions) and
the `else_eq` lemmas below. -/
attribute [local simp] CertiLean.CompCert.V318.Concrete.Scalar.Context.sizeOf
  CertiLean.CompCert.V318.Concrete.Scalar.add CertiLean.CompCert.V318.Concrete.Scalar.addPointerInt
  CertiLean.CompCert.V318.Concrete.Scalar.binary CertiLean.CompCert.V318.Concrete.Scalar.binaryArithmetic
  CertiLean.CompCert.V318.Concrete.Scalar.binaryArithmetic._sparseCasesOn_1.else_eq
  CertiLean.CompCert.V318.Concrete.Scalar.binaryArithmetic._sparseCasesOn_4.else_eq
  CertiLean.CompCert.V318.Concrete.Scalar.compare CertiLean.CompCert.V318.Concrete.Scalar.compareWord
  CertiLean.CompCert.V318.Concrete.Scalar.comparisonOfOperation
  CertiLean.CompCert.V318.Concrete.Scalar.evaluateFloat CertiLean.CompCert.V318.Concrete.Scalar.evaluateWord
  CertiLean.CompCert.V318.Concrete.Scalar.negative
  CertiLean.CompCert.V318.Concrete.Scalar.notInt CertiLean.CompCert.V318.Concrete.Scalar.offsetOfWord32
  CertiLean.CompCert.V318.Concrete.Scalar.scaledOffset CertiLean.CompCert.V318.Concrete.Scalar.shift
  CertiLean.CompCert.V318.Concrete.Scalar.shift._sparseCasesOn_1.else_eq
  CertiLean.CompCert.V318.Concrete.Scalar.shift._sparseCasesOn_4.else_eq
  CertiLean.CompCert.V318.Concrete.Scalar.unary CertiLean.CompCert.V318.Concrete.binaryArithmeticType
  CertiLean.CompCert.V318.Concrete.changeAttributes CertiLean.CompCert.V318.Concrete.classifyAdd
  CertiLean.CompCert.V318.Concrete.classifyBinaryArithmetic CertiLean.CompCert.V318.Concrete.classifyCompare
  CertiLean.CompCert.V318.Concrete.classifyNegative._sparseCasesOn_2.else_eq
  CertiLean.CompCert.V318.Concrete.classifyNegative._sparseCasesOn_3.else_eq
  CertiLean.CompCert.V318.Concrete.classifyShift CertiLean.CompCert.V318.Concrete.removeAttributes
  CertiLean.CompCert.V318.Concrete.typeConversion
