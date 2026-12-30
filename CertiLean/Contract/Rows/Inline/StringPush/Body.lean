/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Rows.Inline.StringPush.Encoded
public import CertiLean.Contract.Rows.Inline.UpdateBodies

/-!
# The inline string writer of lean.h

The function at lines 1488–1521 writes at most four UTF-8 bytes in place.
The calls to the count check, the object cast and the cold path remain in the body.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.StringPush

open CertiLean.CompCert.V318 ClightSemantics Concrete Concrete.Runtime
open CertiLean.CompCert.V318.Clight (CType Expr Statement noAttr)
open CertiLean.EmitC ScalarClight
open CertiLean.Runtime.Header.Inline ObjectBody

local notation "cName" => LP64ClightContext.sourceIdentifier

/-- The string argument. -/
def input : Expr := var "s" object

/-- The Unicode scalar, passed unboxed. -/
def scalar : Expr := var "c" uint32Type

/-- Shift the scalar, omitting the shift for the last six bits. -/
def shifted (n : UInt32) : Expr :=
  if n = 0 then scalar else .binary .shiftRight scalar (.constInt n signedIntType) uint32Type

/-- The payload and prefix bits before narrowing to one byte. -/
def Part.expr : Part → Expr
  | .ascii => scalar
  | .lead bits tag => .binary .or (.constInt tag signedIntType) (shifted bits) uint32Type
  | .follow bits => .binary .or (.constInt 0x80 signedIntType)
      (.binary .and (shifted bits) (.constInt 0x3f signedIntType) uint32Type) uint32Type

/-- The location of the old terminator. The addition precedes the subtraction. -/
def start : Expr :=
  let bytes := .cast (Shape.string.member "m_data" (.array char 0 noAttr) t2) bytePointer
  .binary .sub (.binary .add bytes (sizeTemp t3) bytePointer) (.constInt 1 signedIntType) bytePointer

/-- Index the pointer saved in temporary 4. -/
def dest (i : Expr) : Expr := index (.tempVariable t4 bytePointer) i uint8Type

/-- Replace the old terminator with the bytes in one arm, then set the width. -/
def write : Nat → List Part → Statement
  | i, [] => .setTemp t5 (.constInt i.toUInt32 signedIntType)
  | i, part :: more =>
    .sequence (.assign (dest (.constInt i.toUInt32 signedIntType)) (.cast part.expr uint8Type))
      (write (i + 1) more)

/-- The nested character tests in the header. -/
def emit : List Branch → Statement
  | [] => write 0 four
  | (bound, bytes) :: more =>
    .ifThenElse (.binary .less scalar (.constInt bound signedIntType) signedIntType)
      (write 0 bytes) (emit more)

/-- Read the length after the size store, increase it and return the same pointer. -/
def finish : Statement :=
  let len := Shape.string.member "m_length" size t2
  .sequence (.assign len (.binary .add len (.constInt 1 signedIntType) size))
    (.return (some input))

/-- Terminate the bytes and advance the size by the number of bytes written. -/
def terminate : Statement :=
  let n := Expr.tempVariable t5 uint32Type
  .sequence (.assign (dest n) (.constInt 0 signedIntType)) <|
  .sequence (.assign (Shape.string.member "m_size" size t2) (.binary .add (sizeTemp t3) n size))
    finish

/-- Use the fast path only if there is room for a four-byte character. -/
def exclusive : Statement :=
  .sequence (Shape.string.called t2 input).statement <|
  .sequence (.setTemp t3 (Shape.string.member "m_size" size t2)) <|
  .ifThenElse (.binary .lessEqual
    (.binary .add (sizeTemp t3) (.constInt 4 signedIntType) size)
    (Shape.string.member "m_capacity" size t2) signedIntType)
    (.sequence (.setTemp t4 start) (.sequence (emit thresholds) terminate)) .skip

/-- The library call for nonexclusive strings and for growth. -/
def cold : Statement :=
  returnedExternal t6 "lean_string_push_cold" [object, uint32Type] [input, scalar]

/-- The inline body with locals in Clight temporaries. No temporary is address-taken. -/
def push : Clight.Function where
  returnType := object
  callingConvention := Clight.defaultCallingConvention
  parameters := [(cName "s", object), (cName "c", uint32Type)]
  variables := []
  temporaries := [(t6, object), (t5, uint32Type), (t4, bytePointer), (t3, size),
    (t2, Shape.string.pointer), (t1, boolType)]
  body :=
    .sequence (Called.mk t1 exclusiveNames.isExclusive
      (GeneratedMain.DataRuntimeHeaderClight.isExclusiveFunction exclusiveNames) [input]).statement <|
    .sequence (.ifThenElse (.tempVariable t1 boolType) exclusive .skip) cold

end CertiLean.Tactic.Header.Inline.StringPush
