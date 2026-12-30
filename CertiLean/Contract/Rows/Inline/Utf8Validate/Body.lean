/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Rows.Inline.Utf8Get.Assembly
public import CertiLean.Contract.Rows.Inline.Utf8Position.Loop
public import CertiLean.Contract.Rows.Inline.ByteHash.Bytes

/-!
# Clight byte-array validation

The release wrapper in runtime/object.cpp lines 2170–2173 initializes
the offset and character counter. Both C++ functions of runtime/utf8.cpp
lines 132–185 are inlined. Their reference arguments become shared
temporaries. Failure exits the outer function immediately. The normal
loop exit returns true. The count is incremented even though the wrapper
does not use it afterwards.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.Utf8Validate

open CertiLean.CompCert.V318 Concrete
open CertiLean.CompCert.V318.Clight (Expr Statement CType noAttr)
open CertiLean.EmitC ScalarClight
open Utf8Position
open Utf8Get (threshold pair triple quad)
open ObjectBody (object size Shape t1 t2 t3 t4 t5 t6 t7 t8)

local notation "cName" => LP64ClightContext.sourceIdentifier

def counter : Clight.Ident := cName "num_chars"
def ptr : CType := .pointer uint8Type noAttr

def member (field : _root_.String) (type : CType) : Expr :=
  let obj := Expr.cast (.variable (cName "a") object) Shape.sarray.pointer
  .field (.dereference obj Shape.sarray.type) (cName field) type

def table : Expr := member "m_data" (.array uint8Type 0 noAttr)
def stored : Expr := member "m_size" size

def byte (i : Expr) : Expr :=
  .cast (ObjectBody.index (.tempVariable t4 ptr) i uint8Type) uint32Type

def failure : Statement := .return (some (.constInt 0 signedIntType))
def success : Statement := .return (some (.constInt 1 signedIntType))

def advance (k : Nat) : Statement := .setTemp t2 (Advance.amount k)

def cont (id : Clight.Ident) (rest : Statement) : Statement :=
  let bits := Utf8Get.masked id 0xc0
  .ifThenElse (.binary .notEqual bits (.constInt 0x80 signedIntType) signedIntType) failure rest

def load (id : Clight.Ident) (j : Nat) (rest : Statement) : Statement :=
  .sequence (.setTemp id (byte (Advance.amount j))) rest

def enough (j : Nat) (rest : Statement) : Statement :=
  .ifThenElse (.binary .greaterEqual (Advance.amount j) stop signedIntType) failure rest

def check₂ : Statement :=
  .sequence (.setTemp t1 pair) <|
    .ifThenElse (threshold .less 0x80) failure (advance 2)

def check₃ : Statement :=
  .sequence (.setTemp t1 triple) <|
    .ifThenElse (threshold .less 0x800) failure <|
    .ifThenElse (threshold .greaterEqual 0xd800)
      (.ifThenElse (threshold .lessEqual 0xdfff) failure (advance 3)) (advance 3)

def check₄ : Statement :=
  .sequence (.setTemp t1 quad) <|
    .ifThenElse (threshold .less 0x10000) failure <|
    .ifThenElse (threshold .greater 0x10ffff) failure (advance 4)

def branch : Nat → Statement
  | 1 => advance 1
  | 2 => enough 1 (load t6 1 (cont t6 check₂))
  | 3 => enough 2 (load t6 1 (load t7 2 (cont t6 (cont t7 check₃))))
  | 4 => enough 3 (load t6 1 (load t7 2 (load t8 3 (cont t6 (cont t7 (cont t8 check₄))))))
  | _ => failure

def step : Statement :=
  .sequence (.setTemp t5 (byte current)) (Input.unsigned.select branch failure)

def tick : Statement :=
  .setTemp counter (.binary .add (.tempVariable counter size) (.constInt 1 signedIntType) size)

def loop : Statement :=
  .loop (.ifThenElse (.binary .less current stop signedIntType) (.sequence step tick) success) .skip

def code : Code where
  symbol := "lean_string_validate_utf8"
  function := {
    returnType := uint8Type
    callingConvention := Clight.defaultCallingConvention
    parameters := [(cName "a", object)]
    variables := []
    temporaries := [(t1, uint32Type), (t2, size), (t3, size), (t4, ptr),
      (t5, uint32Type), (t6, uint32Type), (t7, uint32Type), (t8, uint32Type), (counter, size)]
    body := .sequence (.setTemp t2 (.constLong 0 size)) <|
      .sequence (.setTemp counter (.constLong 0 size)) <|
      .sequence (.setTemp t4 table) <| .sequence (.setTemp t3 stored) loop }
  fields := [⟨cName Shape.sarray.struct, cName "m_data", 24, .full⟩,
    ⟨cName Shape.sarray.struct, cName "m_size", 8, .full⟩]

end CertiLean.Tactic.Header.Inline.Utf8Validate
