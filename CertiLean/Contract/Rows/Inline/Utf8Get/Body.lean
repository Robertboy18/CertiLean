/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Rows.Inline.Utf8Get.Source
public import CertiLean.Contract.Rows.Inline.Utf8Position.Advance

/-!
# The runtime UTF-8 decoder

The release C++ helper `lean_string_utf8_get_core` in runtime/object.cpp
lines 2314–2354 is inlined into the normal and panicking readers.
Its reference argument is the local result, here temporary 1. A successful
return from the helper goes straight to the caller's return of that
result. An unsuccessful branch falls through to the next test.

Both callers evaluate `lean_string_size(s) - 1` twice, first to save
the size passed to the helper and then for the initial bounds test.
The bounds of the last required byte are checked before any continuation
is read. The panic call is retained, with no assumption on its behavior.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.Utf8Get

open CertiLean.CompCert.V318 ClightSemantics Concrete Concrete.Runtime
open CertiLean.CompCert.V318.Clight (Expr Statement)
open CertiLean.EmitC ScalarClight
open CertiLean.Runtime.Header.Inline
open Utf8Position
open ObjectBody (size t1 t5 t6 t7 t8)

local notation "cName" => LP64ClightContext.sourceIdentifier

def temp (id : Clight.Ident) : Expr := .tempVariable id uint32Type

def masked (id : Clight.Ident) (mask : UInt8) : Expr :=
  .binary .and (temp id) (.constInt mask.toUInt32 signedIntType) uint32Type

def shifted (id : Clight.Ident) (mask : UInt8) (bits : UInt32) : Expr :=
  .binary .shiftLeft (masked id mask) (.constInt bits signedIntType) uint32Type

def join (l r : Expr) : Expr := .binary .or l r uint32Type

def pair : Expr := join (shifted t5 0x1f 6) (masked t6 0x3f)

def triple : Expr :=
  join (join (shifted t5 0x0f 12) (shifted t6 0x3f 6)) (masked t7 0x3f)

def quad : Expr :=
  join (join (join (shifted t5 0x07 18) (shifted t6 0x3f 12)) (shifted t7 0x3f 6)) (masked t8 0x3f)

def ok : Statement := .return (some (temp t1))

def threshold (op : Clight.BinaryOperation) (n : UInt32) : Expr :=
  .binary op (temp t1) (.constInt n signedIntType) signedIntType

def result₂ : Statement :=
  .sequence (.setTemp t1 pair) <|
  .ifThenElse (threshold .greaterEqual 0x80) ok .skip

def result₃ : Statement :=
  .sequence (.setTemp t1 triple) <|
  .ifThenElse (threshold .greaterEqual 0x800)
    (.ifThenElse (threshold .less 0xd800) ok (.ifThenElse (threshold .greater 0xdfff) ok .skip))
    .skip

def result₄ : Statement :=
  .sequence (.setTemp t1 quad) <|
  .ifThenElse (threshold .greaterEqual 0x10000)
    (.ifThenElse (threshold .lessEqual 0x10ffff) ok .skip) .skip

/-- The array access at `i + j` casts a signed char to unsigned char
and then extends to unsigned. -/
def byte (j : Nat) : Expr :=
  .cast (.cast (ObjectBody.index data (Advance.amount j) ObjectBody.char) uint8Type) uint32Type

def fetch (id : Clight.Ident) (j : Nat) (thenDo : Statement) : Statement :=
  .sequence (.setTemp id (byte j)) thenDo

def bounded (j : Nat) (body : Statement) : Statement :=
  .ifThenElse (.binary .less (Advance.amount j) stop signedIntType) body .skip

def attempt (mask pattern : UInt8) (body rest : Statement) : Statement :=
  .sequence (.ifThenElse (Input.unsigned.test mask pattern) body .skip) rest

inductive Mode
  | get
  | bang
  /-- A local return register for the pair of a success flag and a
  32-bit output reference. The all-ones sentinel is outside Unicode. -/
  | probe

namespace Mode

def failure : Mode → Statement
  | .get => .return (some (.constInt 65 signedIntType))
  | .probe => .return (some (.constInt 0xffffffff uint32Type))
  | .bang =>
    .sequence (.call (some t1)
      (.variable (cName "lean_string_utf8_get_panic")
        (.function [] uint32Type Clight.defaultCallingConvention)) []) ok

def last (mode : Mode) : Statement :=
  attempt 0xf8 0xf0 (bounded 3 (fetch t6 1 (fetch t7 2 (fetch t8 3 result₄)))) mode.failure

def third (mode : Mode) : Statement :=
  attempt 0xf0 0xe0 (bounded 2 (fetch t6 1 (fetch t7 2 result₃))) mode.last

def second (mode : Mode) : Statement :=
  attempt 0xe0 0xc0 (bounded 1 (fetch t6 1 result₂)) mode.third

def tests (mode : Mode) : Statement :=
  attempt 0x80 0 (.sequence (.setTemp t1 (temp t5)) ok) mode.second

def core (mode : Mode) : Statement :=
  .sequence (.setTemp t5 (.cast byteAt uint32Type)) mode.tests

def small (mode : Mode) : Statement :=
  .ifThenElse (.binary .greaterEqual current length signedIntType) mode.failure mode.core

def symbol : Mode → _root_.String
  | .get => "lean_string_utf8_get"
  | .bang => "lean_string_utf8_get_bang"
  | .probe => "lean_string_utf8_get_probe"

def code (mode : Mode) : Code :=
  make .unsigned mode.symbol mode.failure mode.small uint32Type uint32Type
    [(t6, uint32Type), (t7, uint32Type), (t8, uint32Type)]

end Mode

end CertiLean.Tactic.Header.Inline.Utf8Get
