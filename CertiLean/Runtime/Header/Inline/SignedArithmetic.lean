/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Header.Inline.SignedBitwise

/-!
# The Clight of `abs`, `div` and `mod` of the signed integer types of `lean.h`

The pinned Lean 4.37.0 runtime header defines `abs` of `Int8`, `Int16`, `Int32`, `Int64` and
`ISize` (`lean.h` lines 2606, 2747, 2887, 3029 and 3173) on the unsigned bits, with the negation
on the unsigned word:

    static inline uint8_t lean_int8_abs(uint8_t a) {
        return (int8_t)a < 0 ? -a : a;
    }

and `div` and `mod` (lines 2549/2557, 2690/2698, 2830/2838, 2970/2979 and 3112/3121) by the
signed operation, `0` (for `div`) or the dividend (for `mod`) at a zero divisor, at `int8_t`,
`int16_t` and `int32_t` on the operands widened to the next signed type:

    static inline uint8_t lean_int8_div(uint8_t a1, uint8_t a2) {
        int8_t lhs = (int8_t)a1;
        int8_t rhs = (int8_t)a2;
        if (rhs == 0) return 0;
        return (uint8_t)((int16_t)lhs / (int16_t)rhs);
    }

and at `int64_t` (and `ptrdiff_t`, `long` on the LP64 targets) with the case `INT64_MIN / -1`
returned before the division:

    static inline uint64_t lean_int64_div(uint64_t a1, uint64_t a2) {
        int64_t lhs = (int64_t)a1;
        int64_t rhs = (int64_t)a2;
        if (rhs == 0) return 0;
        if (lhs == INT64_MIN && rhs == -1) return (uint64_t)INT64_MIN;
        return (uint64_t)(lhs / rhs);
    }

`abs`, `widened` and `checked` are these bodies in Clight1, as printed by `ccomp -dclight`
(CompCert 3.18): the conditional `?:` of `abs` and the `&&` of `checked` set a temporary of the
compiler (the C name `UIntHeaderClight.temporaryName`), the locals are temporaries of the same
names declared through `lift`, and `INT64_MIN` is `-9223372036854775807LL - 1` (`longMinimum`).
-/

@[expose] public section

namespace CertiLean.EmitC.SignedHeaderClight

open CertiLean.CompCert.V318

/-- `lean_intN_abs`: `return (intN_t)a < 0 ? -a : a;`, the comparison at the signed type `signed`
and the negation of the unsigned word at its promoted type (`Width.operationType`), through the
compiler temporary `temporary`. -/
def abs (signed : Clight.CType) (width : UIntHeaderClight.Width) (first temporary : Clight.Ident) :
    Clight.Function where
  returnType := width.type
  callingConvention := Clight.defaultCallingConvention
  parameters := [(first, width.type)]
  variables := []
  temporaries := [(temporary, width.operationType)]
  body := .sequence
    (.sequence .skip
      (.ifThenElse
        (.binary .less (.cast (.variable first width.type) signed)
          (.constInt 0 UIntHeaderClight.intType) UIntHeaderClight.intType)
        (.sequence .skip (.setTemp temporary
          (.cast (.unary .neg (.variable first width.type) width.operationType)
            width.operationType)))
        (.sequence .skip
          (.setTemp temporary (.cast (.variable first width.type) width.operationType)))))
    (.return (some (.tempVariable temporary width.operationType)))

/-- `if (rhs == 0) return value;` at the signed type `signed` of the temporary `rhs`. -/
def returnOnZero (signed : Clight.CType) (rhs : Clight.Ident) (value : Clight.Expr) :
    Clight.Statement :=
  .ifThenElse (.binary .equal (.tempVariable rhs signed) (.constInt 0 UIntHeaderClight.intType)
      UIntHeaderClight.intType)
    (.return (some value)) .skip

/-- The value of `div` (`operation` `.div`) or `mod` at a zero divisor: `0`, or the dividend
`(uintN_t)lhs`. -/
def zeroDivisorValue (operation : Clight.BinaryOperation) (signed : Clight.CType)
    (width : UIntHeaderClight.Width) (lhs : Clight.Ident) : Clight.Expr :=
  match operation with
  | .div => .constInt 0 UIntHeaderClight.intType
  | .add | .sub | .mul | .mod | .and | .or | .xor | .shiftLeft | .shiftRight
    | .equal | .notEqual | .less | .greater | .lessEqual | .greaterEqual =>
      .cast (.tempVariable lhs signed) width.type

/-- `lean_intN_div` and `lean_intN_mod` at `int8_t`, `int16_t` and `int32_t`:
`intN_t lhs = (intN_t)a1; intN_t rhs = (intN_t)a2; if (rhs == 0) return value;
return (uintN_t)((wide)lhs op (wide)rhs);`, the operation `operation` at the next signed type
`wide`. -/
def widened (signed wide : Clight.CType) (width : UIntHeaderClight.Width)
    (operation : Clight.BinaryOperation) (first second lhs rhs : Clight.Ident) : Clight.Function :=
  UIntHeaderClight.binaryFunction width width.type first second [(lhs, signed), (rhs, signed)]
    (.sequence (.setTemp lhs (lift (.cast (.variable first width.type) signed) signed))
      (.sequence (.setTemp rhs (lift (.cast (.variable second width.type) signed) signed))
        (.sequence (returnOnZero signed rhs (zeroDivisorValue operation signed width lhs))
          (.return (some (.cast (.binary operation (.cast (.tempVariable lhs signed) wide)
            (.cast (.tempVariable rhs signed) wide) (promoted wide)) width.type))))))

/-- `INT64_MIN`, `-9223372036854775807LL - 1`. -/
def longMinimum : Clight.Expr :=
  .binary .sub
    (.unary .neg (.constLong (UInt64.ofNat 9223372036854775807) (.long .signed Clight.noAttr))
      (.long .signed Clight.noAttr))
    (.constInt 1 UIntHeaderClight.intType) (.long .signed Clight.noAttr)

/-- The value of `div` (`operation` `.div`) or `mod` at `INT64_MIN` and `-1`:
`(uint64_t)INT64_MIN`, or `0`. -/
def overflowValue (operation : Clight.BinaryOperation) : Clight.Expr :=
  match operation with
  | .div => .cast longMinimum ScalarClight.uint64Type
  | .add | .sub | .mul | .mod | .and | .or | .xor | .shiftLeft | .shiftRight
    | .equal | .notEqual | .less | .greater | .lessEqual | .greaterEqual =>
      .constInt 0 UIntHeaderClight.intType

/-- `lean_int64_div` and `lean_int64_mod` (and `lean_isize_div`, `lean_isize_mod` on the LP64
targets): `int64_t lhs = (int64_t)a1; int64_t rhs = (int64_t)a2; if (rhs == 0) return value;
if (lhs == INT64_MIN && rhs == -1) return overflow; return (uint64_t)(lhs op rhs);`, the `&&`
through the compiler temporary `flag`. -/
def checked (operation : Clight.BinaryOperation) (first second lhs rhs flag : Clight.Ident) :
    Clight.Function :=
  let long : Clight.CType := .long .signed Clight.noAttr
  UIntHeaderClight.binaryFunction .uint64 ScalarClight.uint64Type first second
    [(lhs, long), (rhs, long), (flag, UIntHeaderClight.intType)]
    (.sequence (.setTemp lhs (.cast (.variable first ScalarClight.uint64Type) long))
      (.sequence (.setTemp rhs (.cast (.variable second ScalarClight.uint64Type) long))
        (.sequence (returnOnZero long rhs (zeroDivisorValue operation long .uint64 lhs))
          (.sequence
            (.sequence
              (.ifThenElse
                (.binary .equal (.tempVariable lhs long) longMinimum UIntHeaderClight.intType)
                (.setTemp flag (.cast (.binary .equal (.tempVariable rhs long)
                  (.unary .neg (.constInt 1 UIntHeaderClight.intType) UIntHeaderClight.intType)
                  UIntHeaderClight.intType) ScalarClight.boolType))
                (.setTemp flag (.constInt 0 UIntHeaderClight.intType)))
              (.ifThenElse (.tempVariable flag UIntHeaderClight.intType)
                (.return (some (overflowValue operation))) .skip))
            (.return (some (.cast (.binary operation (.tempVariable lhs long)
              (.tempVariable rhs long) long) ScalarClight.uint64Type)))))))

end CertiLean.EmitC.SignedHeaderClight
