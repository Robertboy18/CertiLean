/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Header.Inline.SignedCompare

/-!
# The Clight of the bitwise operations of the signed integer types of `lean.h`

The pinned Lean 4.37.0 runtime header passes an `Int8`, `Int16`, `Int32`, or `Int64` as the
`uintN_t` of its bits and defines its bitwise and, or, exclusive or and complement as
`static inline` C functions (`lean.h`, lines 2565-2604, 2706-2745, 2846-2885 and 2988-3027) that
copy the arguments into locals of the signed type and return the `uintN_t` of the operation:

    static inline uint8_t lean_int8_land(uint8_t a1, uint8_t a2) {
        int8_t lhs = (int8_t)a1;
        int8_t rhs = (int8_t)a2;

        return (uint8_t)(lhs & rhs);
    }

    static inline uint8_t lean_int8_complement(uint8_t a) {
        int8_t arg = (int8_t)a;

        return (uint8_t)(~arg);
    }

and the same with `|` (`lor`) and `^` (`xor`) and at `int16_t`, `int32_t` and `int64_t`.
`bitwise` and `complement` are these bodies in Clight1, as `SignedHeaderClight.compare`: the
parameters read from memory (as in `Runtime.Header.Inline.UInt`) and the locals in the
temporaries of the same names, as `SimplLocals` lifts them, each declaration through
`SimplLocals.make_cast` (`lift`). The operation is at the promoted type of the operands
(`promoted`): C promotes `signed char`, `short` and `int` to `int`, and keeps `long`, the `int64_t`
of the LP64 targets. `ccomp -dclight` (CompCert 3.18) prints these bodies for the four types.

The bitwise operations of `ISize` (`lean.h` lines 3130-3171) are the same bodies at `ptrdiff_t`
and `size_t`, which are `long` and `unsigned long` on the LP64 targets: `bitwise` and `complement`
at `long` and `UIntHeaderClight.Width.uint64`, the bodies of `lean_int64_*`.
-/

@[expose] public section

namespace CertiLean.EmitC.SignedHeaderClight

open CertiLean.CompCert.V318

/-- The type of a C integer operation on two operands of the signed type `type` of the bitwise
operations: `long` at `long` (`int64_t`), `int` otherwise (`signed char`, `short` and `int`, which
the integer promotions convert to `int`). -/
def promoted (type : Clight.CType) : Clight.CType :=
  match type with
  | .long sign attr => .long sign attr
  | .void | .int .. | .float .. | .pointer .. | .array .. | .function .. | .struct ..
    | .union .. => UIntHeaderClight.intType

/-- `lean_intN_land`, `lean_intN_lor` and `lean_intN_xor` at the `operation` `&`, `|` and `^`:
`intN_t lhs = (intN_t)a1; intN_t rhs = (intN_t)a2; return (uintN_t)(lhs op rhs);` for `a1` and
`a2` of the width `width` (`uintN_t`), with `signed` the C type `intN_t`, the parameters `first`
and `second` and the temporaries `lhs` and `rhs`. -/
def bitwise (signed : Clight.CType) (width : UIntHeaderClight.Width)
    (operation : Clight.BinaryOperation) (first second lhs rhs : Clight.Ident) :
    Clight.Function :=
  UIntHeaderClight.binaryFunction width width.type first second [(lhs, signed), (rhs, signed)]
    (.sequence (.setTemp lhs (lift (.cast (.variable first width.type) signed) signed))
      (.sequence (.setTemp rhs (lift (.cast (.variable second width.type) signed) signed))
        (.return (some (.cast (.binary operation (.tempVariable lhs signed)
          (.tempVariable rhs signed) (promoted signed)) width.type)))))

/-- `lean_intN_complement`: `intN_t arg = (intN_t)a; return (uintN_t)(~arg);` for `a` of the
width `width` (`uintN_t`), with `signed` the C type `intN_t`, the parameter `first` and the
temporary `arg`. -/
def complement (signed : Clight.CType) (width : UIntHeaderClight.Width)
    (first arg : Clight.Ident) : Clight.Function where
  returnType := width.type
  callingConvention := Clight.defaultCallingConvention
  parameters := [(first, width.type)]
  variables := []
  temporaries := [(arg, signed)]
  body := .sequence (.setTemp arg (lift (.cast (.variable first width.type) signed) signed))
    (.return (some (.cast (.unary .notInt (.tempVariable arg signed) (promoted signed))
      width.type)))

end CertiLean.EmitC.SignedHeaderClight
