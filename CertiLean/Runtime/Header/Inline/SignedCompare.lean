/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Header.Inline.Bool

/-!
# The Clight of the comparisons of the signed integer types of `lean.h`

The pinned Lean 4.37.0 runtime header passes an `Int8`, `Int16`, `Int32` or `Int64` as the
`uintN_t` of its bits and defines its comparisons as `static inline` C functions (`lean.h`, lines
2611-2630, 2752-2771, 2892-2911 and 3034-3053) that copy both arguments into locals of the signed
type and compare them:

    static inline uint8_t lean_int8_dec_lt(uint8_t a1, uint8_t a2) {
        int8_t lhs = (int8_t)a1;
        int8_t rhs = (int8_t)a2;

        return lhs < rhs;
    }

and the same with `==` (`dec_eq`) and `<=` (`dec_le`) and at `int16_t`, `int32_t` and `int64_t`.
`compare` is this body in Clight1 with the parameters `first` and `second` read from memory (as in
`Runtime.Header.Inline.UInt`) and the locals `lhs` and `rhs` in the temporaries of the same names,
as `SimplLocals` lifts them (their addresses are not taken): each declaration is `lhs = v;` with
`v` the cast `(int8_t)a1` passed through `SimplLocals.make_cast` at the type of the local
(`lift`), and the comparison is at `int`. clightgen 3.18 prints this body for the four types, with
the parameters as temporaries.

The comparisons of `ISize` (`lean.h` lines 3178-3197) are the same body at `ptrdiff_t` and
`size_t`, which are `long` and `unsigned long` on the LP64 targets: `compare` at `long` and
`UIntHeaderClight.Width.uint64`, the body of `lean_int64_dec_*`.
-/

@[expose] public section

namespace CertiLean.EmitC.SignedHeaderClight

open CertiLean.CompCert.V318

/-- `SimplLocals.make_cast value type`, the value stored into a local of type `type` that
`SimplLocals` lifts into a temporary: the cast `(type)value` when `type` is a `char`, `short` or
`_Bool` (an integer cast that is not the identity, `cast_case_i2i` at `I8`, `I16`, `IBool`) and
`value` itself at the other types of the comparisons, `int` and `long`. -/
def lift (value : Clight.Expr) (type : Clight.CType) : Clight.Expr :=
  match type with
  | .int .i8 _ _ | .int .i16 _ _ | .int .ibool _ _ => .cast value type
  | .int .i32 _ _ | .void | .long .. | .float .. | .pointer .. | .array ..
    | .function .. | .struct .. | .union .. => value

/-- `lean_intN_dec_eq`, `lean_intN_dec_lt` and `lean_intN_dec_le` at the `operation` `==`, `<`
and `<=`: `intN_t lhs = (intN_t)a1; intN_t rhs = (intN_t)a2; return lhs op rhs;` for `a1` and
`a2` of the width `width` (`uintN_t`), with `signed` the C type `intN_t`, the parameters `first`
and `second` and the temporaries `lhs` and `rhs`. -/
def compare (signed : Clight.CType) (width : UIntHeaderClight.Width)
    (operation : Clight.BinaryOperation) (first second lhs rhs : Clight.Ident) :
    Clight.Function :=
  UIntHeaderClight.binaryFunction width ScalarClight.uint8Type first second
    [(lhs, signed), (rhs, signed)]
    (.sequence (.setTemp lhs (lift (.cast (.variable first width.type) signed) signed))
      (.sequence (.setTemp rhs (lift (.cast (.variable second width.type) signed) signed))
        (.return (some (.binary operation (.tempVariable lhs signed) (.tempVariable rhs signed)
          UIntHeaderClight.intType)))))

end CertiLean.EmitC.SignedHeaderClight
