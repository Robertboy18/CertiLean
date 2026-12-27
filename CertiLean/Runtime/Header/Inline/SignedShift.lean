/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Header.Inline.SignedBitwise

/-!
# The Clight of the shifts of the signed integer types of `lean.h`

The pinned Lean 4.37.0 runtime header defines the shifts of `Int8`, `Int16`, `Int32` and `Int64`
(`lean.h`, lines 2586-2598, 2727-2739, 2867-2879 and 3009-3021) on the `uintN_t` bits of the
arguments, with the shift amount reduced to `0 … N - 1` by the signed remainder:

    static inline uint8_t lean_int8_shift_right(uint8_t a1, uint8_t a2) {
        int8_t lhs = (int8_t)a1;
        int8_t rhs = (((int8_t)a2 % 8) + 8) % 8; // this is smod 8

        return (uint8_t)(lhs >> rhs);
    }

    static inline uint8_t lean_int8_shift_left(uint8_t a1, uint8_t a2) {
        int8_t rhs = (((int8_t)a2 % 8) + 8) % 8; // this is smod 8

        // do not cast to `int8_t`, as there negative `a1` is undefined behavior
        return a1 << (uint8_t)rhs;
    }

and the same at `int16_t` (16), `int32_t` (32) and `int64_t` (64). `shiftRight` and `shiftLeft`
are these bodies in Clight1, as `bitwise`: the parameters read from memory, the locals in the
temporaries of the same names, each declaration through `SimplLocals.make_cast` (`lift`), and
the operations at the promoted type (`promoted`: `int`, or `long` at `int64_t`); the shift amount
is `shiftAmount`, and the left shift is on the unsigned word `a1` at its promoted type
(`Width.operationType`). `ccomp -dclight` (CompCert 3.18) prints these bodies for the four types.

Not here: the shifts of `ISize` (`lean.h` lines 3151-3165) and of `USize` (lines 2454-2455),
whose bodies take `sizeof(ptrdiff_t) * 8` and `sizeof(size_t) * 8`, an expression `Esizeof`:
they are the bodies of `Runtime.Header.Inline.SizeShift`, which the header checker
`Runtime.Header.Inline.evalExpr?` evaluates at the `sizeof` of the composite environment.
-/

@[expose] public section

namespace CertiLean.EmitC.SignedHeaderClight

open CertiLean.CompCert.V318

/-- The shift amount `(((intN_t)a2 % N) + N) % N` at the signed type `signed`, from the parameter
`second` of the width `width` (`N` is `width.bits`), declared through `lift`. -/
def shiftAmount (signed : Clight.CType) (width : UIntHeaderClight.Width) (second : Clight.Ident) :
    Clight.Expr :=
  let size : Clight.Expr := .constInt width.bits UIntHeaderClight.intType
  lift (.binary .mod (.binary .add (.binary .mod (.cast (.variable second width.type) signed) size
    (promoted signed)) size (promoted signed)) size (promoted signed)) signed

/-- `lean_intN_shift_right`: `intN_t lhs = (intN_t)a1; intN_t rhs = (((intN_t)a2 % N) + N) % N;
return (uintN_t)(lhs >> rhs);`, the arithmetic shift at the promoted type of `signed`. -/
def shiftRight (signed : Clight.CType) (width : UIntHeaderClight.Width)
    (first second lhs rhs : Clight.Ident) : Clight.Function :=
  UIntHeaderClight.binaryFunction width width.type first second [(lhs, signed), (rhs, signed)]
    (.sequence (.setTemp lhs (lift (.cast (.variable first width.type) signed) signed))
      (.sequence (.setTemp rhs (shiftAmount signed width second))
        (.return (some (.cast (.binary .shiftRight (.tempVariable lhs signed)
          (.tempVariable rhs signed) (promoted signed)) width.type)))))

/-- `lean_intN_shift_left`: `intN_t rhs = (((intN_t)a2 % N) + N) % N;
return a1 << (uintN_t)rhs;`, the shift of the unsigned word at its promoted type. -/
def shiftLeft (signed : Clight.CType) (width : UIntHeaderClight.Width)
    (first second rhs : Clight.Ident) : Clight.Function :=
  UIntHeaderClight.binaryFunction width width.type first second [(rhs, signed)]
    (.sequence (.setTemp rhs (shiftAmount signed width second))
      (.return (some (.binary .shiftLeft (.variable first width.type)
        (.cast (.tempVariable rhs signed) width.type) width.operationType))))

end CertiLean.EmitC.SignedHeaderClight
