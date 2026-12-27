/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Header.Inline.SignedShift

/-!
# The Clight of the shifts of `size_t` and `ptrdiff_t` in `lean.h`

The pinned Lean 4.37.0 runtime header reduces the shift amount of `USize` and `ISize` by the
number of bits of the C type, `sizeof(T) * 8` (`lean.h`, lines 2454-2455, one line each, and
3151-3165):

    static inline size_t lean_usize_shift_left(size_t a, size_t b) {
        return a << (b %  (sizeof(size_t) * 8)); }
    static inline size_t lean_usize_shift_right(size_t a, size_t b) {
        return a >> (b % (sizeof(size_t) * 8)); }

    static inline size_t lean_isize_shift_right(size_t a1, size_t a2) {
        ptrdiff_t lhs = (ptrdiff_t)a1;
        ptrdiff_t size = sizeof(ptrdiff_t) * 8;
        ptrdiff_t rhs = (((ptrdiff_t)a2 % size) + size) % size; // this is smod

        return (size_t)(lhs >> rhs);
    }

    static inline size_t lean_isize_shift_left(size_t a1, size_t a2) {
        ptrdiff_t size = sizeof(ptrdiff_t) * 8;
        ptrdiff_t rhs = (((ptrdiff_t)a2 % size) + size) % size; // this is smod

        // do not cast to `int64_t`, as there negative `a1` is undefined behavior
        return a1 << (size_t)rhs;
    }

On the LP64 targets `size_t` is `unsigned long` and `ptrdiff_t` is `long`. `sizeof(T)` is the
Clight expression `Esizeof T size_t` (`Clight.Expr.sizeOf`), so `sizeof(T) * 8` is the product
of the `size_t` `sizeof(T)` and the `int` `8` at `size_t` (`UIntHeaderClight.sizeBits`).
`UIntHeaderClight.sizeShiftLeft` and `sizeShiftRight` are the `size_t` bodies in Clight1, as the
`uintN_t` shifts of `Runtime.Header.Inline.UInt` (`UIntHeaderClight.shift`) with `sizeof(size_t) *
8` for `N`; `SignedHeaderClight.sizeShiftRight` and `sizeShiftLeft` are the `ptrdiff_t` bodies,
as the `int64_t` shifts of `Runtime.Header.Inline.SignedShift` with the local `size` declared
through `lift` and read for `N`. `clightgen` (CompCert 3.18) prints these four bodies, after
`SimplLocals`, with the same expressions and types.
-/

@[expose] public section

namespace CertiLean.EmitC.UIntHeaderClight

open CertiLean.CompCert.V318

/-- `sizeof(t) * 8`, the number of bits of the C type `t`: the product, at `size_t`
(`unsigned long` on the LP64 targets), of `sizeof(t)` (of type `size_t`) and the `int` `8`. -/
def sizeBits (t : Clight.CType) : Clight.Expr :=
  .binary .mul (.sizeOf t ScalarClight.uint64Type) (.constInt 8 intType) ScalarClight.uint64Type

/-- A shift `a op (b % (sizeof(size_t) * 8))` of `size_t`, at `unsigned long`. -/
def sizeShift (operation : Clight.BinaryOperation) (first second : Clight.Ident) :
    Clight.Function :=
  binaryFunction .usize Width.usize.type first second []
    (.return (some (.binary operation (.variable first Width.usize.type)
      (.binary .mod (.variable second Width.usize.type) (sizeBits Width.usize.type)
        Width.usize.operationType)
      Width.usize.operationType)))

/-- `lean_usize_shift_left`: `return a << (b % (sizeof(size_t) * 8));`. -/
def sizeShiftLeft (first second : Clight.Ident) : Clight.Function :=
  sizeShift .shiftLeft first second

/-- `lean_usize_shift_right`: `return a >> (b % (sizeof(size_t) * 8));`. -/
def sizeShiftRight (first second : Clight.Ident) : Clight.Function :=
  sizeShift .shiftRight first second

end CertiLean.EmitC.UIntHeaderClight

namespace CertiLean.EmitC.SignedHeaderClight

open CertiLean.CompCert.V318
open CertiLean.EmitC.ScalarClight (signedLongType)

/-- The shift amount `(((ptrdiff_t)a2 % size) + size) % size` of `ptrdiff_t`, from the parameter
`second` of type `size_t` and the local `size`, declared through `lift`. -/
def sizeShiftAmount (second size : Clight.Ident) : Clight.Expr :=
  let bits : Clight.Expr := .tempVariable size signedLongType
  lift (.binary .mod (.binary .add (.binary .mod
    (.cast (.variable second UIntHeaderClight.Width.usize.type) signedLongType) bits
    (promoted signedLongType)) bits (promoted signedLongType)) bits (promoted signedLongType))
    signedLongType

/-- `lean_isize_shift_right`: `ptrdiff_t lhs = (ptrdiff_t)a1; ptrdiff_t size = sizeof(ptrdiff_t) *
8; ptrdiff_t rhs = (((ptrdiff_t)a2 % size) + size) % size; return (size_t)(lhs >> rhs);`, the
arithmetic shift at `long`. -/
def sizeShiftRight (first second lhs size rhs : Clight.Ident) : Clight.Function :=
  let width := UIntHeaderClight.Width.usize
  UIntHeaderClight.binaryFunction width width.type first second
    [(lhs, signedLongType), (size, signedLongType), (rhs, signedLongType)]
    (.sequence (.setTemp lhs
      (lift (.cast (.variable first width.type) signedLongType) signedLongType))
      (.sequence (.setTemp size (lift (UIntHeaderClight.sizeBits signedLongType) signedLongType))
        (.sequence (.setTemp rhs (sizeShiftAmount second size))
          (.return (some (.cast (.binary .shiftRight (.tempVariable lhs signedLongType)
            (.tempVariable rhs signedLongType) (promoted signedLongType)) width.type))))))

/-- `lean_isize_shift_left`: `ptrdiff_t size = sizeof(ptrdiff_t) * 8; ptrdiff_t rhs =
(((ptrdiff_t)a2 % size) + size) % size; return a1 << (size_t)rhs;`, the shift of the `size_t`
word. -/
def sizeShiftLeft (first second size rhs : Clight.Ident) : Clight.Function :=
  let width := UIntHeaderClight.Width.usize
  UIntHeaderClight.binaryFunction width width.type first second
    [(size, signedLongType), (rhs, signedLongType)]
    (.sequence (.setTemp size (lift (UIntHeaderClight.sizeBits signedLongType) signedLongType))
      (.sequence (.setTemp rhs (sizeShiftAmount second size))
        (.return (some (.binary .shiftLeft (.variable first width.type)
          (.cast (.tempVariable rhs signedLongType) width.type) width.operationType)))))

end CertiLean.EmitC.SignedHeaderClight
