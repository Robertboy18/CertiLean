/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Lowering.Scalar

/-!
# The Clight of the unsigned-integer functions of `lean.h`

The pinned Lean 4.37.0 runtime header defines the `@[extern]` implementations of the `UInt8`,
`UInt16`, `UInt32` and `UInt64` operations as `static inline` C functions with the same bodies at
each width `uintN_t` in `lean.h`; for `uint32_t` (lines 2331-2359):

    static inline uint32_t lean_uint32_add(uint32_t a1, uint32_t a2) { return a1+a2; }
    static inline uint32_t lean_uint32_sub(uint32_t a1, uint32_t a2) { return a1-a2; }
    static inline uint32_t lean_uint32_mul(uint32_t a1, uint32_t a2) { return 1U*a1*a2; }
    static inline uint32_t lean_uint32_div(uint32_t a1, uint32_t a2) { return a2 == 0 ? 0  : a1/a2; }
    static inline uint32_t lean_uint32_mod(uint32_t a1, uint32_t a2) { return a2 == 0 ? a1 : a1%a2; }
    static inline uint32_t lean_uint32_land(uint32_t a, uint32_t b) { return a & b; }
    static inline uint32_t lean_uint32_lor(uint32_t a, uint32_t b) { return a | b; }
    static inline uint32_t lean_uint32_xor(uint32_t a, uint32_t b) { return a ^ b; }
    static inline uint32_t lean_uint32_shift_left(uint32_t a, uint32_t b) { return a << (b % 32); }
    static inline uint32_t lean_uint32_shift_right(uint32_t a, uint32_t b) { return a >> (b % 32); }
    static inline uint32_t lean_uint32_complement(uint32_t a) { return ~a; }
    static inline uint32_t lean_uint32_neg(uint32_t a) { return -a; }
    static inline uint8_t lean_uint32_dec_eq(uint32_t a1, uint32_t a2) { return a1 == a2; }
    static inline uint8_t lean_uint32_dec_lt(uint32_t a1, uint32_t a2) { return a1 < a2; }
    static inline uint8_t lean_uint32_dec_le(uint32_t a1, uint32_t a2) { return a1 <= a2; }
    static inline uint8_t lean_uint32_to_uint8(uint32_t a) { return ((uint8_t)a); }
    static inline uint16_t lean_uint32_to_uint16(uint32_t a) { return ((uint16_t)a); }
    static inline uint64_t lean_uint32_to_uint64(uint32_t a) { return ((uint64_t)a); }
    static inline size_t lean_uint32_to_usize(uint32_t a) { return ((size_t)a); }

The shift amounts are reduced modulo the width (`b % 8`, …, `b % 64`). As for
`lean_uint8_dec_eq` (`Header.UInt8DecEq`), each definition has internal linkage in every
translation unit that includes the header and CompCert 3.18 keeps its body as an internal
function. The definitions below are those bodies in Clight1, at the width `width`
(`Width`), with parameter identifiers `first` and `second`: the parameters live in memory, the
constants `0` and `N` are `int`, `1U` is `unsigned int`, the arithmetic is at the promoted type
`width.operationType` (`int` for `uint8_t` and `uint16_t`, C11 6.3.1.1), `1U*a1*a2` at
`width.productType`, a comparison has type `int`, and the `return` casts the value to the
return type. A conversion to `size_t` is the body on the LP64 targets, where `size_t` is
`unsigned long` (`ScalarClight.uint64Type`).

Clight has no conditional expression. For `return c ? x : y`, CompCert's `SimplExpr` introduces
the temporary `temporary` of the type of the conditional, assigns it in the two branches of an
`if` and returns it (`div`, `mod`): this transcription of the `SimplExpr` translation of
`Econdition` is trusted, as are the other transcriptions of `lean.h` into Clight.
-/

@[expose] public section

namespace CertiLean.EmitC.UIntHeaderClight

open CertiLean.CompCert.V318

-- `unsigned int`, the Clight type of `uint32_t` and of `1U`, is `ScalarClight.uint32Type`.
export CertiLean.EmitC.ScalarClight (uint32Type)

/-- `int`, the Clight type of the constants `0` and `N` and of comparisons. -/
abbrev intType : Clight.CType :=
  ToClight.intType .signed

/-- The C types of an unsigned width of `lean.h`. -/
structure Width where
  /-- The parameter and return type `uintN_t`. -/
  type : Clight.CType
  /-- The promoted type of `uintN_t`, the type of `a1+a2`, `a1/a2`, `a & b`, `b % N`, `a << n`,
  `~a` and of the conditionals. -/
  operationType : Clight.CType
  /-- The type of `1U*a1*a2`. -/
  productType : Clight.CType
  /-- The number of bits `N`. -/
  bits : UInt32

/-- `uint8_t`: promoted to `int`. -/
def Width.uint8 : Width := ⟨ScalarClight.uint8Type, intType, uint32Type, 8⟩

/-- `uint16_t`: promoted to `int`. -/
def Width.uint16 : Width := ⟨ScalarClight.uint16Type, intType, uint32Type, 16⟩

/-- `uint32_t`: `unsigned int`. -/
def Width.uint32 : Width := ⟨uint32Type, uint32Type, uint32Type, 32⟩

/-- `uint64_t`: `unsigned long`. -/
def Width.uint64 : Width := ⟨ScalarClight.uint64Type, ScalarClight.uint64Type,
  ScalarClight.uint64Type, 64⟩

/-- `size_t` on the LP64 targets: `unsigned long`, the C types of `uint64_t`. The bodies at this
width are those of the `uint64_t` functions but `lean_usize_mul` (`return a1*a2;`, `sizeMul`)
and the `size_t` shifts (`b % (sizeof(size_t) * 8)`, `sizeShiftLeft` and `sizeShiftRight` of
`Runtime.Header.Inline.SizeShift`). -/
def Width.usize : Width := Width.uint64

/-- A header function of `width.type` parameters `first` and `second` with return type
`returnType`, temporaries `temporaries` and body `body`. -/
def binaryFunction (width : Width) (returnType : Clight.CType) (first second : Clight.Ident)
    (temporaries : List (Clight.Ident × Clight.CType)) (body : Clight.Statement) :
    Clight.Function where
  returnType := returnType
  callingConvention := Clight.defaultCallingConvention
  parameters := [(first, width.type), (second, width.type)]
  variables := []
  temporaries := temporaries
  body := body

/-- A header function of the parameter `first` of type `type` with return type `returnType`
returning `value`. -/
def unaryFunction (type returnType : Clight.CType) (first : Clight.Ident) (value : Clight.Expr) :
    Clight.Function where
  returnType := returnType
  callingConvention := Clight.defaultCallingConvention
  parameters := [(first, type)]
  variables := []
  temporaries := []
  body := .return (some value)

/-- A header function returning `a op b` at the promoted type. -/
def binaryOperation (width : Width) (operation : Clight.BinaryOperation)
    (first second : Clight.Ident) : Clight.Function :=
  binaryFunction width width.type first second []
    (.return (some (.binary operation (.variable first width.type) (.variable second width.type)
      width.operationType)))

/-- `lean_uintN_add`: `return a1+a2;`. -/
def add (width : Width) (first second : Clight.Ident) : Clight.Function :=
  binaryOperation width .add first second

/-- `lean_uintN_sub`: `return a1-a2;`. -/
def sub (width : Width) (first second : Clight.Ident) : Clight.Function :=
  binaryOperation width .sub first second

/-- `lean_uintN_mul`: `return 1U*a1*a2;`, that is `(1U*a1)*a2`. -/
def mul (width : Width) (first second : Clight.Ident) : Clight.Function :=
  binaryFunction width width.type first second []
    (.return (some (.binary .mul
      (.binary .mul (.constInt 1 uint32Type) (.variable first width.type) width.productType)
      (.variable second width.type) width.productType)))

/-- `lean_usize_mul`: `return a1*a2;` at `size_t`, `unsigned long` on the LP64 targets (the
`uintN_t` functions are `return 1U*a1*a2;`). -/
def sizeMul (first second : Clight.Ident) : Clight.Function :=
  binaryOperation .usize .mul first second

/-- The Clight of `return a2 == 0 ? zeroValue : nonzeroValue;` with the temporary `temporary` of
the promoted type. -/
def conditionalOnZero (width : Width) (second temporary : Clight.Ident)
    (zeroValue nonzeroValue : Clight.Expr) : Clight.Statement :=
  .sequence
    (.sequence .skip
      (.ifThenElse
        (.binary .equal (.variable second width.type) (.constInt 0 intType) intType)
        (.sequence .skip (.setTemp temporary (.cast zeroValue width.operationType)))
        (.sequence .skip (.setTemp temporary (.cast nonzeroValue width.operationType)))))
    (.return (some (.tempVariable temporary width.operationType)))

/-- `lean_uintN_div`: `return a2 == 0 ? 0 : a1/a2;`, with the temporary `temporary`. -/
def div (width : Width) (first second temporary : Clight.Ident) : Clight.Function :=
  binaryFunction width width.type first second [(temporary, width.operationType)]
    (conditionalOnZero width second temporary (.constInt 0 intType)
      (.binary .div (.variable first width.type) (.variable second width.type)
        width.operationType))

/-- `lean_uintN_mod`: `return a2 == 0 ? a1 : a1%a2;`, with the temporary `temporary`. -/
def mod (width : Width) (first second temporary : Clight.Ident) : Clight.Function :=
  binaryFunction width width.type first second [(temporary, width.operationType)]
    (conditionalOnZero width second temporary (.variable first width.type)
      (.binary .mod (.variable first width.type) (.variable second width.type)
        width.operationType))

/-- `lean_uintN_land`: `return a & b;`. -/
def land (width : Width) (first second : Clight.Ident) : Clight.Function :=
  binaryOperation width .and first second

/-- `lean_uintN_lor`: `return a | b;`. -/
def lor (width : Width) (first second : Clight.Ident) : Clight.Function :=
  binaryOperation width .or first second

/-- `lean_uintN_xor`: `return a ^ b;`. -/
def xor (width : Width) (first second : Clight.Ident) : Clight.Function :=
  binaryOperation width .xor first second

/-- A shift `a op (b % N)`. -/
def shift (width : Width) (operation : Clight.BinaryOperation) (first second : Clight.Ident) :
    Clight.Function :=
  binaryFunction width width.type first second []
    (.return (some (.binary operation (.variable first width.type)
      (.binary .mod (.variable second width.type) (.constInt width.bits intType)
        width.operationType)
      width.operationType)))

/-- `lean_uintN_shift_left`: `return a << (b % N);`. -/
def shiftLeft (width : Width) (first second : Clight.Ident) : Clight.Function :=
  shift width .shiftLeft first second

/-- `lean_uintN_shift_right`: `return a >> (b % N);`. -/
def shiftRight (width : Width) (first second : Clight.Ident) : Clight.Function :=
  shift width .shiftRight first second

/-- `lean_uintN_complement`: `return ~a;`. -/
def complement (width : Width) (first : Clight.Ident) : Clight.Function :=
  unaryFunction width.type width.type first
    (.unary .notInt (.variable first width.type) width.operationType)

/-- `lean_uintN_neg`: `return -a;`. -/
def neg (width : Width) (first : Clight.Ident) : Clight.Function :=
  unaryFunction width.type width.type first
    (.unary .neg (.variable first width.type) width.operationType)

/-- A comparison `a1 op a2` of type `int`, returned as `uint8_t`. -/
def comparison (width : Width) (operation : Clight.BinaryOperation)
    (first second : Clight.Ident) : Clight.Function :=
  binaryFunction width ScalarClight.uint8Type first second []
    (.return (some (.binary operation (.variable first width.type) (.variable second width.type)
      intType)))

/-- `lean_uintN_dec_eq`: `return a1 == a2;`. -/
def decEq (width : Width) (first second : Clight.Ident) : Clight.Function :=
  comparison width .equal first second

/-- `lean_uintN_dec_lt`: `return a1 < a2;`. -/
def decLt (width : Width) (first second : Clight.Ident) : Clight.Function :=
  comparison width .less first second

/-- `lean_uintN_dec_le`: `return a1 <= a2;`. -/
def decLe (width : Width) (first second : Clight.Ident) : Clight.Function :=
  comparison width .lessEqual first second

/-- A conversion `return ((target)a);` from `source.type` to `target.type`. -/
def conversion (source target : Width) (first : Clight.Ident) : Clight.Function :=
  unaryFunction source.type target.type first (.cast (.variable first source.type) target.type)

/-- The Clight type `lean_object *` over the structure tag `object` of `lean_object`. -/
def objectPointer (object : Clight.Ident) : Clight.CType :=
  .pointer (.struct object Clight.noAttr) Clight.noAttr

/-- `lean_uintN_to_nat` for `N` = 8, 16 and 32 (`lean.h:2255`, `:2293`, `:2330`):

    static inline lean_obj_res lean_uint8_to_nat(uint8_t a) { return lean_usize_to_nat((size_t)a); }

on the parameter `first` of the unsigned integer type of size `size`, as `SimplExpr` writes it:
the call of `callee` (`lean_usize_to_nat`, of type `lean_object *(size_t)`; `size_t` is
`unsigned long` on the LP64 targets, `ScalarClight.uint64Type`) on the cast `(size_t)a` into the
temporary `temporary`, then the return of `temporary`; `object` is the structure tag
`lean_object` of the result type `lean_object *` (`objectPointer`). -/
def toNat (size : Clight.IntSize) (first temporary callee object : Clight.Ident) :
    Clight.Function where
  returnType := objectPointer object
  callingConvention := Clight.defaultCallingConvention
  parameters := [(first, .int size .unsigned Clight.noAttr)]
  variables := []
  temporaries := [(temporary, objectPointer object)]
  body :=
    .sequence
      (.call (some temporary)
        (.variable callee
          (.function [ScalarClight.uint64Type] (objectPointer object)
            Clight.defaultCallingConvention))
        [.cast (.variable first (.int size .unsigned Clight.noAttr)) ScalarClight.uint64Type])
      (.return (some (.tempVariable temporary (objectPointer object))))

/-- `lean_uint64_to_nat` (`lean.h:1717`):

    static inline lean_obj_res lean_uint64_to_nat(uint64_t n) {
        if (LEAN_LIKELY(n <= LEAN_MAX_SMALL_NAT))
            return lean_box(n);
        else
            return lean_big_uint64_to_nat(n);
    }

on the parameter `parameter` of type `uint64_t` (`unsigned long` on the LP64 targets,
`ScalarClight.uint64Type`, which is also `size_t`), as `SimplExpr` writes it, in the Clight1 form
that reads the parameter from memory (`Clight1.RestoreLiftedBindings`): the condition
`n <= SIZE_MAX >> 1` (`LEAN_MAX_SMALL_NAT`), then the call of `box` (`lean_box`, of type
`lean_object *(size_t)`) into the temporary `first` and the return of `first`, or the call of `big`
(`lean_big_uint64_to_nat`, of the same type) into the temporary `second` and the return of
`second`; `object` is the structure tag `lean_object` of the result type `lean_object *`
(`objectPointer`). It is the body of `lean_usize_to_nat` (`lean.h:1708`) of the header with
`lean_big_uint64_to_nat` for `lean_big_usize_to_nat`, since `uint64_t` and `size_t` are one type
on LP64. -/
def uint64ToNat (parameter first second box big object : Clight.Ident) : Clight.Function where
  returnType := objectPointer object
  callingConvention := Clight.defaultCallingConvention
  parameters := [(parameter, ScalarClight.uint64Type)]
  variables := []
  temporaries := [(second, objectPointer object), (first, objectPointer object)]
  body :=
    .ifThenElse
      (.binary .lessEqual (.variable parameter ScalarClight.uint64Type)
        (.binary .shiftRight
          (.constLong (UInt64.ofNat 18446744073709551615) ScalarClight.uint64Type)
          ScalarClight.one ScalarClight.uint64Type)
        ScalarClight.signedIntType)
      (.sequence
        (.call (some first)
          (.variable box
            (.function [ScalarClight.uint64Type] (objectPointer object)
              Clight.defaultCallingConvention))
          [.variable parameter ScalarClight.uint64Type])
        (.return (some (.tempVariable first (objectPointer object)))))
      (.sequence
        (.call (some second)
          (.variable big
            (.function [ScalarClight.uint64Type] (objectPointer object)
              Clight.defaultCallingConvention))
          [.variable parameter ScalarClight.uint64Type])
        (.return (some (.tempVariable second (objectPointer object)))))

end CertiLean.EmitC.UIntHeaderClight

/- Realized here, once, for the modules that use them (each would otherwise realize its own copy): the equation
lemmas of the definitions below (`eq_<n>`, with the `else_eq` lemmas of their `_sparseCasesOn_<n>` definitions). -/
attribute [local simp] CertiLean.EmitC.UIntHeaderClight.unaryFunction
