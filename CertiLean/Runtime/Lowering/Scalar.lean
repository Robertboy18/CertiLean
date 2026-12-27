/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Lowering.Basic

/-!
# Clight scalar types

One definition of each C scalar type that the reconstructed runtime headers and the generated
runtime calls share: `bool`, `int`, `long`, `uint8_t`, `uint16_t`, `uint32_t`, `uint64_t`, `float`,
`double`, and the target-selected `size_t`, and of the `int` constants `zero` and `one`. The header
and lowering namespaces that name them (for example `RuntimeHeaderClight`,
`InitializationHeaderClight`, `ProjectionHeaderClight`, `LeanObjectTagClight`,
`IsSharedHeaderClight`, `AdaptedHeader` and `GeneratedMain.InlineHeaderClight`) re-export them with
`export`, so `RuntimeHeaderClight.uint16Type` and `ProjectionHeaderClight.uint16Type` denote the
same constant.
-/

@[expose] public section

namespace CertiLean.EmitC.ScalarClight

open CertiLean.CompCert.V318

/-- Clight `bool` (`_Bool`). -/
def boolType : Clight.CType :=
  .int .ibool .unsigned Clight.noAttr

/-- Clight `int`. -/
def signedIntType : Clight.CType :=
  .int .i32 .signed Clight.noAttr

/-- Clight `long`: `int64_t`, `ptrdiff_t` and the C `long` of the runtime helpers on the LP64
targets. -/
def signedLongType : Clight.CType :=
  .long .signed Clight.noAttr

/-- The Clight `int` constant `0`. -/
def zero : Clight.Expr :=
  .constInt (UInt32.ofNat 0) signedIntType

/-- The Clight `int` constant `1`. -/
def one : Clight.Expr :=
  .constInt (UInt32.ofNat 1) signedIntType

/-- Clight `uint8_t`. -/
def uint8Type : Clight.CType :=
  .int .i8 .unsigned Clight.noAttr

/-- Clight `uint16_t`. -/
def uint16Type : Clight.CType :=
  .int .i16 .unsigned Clight.noAttr

/-- Clight `uint32_t`. -/
def uint32Type : Clight.CType :=
  .int .i32 .unsigned Clight.noAttr

/-- Clight `uint64_t`; on the pinned LP64 target it is also `size_t`. -/
def uint64Type : Clight.CType :=
  .long .unsigned Clight.noAttr

/-- Clight `float`. -/
def float32Type : Clight.CType :=
  .float .f32 Clight.noAttr

/-- Clight `double`. -/
def float64Type : Clight.CType :=
  .float .f64 Clight.noAttr

/--
Clight `size_t` on a supported target: `unsigned int` for 32-bit pointers and
`unsigned long` otherwise, the value of `ToClight.sizeType` on both supported widths.
-/
def sizeType (context : ToClight.Context) : Clight.CType :=
  if context.target.pointerBits = 32 then
    ToClight.intType .unsigned
  else
    .long .unsigned Clight.noAttr

end CertiLean.EmitC.ScalarClight

/- Realized here, once, for the modules that use them (each would otherwise realize its own copy): the equation
lemmas of the definitions below (`eq_<n>`, with the `else_eq` lemmas of their `_sparseCasesOn_<n>` definitions). -/
attribute [local simp] CertiLean.EmitC.ScalarClight.boolType CertiLean.EmitC.ScalarClight.float32Type
  CertiLean.EmitC.ScalarClight.float64Type CertiLean.EmitC.ScalarClight.signedIntType
  CertiLean.EmitC.ScalarClight.uint32Type CertiLean.EmitC.ScalarClight.zero
