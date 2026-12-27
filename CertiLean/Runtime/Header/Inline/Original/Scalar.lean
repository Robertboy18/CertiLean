/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Header.Inline.Definition
public import CertiLean.Runtime.Header.Inline.UInt

/-!
# The Clight1 body of `lean_is_scalar`

Lean 4.37's `lean.h` defines

```c
static inline LEAN_ALWAYS_INLINE uint8_t lean_is_scalar(lean_object * o) { return ((size_t)(o) & 1) == 1; }
```

`OriginalScalarClight.function parameter object` is its CompCert 3.18 Clight1 body on LP64, which
reads the parameter `o` from memory: the cast of `o` to `unsigned long`, the `&` with `1`, the
comparison with `1`, returned as `uint8_t`. `definition` packages this body as a
`UIntHeaderClight.Definition` over the C names `o` and `lean_object`.
`OriginalScalarClight.word_steps` (`Runtime.Header.Inline.Original.ScalarEval`) runs it.
-/

@[expose] public section

namespace CertiLean.EmitC.OriginalScalarClight

open CertiLean.CompCert.V318

/-- The Clight1 body of `lean_is_scalar` in the unmodified LP64 header (`lean.h:366`). -/
def function (parameter object : Clight.Ident) : Clight.Function :=
  let pointer := UIntHeaderClight.objectPointer object
  let one := Clight.Expr.constInt 1 UIntHeaderClight.intType
  let masked := Clight.Expr.binary .and (.cast (.variable parameter pointer) ScalarClight.uint64Type)
    one ScalarClight.uint64Type
  UIntHeaderClight.unaryFunction pointer ScalarClight.uint8Type parameter
    (.binary .equal masked one UIntHeaderClight.intType)

/-- `lean_is_scalar` with the body `function` over the C names `o` and `lean_object`. -/
def definition : UIntHeaderClight.Definition :=
  ⟨"lean_is_scalar", ["o", "lean_object"], fun ident => function (ident "o") (ident "lean_object")⟩

end CertiLean.EmitC.OriginalScalarClight
