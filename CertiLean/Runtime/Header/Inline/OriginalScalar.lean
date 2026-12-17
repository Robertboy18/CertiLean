/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Runtime.Header.Inline.Definition
import CertiLean.Runtime.Header.Inline.UInt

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

def definition : UIntHeaderClight.Definition :=
  ⟨"lean_is_scalar", ["o", "lean_object"], fun ident => function (ident "o") (ident "lean_object")⟩

end CertiLean.EmitC.OriginalScalarClight
