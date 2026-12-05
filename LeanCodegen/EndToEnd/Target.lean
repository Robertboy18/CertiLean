/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.ToClight.LP64
import LeanCodegen.Tactic.Kernel

/-!
# The Clight target of the end-to-end examples

Every end-to-end example builds its certificates (`EndToEnd.<Example>.Certificate`)
for the pinned LP64 lowering context, with CompCert's `prog_main` named by the
source identifier of `main`. This module defines both once, with the
injectivity of source identifiers in the form the examples use, the Clight type
`lean_object *` in its two spellings, and the emission of the impure type
`UInt8` as `uint8_t`.
-/

namespace LeanCodegen.EndToEnd

open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC

/-- The pinned LP64 lowering context. -/
abbrev clightContext : ToClight.Context := LP64ClightContext.context

/-- The CompCert `prog_main` atom. -/
def main : Clight.Ident := LP64ClightContext.sourceIdentifier "main"

/-- Two source names have the same LP64 identifier exactly when they are equal. -/
theorem sourceIdentifier_eq_iff {left right : String} :
    LP64ClightContext.sourceIdentifier left =
        LP64ClightContext.sourceIdentifier right ↔
      left = right :=
  ⟨fun same => LP64ClightContext.sourceIdentifier_injective same, congrArg _⟩

/-- The Clight type `lean_object *` of the LP64 context, as `ToClight` lowers it. -/
def objectType : Clight.CType :=
  ToClight.pointerType LP64ClightContext.context.leanObjectType

/-- The Clight type `lean_object *` of the LP64 context, spelled out. -/
abbrev objectPointer : Clight.CType :=
  .pointer (.struct (LP64ClightContext.sourceIdentifier "lean_object")
    Clight.noAttr) Clight.noAttr

/-- The checked lowering binding of a `uint32_t` parameter with the C name `v_x_1_`: the
parameter of the generated function of `WrapOf.wrap`. -/
def uint32ParameterBinding : ToClight.LocalBinding where
  sourceName := "v_x_1_"
  identifier := LP64ClightContext.sourceIdentifier "v_x_1_"
  type := ScalarClight.uint32Type
  kind := .variable

/-- `.uint32` lowers to the type of `uint32ParameterBinding` in the LP64 context. -/
theorem uint32ParameterBinding_typeTranslation :
    ToClight.ofType LP64ClightContext.context .uint32 = .ok uint32ParameterBinding.type := by
  kernel_rfl

end LeanCodegen.EndToEnd
