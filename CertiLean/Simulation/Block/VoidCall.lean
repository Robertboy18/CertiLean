/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.ToClight.Expr

/-!
# The lowered shape of a generated void runtime call

`VoidCallLowering context name function arguments initialState finalState statement` is the
proof-relevant shape of a lowered generated call `name(arguments)` of a void runtime function: the
context resolves `name` to an identifier, the lowering keeps the state, and `statement` is `skip`
followed by the call of `function` at that identifier on `arguments`. The function designator
`function` fixes the Clight type of the call, so one structure covers every void runtime call of
generated code.
-/

@[expose] public section

namespace CertiLean.EmitC

open CertiLean.CompCert.V318

/-- Proof-relevant shape of a lowered void runtime call `name(arguments)`: `name` resolves to
`functionIdentifier`, the final lowering state is the initial one, and `statement` is `skip`
followed by the call of `function functionIdentifier` on `arguments`. -/
structure VoidCallLowering
    (context : ToClight.Context)
    (name : String)
    (function : Clight.Ident → Clight.Expr)
    (arguments : List Clight.Expr)
    (initialState finalState : ToClight.State)
    (statement : Clight.Statement) : Type where
  functionIdentifier : Clight.Ident
  functionIdentifier_eq :
    context.identifier name = some functionIdentifier
  finalState_eq :
    finalState = initialState
  statement_eq :
    statement =
      .sequence .skip
        (.call none (function functionIdentifier) arguments)

end CertiLean.EmitC
