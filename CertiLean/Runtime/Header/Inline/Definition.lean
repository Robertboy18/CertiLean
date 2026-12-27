/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Lowering.Basic

/-!
# Header function definitions over a naming

`UIntHeaderClight.Definition` packages the Clight body of an inline `lean.h` function: its C symbol,
the other C names it uses (parameters, temporaries, callees, structure tags) and the body as a
function of a naming of these names. `headerDefinition context definition` instantiates the body
with the identifiers of `context` (`identifierOf`) and pairs it with the identifier of the symbol;
it fails with `missingIdentifier` (`identifierIn`) when `context` has no identifier for the symbol
or for one of the names.
-/

@[expose] public section

namespace CertiLean.EmitC.UIntHeaderClight

open CertiLean.CompCert.V318

/-- A pinned inline header body, over a naming of its C parameters, locals and dependencies. -/
structure Definition where
  symbol : String
  names : List String
  function : (String → Clight.Ident) → Clight.Function

/-- The identifier of `name` in `context`; it fails with `missingIdentifier name` when `context`
has none. -/
def identifierIn (context : ToClight.Context) (name : String) : ToClight.Result Clight.Ident :=
  match context.identifier name with
  | some identifier => pure identifier
  | none => throw (.missingIdentifier name)

/-- The identifier of `name` in `context`, and `1` when `context` has none: the naming of the C
names of a header function in `context` (`headerDefinition` checks first that `context` has an
identifier for each of them). -/
def identifierOf (context : ToClight.Context) (name : String) : Clight.Ident :=
  (context.identifier name).getD .one

/-- The definition of `definition` in `context`: the identifier of its symbol with the internal
function `definition.function (identifierOf context)`. It fails when `context` has no identifier
for the symbol or for one of `definition.names`. -/
def headerDefinition (context : ToClight.Context) (definition : Definition) :
    ToClight.Result (Clight.Ident × Clight.GlobDef) := do
  let function ← identifierIn context definition.symbol
  let _ ← definition.names.mapM (identifierIn context)
  pure (function, .function (.internal (definition.function (identifierOf context))))

end CertiLean.EmitC.UIntHeaderClight
