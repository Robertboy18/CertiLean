/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.ToClight.Parameters

/-!
# Lowering one function body

The parameter list and body are lowered in the same state. The enclosing translation unit
threads the resulting string table through subsequent definitions.
-/

@[expose] public section

namespace CertiLean.EmitC.ToClight

open CertiLean.EmitC CertiLean.CompCert.V318

/-- The result of lowering one Surface-C function definition: the Clight function, the string table after its body, and
the string globals of the string literals it introduced. -/
structure LoweredFunction where
  function : Clight.Function
  stringTable : StringTable
  stringGlobals : List (Clight.Ident × Clight.GlobDef)

/-- Lower a Surface-C function definition starting from `stringTable`: the lowered parameters, body, variables and
temporaries form the Clight function, returned with the final string table and the new string globals. -/
def lowerFunction (context : Context)
    (definition : Surface.FunctionDefinition)
    (stringTable : StringTable := {}) :
    Result LoweredFunction := do
  let computation : LowerM (List (Clight.Ident × Clight.CType) × Clight.Statement) := do
    let parameters ← definition.parameters.mapM (addParameter context)
    let body ← lowerStatements context definition.body
    pure (parameters, Clight.Statement.sourceSeq body)
  let ((parameters, body), state) ←
    computation.run { stringTable := stringTable }
  pure {
    function := {
      returnType := ← ofType context definition.result
      callingConvention := Clight.defaultCallingConvention
      parameters := parameters
      variables := state.variables.reverse
      temporaries := state.temporaries
      body := body
    }
    stringTable := state.stringTable
    stringGlobals :=
      state.newStrings.reverse.map fun (value, identifier) =>
        stringGlobal context identifier value
  }

end CertiLean.EmitC.ToClight
