/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.CompCert.V318.Semantics.Eval
import CertiLean.Runtime.Header.Inline.ObjTagNatDefinitions

namespace CertiLean.EmitC.ToClight

open CertiLean.CompCert.V318

/--
The calling convention of a declared function: CompCert's default for a prototype and the
unprototyped one for a declaration without a prototype (`Surface.FunctionDeclaration.prototyped`),
as clightgen gives `void lean_initialize();`.
-/
def declarationCallingConvention (declaration : Surface.FunctionDeclaration) :
    Clight.CallingConvention :=
  bif declaration.prototyped then Clight.defaultCallingConvention
  else unprototypedCallingConvention

/-- Resolve a prototype to a function with exactly its lowered ABI. An inherited header prototype
must name the indicated row, and all names in its internal body must resolve in this context. -/
def declaredFundef (context : Context) (declaration : Surface.FunctionDeclaration)
    (arguments : List Clight.CType) (result : Clight.CType) :
    Result { function : Clight.Fundef // ClightSemantics.fundefType function =
      .function arguments result (declarationCallingConvention declaration) } := do
  let convention := declarationCallingConvention declaration
  match declaration.linkage with
  | .fromHeader row =>
      unless Surface.HeaderFunction.lookup declaration.name = some row do
        throw (.conflictingHeaderDeclaration declaration.name)
      let _ ← row.definition.names.mapM (EmitC.UIntHeaderClight.identifierIn context)
      let body := row.definition.function (EmitC.UIntHeaderClight.identifierOf context)
      if shape : Source.Claim.typeBeq (ClightSemantics.functionType body) (.function arguments result convention) then
        return ⟨.internal body, Source.Claim.eq_of_typeBeq shape⟩
      else throw (.conflictingHeaderDeclaration declaration.name)
  | .plain | .internal | .exported | .external =>
      let signature := externalSignature arguments result convention
      return ⟨.external (externalFunction context declaration.name signature) arguments result convention, rfl⟩

/-- Lower a declaration to its identifier and the function resolved at the declared ABI. -/
def lowerFunctionDeclaration (context : Context)
    (declaration : Surface.FunctionDeclaration) :
    Result (Clight.Ident × Clight.GlobDef) := do
  let some identifier := context.identifier declaration.name
    | throw (.missingIdentifier declaration.name)
  let arguments ←
    declaration.parameters.mapM fun parameter =>
      ofType context parameter.type
  let result ← ofType context declaration.result
  let function ← declaredFundef context declaration arguments result
  pure (identifier, .function function.val)

/--
Every successful function-declaration lowering produces a Clight function
definition rather than a global variable.
-/
theorem lowerFunctionDeclaration_isFunction
    (context : Context)
    (declaration : Surface.FunctionDeclaration)
    {loweredDefinition : Clight.Ident × Clight.GlobDef}
    (lowering :
      lowerFunctionDeclaration context declaration =
        .ok loweredDefinition) :
    ∃ identifier : Clight.Ident,
      ∃ function : Clight.Fundef,
        loweredDefinition = (identifier, .function function) := by
  unfold lowerFunctionDeclaration at lowering
  cases identifierLookup : context.identifier declaration.name with
  | none =>
      simp only [identifierLookup] at lowering
      cases lowering
  | some identifier =>
      cases argumentLowering :
          declaration.parameters.mapM fun parameter =>
            ofType context parameter.type with
      | error error =>
          simp only [identifierLookup, argumentLowering, Bind.bind,
            Except.bind] at lowering
          cases lowering
      | ok arguments =>
          cases resultLowering : ofType context declaration.result with
          | error error =>
              simp only [identifierLookup, argumentLowering,
                resultLowering, Bind.bind, Except.bind] at lowering
              cases lowering
          | ok result =>
              simp only [identifierLookup, argumentLowering,
                resultLowering, Bind.bind, Except.bind] at lowering
              cases resolved : declaredFundef context declaration arguments result with
              | error error => simp [resolved] at lowering
              | ok function =>
                  simp only [resolved, Pure.pure, Except.pure, Except.ok.injEq] at lowering
                  exact ⟨identifier, function.val, lowering.symm⟩

/-- A successfully resolved prototype has its declared argument types, return type and calling convention. -/
theorem lowerFunctionDeclaration_callShape {context : Context} {declaration : Surface.FunctionDeclaration}
    {selected identifier : Clight.Ident} {function : Clight.Fundef}
    {arguments : List Clight.CType} {result : Clight.CType}
    (lowering : lowerFunctionDeclaration context declaration = .ok (selected, .function function))
    (named : context.identifier declaration.name = some identifier)
    (parameters : declaration.parameters.mapM (fun parameter => ofType context parameter.type) = .ok arguments)
    (returned : ofType context declaration.result = .ok result) :
    selected = identifier ∧ ClightSemantics.fundefType function =
      .function arguments result (declarationCallingConvention declaration) := by
  unfold lowerFunctionDeclaration at lowering
  rw [named, parameters, returned] at lowering
  cases resolved : declaredFundef context declaration arguments result with
  | error error => simp [resolved, Bind.bind, Except.bind] at lowering
  | ok checked =>
      simp only [Bind.bind, Except.bind, resolved, Pure.pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq, Clight.GlobDef.function.injEq] at lowering
      exact ⟨lowering.1.symm, lowering.2 ▸ checked.property⟩

/-- Check the claims about prior header definitions before any prototype is shadowed or
deduplicated. A variable or a second function body cannot define a name owned by the header. -/
def checkHeaderRedeclarations (context : Context) (items : List Surface.ExternalItem) : Result Unit :=
  items.forM fun item => do
    match item with
    | .functionDeclaration declaration =>
        match Surface.HeaderFunction.lookup declaration.name, declaration.linkage with
        | some row, .fromHeader declared =>
            unless row = declared do throw (.conflictingHeaderDeclaration declaration.name)
            let _ ← lowerFunctionDeclaration context declaration
            pure ()
        | none, .plain | none, .external | none, .exported | none, .internal => pure ()
        | _, _ => throw (.conflictingHeaderDeclaration declaration.name)
    | .functionDefinition definition => checkDefinition definition.name definition.linkage
    | .globalDefinition definition => checkDefinition definition.name definition.linkage
    | .include _ | .conditional .. | .pragma _ => pure ()
where
  checkDefinition (name : String) (linkage : Surface.Linkage) : Result Unit :=
    match Surface.HeaderFunction.lookup name, linkage with
    | some _, _ | none, .fromHeader _ => throw (.conflictingHeaderDeclaration name)
    | none, .plain | none, .external | none, .exported | none, .internal => pure ()

end CertiLean.EmitC.ToClight
