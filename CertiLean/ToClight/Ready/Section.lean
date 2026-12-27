/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EmitC.Ready.Joins
public import CertiLean.EmitC.Ready.Objects
public import CertiLean.EmitC.Ready.Returns
public import CertiLean.ToClight.Ready.Labels

/-!
# Static readiness for a function section

The execution proof needs seven finite structural invariants from
the exact declarations retained after internalization: generated-label
uniqueness, emitted-local name separation, exact lexical-to-resolved join
agreement, jump-representation agreement, and object representation for
closure calls, reference constructors, and scalar boxing results, together
with return-representation agreement. This module checks and packages them
once for every generated-C certificate.
-/

@[expose] public section

namespace CertiLean.EmitC.FunctionSectionReadiness

open Lean.Compiler.LCNF

/-- All finite body invariants needed by recursive simulation. -/
structure Certificate
    (resolved : Resolve.FunctionSection)
    (runtime : Resolve.RuntimeBoundary) : Type where
  labelsUnique :
    GeneratedLabelCertificate.FunctionSectionLabelsUnique
      resolved runtime
  cNamesReady :
    NameReadiness.FunctionSectionCNamesReady resolved runtime
  joinResolutionReady :
    JoinResolutionReadiness.FunctionSectionReady resolved runtime
  jumpTypesReady :
    Readiness.SectionReady Readiness.DeclJumpTypesReady resolved runtime
  objectRepresentationsReady :
    Readiness.SectionReady ObjectRepresentationReadiness.DeclReady resolved runtime
  scalarBoxingReady :
    Readiness.SectionReady (fun _ => ScalarBoxingReadiness.DeclReady) resolved runtime
  returnTypesReady :
    Readiness.SectionReady ReturnTypeReadiness.DeclReady resolved runtime

/-- Run all finite section checks and retain their kernel proofs. -/
def check
    (resolved : Resolve.FunctionSection)
    (runtime : Resolve.RuntimeBoundary) :
    Option (Certificate resolved runtime) :=
  match GeneratedLabelCertificate.checkFunctionSection
      resolved runtime with
  | .error _ =>
      none
  | .ok labelsUnique =>
      match NameReadiness.checkFunctionSection resolved runtime with
      | .error _ =>
          none
      | .ok cNamesReady =>
          match
              JoinResolutionReadiness.checkFunctionSection
                resolved runtime with
          | .error _ =>
              none
          | .ok joinResolutionReady =>
              match Readiness.checkSection Readiness.checkDecl resolved runtime with
              | .error _ =>
                  none
              | .ok jumpTypesReady =>
                  match
                      Readiness.checkSection ObjectRepresentationReadiness.checkDecl
                        resolved runtime with
                  | .error _ =>
                      none
                  | .ok objectRepresentationsReady =>
                      match
                          Readiness.checkSection
                            (fun _ => ScalarBoxingReadiness.checkDecl) resolved runtime with
                      | .error _ =>
                          none
                      | .ok scalarBoxingReady =>
                          match
                              Readiness.checkSection ReturnTypeReadiness.checkDecl
                                resolved runtime with
                          | .error _ =>
                              none
                          | .ok returnTypesReady =>
                              some {
                                labelsUnique := labelsUnique.down
                                cNamesReady := cNamesReady.down
                                joinResolutionReady :=
                                  joinResolutionReady
                                jumpTypesReady := jumpTypesReady.down
                                objectRepresentationsReady :=
                                  objectRepresentationsReady.down
                                scalarBoxingReady :=
                                  scalarBoxingReady.down
                                returnTypesReady := returnTypesReady.down
                              }

section Selectors

variable {resolved : Resolve.FunctionSection} {runtime : Resolve.RuntimeBoundary}
  (certificate : Certificate resolved runtime) {declaration : Decl .impure}
  {code : Code .impure}
  (declarationMember : declaration ∈ resolved.internalized.declarations.toList)
  (value : declaration.value = .code code)

include certificate declarationMember value in
/-- Select generated-label uniqueness for one exact code declaration. -/
theorem Certificate.codeGeneratedLabelsUnique :
    GeneratedLabelReadiness.Code.GeneratedLabelsUnique
      (FunctionContext.forDeclaration
        (resolved.context runtime) declaration)
      code := by
  simpa [GeneratedLabelCertificate.declarationContext] using
    certificate.labelsUnique.code declarationMember value

include certificate declarationMember value in
/-- Select emitted-local name readiness for one exact code declaration. -/
theorem Certificate.codeCNamesReady :
    NameReadiness.CodeCNamesReady
      (FunctionContext.forDeclaration
        (resolved.context runtime) declaration)
      code :=
  certificate.cNamesReady.code declarationMember value

include certificate declarationMember value in
/--
Select exact lexical-to-resolved join agreement for one internalized code
declaration.
-/
theorem Certificate.codeJoinResolutionReady :
    Nonempty
      (JoinResolutionReadiness.CodeReady
        (FunctionContext.forDeclaration
          (resolved.context runtime) declaration)
        code) :=
  certificate.joinResolutionReady.code declarationMember value

include certificate declarationMember in
/--
Select exact emitted-local resolver readiness for every current parameter of
one internalized declaration.
-/
theorem Certificate.functionParametersCNamesReady :
    NameReadiness.JoinParametersResolverReady
      (FunctionContext.forDeclaration
        (resolved.context runtime) declaration)
      declaration.params.toList :=
  NameReadiness.FunctionSectionCNamesReady.parameters
    certificate.cNamesReady declarationMember

include certificate declarationMember in
/--
Select the checked object-pointer representations used by an actual boxed
entry for one internalized declaration.
-/
theorem Certificate.boxedEntryParametersReady :
    NameReadiness.BoxedEntryParametersReady
      (resolved.context runtime) declaration :=
  NameReadiness.FunctionSectionCNamesReady.boxedParameters
    certificate.cNamesReady declarationMember

include certificate declarationMember value in
/-- Select jump-representation readiness for one exact code declaration. -/
theorem Certificate.codeJumpTypesReady :
    Readiness.CodeJumpTypesReady
      (FunctionContext.forDeclaration
        (resolved.context runtime) declaration)
      code :=
  Every.code_of_mem (valueReady := fun declaration =>
      Readiness.DeclValueJumpTypesReady
        (FunctionContext.forDeclaration (resolved.context runtime) declaration))
    certificate.jumpTypesReady declarationMember value

include certificate declarationMember value in
/--
Select closure and reference-constructor object representation readiness for
one exact code declaration.
-/
theorem Certificate.codeObjectRepresentationsReady :
    ObjectRepresentationReadiness.CodeReady
      (FunctionContext.forDeclaration
        (resolved.context runtime) declaration)
      code :=
  Every.code_of_mem (valueReady := fun declaration =>
      ObjectRepresentationReadiness.DeclValueReady
        (FunctionContext.forDeclaration (resolved.context runtime) declaration))
    certificate.objectRepresentationsReady declarationMember value

include certificate declarationMember value in
/--
Select scalar-boxing result representation readiness for one exact code
declaration.
-/
theorem Certificate.codeScalarBoxingReady :
    ScalarBoxingReadiness.CodeReady code :=
  Every.code_of_mem (valueReady := fun _ => ScalarBoxingReadiness.DeclValueReady)
    certificate.scalarBoxingReady declarationMember value

include certificate declarationMember value in
/--
Select return-representation readiness for one exact code declaration.
-/
theorem Certificate.codeReturnTypesReady :
    ReturnTypeReadiness.CodeReady
      (FunctionContext.forDeclaration
        (resolved.context runtime) declaration)
      declaration.type
      code :=
  Every.code_of_mem (valueReady := fun declaration =>
      ReturnTypeReadiness.DeclValueReady
        (FunctionContext.forDeclaration (resolved.context runtime) declaration) declaration.type)
    certificate.returnTypesReady declarationMember value

end Selectors

end CertiLean.EmitC.FunctionSectionReadiness
