/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Program.Pipeline
public import CertiLean.Simulation.Concrete.Root

/-!
# The located root of a function-section member

`EmitC.BodyReadiness` collects the readiness of a declaration's body that a function-section
certificate holds for every internalized declaration: resolver-ready and boxed-entry parameters,
unique generated labels, and the name, join-resolution, jump-type, object-representation,
scalar-boxing and return-type readiness of the body.
`FunctionSectionCertificate.bodyReadiness` selects it from the certificate.

`RootEnvironment.toLocatedSection` is `RootEnvironment.toLocatedEntry` for an internalized
declaration of a checked function section: the certificate supplies that readiness and the LP64
context its source-identifier injectivity; the caller gives the facts about the declaration's
entry and the self-call and partial-application readiness of the body.

All of these hold for all programs, every runtime interface and every function section.
-/

@[expose] public section

namespace CertiLean.EmitC

open Lean.Compiler.LCNF
open CertiLean.EmitC.Simulation

/-- The readiness of the body `code` of `declaration`, emitted from `baseContext` in the body
context `directContext`, that a function-section certificate holds for each of its internalized
declarations: resolver-ready parameters, ready boxed-entry parameters, unique generated labels,
and name, join-resolution, jump-type, object-representation, scalar-boxing and return-type
readiness of `code`. -/
structure BodyReadiness (baseContext directContext : Direct.Context) (declaration : Decl .impure)
    (code : Code .impure) : Prop where
  parametersReady :
    NameReadiness.JoinParametersResolverReady directContext declaration.params.toList
  boxedParametersReady : NameReadiness.BoxedEntryParametersReady baseContext declaration
  labelsUnique : GeneratedLabelReadiness.Code.GeneratedLabelsUnique directContext code
  cNamesReady : NameReadiness.CodeCNamesReady directContext code
  joinResolutionReady : Nonempty (JoinResolutionReadiness.CodeReady directContext code)
  jumpTypesReady : Readiness.CodeJumpTypesReady directContext code
  objectRepresentationsReady : ObjectRepresentationReadiness.CodeReady directContext code
  scalarBoxingReady : ScalarBoxingReadiness.CodeReady code
  returnTypesReady : ReturnTypeReadiness.CodeReady directContext declaration.type code

/-- The body readiness of an internalized declaration with body `code`, from a certificate of
its function section; for every function section. -/
theorem Pipeline.FunctionSectionCertificate.bodyReadiness
    {resolved : Resolve.FunctionSection} {boundary : Resolve.RuntimeBoundary}
    {clightContext : ToClight.Context} {output : String}
    (functionSection :
      Pipeline.FunctionSectionCertificate resolved boundary clightContext output)
    {declaration : Decl .impure} {code : Code .impure}
    (member : declaration ∈ resolved.internalized.declarations.toList)
    (value : declaration.value = .code code) :
    BodyReadiness (resolved.context boundary)
      (FunctionContext.forDeclaration (resolved.context boundary) declaration)
      declaration code where
  parametersReady := functionSection.functionParametersCNamesReady member
  boxedParametersReady := functionSection.boxedEntryParametersReady member
  labelsUnique := functionSection.codeGeneratedLabelsUnique member value
  cNamesReady := functionSection.codeCNamesReady member value
  joinResolutionReady := functionSection.codeJoinResolutionReady member value
  jumpTypesReady := functionSection.codeJumpTypesReady member value
  objectRepresentationsReady := functionSection.codeObjectRepresentationsReady member value
  scalarBoxingReady := functionSection.codeScalarBoxingReady member value
  returnTypesReady := functionSection.codeReturnTypesReady member value

end CertiLean.EmitC

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

universe u

namespace RootEnvironment

/-- The located root at the entry of an internalized declaration of a function section
certified by `functionSection`; the readiness facts the certificate holds are taken from it. -/
theorem toLocatedSection
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {continuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {entryLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {entryTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {code : Code .impure}
    {root : Option LexicalRoot}
    {emitted :
      EmittedFunctionStartPlacement directContext code
        LP64ClightContext.context lowered continuation}
    {entryResources : Memory.State → Sort u}
    (environment :
      RootEnvironment program runtime projectionIds
        directContext lowered continuation entryLocals entryTemps allocation
        sourceJoins sourceState code emitted entryResources root)
    {outerMemory : Memory.State}
    (resources : entryResources outerMemory)
    {resolved : Resolve.FunctionSection}
    {boundary : Resolve.RuntimeBoundary}
    {clightContext : ToClight.Context}
    {output : String}
    (functionSection :
      Pipeline.FunctionSectionCertificate resolved boundary clightContext output)
    {declaration : Decl .impure}
    (member : declaration ∈ resolved.internalized.declarations.toList)
    {info : Direct.FunctionInfo}
    (context_eq :
      directContext = {
        resolved.context boundary with
        currentFunction := declaration.name
        currentParameters := declaration.params
      })
    (functionInfo :
      Direct.requireFunction (resolved.context boundary) declaration.name = .ok info)
    (active :
      ¬(info.hasInitAttribute ||
        info.declarationMode = .simpleGround))
    (value :
      declaration.value = .code code)
    (functionEmission :
      Direct.emitFunctionDefinition (resolved.context boundary) declaration =
        .ok (some emitted.definition))
    (selfCallsReady :
      Readiness.CodeSelfCallsReady
        directContext.currentFunction directContext.currentParameters.toList
        code)
    (partialApplicationsReady :
      Nonempty
        (PartialApplicationReadiness.CodeReady
          (clightModel program runtime) directContext
          LP64ClightContext.context code))
    (partialApplicationLocalsReady :
      PartialApplicationLocalReadiness.Environment directContext
        LP64ClightContext.context lowered.function sourceJoins code) :
    Nonempty
      (LocatedRoot program runtime projectionIds directContext
        lowered continuation entryLocals entryTemps allocation outerMemory
        sourceJoins sourceState code emitted root) := by
  subst context_eq
  exact environment.toLocatedEntry resources rfl functionInfo active value functionEmission
    (functionSection.functionParametersCNamesReady member)
    (functionSection.boxedEntryParametersReady member)
    (functionSection.codeGeneratedLabelsUnique member value)
    LP64ClightContext.sourceIdentifiersInjective
    (functionSection.codeCNamesReady member value)
    (functionSection.codeJoinResolutionReady member value)
    (functionSection.codeJumpTypesReady member value)
    selfCallsReady partialApplicationsReady
    (functionSection.codeObjectRepresentationsReady member value)
    (functionSection.codeScalarBoxingReady member value)
    (functionSection.codeReturnTypesReady member value)
    partialApplicationLocalsReady

end RootEnvironment

end CertiLean.CompCert.V318.Concrete.Runtime
