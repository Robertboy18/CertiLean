/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.CallChain.Leaf
import CertiLean.Tactic.Certify.Total

/-!
# `mid` as a framed callee that calls

`midFunction.declaration`, the internalized declaration of `mid` that the pipeline run
`evaluation` records, has the body `midCode`: `let _x.5 := leaf x.4; return _x.5`
(`midValue_eq`, checked by the kernel). `midPlacement` places that body in its lowered C function
`midLowered`, and `midFunctionNames` is the emitted-name certificate of that function, both
computed by the kernel from the recorded module.

`chainDeclarations` is the module `[leafDeclaration, midDeclaration]` of the callees, and
`functions` sends `leaf`, `mid` and `top` to their lowered C functions.

`midCallee` is the `GeneratedCallee` of `mid` in `checked`. `midReady` certifies the body
(`CalleeBodyReady`) with `body_ready`: one kernel evaluation of the body validator
`BodyModule.validate` over the call target `leaf` (`CallTarget.ofLookup` at the identifier
`leafIdentifier` under which `checked` defines `leafLowered.function`), and
`BodyModule.validate_sound`.

`leafReadyCallee`, `midReadyCallee` and `chainReadyCallees` make the declarations of
`chainDeclarations` `ReadyCallee`s over `chainPrimitives`, at every runtime interface with the
scalar-boxing and constructor layers.

`top`, the third emitted function, is an input of the closing route (`topInput`), on the line route
by one kernel evaluation of `lineCalleeCheck` (`topInputReady`); `topReady` certifies its body
`let _x.7 := mid x.6; return _x.7` over the call target `mid` (`midIdentifier`, `lookup_mid`), and
`topReadyCallee` is its `ReadyCallee`. At every runtime interface with the scalar-boxing and
constructor layers, every initial memory and every continuation:

* `topExecution_closed` (claim level (1)): every run of `top`'s body under the closed calls of
  `chainDeclarations` (`closedPrimitives`) is matched by a run of the call of `top`'s lowered
  function, the internal calls of `mid` and `leaf` running their own lowered functions. It is
  `ReadyCallee.execution_closed` (`EndToEnd/Closing/Module.lean`) at `topReadyCallee` and
  `chainReadyCallees`.
* `topReturns_some`: the call returns a pointer to a valid block with `m_rc` 1, the header word
  `0x01010010` of `Option.some`, tag 1 and field 0 `lean_box(x)`. It is `topExecution_closed` at the
  run of the body that the readback denotation computes (`topDenote`,
  `exists_topClosedSourceRun`, by `Readback.denote_sound`).

`lake exe certify` proves `mid` and `top` at claim level (3) in `GeneratedRuntime base program
EndToEnd.dispatcherIds` for every `base` with `GeneratedRuntime.ExcludesOn base`, so also in the
runtime interface `dispatcher` of the program (`mid.certified.total`, `top.certified.total`); this module is also the fixture of the tests of the body
validator and of `lower_refines` on a module with calls (`tests/CertiLeanTest/Body/Module.lean`,
`ShapedCall.lean`, `Validate.lean`).
-/

namespace CertiLean.EndToEnd.CallChain

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

noncomputable section

/-! ## The body of `mid` -/

/-- The internalized declaration of `mid`. -/
abbrev midDeclaration : Decl .impure :=
  midFunction.declaration

/-- The internalized parameter `x.4 : UInt8` of `mid`. -/
abbrev midParameter : Param .impure where
  fvarId := uniqFVarId 4
  binderName := .num `x 4
  type := uint8
  borrow := false

/-- The internalized call `let _x.5 := leaf x.4` of `mid`. -/
abbrev leafCallLet : LetDecl .impure where
  fvarId := uniqFVarId 5
  binderName := .num `_x 5
  type := tobj
  value := .fap `CertiLean.EndToEnd.CallChain.leaf #[.fvar (uniqFVarId 4)]

/-- The impure LCNF body of `mid`. -/
abbrev midCode : Code .impure :=
  .let leafCallLet (.return leafCallLet.fvarId)

/-- The value of `midDeclaration` is the impure code `midCode`. -/
theorem midValue_eq : midDeclaration.value = .code midCode := by
  kernel_rfl

/-- The parameters of `midDeclaration` are exactly `midParameter`. -/
theorem midParams_eq : midDeclaration.params = #[midParameter] := by
  kernel_rfl

/-- `midDeclaration` is one of the internalized declarations of `resolved`. -/
certilean_certificate declaration_mem (name := midDeclaration_mem)
    (declaration := midDeclaration) (function := midFunction)

/-- The emitter context inside `mid`. -/
abbrev midContext : Direct.Context :=
  FunctionContext.forDeclaration (resolved.context runtime) midDeclaration

/-- The C names and modes the emitter resolves for `mid`. -/
def midInformation : Direct.FunctionInfo :=
  okValue (Direct.requireFunction (resolved.context runtime) midDeclaration.name)
    (by decide +kernel)

/-- `Direct.requireFunction` resolves the name of `midDeclaration` in the emitter context `resolved.context runtime` to
`midInformation`. -/
theorem midRequireFunction_eq :
    Direct.requireFunction (resolved.context runtime) midDeclaration.name =
      .ok midInformation :=
  eq_okValue _ _

/-- `Direct.emitFunctionDefinition` emits `midFunction.definition` for `midDeclaration` in the emitter context
`resolved.context runtime`. -/
theorem midDefinition_eq :
    Direct.emitFunctionDefinition (resolved.context runtime) midDeclaration =
      .ok (some midFunction.definition) := by
  kernel_rfl

/-- `ToClight.lowerFunction` lowers `midFunction.definition` with its string table to `midLowered`. -/
certilean_certificate lowered_eq (name := midLowered_eq) (function := midFunction)
    (lowered := midLowered)

/-! ## The emitted placement -/

/-- The lowering of `mid`'s parameter list from the string table it is lowered with. -/
def midParameterLowering : List (Clight.Ident × Clight.CType) × ToClight.State :=
  okValue
    ((midFunction.definition.parameters.mapM (ToClight.addParameter clightContext)).run
      { stringTable := midFunction.stringTable })
    (by decide +kernel)

/-- The lowering state at `_start` of `mid`. -/
abbrev midStartState : ToClight.State :=
  midParameterLowering.2

/-- The Surface-C body the emitter produces for `mid`. -/
def midSurfaceBody : Surface.Statement :=
  okValue (Direct.emitCode midContext midCode) (by decide +kernel)

/-- The checked Clight lowering of `mid`'s body at `_start`. -/
def midBodyLowering : List Clight.Statement × ToClight.State :=
  okValue ((ToClight.lowerStatements clightContext [midSurfaceBody]).run midStartState)
    (by decide +kernel)

/-- The emitted placement of `mid`'s body inside its lowered C function: nothing precedes
`_start`, as the parameter is an ordinary C parameter. -/
def midPlacement
    (runtime : Concrete.Runtime.Interface)
    (continuation : ClightSemantics.Continuation (clightModel checked runtime)) :
    EmittedFunctionStartPlacement midContext midCode clightContext midLowered
      continuation where
  definition := midFunction.definition
  stringTable := midFunction.stringTable
  parameters := midParameterLowering.1
  parameterState := midStartState
  bodyInitialLoweringState := midStartState
  bodyFinalLoweringState := midBodyLowering.2
  surfaceOuterBefore := []
  body := midSurfaceBody
  entryName := "_start"
  entryLabel := LP64ClightContext.sourceIdentifier "_start"
  clightOuterBefore := []
  bodyStatements := midBodyLowering.1
  bodyEmission := eq_okValue _ _
  definitionBody := by kernel_rfl
  parametersLowering := eq_okValue _ _
  entryIdentifier := rfl
  outerBeforeLowering := by
    rw [ToClight.lowerStatements]
    rfl
  bodyLowering := eq_okValue _ _
  functionLowering := midLowered_eq
  outerLabelsAbsent := by
    intro statement member
    simp at member

/-- The emitted function of `mid`, with the emission and placement data from which its
separation from runtime helper names is derived. -/
def midFunctionNames
    (runtime : Concrete.Runtime.Interface)
    (continuation : ClightSemantics.Continuation (clightModel checked runtime)) :
    OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
      (model := clightModel checked runtime)
      (clightContext := LP64ClightContext.context)
      midContext midLowered.function where
  code := midCode
  lowered := midLowered
  continuation := continuation
  placement := midPlacement runtime continuation
  function_eq := rfl
  baseContext := resolved.context CallChain.runtime
  declaration := midDeclaration
  info := midInformation
  sourceIdentifiersInjective := LP64ClightContext.sourceIdentifiersInjective
  requireFunction := midRequireFunction_eq
  active := by decide +kernel
  value_eq := midValue_eq
  emission := midDefinition_eq

/-! ## Facts about the lowered function and the emitter context -/

/-- The parameter of `mid`'s C function: `uint8_t v_x_4_`. -/
theorem midLowered_parameters :
    midLowered.function.parameters =
      [(LP64ClightContext.sourceIdentifier "v_x_4_", ScalarClight.uint8Type)] := by
  kernel_rfl

/-- The local of `mid`'s C function: the object `leaf` returns. -/
theorem midLowered_variables :
    midLowered.function.variables =
      [(LP64ClightContext.sourceIdentifier "v___x_5_", objectType)] := by
  kernel_rfl

/-- `Direct.emitJoinPoints` emits no join points for `midCode` in `midContext`. -/
certilean_certificate emitJoinPoints_eq (name := midEmitJoinPoints_eq)
    (context := midContext) (code := midCode)

/-- `midContext` gives the free variable `uniqFVarId 4` the type `uint8`. -/
certilean_certificate localType (name := midContext_localType)
    (context := midContext) (fvar := uniqFVarId 4) (type := uint8)

/-! ## The module of the callees -/

/-- The name of the internalized declaration of `leaf`. -/
theorem leafDeclaration_name : leafDeclaration.name = `CertiLean.EndToEnd.CallChain.leaf := by
  kernel_rfl

/-- The name of the internalized declaration of `mid`. -/
theorem midDeclaration_name : midDeclaration.name = `CertiLean.EndToEnd.CallChain.mid := by
  kernel_rfl

/-- The callees of the module: `leaf` and `mid`, which calls `leaf`. -/
abbrev chainDeclarations : List (Decl .impure) :=
  [leafDeclaration, midDeclaration]

/-- The Clight functions of the module's declarations: the lowered functions of `leaf`, `mid` and
`top`. -/
def functions (name : Name) : Option Clight.Function :=
  if name = `CertiLean.EndToEnd.CallChain.leaf then some leafLowered.function
  else if name = `CertiLean.EndToEnd.CallChain.mid then some midLowered.function
  else if name = `CertiLean.EndToEnd.CallChain.top then some topLowered.function
  else none

/-! ## The compiler readiness of `mid` -/

/-- The C local of the parameter of `mid`: `uint8_t v_x_4_`. -/
def midParameterBinding : ToClight.LocalBinding where
  sourceName := "v_x_4_"
  identifier := LP64ClightContext.sourceIdentifier "v_x_4_"
  type := ScalarClight.uint8Type
  kind := .variable

/-- The locals of `midStartState` are exactly `midParameterBinding`. -/
theorem midStartState_locals : midStartState.locals = [midParameterBinding] := by
  kernel_rfl

/-- `mid` calls `leaf`, of arity one, and matches on no constructor. -/
def midGlobals : GlobalInfo where
  functionArity name := if name = `CertiLean.EndToEnd.CallChain.leaf then some 1 else none
  constructorTags _ := []

/-- The emitter context `midContext` covers the global information `midGlobals` (`Readiness.ContextCoversGlobals`). -/
certilean_certificate globalsCovered (name := midGlobalsCovered) (context := midContext)
    (globals := midGlobals) (information := leafInformation)

/-- `ToClight.findLocal?` finds `midParameterBinding` under its source name among the locals of `midStartState`. -/
theorem midParameterLookup :
    ToClight.findLocal? midParameterBinding.sourceName midStartState.locals =
      some midParameterBinding := by
  rw [midStartState_locals]
  simp [ToClight.findLocal?, midParameterBinding]

/-- `ToClight.ofType` translates the Surface-C type `uint8` in `LP64ClightContext.context` to the type of
`midParameterBinding`. -/
theorem midParameterTypeTranslation :
    ToClight.ofType LP64ClightContext.context .uint8 = .ok midParameterBinding.type := by
  kernel_rfl

/-- The checked binding of `mid`'s parameter at `_start`. -/
def midParameterOrigin :
    LocalBindingOrigin midContext LP64ClightContext.context midStartState
      (uniqFVarId 4) where
  sourceName := midParameterBinding.sourceName
  sourceSurfaceType := .uint8
  binding := midParameterBinding
  localEmission := by kernel_rfl
  bindingLookup := midParameterLookup
  typeTranslation := midParameterTypeTranslation
  variableKind := rfl

/-- The compiler readiness of `mid`'s body: the call of `leaf` on the parameter, returned. -/
theorem midCodeReady :
    CodeReady midGlobals RuntimeLimits.lean64
      (Scope.empty.addParams midDeclaration.params.toList) midCode := by
  have members : midDeclaration.params.toList = [midParameter] := by
    rw [midParams_eq]
  rw [members]
  exact
    .letDecl
      ⟨rfl, by
        simp [ArgsReady, Every, ArgReady, Scope.addParams, Scope.addParam,
          Scope.addVariable, Scope.empty]⟩
      (by
        simp [Scope.Fresh, Scope.addParams, Scope.addParam, Scope.addVariable,
          Scope.empty])
      (.return (Or.inl rfl))

/-- The lowering identifiers of `mid`'s locals at `_start` are their source identifiers. -/
theorem midLoweringIdentifiers :
    midStartState.SourceIdentifiersAgree LP64ClightContext.context := by
  intro name binding found
  rw [midStartState_locals] at found
  simp only [ToClight.findLocal?] at found
  split at found
  · next sameName =>
      cases found
      rw [← sameName]
      rfl
  · cases found

/-- `mid`'s body calls `leaf`, not `mid`. -/
theorem midSelfCallsReady :
    Readiness.CodeSelfCallsReady midContext.currentFunction
      midContext.currentParameters.toList midCode :=
  .letDecl (fun same => absurd same (by decide +kernel)) .return

/-- `mid`'s body creates no partial application. -/
def midPartialApplicationsReady
    (runtime : Concrete.Runtime.Interface) :
    PartialApplicationReadiness.CodeReady
      (clightModel checked runtime) midContext LP64ClightContext.context midCode :=
  .letDecl () .return

/-- `mid`'s body creates no partial application in its generated function. -/
def midPartialApplicationLocalsReady :
    PartialApplicationLocalReadiness.CodeReady midContext
      LP64ClightContext.context midLowered.function midCode :=
  .letDecl () .return

/-! ## The callee -/

/-- `mid` as a generated callee of `checked`: its emitted placement, readiness facts and
parameter origin, each computed by the kernel from the recorded module. -/
def midCallee (runtime : Concrete.Runtime.Interface) : GeneratedCallee checked runtime where
  baseContext := resolved.context CallChain.runtime
  directContext := midContext
  declaration := midDeclaration
  code := midCode
  info := midInformation
  lowered := midLowered
  placement := midPlacement runtime .stop
  outerEmpty := rfl
  joinPoints := midEmitJoinPoints_eq
  context_eq := rfl
  functionInfo := midRequireFunction_eq
  active := by decide +kernel
  value := midValue_eq
  functionEmission := midDefinition_eq
  parametersReady :=
    functionSectionCertificate.functionParametersCNamesReady midDeclaration_mem
  boxedParametersReady :=
    functionSectionCertificate.boxedEntryParametersReady midDeclaration_mem
  labelsUnique :=
    functionSectionCertificate.codeGeneratedLabelsUnique midDeclaration_mem midValue_eq
  cNamesReady := functionSectionCertificate.codeCNamesReady midDeclaration_mem midValue_eq
  joinResolutionReady :=
    functionSectionCertificate.codeJoinResolutionReady midDeclaration_mem midValue_eq
  jumpTypesReady :=
    functionSectionCertificate.codeJumpTypesReady midDeclaration_mem midValue_eq
  selfCallsReady := midSelfCallsReady
  partialApplicationsReady := ⟨midPartialApplicationsReady runtime⟩
  objectRepresentationsReady :=
    functionSectionCertificate.codeObjectRepresentationsReady midDeclaration_mem midValue_eq
  scalarBoxingReady :=
    functionSectionCertificate.codeScalarBoxingReady midDeclaration_mem midValue_eq
  returnTypesReady :=
    functionSectionCertificate.codeReturnTypesReady midDeclaration_mem midValue_eq
  partialApplicationLocalsReady :=
    PartialApplicationLocalReadiness.Environment.empty
      ⟨midPartialApplicationLocalsReady⟩
  globals := midGlobals
  globalsCovered := midGlobalsCovered
  ready := midCodeReady
  origins := .cons midParameterOrigin .nil
  parameters_eq := midLowered_parameters
  namesNodup := by
    rw [midLowered_parameters, midLowered_variables]
    simp [sourceIdentifier_eq_iff]
  parametersByValue := by
    rw [midLowered_parameters]
    intro parameter member
    simp only [List.mem_singleton] at member
    subst member
    exact .int _ _ _
  loweringIdentifiers := midLoweringIdentifiers
  localNamesInjective :=
    localNamesInjective_of_nodup
      (EmitC.Resolve.FunctionSection.context_localName resolved CallChain.runtime)
      (by decide +kernel)
  parametersNodup := by decide +kernel
  parameterTypes := by
    intro parameter member
    have members : midDeclaration.params.toList = [midParameter] := by
      rw [midParams_eq]
    rw [members, List.mem_singleton] at member
    subst member
    exact midContext_localType

/-! ## `mid` as a declaration of its module -/

/--
**The body of `mid` is certified.**

For every runtime interface, projection-helper identifiers and primitive set, the body of `mid` is
certified for its generated callee `midCallee runtime` in the module `chainDeclarations`
(`CalleeBodyReady`): the call let of `leaf`, whose argument is a variable with the parameter type
of `leaf` and whose type is the result type of `leaf`, then the `return`. `body_ready` checks this
by one kernel evaluation of `BodyModule.validate` and concludes by `BodyModule.validate_sound`.
-/
theorem midReady
    {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives} :
    CalleeBodyReady programCertificate checked runtime projectionIds chainDeclarations primitives functions
      (midCallee runtime) midCode := by
  body_ready {} using
    { targets := [CallTarget.ofLookup `CertiLean.EndToEnd.CallChain.leaf leafIdentifier
        leafLowered.function (by simp [functions]) lookup_leaf
        (definitionNamesNodup_of programCertificate checked_input)] }

/-! ## The declarations of the module as ready callees -/

/-- The top-half primitives with the partial applications at the arities of `chainDeclarations`,
the primitives of the bodies of the module. -/
abbrev chainPrimitives : CertiLean.Runtime.Primitives :=
  Source.Model.prims.withPartialApply (GlobalInfo.ofDecls chainDeclarations)

/-- `leaf` as a `ReadyCallee` of `chainDeclarations`, for every runtime with the scalar-boxing and
constructor layers. -/
def leafReadyCallee {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (boxing : ScalarBoxingRuntimeLayer.Includes runtime)
    (constructor : ConstructorRuntimeLayer.Includes runtime checked projectionIds) :
    ReadyCallee programCertificate checked runtime projectionIds chainDeclarations chainPrimitives
      functions leafDeclaration where
  callee := leafCallee runtime
  declaration_eq := rfl
  baseContext_eq := rfl
  functionLookup := by rw [leafDeclaration_name]; simp [functions]; rfl
  ready :=
    leafReady boxing constructor
      { box := fun _ _ _ _ _ evaluation => evaluation
        unbox := fun _ _ _ _ _ evaluation => evaluation } rfl

/-- `mid` as a `ReadyCallee` of `chainDeclarations`, for every runtime. -/
def midReadyCallee {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} :
    ReadyCallee programCertificate checked runtime projectionIds chainDeclarations chainPrimitives
      functions midDeclaration where
  callee := midCallee runtime
  declaration_eq := rfl
  baseContext_eq := rfl
  functionLookup := by rw [midDeclaration_name]; simp [functions]; rfl
  ready := midReady

open Classical in
/-- Every declaration of `chainDeclarations` is a `ReadyCallee`, for every runtime with the
scalar-boxing and constructor layers. -/
def chainReadyCallees {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (boxing : ScalarBoxingRuntimeLayer.Includes runtime)
    (constructor : ConstructorRuntimeLayer.Includes runtime checked projectionIds) :
    ∀ d ∈ chainDeclarations,
      ReadyCallee programCertificate checked runtime projectionIds chainDeclarations chainPrimitives
        functions d := fun d member =>
  if isLeaf : d = leafDeclaration then isLeaf ▸ leafReadyCallee boxing constructor
  else
    have isMid : d = midDeclaration := by
      simp only [chainDeclarations, List.mem_cons, List.not_mem_nil, or_false] at member
      exact member.resolve_left isLeaf
    isMid ▸ midReadyCallee

/-- The bodies of `chainDeclarations` pass the join-scope check `Guard.scopedOk`. -/
theorem chainJoinsScoped :
    ∀ d ∈ chainDeclarations, ∀ body, d.value = .code body →
      Source.Guard.scopedOk [] body = true := by
  intro d member body value
  simp only [chainDeclarations, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · obtain rfl := DeclValue.code.inj (leafValue_eq.symm.trans value)
    decide +kernel
  · obtain rfl := DeclValue.code.inj (midValue_eq.symm.trans value)
    decide +kernel

/-! ## `top` -/

/-- The internalized declaration of `top`. -/
abbrev topDeclaration : Decl .impure :=
  topFunction.declaration

/-- The internalized parameter `x.6 : UInt8` of `top`. -/
abbrev topParameter : Param .impure where
  fvarId := uniqFVarId 6
  binderName := .num `x 6
  type := uint8
  borrow := false

/-- The internalized call `let _x.7 := mid x.6` of `top`. -/
abbrev midCallLet : LetDecl .impure where
  fvarId := uniqFVarId 7
  binderName := .num `_x 7
  type := tobj
  value := .fap `CertiLean.EndToEnd.CallChain.mid #[.fvar (uniqFVarId 6)]

/-- The impure LCNF body of `top`. -/
abbrev topCode : Code .impure :=
  .let midCallLet (.return midCallLet.fvarId)

/-- The value of `topDeclaration` is the impure code `topCode`. -/
theorem topValue_eq : topDeclaration.value = .code topCode := by
  kernel_rfl

/-- The parameters of `topDeclaration` are exactly `topParameter`. -/
theorem topParams_eq : topDeclaration.params = #[topParameter] := by
  kernel_rfl

/-- The name of the internalized declaration of `top`. -/
theorem topDeclaration_name : topDeclaration.name = `CertiLean.EndToEnd.CallChain.top := by
  kernel_rfl

/-- The emitted function of `top`, the third definition of `evaluation`, as an input of the
closing route. -/
def topInput : Closing.Input where
  recording := recording
  evaluation := evaluation
  inlineClosure := false
  valid := valid
  checks := checks.defined
  filtered := false
  kept _ := checks.withoutDefined_eq
  clight1 := Bool.noConfusion
  definable := checks.definesOnly _ _
  index := 2
  index_lt := by decide +kernel

/-- The readiness of the line route for `topInput`, by one kernel evaluation of
`lineCalleeCheck`. -/
theorem topInputReady : topInput.LineCalleeReady :=
  Closing.Input.of_lineCalleeCheck _ (by decide +kernel)

/-- The CompCert identifier of `mid`'s C function. -/
def midIdentifier : Clight.Ident :=
  LP64ClightContext.sourceIdentifier midFunction.definition.name

/-- The checked program defines `midIdentifier` as the lowered function of `mid`. -/
theorem lookup_mid :
    checked.input.definitions.lookup midIdentifier =
      some (.function (.internal midLowered.function)) := by
  kernel_rfl

/--
**The body of `top` is certified.**

For every runtime interface, projection-helper identifiers and primitive set, the body of `top` is
certified for its generated callee `topInputReady.callee` in the module `chainDeclarations`
(`CalleeBodyReady`): the call let of `mid`, then the `return`. `body_ready` checks this by one
kernel evaluation of `BodyModule.validate` over the call target `mid` and concludes by
`BodyModule.validate_sound`.
-/
theorem topReady {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives} :
    CalleeBodyReady topInput.programCertificate topInput.program runtime projectionIds
      chainDeclarations primitives functions (topInputReady.callee topInput.program runtime)
      topInput.code := by
  body_ready {} using
    { targets := [CallTarget.ofLookup `CertiLean.EndToEnd.CallChain.mid midIdentifier
        midLowered.function (by simp [functions]) lookup_mid
        (definitionNamesNodup_of programCertificate checked_input)] }

/-- `functions` maps `top` to its lowered function. -/
theorem topLookup : functions topInput.declaration.name = some topInput.function := by
  rw [show topInput.declaration = topDeclaration from rfl, topDeclaration_name]
  simp [functions]
  rfl

/-- `top` as a `ReadyCallee` of `chainDeclarations`, for every runtime. -/
def topReadyCallee {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} :
    ReadyCallee programCertificate checked runtime projectionIds chainDeclarations chainPrimitives
      functions topDeclaration :=
  topInputReady.readyCallee topLookup topReady

/-! ## The call of `top` in every runtime -/

/-- The primitives of the top half (`Source.Model.prims`: the concrete box relation, no primitive
calls) with the calls answered by the closed call relation of the module `chainDeclarations`. -/
def closedPrimitives : CertiLean.Runtime.Primitives :=
  Source.Model.prims.closeCalls chainDeclarations

/-- The source state at the entry of `top`'s body on `x`: the parameter `x.6` bound to the
`UInt8` scalar `x`. -/
def topEntryState (x : UInt8) : CertiLean.Runtime.State :=
  CertiLean.Runtime.State.empty.write (uniqFVarId 6) (.scalar (.uint8 x))

/--
**The call of `top`'s generated C function runs its body, in every runtime (claim level 1).**

For every runtime interface with the scalar-boxing and constructor runtime layers, byte `x`,
memory and continuation, every run of `top`'s body under `closedPrimitives` from
`topEntryState x` is matched by a run of the call of `top`'s lowered function on the `uint8_t`
argument `x` in the concrete Clight model, to a state related to the source result. This is
`ReadyCallee.execution_closed` at `topReadyCallee`, with the declarations of the module ready by
`chainReadyCallees` and the empty source heap related to every memory
(`AllocationStateRelation.ofEmptyHeap`).
-/
theorem topExecution_closed
    (runtime : Concrete.Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (boxing : ScalarBoxingRuntimeLayer.Includes runtime)
    (constructor : ConstructorRuntimeLayer.Includes runtime checked projectionIds)
    (x : UInt8)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation (clightModel checked runtime))
    {sourceResult : ExecResult (CertiLean.Runtime.model closedPrimitives)}
    (sourceExecution :
      Exec (CertiLean.Runtime.model closedPrimitives) JoinEnv.empty
        (topEntryState x) topCode sourceResult) :
    ∃ entryLocals rootAllocation traces targetState,
      ClightSemantics.Steps (clightModel checked runtime)
          (Clight1FunctionEntry checked runtime)
          (.calling (.internal topLowered.function) [.int x.toUInt32]
            continuation initialMemory)
          traces targetState ∧
        ResultRelation checked runtime closedPrimitives
          projectionIds continuation.callContinuation
          entryLocals rootAllocation sourceResult targetState :=
  topReadyCallee.execution_closed (state := CertiLean.Runtime.State.empty)
    (arguments := [.scalar (.uint8 x)])
    (argumentValues := ([.uint8 x] : List CertiLean.Runtime.Scalar).map scalarValue) checked_input
    (chainReadyCallees boxing constructor)
    (fun _ _ _ _ _ primitive => Source.Model.Prim.eq_none (by decide +kernel) primitive)
    topValue_eq topLookup continuation
    (AllocationStateRelation.ofEmptyHeap (reserved := fun _ => False) rfl rfl)
    (fun _ reserved => reserved.elim)
    (by rw [topParams_eq]; exact argumentsRelation_scalars _ [.uint8 x])
    (Source.Claim.argumentsCasted_of_entryCheck topInput (by decide +kernel) rfl)
    (by rw [topParams_eq]; exact .cons (.scalar (.uint8 x)) .nil)
    (by rw [topParams_eq]; rfl)
    sourceExecution

/-! ## The return of `top` -/

/-- The readback summaries of the closed calls of `chainDeclarations` at depth `2`, the depth of
the call chain `mid`, `leaf`. -/
abbrev topSummaries :=
  Source.Readback.closedSummaries chainDeclarations
    (Source.Claim.closeCallsSummaries chainDeclarations) Source.Model.enter Source.Model.leave 2

/-- The readback denotation of `top`'s body on `x` returns the heap address `0`, which holds the
`Option.some` object of `lean_box(x)`. -/
theorem topDenote (x : UInt8) :
    (Source.Readback.denote topSummaries topCode Source.Readback.JoinDen.empty
        (topEntryState x)).map (fun outcome => (outcome.1, outcome.2.heap 0)) =
      some (.heap 0,
        some (CertiLean.Runtime.HeapObject.initialConstructor someInfo [.tagged x.toNat])) := by
  rfl

/-- A run of `top`'s body on `x` under `closedPrimitives` returns the heap address `0` in a
state whose heap holds the `Option.some` object of `lean_box(x)` there: `topDenote` by
`Readback.denote_sound`. -/
theorem exists_topClosedSourceRun (x : UInt8) :
    ∃ finalState : CertiLean.Runtime.State,
      finalState.heap 0 =
          some (CertiLean.Runtime.HeapObject.initialConstructor someInfo [.tagged x.toNat]) ∧
        Exec (CertiLean.Runtime.model closedPrimitives) JoinEnv.empty (topEntryState x)
          topCode (.returned (.heap 0) finalState) := by
  obtain ⟨⟨result, finalState⟩, denoted, same⟩ := Option.map_eq_some_iff.1 (topDenote x)
  obtain ⟨rfl, heap⟩ := Prod.mk.inj same
  exact ⟨finalState, heap,
    Source.Readback.denote_sound (σ := topSummaries) (c := closedPrimitives.call)
      (fun _ _ _ _ h =>
        Source.Model.literal?_iff.1 (by erw [Source.Readback.closedSummaries_literal] at h; exact h))
      (fun _ _ _ _ _ h => Source.Claim.closeCallsSummaries_sound chainJoinsScoped 2 h)
      (Source.Guard.scopedOk_sound [] topCode (by decide +kernel))
      (Source.Readback.JoinsRealize.nil _ _ _) denoted⟩

section ReturnedObject

open CertiLean.EmitC.RuntimeRefinement

/--
**The call of `top`'s generated C function returns `some x`.** For every runtime interface
with the scalar-boxing and constructor runtime layers, byte `x`, memory and continuation, the call
of `top`'s function on the `uint8_t` argument `x` in the concrete Clight model, which runs the
internal call of `mid`'s function, returns to `continuation.callContinuation` a pointer to the
start of a valid block whose `int` at byte 0 (`m_rc`) reads `1`, whose 32-bit word at byte 4
reads `0x01010010` (`optionSome_header`), whose packed header tag reads `1`, the constructor
index of `Option.some`, and whose object field `0` holds `lean_box(x)`. This is
`topExecution_closed` at the run `exists_topClosedSourceRun`, read through the heap relation of
the final state.
-/
theorem topReturns_some
    (runtime : Concrete.Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (boxing : ScalarBoxingRuntimeLayer.Includes runtime)
    (constructor : ConstructorRuntimeLayer.Includes runtime checked projectionIds)
    (x : UInt8)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation (clightModel checked runtime)) :
    ∃ traces finalMemory block,
      ClightSemantics.Steps (clightModel checked runtime)
        (Clight1FunctionEntry checked runtime)
        (.calling (.internal topLowered.function) [.int x.toUInt32] continuation initialMemory)
        traces
        (.returning (.pointer block Offset.zero) continuation.callContinuation finalMemory) ∧
      finalMemory.validBlock block ∧
      finalMemory.load .int32 block 0 = some (.int 1) ∧
      finalMemory.load .int32 block 4 = some (.int 0x01010010) ∧
      Memory.dereference ProjectionHeaderClight.signedIntType finalMemory
        block Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8)
        (.int 1) ∧
      Memory.dereference (ProjectionHeaderClight.objectPointerType projectionIds)
        finalMemory block (Layout.constructorObjectFieldOffset 0) .full
        (.long (taggedWord x.toNat)) := by
  obtain ⟨finalState, heap, run⟩ := exists_topClosedSourceRun x
  obtain ⟨entryLocals, rootAllocation, traces, targetState, steps, related⟩ :=
    topExecution_closed runtime projectionIds boxing constructor x initialMemory continuation run
  cases targetState with
  | returning value finalContinuation finalMemory =>
      obtain ⟨rfl, finalAllocation, _, stateRelated, valueRelated⟩ := related
      obtain ⟨_, rfl⟩ := EmbeddedValueRelation.heap_iff.mp valueRelated
      have constructor := stateRelated.constructors 0 _ [.tagged x.toNat] [] [] heap rfl
      obtain ⟨fieldValue, fieldRelated, fieldRead⟩ :=
        constructor.layout.objectFieldRead 0 (.tagged x.toNat) rfl
      cases fieldRelated
      obtain ⟨rc, rcRead, encodes⟩ := constructor.headerRead.rcRead
      have singleThreaded : CertiLean.Runtime.RefCount.Encodes (.singleThreaded 1) rc :=
        encodes
      have rc_eq : rc = 1 := Int32.toInt_inj.mp (by simpa using singleThreaded.2)
      subst rc_eq
      have one_eq : (1 : Int32).toUInt32 = 1 := by decide
      rw [one_eq] at rcRead
      exact
        ⟨traces, finalMemory, _, steps, constructor.layout.validBlock, rcRead,
          (by
            rw [← optionSome_header]
            exact constructor.headerRead.headerWordRead),
          constructor.layout.tagRead, fieldRead⟩
  | _ => cases related

end ReturnedObject

end

end CertiLean.EndToEnd.CallChain
