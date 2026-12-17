/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.WrapOf.Callee
import CertiLean.EndToEnd.SingleParameter
import CertiLean.EndToEnd.Closing.Object
import CertiLean.Runtime.Concrete.CtorRead
import CertiLean.Simulation.Concrete.Reads.Entry

/-!
# The generated function of `wrapOf`

`wrapOfFunction.declaration`, the internalized declaration of `wrapOf` that the pipeline run
`evaluation` records, has the body `wrapOfCode`: `let _x.5 := wrap x.4; return _x.5`
(`wrapOfValue_eq`, checked by the kernel). `wrapOfPlacement` places that body in its lowered C
function `wrapOfLowered` for every continuation, and `wrapOfFunctionNames` is the emitted-name
certificate of that function, both computed by the kernel from the recorded module.

`wrapCall` is the `CallLet` of the `let` of `wrapOf` that calls `wrap`: the emitter's function table
entry `wrapInformation`, the global designator of type `lean_object *(uint32_t)`, the identifier
`wrapIdentifier` under which `checked` defines `wrapLowered.function`, and the argument and result
types, each computed by the kernel. The argument `x.4` of the call has the parameter type
`UInt32` of `wrap` (`wrapCall_parameterTypes`), and the result of the call has the type `tobj` of
the `let` (`CallResultType.of_checkModule`).

`closedPrimitives` answers the calls of `wrap` by the closed call relation of the module
`[wrapDeclaration]`. Its calls refine by the call knot `callsRefine_closeCalls` and the module
theorem `bodiesRefine_of_moduleCallees` with `wrapModuleCallee` (`closedPrimitives_callsRefine`).

As a root, `wrapOf` is entered on the 32-bit integer `x` from the source state
`wrapOfEntryState x`; `wrapOfRootInvariant` is the root runtime invariant at its function entry
and `wrapOfLocatedRoot` the exact located root of its generated body. `wrapOfExecution` is the
refinement of `wrapOf`'s body from that root for every primitive set whose calls refine, and
`wrapOfExecution_closed` is it for `closedPrimitives`, with
`wrap` running its own generated C function. Under `closedPrimitives` the body has a run on every
`x`, through the closed call `wrap_closedCall`, so the call of `wrapOf`'s function on `x` returns
(`wrapOfReturns_some`) a pointer to an `Option.some` block with reference count `1` whose field
holds `lean_box(x)` (from the run `wrapOfClosedSourceRun` to `wrapOfFinalState x`, whose heap
holds that object at `0`). `wrapOfReturns_some_dispatcher` is it over the fixed runtime
`dispatcher checked`; the statement of `wrapOfExecution_closed` there is an example in
`CertiLeanTest.EndToEnd.DispatcherForms`.

While `lake exe certify` proves `wrap` and `wrapOf` only at claim level (1)
(`wrap.certified.refines`, `wrapOf.certified.refines`, fragment `line`), this module
is the sole evidence for the readback of an object that a callee allocates, and for the readback
of the boxed `UInt32` field of an allocated `Option.some` block.
-/

namespace CertiLean.EndToEnd.WrapOf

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

/-! ## The body of `wrapOf` -/

/-- The internalized declaration of `wrapOf`. -/
abbrev wrapOfDeclaration : Decl .impure :=
  wrapOfFunction.declaration

/-- The internalized parameter `x.4 : UInt32` of `wrapOf`. -/
abbrev wrapOfParameter : Param .impure where
  fvarId := uniqFVarId 4
  binderName := .num `x 4
  type := uint32
  borrow := false

/-- The internalized call `let _x.5 := wrap x.4` of `wrapOf`. -/
abbrev callLet : LetDecl .impure where
  fvarId := uniqFVarId 5
  binderName := .num `_x 5
  type := tobj
  value := .fap `CertiLean.EndToEnd.WrapOf.wrap #[.fvar (uniqFVarId 4)]

/-- The impure LCNF body of `wrapOf`. -/
abbrev wrapOfCode : Code .impure :=
  .let callLet (.return callLet.fvarId)

certilean_certificate value_eq (name := wrapOfValue_eq) (declaration := wrapOfDeclaration)
    (code := wrapOfCode)

/-- `wrapOfDeclaration` is one of the internalized declarations of `resolved`. -/
certilean_certificate declaration_mem (name := wrapOfDeclaration_mem)
    (declaration := wrapOfDeclaration) (function := wrapOfFunction)

/-- The emitter context inside `wrapOf`. -/
certilean_certificate directContext (name := wrapOfContext) (declaration := wrapOfDeclaration)

/-- The C names and modes the emitter resolves for `wrapOf`. -/
certilean_certificate information (name := wrapOfInformation) (declaration := wrapOfDeclaration)

/-- `Direct.requireFunction` resolves the name of `wrapOfDeclaration` to `wrapOfInformation`. -/
certilean_certificate requireFunction_eq (name := wrapOfRequireFunction_eq)
    (declaration := wrapOfDeclaration) (information := wrapOfInformation)

/-- `Direct.emitFunctionDefinition` emits `wrapOfFunction.definition` for `wrapOfDeclaration`. -/
certilean_certificate definition_eq (name := wrapOfDefinition_eq) (declaration := wrapOfDeclaration)
    (definition := wrapOfFunction.definition)

/-- `ToClight.lowerFunction` lowers `wrapOfFunction.definition` with its string table to `wrapOfLowered`. -/
certilean_certificate lowered_eq (name := wrapOfLowered_eq) (function := wrapOfFunction)
    (lowered := wrapOfLowered)

/-! ## The emitted placement -/

/-- The lowering of `wrapOf`'s parameter list from the string table it is lowered with. -/
certilean_certificate parameterLowering (name := wrapOfParameterLowering)
    (definition := wrapOfFunction.definition) (stringTable := wrapOfFunction.stringTable)

/-- The lowering state at `_start` of `wrapOf`. -/
certilean_certificate startState (name := wrapOfStartState) (lowering := wrapOfParameterLowering)

/-- The Surface-C body the emitter produces for `wrapOf`. -/
certilean_certificate body (name := wrapOfSurfaceBody) (context := wrapOfContext) (code := wrapOfCode)

/-- The checked Clight lowering of `wrapOf`'s body at `_start`. -/
certilean_certificate bodyLowering (name := wrapOfBodyLowering) (body := wrapOfSurfaceBody)
    (state := wrapOfStartState)

/-- The emitted placement of `wrapOf`'s body inside its lowered C function: nothing precedes
`_start`, as the parameter is an ordinary C parameter. -/
certilean_certificate placement (name := wrapOfPlacement) (model := clightModel checked)
    (definition := wrapOfFunction.definition) (stringTable := wrapOfFunction.stringTable)
    (body := wrapOfSurfaceBody) (code := wrapOfCode) (context := wrapOfContext)
    (lowered := wrapOfLowered) (lowering := wrapOfParameterLowering) (state := wrapOfStartState)
    (statements := wrapOfBodyLowering) (lowered_eq := wrapOfLowered_eq)

/-- The emitted function of `wrapOf`, with the emission and placement data from which its
separation from runtime helper names is derived. -/
def wrapOfFunctionNames
    (runtime : Concrete.Runtime.Interface)
    (continuation : ClightSemantics.Continuation (clightModel checked runtime)) :
    OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
      (model := clightModel checked runtime)
      (clightContext := LP64ClightContext.context)
      wrapOfContext wrapOfLowered.function where
  code := wrapOfCode
  lowered := wrapOfLowered
  continuation := continuation
  placement := wrapOfPlacement runtime continuation
  function_eq := rfl
  baseContext := resolved.context WrapOf.runtime
  declaration := wrapOfDeclaration
  info := wrapOfInformation
  sourceIdentifiersInjective := LP64ClightContext.sourceIdentifiersInjective
  requireFunction := wrapOfRequireFunction_eq
  active := by decide +kernel
  value_eq := wrapOfValue_eq
  emission := wrapOfDefinition_eq

/-! ## Facts about the lowered function and the emitter context -/

/-- The parameter of `wrapOf`'s C function: `uint32_t v_x_4_`. -/
certilean_certificate lowered_parameters (name := wrapOfLowered_parameters) (lowered := wrapOfLowered)
    (parameters := [(LP64ClightContext.sourceIdentifier "v_x_4_", uint32Type)])

/-- The local of `wrapOf`'s C function: the object `wrap` returns. -/
certilean_certificate lowered_variables (name := wrapOfLowered_variables) (lowered := wrapOfLowered)
    (variables := [(LP64ClightContext.sourceIdentifier "v___x_5_", objectType)])

/-- The body `wrapOfCode` emits no join points in `wrapOfContext`. -/
certilean_certificate emitJoinPoints_eq (name := wrapOfEmitJoinPoints_eq) (context := wrapOfContext)
    (code := wrapOfCode)

/-- `wrapOfContext` gives the parameter `x.4` (`uniqFVarId 4`) the type `uint32`. -/
certilean_certificate localType (name := wrapOfContext_localType) (context := wrapOfContext)
    (fvar := uniqFVarId 4) (type := uint32)

/-! ## The call of `wrap` -/

/-- The Clight functions of the module's declarations: the lowered functions of `wrap` and
`wrapOf`. -/
def functions (name : Name) : Option Clight.Function :=
  if name = `CertiLean.EndToEnd.WrapOf.wrap then some wrapLowered.function
  else if name = `CertiLean.EndToEnd.WrapOf.wrapOf then some wrapOfLowered.function
  else none

/-- The Surface C type of `wrap`'s C function, `lean_object *(uint32_t)`. -/
def wrapSurfaceType : Surface.CType :=
  .function (.pointer .leanObject) [.uint32]

/-- The parameter types of `wrap`'s lowered C function are `[uint32Type]`. -/
theorem wrapLowered_parameterTypes :
    wrapLowered.function.parameters.map Prod.snd = [uint32Type] := by
  rw [wrapLowered_parameters]
  rfl

/-- The `CallLet` of the `let` of `wrapOf` that calls `wrap`. -/
def wrapCall : CallLet checked wrapOfContext wrapOfLowered.function functions callLet where
  name := `CertiLean.EndToEnd.WrapOf.wrap
  arguments := #[.fvar (uniqFVarId 4)]
  value_eq := rfl
  info := wrapInformation
  infoRequired := by kernel_rfl
  callMode := by kernel_rfl
  referenceMode := by kernel_rfl
  parametersPresent := by decide +kernel
  functionSurfaceType := wrapSurfaceType
  globalEmission := by kernel_rfl
  identifier := wrapIdentifier
  identifierResolution := by kernel_rfl
  function := wrapLowered.function
  functionLookup := by simp [functions]
  functionTypeTranslation := by kernel_rfl
  member := wrap_mem
  definitionNamesNodup := by
    rw [checked_input]
    exact programCertificate.definitionNamesNodup
  identifierAbsent := by decide +kernel
  parameterCount := by kernel_rfl
  parametersNonempty := by
    intro empty
    have types := wrapLowered_parameterTypes
    rw [empty] at types
    cases types
  argumentTypes := by
    rw [wrapLowered_parameterTypes]
    exact .cons (sourceType := uint32) (surfaceType := .uint32) (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) .nil
  resultSurfaceType := .pointer .leanObject
  resultEmission := by kernel_rfl
  resultTranslation := by kernel_rfl

/-- The argument `x.4` of `wrapCall` has the type `UInt32` of the parameter of `wrap`. -/
theorem wrapCall_parameterTypes :
    ∀ d ∈ [wrapDeclaration], d.name = wrapCall.name →
      CallParameterTypes wrapOfContext wrapCall.arguments.toList d.params.toList :=
  CallParameterTypes.of_checkModule (by kernel_rfl)

/-! ## With `wrap` running its own body -/

/-- The name of the internalized declaration of `wrap`. -/
theorem wrapDeclaration_name : wrapDeclaration.name = `CertiLean.EndToEnd.WrapOf.wrap := by
  kernel_rfl

/-- The boxes of the top-half primitives with the partial applications at the arities of
`[wrapDeclaration]` are the concrete box relation. -/
theorem prims_withPartialApply_boxingRefinement :
    CertiLean.Runtime.BoxingRefinement
      (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [wrapDeclaration])) where
  box _ _ _ _ _ evaluation := evaluation
  unbox _ _ _ _ _ evaluation := evaluation

/-- The primitives of the top half (`Source.Model.prims`: the concrete box relation, no primitive
calls) with the calls answered by the closed call relation of the module `[wrapDeclaration]`. -/
def closedPrimitives : CertiLean.Runtime.Primitives :=
  Source.Model.prims.closeCalls [wrapDeclaration]

/-- **The call knot for `wrap`.** The calls of `closedPrimitives` refine: each runs the generated
function of `wrap` (`callsRefine_closeCalls` and `bodiesRefine_of_moduleCallees` with
`wrapModuleCallee`). -/
theorem closedPrimitives_callsRefine
    {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (boxing : ScalarBoxingRuntimeLayer.Includes runtime)
    (constructor : ConstructorRuntimeLayer.Includes runtime checked projectionIds) :
    CallsRefine checked runtime projectionIds [wrapDeclaration] functions
      closedPrimitives.call :=
  callsRefine_closeCalls
    (CallsRefine.of_eq_none fun _ _ _ _ _ primitive =>
      Source.Model.Prim.eq_none (by decide +kernel) primitive)
    (bodiesRefine_of_moduleCallees fun d member => by
      rw [List.mem_singleton] at member
      subst member
      exact wrapModuleCallee boxing constructor prims_withPartialApply_boxingRefinement rfl
        (by rw [wrapDeclaration_name]; simp [functions]))

/-! ## The root of `wrapOf` -/

/-- The C name of the parameter of `wrapOf`. -/
def wrapOfParameterName : String := "v_x_4_"

/-- The C local of the parameter of `wrapOf`: `uint32_t v_x_4_`. -/
certilean_certificate parameterBinding (name := wrapOfParameterBinding)
    (sourceName := wrapOfParameterName) (type := uint32Type)

/-- The locals of `wrapOfStartState` are `[wrapOfParameterBinding]`. -/
certilean_certificate startState_locals (name := wrapOfStartState_locals) (state := wrapOfStartState)
    (binding := wrapOfParameterBinding)

/-- The source state at the entry of `wrapOf` as a root: the parameter holds `x`, the heap is
empty. -/
def wrapOfEntryState (x : UInt32) : CertiLean.Runtime.State :=
  CertiLean.Runtime.State.empty.write (uniqFVarId 4) (.scalar (.uint32 x))

/-- A local that `wrapOfEntryState x` reads is `x.4` (`uniqFVarId 4`), and its value is `.scalar (.uint32 x)`. -/
theorem wrapOfEntryState_read {x : UInt32} {fvarId : FVarId}
    {value : CertiLean.Runtime.Value}
    (read : (wrapOfEntryState x).read fvarId = some value) :
    fvarId = uniqFVarId 4 ∧ value = .scalar (.uint32 x) :=
  CertiLean.Runtime.State.read_write_unbound (fun _ => rfl) read

/-- The root entry state of `wrapOf` is typed by the emitter context. -/
theorem wrapOfRootEntryState_typed (x : UInt32) :
    SourceStateTyped wrapOfContext (wrapOfEntryState x) := by
  intro localId sourceValue read
  obtain ⟨rfl, rfl⟩ := wrapOfEntryState_read read
  exact ⟨uint32, wrapOfContext_localType, .scalar (.uint32 x)⟩

/-- `wrapOf` calls `wrap`, of arity one, and matches on no constructor. -/
def wrapOfGlobals : GlobalInfo where
  functionArity name := if name = `CertiLean.EndToEnd.WrapOf.wrap then some 1 else none
  constructorTags _ := []

/-- `wrapOfContext` covers the globals `wrapOfGlobals` (`Readiness.ContextCoversGlobals`). -/
certilean_certificate globalsCovered (name := wrapOfGlobalsCovered) (context := wrapOfContext)
    (globals := wrapOfGlobals) (information := wrapInformation)

/-- `ToClight.findLocal?` finds `wrapOfParameterBinding` under `wrapOfParameterName` in the locals of
`wrapOfStartState`. -/
certilean_certificate parameterLookup (name := wrapOfParameterLookup)
    (parameter := wrapOfParameterName) (state := wrapOfStartState)
    (binding := wrapOfParameterBinding) (locals := wrapOfStartState_locals)

/-- `ToClight.ofType` translates the Surface-C type `.uint32` to the type of `wrapOfParameterBinding` under
`LP64ClightContext.context`. -/
certilean_certificate parameterTypeTranslation (name := wrapOfParameterTypeTranslation)
    (type := .uint32) (binding := wrapOfParameterBinding)

/-- The checked binding of `wrapOf`'s parameter at `_start`. -/
def wrapOfParameterOrigin :
    LocalBindingOrigin wrapOfContext LP64ClightContext.context wrapOfStartState
      (uniqFVarId 4) where
  sourceName := wrapOfParameterName
  sourceSurfaceType := .uint32
  binding := wrapOfParameterBinding
  localEmission := by kernel_rfl
  bindingLookup := wrapOfParameterLookup
  typeTranslation := wrapOfParameterTypeTranslation
  variableKind := rfl

/-- The source parameter of `wrapOf` is read from its generated local at entry. -/
def wrapOfParameterReads
    {runtime : Concrete.Runtime.Interface}
    (x : UInt32)
    {entryLocals :
      ClightSemantics.LocalEnvironment (clightModel checked runtime)}
    {entryTemps :
      ClightSemantics.TempEnvironment (clightModel checked runtime)}
    {entryMemory : Memory.State}
    (block : Block)
    (lookup :
      entryLocals wrapOfParameterBinding.identifier = some (block, wrapOfParameterBinding.type))
    (stored :
      Memory.dereference uint32Type entryMemory block Offset.zero .full (.int x)) :
    ScopedCapturedReadBoundary checked runtime wrapOfContext
      (Scope.empty.addParams [wrapOfParameter]) wrapOfStartState entryLocals
      entryTemps (BlockAllocation.entry entryMemory.nextBlock) entryMemory
      (wrapOfEntryState x) :=
  ScopedCapturedReadBoundary.ofOrigin wrapOfParameterOrigin wrapOfEntryState_read lookup
    { representation := .uint32 x, allocated := trivial } (fun surface => by cases surface)
    (.lvalue (.local lookup) stored)

/-- The compiler readiness of `wrapOf`'s body: the call of `wrap` on the parameter, returned. -/
theorem wrapOfCodeReady :
    CodeReady wrapOfGlobals RuntimeLimits.lean64
      (Scope.empty.addParams [wrapOfParameter]) wrapOfCode :=
  .letDecl
    ⟨rfl, by
      simp [ArgsReady, Every, ArgReady, Scope.addParams, Scope.addParam,
        Scope.addVariable, Scope.empty]⟩
    (by
      simp [Scope.Fresh, Scope.addParams, Scope.addParam, Scope.addVariable,
        Scope.empty])
    (.return (Or.inl rfl))

/-- The lowering identifiers of `wrapOf`'s locals at `_start` are their source identifiers. -/
certilean_certificate startState_identifiers (name := wrapOfLoweringIdentifiers)
    (state := wrapOfStartState)

/-- The root runtime invariant of `wrapOf` at its function entry. -/
theorem wrapOfRootInvariant
    {runtime : Concrete.Runtime.Interface}
    (projectionIds : ProjectionHeaderClight.Identifiers)
    {x : UInt32}
    {initialMemory entryMemory : Memory.State}
    {entryLocals :
      ClightSemantics.LocalEnvironment (clightModel checked runtime)}
    {entryTemps :
      ClightSemantics.TempEnvironment (clightModel checked runtime)}
    (entry :
      ClightSemantics.FunctionEntry1 (clightModel checked runtime)
        (allocator checked runtime) wrapOfLowered.function [.int x]
        initialMemory entryLocals entryTemps entryMemory) :
    AllocationRootRuntimeInvariant checked runtime projectionIds
      wrapOfContext wrapOfLowered.function wrapOfStartState entryLocals entryTemps
      (BlockAllocation.entry entryMemory.nextBlock) entryMemory JoinEnv.empty
      (wrapOfEntryState x) wrapOfCode := by
  obtain ⟨block, lookup, stored⟩ :=
    FunctionEntry1.singleParameter_readback wrapOfLowered_parameters rfl
      (by simp [Scalar.CanonicalFor, uint32Type]) entry
  exact
    AllocationRootRuntimeInvariant.ofFunctionEntry [wrapOfParameter]
      (GeneratedFunctionStateRelation.ofEmptyHeap rfl rfl
        (Memory.functionEntry_localAllocationInvariant _ _ entry))
      wrapOfGlobals wrapOfGlobalsCovered wrapOfCodeReady (.cons wrapOfParameterOrigin .nil)
      (wrapOfParameterReads x block lookup stored)
      { loweringIdentifiers := wrapOfLoweringIdentifiers
        localNamesInjective :=
          localNamesInjective_forDeclaration
            (by decide +kernel)
        localBlocksInjective :=
          Laws.functionEntryLocalBlocksInjective checked runtime entry
        functionAllocation :=
          ⟨allocator checked runtime, [.int x], initialMemory, entryTemps,
            entryMemory, entry⟩ }

/-- `wrapOf`'s generated root, entered with exactly the entry memory. -/
theorem wrapOfRootEnvironment
    {runtime : Concrete.Runtime.Interface}
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (continuation :
      ClightSemantics.Continuation (clightModel checked runtime))
    {x : UInt32}
    {initialMemory entryMemory : Memory.State}
    {entryLocals :
      ClightSemantics.LocalEnvironment (clightModel checked runtime)}
    {entryTemps :
      ClightSemantics.TempEnvironment (clightModel checked runtime)}
    (entry :
      ClightSemantics.FunctionEntry1 (clightModel checked runtime)
        (allocator checked runtime) wrapOfLowered.function [.int x]
        initialMemory entryLocals entryTemps entryMemory) :
    RootEnvironment checked runtime projectionIds
      wrapOfContext wrapOfLowered continuation entryLocals entryTemps
      (BlockAllocation.entry entryMemory.nextBlock) JoinEnv.empty
      (wrapOfEntryState x) wrapOfCode (wrapOfPlacement runtime continuation)
      (fun memory => memory = entryMemory) where
  entryInvariant _ atEntry := by
    subst atEntry
    exact wrapOfRootInvariant projectionIds entry

/-- `wrapOf`'s body calls `wrap`, not `wrapOf`. -/
certilean_certificate selfCallsReady (name := wrapOfSelfCallsReady) (context := wrapOfContext)
    (code := wrapOfCode)

/-- `wrapOf`'s body creates no partial application. -/
def wrapOfPartialApplicationsReady
    (runtime : Concrete.Runtime.Interface) :
    PartialApplicationReadiness.CodeReady
      (clightModel checked runtime) wrapOfContext LP64ClightContext.context wrapOfCode :=
  .letDecl () .return

/-- `wrapOf`'s body creates no partial application in its generated function. -/
def wrapOfPartialApplicationLocalsReady :
    PartialApplicationLocalReadiness.CodeReady wrapOfContext
      LP64ClightContext.context wrapOfLowered.function wrapOfCode :=
  .letDecl () .return

/-- The exact located root of `wrapOf`'s generated body. -/
theorem wrapOfLocatedRoot
    {runtime : Concrete.Runtime.Interface}
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (continuation :
      ClightSemantics.Continuation (clightModel checked runtime))
    {x : UInt32}
    {initialMemory entryMemory : Memory.State}
    {entryLocals :
      ClightSemantics.LocalEnvironment (clightModel checked runtime)}
    {entryTemps :
      ClightSemantics.TempEnvironment (clightModel checked runtime)}
    (entry :
      ClightSemantics.FunctionEntry1 (clightModel checked runtime)
        (allocator checked runtime) wrapOfLowered.function [.int x]
        initialMemory entryLocals entryTemps entryMemory) :
    Nonempty
      (LocatedRoot checked runtime projectionIds wrapOfContext
        wrapOfLowered continuation entryLocals entryTemps
        (BlockAllocation.entry entryMemory.nextBlock) entryMemory JoinEnv.empty
        (wrapOfEntryState x) wrapOfCode (wrapOfPlacement runtime continuation)) :=
  (wrapOfRootEnvironment projectionIds continuation entry).toLocatedEntry
    (outerMemory := entryMemory) rfl
    (baseContext := resolved.context WrapOf.runtime)
    (declaration := wrapOfDeclaration)
    rfl wrapOfRequireFunction_eq (by decide +kernel) wrapOfValue_eq wrapOfDefinition_eq
    (functionSectionCertificate.functionParametersCNamesReady wrapOfDeclaration_mem)
    (functionSectionCertificate.boxedEntryParametersReady wrapOfDeclaration_mem)
    (functionSectionCertificate.codeGeneratedLabelsUnique wrapOfDeclaration_mem
      wrapOfValue_eq)
    LP64ClightContext.sourceIdentifiersInjective
    (functionSectionCertificate.codeCNamesReady wrapOfDeclaration_mem wrapOfValue_eq)
    (functionSectionCertificate.codeJoinResolutionReady wrapOfDeclaration_mem
      wrapOfValue_eq)
    (functionSectionCertificate.codeJumpTypesReady wrapOfDeclaration_mem wrapOfValue_eq)
    wrapOfSelfCallsReady
    ⟨wrapOfPartialApplicationsReady runtime⟩
    (functionSectionCertificate.codeObjectRepresentationsReady
      wrapOfDeclaration_mem wrapOfValue_eq)
    (functionSectionCertificate.codeScalarBoxingReady wrapOfDeclaration_mem
      wrapOfValue_eq)
    (functionSectionCertificate.codeReturnTypesReady wrapOfDeclaration_mem
      wrapOfValue_eq)
    (PartialApplicationLocalReadiness.Environment.empty
      ⟨wrapOfPartialApplicationLocalsReady⟩)

/-! ## The execution of `wrapOf` -/

/-- The recursive body simulation of `wrapOf`'s body (`LocatedRecursive`): the call step of
`wrapCall` followed by the `return`, for every primitive set whose calls refine
(`CallsRefine [wrapDeclaration] functions`); the result of the call of `wrap` has the type of the
`let` (`CallResultType.of_checkModule`). -/
theorem wrapOfRecursive
    {runtime : Concrete.Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (calls : CallsRefine checked runtime projectionIds [wrapDeclaration] functions
      primitives.call)
    (continuation :
      ClightSemantics.Continuation (clightModel checked runtime))
    (entryLocals :
      ClightSemantics.LocalEnvironment (clightModel checked runtime))
    (rootAllocation : BlockAllocation)
    (sourceResult : ExecResult (CertiLean.Runtime.model primitives)) :
    LocatedRecursive checked runtime primitives projectionIds wrapOfContext
      wrapOfLowered continuation continuation entryLocals rootAllocation JoinEnv.empty
      sourceResult wrapOfCode :=
  LocatedRecursiveWith.callLet (frame := none) (invariant := none) calls wrapCall
    (isTailCall_let_fap wrapCall.value_eq (by kernel_rfl))
    wrapCall_parameterTypes
    (AllocationRemainingFVarReads.callArgumentsSetups_of_variables wrapCall.argumentTypes
      (by simp [wrapCall]))
    (fun _ _ _ result _ => CallResultType.of_checkModule (by kernel_rfl) result) trivial
    (LocatedRecursiveWith.returnLocal (frame := none) (invariant := none) trivial)

/-- The exact body certificate of `wrapOf`'s generated function at its entry locals and memory,
for every source execution of its body from the root entry state. -/
theorem wrapOfBodyCertificate
    {runtime : Concrete.Runtime.Interface}
    (primitives : CertiLean.Runtime.Primitives)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (calls : CallsRefine checked runtime projectionIds [wrapDeclaration] functions
      primitives.call)
    (continuation :
      ClightSemantics.Continuation (clightModel checked runtime))
    {x : UInt32}
    {initialMemory entryMemory : Memory.State}
    {entryLocals :
      ClightSemantics.LocalEnvironment (clightModel checked runtime)}
    {entryTemps :
      ClightSemantics.TempEnvironment (clightModel checked runtime)}
    (entry :
      ClightSemantics.FunctionEntry1 (clightModel checked runtime)
        (allocator checked runtime) wrapOfLowered.function [.int x]
        initialMemory entryLocals entryTemps entryMemory)
    {sourceResult :
      ExecResult (CertiLean.Runtime.model primitives)}
    (sourceExecution :
      Exec (CertiLean.Runtime.model primitives) JoinEnv.empty
        (wrapOfEntryState x) wrapOfCode sourceResult) :
    Nonempty
      (BodyCertificate
        (ResultRelation checked runtime primitives projectionIds
          continuation.callContinuation entryLocals (BlockAllocation.entry entryMemory.nextBlock))
        wrapOfContext LP64ClightContext.context
        (Clight1FunctionEntry checked runtime)
        wrapOfLowered continuation entryLocals entryTemps entryMemory JoinEnv.empty
        (wrapOfEntryState x) wrapOfCode sourceResult (wrapOfPlacement runtime continuation)) := by
  obtain ⟨root⟩ := wrapOfLocatedRoot projectionIds continuation entry
  exact
    root.body_of_located wrapOfEmitJoinPoints_eq fun located =>
      wrapOfRecursive calls continuation entryLocals _ sourceResult located
        (wrapOfRootEntryState_typed x) (BlockAllocation.Extends.refl _) sourceExecution

/--
**The generated C function of `wrapOf` refines its impure LCNF body, through the internal call
of `wrap`'s generated C function.**

For every runtime interface, every primitive set whose calls refine (`CallsRefine
[wrapDeclaration] functions primitives.call`: every source call of `wrap` or `wrapOf` on arguments
of the callee's parameter types keeps the caller's local reads and has a `ClightCallRun` of the
Clight function of the callee, whose result has the callee's result type), every `x : UInt32`,
memory and continuation, and every source execution of the body `let _x.5 := wrap x.4; return
_x.5` from the root entry state binding the parameter to `x`, the call of `wrapOf`'s function on
the 32-bit integer `x` in the concrete Clight model `clightModel checked runtime` takes Clight1
steps to a state related to the same source result by `ResultRelation`.
-/
theorem wrapOfExecution
    (runtime : Concrete.Runtime.Interface)
    (primitives : CertiLean.Runtime.Primitives)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (calls : CallsRefine checked runtime projectionIds [wrapDeclaration] functions
      primitives.call)
    (x : UInt32)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation (clightModel checked runtime))
    {sourceResult : ExecResult (CertiLean.Runtime.model primitives)}
    (sourceExecution :
      Exec (CertiLean.Runtime.model primitives) JoinEnv.empty
        (wrapOfEntryState x) wrapOfCode sourceResult) :
    ∃ entryLocals rootAllocation traces targetState,
      ClightSemantics.Steps (clightModel checked runtime)
          (Clight1FunctionEntry checked runtime)
          (.calling (.internal wrapOfLowered.function) [.int x]
            continuation initialMemory)
          traces targetState ∧
        ResultRelation checked runtime primitives
          projectionIds continuation.callContinuation
          entryLocals rootAllocation sourceResult targetState :=
  BodyCertificate.exists_steps
    (Laws.functionEntry_nonempty checked runtime wrapOfLowered.function
        [.int x] initialMemory
        (by
          rw [wrapOfLowered_parameters, wrapOfLowered_variables]
          simp [sourceIdentifier_eq_iff])
        (by
          rw [wrapOfLowered_parameters]
          intro parameter member
          simp only [List.mem_singleton] at member
          subst member
          exact .int _ _ _)
        (by rw [wrapOfLowered_parameters]; rfl))
    (fun entry =>
      ⟨_, wrapOfBodyCertificate primitives projectionIds calls continuation entry
          sourceExecution⟩)
    rfl

/-- **`wrapOf` refines its body with `wrap` running its own generated C function.**
`wrapOfExecution` for `closedPrimitives`, under the scalar-boxing and constructor runtime layers
that the body of `wrap` uses. -/
theorem wrapOfExecution_closed
    (runtime : Concrete.Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (boxing : ScalarBoxingRuntimeLayer.Includes runtime)
    (constructor : ConstructorRuntimeLayer.Includes runtime checked projectionIds)
    (x : UInt32)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation (clightModel checked runtime))
    {sourceResult : ExecResult (CertiLean.Runtime.model closedPrimitives)}
    (sourceExecution :
      Exec (CertiLean.Runtime.model closedPrimitives) JoinEnv.empty
        (wrapOfEntryState x) wrapOfCode sourceResult) :
    ∃ entryLocals rootAllocation traces targetState,
      ClightSemantics.Steps (clightModel checked runtime)
          (Clight1FunctionEntry checked runtime)
          (.calling (.internal wrapOfLowered.function) [.int x]
            continuation initialMemory)
          traces targetState ∧
        ResultRelation checked runtime closedPrimitives
          projectionIds continuation.callContinuation
          entryLocals rootAllocation sourceResult targetState :=
  wrapOfExecution runtime closedPrimitives projectionIds
    (closedPrimitives_callsRefine boxing constructor)
    x initialMemory continuation
    sourceExecution

/-! ## The return of `wrapOf` -/

/-- The closed call relation of `closedPrimitives`. -/
abbrev closedCalls : Source.CallRel (CertiLean.Runtime.model
    (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [wrapDeclaration]))) :=
  Source.closedCall
    (rt := CertiLean.Runtime.model
      (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [wrapDeclaration])))
    [wrapDeclaration] Source.Model.prims.call Source.Model.enter Source.Model.leave

/-- The call of `wrap` on the word `x` from the caller state `state` is a closed call of
`closedPrimitives`: `wrap`'s body runs in the frame `Source.Model.enter state` and returns the
object of `wrapOutcome`. -/
theorem wrap_closedCall (state : CertiLean.Runtime.State) (x : UInt32) :
    closedPrimitives.call `CertiLean.EndToEnd.WrapOf.wrap [.scalar (.uint32 x)] state
      (Source.Model.leave state (wrapOutcome (Source.Model.enter state) x).2)
      (wrapOutcome (Source.Model.enter state) x).1 := by
  have body := wrapBody_run (R := closedCalls) (Source.Model.enter state) x
  have closed :
      closedCalls wrapDeclaration.name [.scalar (.uint32 x)] state
        (Source.Model.leave state (wrapOutcome (Source.Model.enter state) x).2)
        (wrapOutcome (Source.Model.enter state) x).1 :=
    Source.closedCall_body (d := wrapDeclaration) (List.mem_singleton_self _) wrapValue_eq
      (by rw [wrapParams_eq]; rfl)
      (exec_withPartialApply
        (rt := Source.withCall (CertiLean.Runtime.model Source.Model.prims) closedCalls)
        (partialApply := CertiLean.Runtime.closurePartialApply
          (GlobalInfo.ofDecls [wrapDeclaration]))
        (fun _ _ _ _ _ primitive => False.elim primitive) body)
  rw [wrapDeclaration_name] at closed
  exact closed

/-! ## The returned object -/

section ReturnedObject

open CertiLean.EmitC.RuntimeRefinement

/-- The source state after `wrapOf`'s body under `closedPrimitives` on `x`: back in `wrapOf`'s
frame with the heap of `wrap`'s body, and `_x.5` bound to the object `wrap` returns. -/
def wrapOfFinalState (x : UInt32) : CertiLean.Runtime.State :=
  (Source.Model.leave (wrapOfEntryState x)
      (wrapOutcome (Source.Model.enter (wrapOfEntryState x)) x).2).write (uniqFVarId 5)
    (wrapOutcome (Source.Model.enter (wrapOfEntryState x)) x).1

/-- The source heap after `wrapOf`'s body holds the `Option.some` object at `0`. -/
theorem wrapOfFinalState_heap (x : UInt32) :
    (wrapOfFinalState x).heap 0 =
      some
        (CertiLean.Runtime.HeapObject.initialConstructor someInfo [.tagged x.toNat]) := by
  simp [wrapOfFinalState, wrapOutcome, wrapOfEntryState, Source.Model.leave, Source.Model.enter,
    CertiLean.Runtime.State.write, CertiLean.Runtime.State.allocateConstructor,
    CertiLean.Runtime.State.allocate, CertiLean.Runtime.Heap.insert,
    CertiLean.Runtime.State.empty]

/-- The run of `wrapOf`'s body on `x` under `closedPrimitives`, to `wrapOfFinalState x`. -/
theorem wrapOfClosedSourceRun (x : UInt32) :
    Exec (CertiLean.Runtime.model closedPrimitives) JoinEnv.empty (wrapOfEntryState x)
      wrapOfCode (.returned (.heap 0) (wrapOfFinalState x)) := by
  have read :
      (CertiLean.Runtime.model closedPrimitives).read (wrapOfEntryState x) (uniqFVarId 4) =
        some (.scalar (.uint32 x)) := by
    simp [wrapOfEntryState, CertiLean.Runtime.model, CertiLean.Runtime.State.write,
      CertiLean.Runtime.State.read]
  exact
    .letStep (.fullApply (.cons (.fvar read) .nil) (wrap_closedCall _ x))
      (.return
        (by
          simp [CertiLean.Runtime.model, CertiLean.Runtime.State.write,
            CertiLean.Runtime.State.read]
          rfl))

/--
**The call of `wrapOf`'s generated C function returns `some x`.** For every runtime interface
with the scalar-boxing and constructor runtime layers, word `x`, memory and continuation, the call
of `wrapOf`'s function on the 32-bit integer `x` in the concrete Clight model, which runs the
internal call of `wrap`'s function, returns to `continuation.callContinuation` a pointer to the
start of a valid block whose `int` at byte 0 (`m_rc`) reads `1`, whose 32-bit word at byte 4
reads `0x01010010` (`optionSome_header`), whose packed header tag reads `1`, the constructor
index of `Option.some`, and whose object field `0` holds `lean_box(x)`.
-/
theorem wrapOfReturns_some
    (runtime : Concrete.Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (boxing : ScalarBoxingRuntimeLayer.Includes runtime)
    (constructor : ConstructorRuntimeLayer.Includes runtime checked projectionIds)
    (x : UInt32)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation (clightModel checked runtime)) :
    ∃ traces finalMemory block,
      ClightSemantics.Steps (clightModel checked runtime)
        (Clight1FunctionEntry checked runtime)
        (.calling (.internal wrapOfLowered.function) [.int x] continuation initialMemory)
        traces
        (.returning (.pointer block Offset.zero) continuation.callContinuation finalMemory) ∧
      finalMemory.validBlock block ∧
      finalMemory.load .int32 block 0 = some (.int 1) ∧
      finalMemory.load .int32 block 4 = some (.int 0x01010010) ∧
      Memory.dereference ProjectionHeaderClight.signedIntType finalMemory
        block Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8)
        (.int 1) ∧
      Memory.dereference projectionIds.objectPointerType
        finalMemory block (Layout.constructorObjectFieldOffset 0) .full
        (.long (taggedWord x.toNat)) := by
  obtain ⟨entryLocals, rootAllocation, traces, targetState, steps, related⟩ :=
    wrapOfExecution_closed runtime projectionIds boxing constructor x initialMemory continuation
      (wrapOfClosedSourceRun x)
  cases targetState with
  | returning value finalContinuation finalMemory =>
      obtain ⟨rfl, finalAllocation, _, stateRelated, valueRelated⟩ := related
      obtain ⟨_, rfl⟩ := EmbeddedValueRelation.heap_iff.mp valueRelated
      obtain ⟨valid, rcRead, headerRead, tagRead, fieldRead⟩ :=
        stateRelated.constructors.singleThreadedReads (wrapOfFinalState_heap x) rfl rfl
      exact
        ⟨traces, finalMemory, _, steps, valid, rcRead,
          (by rw [← optionSome_header]; exact headerRead), tagRead, fieldRead 0 _ rfl⟩
  | _ => cases related

/-- `wrapOfReturns_some` for the fixed runtime `dispatcher checked`. -/
theorem wrapOfReturns_some_dispatcher
    (x : UInt32)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation (clightModel checked (dispatcher checked))) :
    ∃ traces finalMemory block,
      ClightSemantics.Steps (clightModel checked (dispatcher checked))
        (Clight1FunctionEntry checked (dispatcher checked))
        (.calling (.internal wrapOfLowered.function) [.int x] continuation initialMemory)
        traces
        (.returning (.pointer block Offset.zero) continuation.callContinuation finalMemory) ∧
      finalMemory.validBlock block ∧
      finalMemory.load .int32 block 0 = some (.int 1) ∧
      finalMemory.load .int32 block 4 = some (.int 0x01010010) ∧
      Memory.dereference ProjectionHeaderClight.signedIntType finalMemory
        block Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8)
        (.int 1) ∧
      Memory.dereference dispatcherIds.objectPointerType
        finalMemory block (Layout.constructorObjectFieldOffset 0) .full
        (.long (taggedWord x.toNat)) :=
  wrapOfReturns_some (dispatcher checked) dispatcherIds
    (dataRuntimeIncludes_dispatcher checked).scalarBoxing
    (dataRuntimeIncludes_dispatcher checked).constructor x initialMemory continuation

end ReturnedObject

end

end CertiLean.EndToEnd.WrapOf
