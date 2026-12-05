/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.Dispatcher
import LeanCodegen.EndToEnd.ToneOf.Call
import LeanCodegen.EndToEnd.ToneOf.Callee
import LeanCodegen.EndToEnd.SingleParameterRoot
import LeanCodegen.Source.Clight

/-!
# The generated C function of `toneOf` runs the call of `tone`

The body of `toneOf` is `let _x.6 := tone c; return _x.6`, and its generated C function calls the
generated C function of `tone`. This module builds the exact located root of
that body at the entry of `toneOf`'s Clight function, the recursive body simulation of the body from
`LocatedRecursiveWith.callLet` for the `CallLet` `toneCall` and
`LocatedRecursiveWith.returnLocal`, and from them `execution`: for every primitive set whose calls
of the module's declarations refine (`CallsRefine [internalToneDeclaration] functions`, whose call
runs also return values of `tone`'s result type `UInt32`), the call of `toneOf`'s Clight function on
`v` takes Clight1 steps, through the internal call of `tone`'s Clight function, to a state related
to the source result.

`execution_closed` discharges that premise for `closedPrimitives`, whose calls are the closed
calls of the module `[internalToneDeclaration]` (`Runtime.Primitives.closeCalls`): their
`ClightCallRun`s come from the call knot `callsRefine_closeCalls` and the module theorem
`bodiesRefine_of_moduleCallees` with `toneModuleCallee`, which runs `tone`'s generated function
through the framed located recursive simulation of its body (`EndToEnd.ToneOf.Callee`).
`returns` reads off the result: on a constructor index `v < 3`, the call of `toneOf`'s function
returns `toneWord v`. `recursive` holds at every root frame: at
`⟨reserved, rootMemory, returnType⟩` it is the body simulation with the frame of the set
`reserved` of blocks (`FramedLocatedRecursive`).

Kept while `lake exe certify` does not certify `toneOf`: its callee `tone` is at
claim level (3), but the call route does not take a statement of `tone`'s Clight
body, so the residual `toneOf.codegen.residual` stays open. This module is the sole
evidence for a call of a function whose body is a `cases` on a constructor index.
-/

namespace LeanCodegen.EndToEnd.ToneOf

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation

/-! ## The body of `toneOf` -/

/-- The impure LCNF body of `toneOf`: the call of `tone`, returned. -/
abbrev code : Code .impure :=
  .let internalCallLet (.return internalCallLet.fvarId)

theorem value_eq : internalToneOfDeclaration.value = .code code := rfl

theorem declaration_mem :
    internalToneOfDeclaration ∈ resolved.internalized.declarations.toList := by
  simp [resolved]

/-- The source state at entry: the parameter holds `v`, the heap is empty. -/
def entryState (v : UInt8) : LeanCodegen.Runtime.State :=
  LeanCodegen.Runtime.State.empty.write internalToneOfParameter.fvarId
    (.scalar (.uint8 v))

/-- The C name of the parameter of `toneOf`. -/
def parameterName : String := "v_c_5_"

/-- The C name of the local bound to the result of the call. -/
def resultName : String := "v___x_6_"

/-- The checked lowering binding of the parameter. -/
def parameterBinding : ToClight.LocalBinding where
  sourceName := parameterName
  identifier := LP64ClightContext.sourceIdentifier parameterName
  type := uint8Type
  kind := .variable

/-! ## The emitted placement -/

/-- The lowering of the parameter list from an empty string table. -/
def parameterLowering :
    List (Clight.Ident × Clight.CType) × ToClight.State :=
  okValue
    ((toneOfDefinition.parameters.mapM (ToClight.addParameter clightContext)).run
      { stringTable := {} })
    (by decide +kernel)

/-- The lowering state at `_start`: the parameter is the only local. -/
abbrev startState : ToClight.State := parameterLowering.2

codegen_certificate startState_locals

/-- The Surface-C body the emitter produces for `toneOf`. -/
def body : Surface.Statement :=
  okValue (Direct.emitCode toneOfContext code) (by decide +kernel)

/-- The checked Clight lowering of the body at `_start`. -/
def bodyLowering : List Clight.Statement × ToClight.State :=
  okValue ((ToClight.lowerStatements clightContext [body]).run startState)
    (by decide +kernel)

/--
The emitted placement of `toneOf`'s body inside its lowered C function: nothing precedes
`_start`, as the parameter is an ordinary C parameter.
-/
def placement
    (runtime : Concrete.Runtime.Interface)
    (continuation :
      ClightSemantics.Continuation (clightModel checked runtime)) :
    EmittedFunctionStartPlacement toneOfContext code clightContext toneOfLowered
      continuation where
  definition := toneOfDefinition
  stringTable := {}
  parameters := parameterLowering.1
  parameterState := startState
  bodyInitialLoweringState := startState
  bodyFinalLoweringState := bodyLowering.2
  surfaceOuterBefore := []
  body := body
  entryName := "_start"
  entryLabel := LP64ClightContext.sourceIdentifier "_start"
  clightOuterBefore := []
  bodyStatements := bodyLowering.1
  bodyEmission := eq_okValue _ _
  definitionBody := by kernel_rfl
  parametersLowering := eq_okValue _ _
  entryIdentifier := rfl
  outerBeforeLowering := by
    rw [ToClight.lowerStatements]
    rfl
  bodyLowering := eq_okValue _ _
  functionLowering := toneOfLowered_eq
  outerLabelsAbsent := by
    intro statement member
    simp at member

/-! ## Facts about the lowered function and the emitter context -/

theorem lowered_parameters :
    toneOfLowered.function.parameters =
      [(LP64ClightContext.sourceIdentifier parameterName, uint8Type)] := by
  kernel_rfl

codegen_certificate lowered_variables (lowered := toneOfLowered)
  (variables := [(LP64ClightContext.sourceIdentifier resultName, uint32Type)])

theorem emitJoinPoints_eq :
    Direct.emitJoinPoints toneOfContext code = .ok [] := by
  kernel_rfl

theorem toneOfContext_localType :
    toneOfContext.localType internalToneOfParameter.fvarId = some uint8 := by
  kernel_rfl

theorem toneOfContext_local :
    toneOfContext.local internalToneOfParameter.fvarId =
      .ok (.local parameterName .uint8) :=
  context_local_toneOfParameter

/-! ## The source entry state -/

theorem entryState_read {v : UInt8} {fvarId : FVarId}
    {value : LeanCodegen.Runtime.Value}
    (read : (entryState v).read fvarId = some value) :
    fvarId = internalToneOfParameter.fvarId ∧ value = .scalar (.uint8 v) := by
  simp only [entryState, LeanCodegen.Runtime.State.write,
    LeanCodegen.Runtime.State.read, LeanCodegen.Runtime.State.empty] at read
  split at read
  · next sameName =>
      refine ⟨?_, (Option.some.inj read).symm⟩
      cases fvarId
      exact congrArg FVarId.mk sameName
  · cases read

/-- The entry state is typed by the compiler context. -/
theorem entryState_typed (v : UInt8) :
    SourceStateTyped toneOfContext (entryState v) := by
  intro localId sourceValue read
  obtain ⟨rfl, rfl⟩ := entryState_read read
  exact ⟨uint8, toneOfContext_localType, .scalar (.uint8 v)⟩

/-! ## The root invariant at the function entry -/

/-- `toneOf` calls `tone`, of arity one, and matches on no constructor. -/
def globals : GlobalInfo where
  functionArity name := if name = ``tone then some 1 else none
  constructorTags _ := []

theorem globalsCovered : Readiness.ContextCoversGlobals toneOfContext globals :=
  .ofSingleFunction (fun _ => rfl) toneInformation (by kernel_rfl) rfl rfl
    ⟨⟨.uint32, rfl⟩, ⟨.uint8, rfl⟩, trivial⟩

codegen_certificate parameterLookup

codegen_certificate parameterTypeTranslation (type := .uint8)

/-- The checked binding of the parameter at `_start`. -/
def parameterOrigin :
    LocalBindingOrigin toneOfContext LP64ClightContext.context
      startState internalToneOfParameter.fvarId where
  sourceName := parameterName
  sourceSurfaceType := .uint8
  binding := parameterBinding
  localEmission := toneOfContext_local
  bindingLookup := parameterLookup
  typeTranslation := parameterTypeTranslation
  variableKind := rfl

/-- The source parameter is read from its generated local at entry. -/
def parameterReads
    {runtime : Concrete.Runtime.Interface}
    (v : UInt8)
    {entryLocals :
      ClightSemantics.LocalEnvironment (clightModel checked runtime)}
    {entryTemps :
      ClightSemantics.TempEnvironment (clightModel checked runtime)}
    {entryMemory : Memory.State}
    (block : Block)
    (lookup :
      entryLocals parameterBinding.identifier =
        some (block, parameterBinding.type))
    (stored :
      Memory.dereference uint8Type entryMemory block Offset.zero .full
        (.int v.toUInt32)) :
    ScopedCapturedReadBoundary checked runtime toneOfContext
      (Scope.empty.addParams [internalToneOfParameter]) startState entryLocals
      entryTemps (BlockAllocation.entry entryMemory.nextBlock) entryMemory
      (entryState v) where
  capture {fvarId} {sourceValue} _ sourceRead := by
    obtain ⟨rfl, rfl⟩ := entryState_read sourceRead
    exact {
      sourceName := parameterName
      sourceSurfaceType := .uint8
      sourceBinding := parameterBinding
      readBlock := block
      targetValue := .int v.toUInt32
      argumentEmission := toneOfContext_local
      sourceBindingLookup := parameterLookup
      sourceTypeTranslation := parameterTypeTranslation
      sourceKind := rfl
      sourceLocalLookup := lookup
      valueRelated := {
        representation := .uint8 v
        allocated := trivial }
      targetObjectCasted := fun surface => by cases surface
      evaluation := .lvalue (.local lookup) stored }

/-- The compiler readiness of the body: the call of `tone` on the parameter, returned. -/
theorem codeReady :
    CodeReady globals RuntimeLimits.lean64
      (Scope.empty.addParams [internalToneOfParameter]) code :=
  .letDecl
    ⟨rfl, by
      simp [ArgsReady, Every, ArgReady, Scope.addParams, Scope.addParam,
        Scope.addVariable, Scope.empty, internalToneOfParameter]⟩
    (by
      simp [Scope.Fresh, Scope.addParams, Scope.addParam, Scope.addVariable,
        Scope.empty, internalCallLet, internalToneOfParameter])
    (.return (Or.inl rfl))

/-- The body calls `tone`, not `toneOf`. -/
theorem selfCallsReady :
    Readiness.CodeSelfCallsReady toneOfContext.currentFunction
      toneOfContext.currentParameters.toList code :=
  .letDecl (fun same => absurd same (by decide)) .return

/-- The body creates no partial application. -/
def partialApplicationsReady
    (runtime : Concrete.Runtime.Interface) :
    PartialApplicationReadiness.CodeReady
      (clightModel checked runtime) toneOfContext LP64ClightContext.context
      code :=
  .letDecl () .return

/-- The body creates no partial application in the generated function. -/
def partialApplicationLocalsReady :
    PartialApplicationLocalReadiness.CodeReady toneOfContext
      LP64ClightContext.context toneOfLowered.function code :=
  .letDecl () .return

/-- The root runtime invariant of `toneOf` at its function entry. -/
theorem rootInvariant :
    SingleParameterRootInvariant checked toneOfContext toneOfLowered.function startState
      (fun v : UInt8 => .int v.toUInt32) entryState code := fun _ (v : UInt8) _ _ _ _ entry =>
  AllocationRootRuntimeInvariant.ofSingleParameterEntry lowered_parameters rfl
    (by simp [Scalar.CanonicalFor, Word32.cast, Word32.ofBits, FixedWidth.zeroExtend, uint8Type])
    rfl rfl globals globalsCovered codeReady (.cons parameterOrigin .nil) (parameterReads v)
    (sourceIdentifiersAgree_of_check (by decide +kernel))
    (localNamesInjective_of_nodup (locals := resolved.internalized.locals) (fun _ => rfl)
      (by decide +kernel))
    entry

/-- `toneOf`'s generated root, entered with exactly the entry memory. -/
theorem rootEnvironment
    {runtime : Concrete.Runtime.Interface}
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (continuation :
      ClightSemantics.Continuation (clightModel checked runtime))
    {v : UInt8}
    {initialMemory entryMemory : Memory.State}
    {entryLocals :
      ClightSemantics.LocalEnvironment (clightModel checked runtime)}
    {entryTemps :
      ClightSemantics.TempEnvironment (clightModel checked runtime)}
    (entry :
      ClightSemantics.FunctionEntry1 (clightModel checked runtime)
        (allocator checked runtime) toneOfLowered.function [.int v.toUInt32]
        initialMemory entryLocals entryTemps entryMemory) :
    RootEnvironment checked runtime projectionIds
      toneOfContext toneOfLowered continuation entryLocals entryTemps
      (BlockAllocation.entry entryMemory.nextBlock) JoinEnv.empty (entryState v)
      code (placement runtime continuation)
      (fun memory => memory = entryMemory) where
  entryInvariant _ atEntry := by
    subst atEntry
    exact rootInvariant projectionIds entry

codegen_certificate requireFunction_eq (declaration := internalToneOfDeclaration)
    (information := toneOfInformation)

/-- The exact located root of `toneOf`'s generated body. -/
theorem locatedRoot
    {runtime : Concrete.Runtime.Interface}
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (continuation :
      ClightSemantics.Continuation (clightModel checked runtime))
    {v : UInt8}
    {initialMemory entryMemory : Memory.State}
    {entryLocals :
      ClightSemantics.LocalEnvironment (clightModel checked runtime)}
    {entryTemps :
      ClightSemantics.TempEnvironment (clightModel checked runtime)}
    (entry :
      ClightSemantics.FunctionEntry1 (clightModel checked runtime)
        (allocator checked runtime) toneOfLowered.function [.int v.toUInt32]
        initialMemory entryLocals entryTemps entryMemory) :
    Nonempty
      (LocatedRoot checked runtime projectionIds toneOfContext
        toneOfLowered continuation entryLocals entryTemps
        (BlockAllocation.entry entryMemory.nextBlock) entryMemory JoinEnv.empty
        (entryState v) code (placement runtime continuation)) :=
  (rootEnvironment projectionIds continuation entry).toLocatedEntry
    (outerMemory := entryMemory) rfl
    (baseContext := resolved.context ToneOf.runtime)
    (declaration := internalToneOfDeclaration)
    rfl requireFunction_eq (by decide) value_eq toneOfDefinition_eq
    (functionSectionCertificate.functionParametersCNamesReady
      declaration_mem)
    (functionSectionCertificate.boxedEntryParametersReady declaration_mem)
    (functionSectionCertificate.codeGeneratedLabelsUnique declaration_mem
      value_eq)
    LP64ClightContext.sourceIdentifiersInjective
    (functionSectionCertificate.codeCNamesReady declaration_mem value_eq)
    (functionSectionCertificate.codeJoinResolutionReady declaration_mem
      value_eq)
    (functionSectionCertificate.codeJumpTypesReady declaration_mem value_eq)
    selfCallsReady
    ⟨partialApplicationsReady runtime⟩
    (functionSectionCertificate.codeObjectRepresentationsReady
      declaration_mem value_eq)
    (functionSectionCertificate.codeScalarBoxingReady declaration_mem
      value_eq)
    (functionSectionCertificate.codeReturnTypesReady declaration_mem
      value_eq)
    (PartialApplicationLocalReadiness.Environment.empty
      ⟨partialApplicationLocalsReady⟩)

/-! ## The closed theorem -/

/--
The recursive body simulation of `toneOf`'s body at every root frame `frame`: the call step of
`toneCall` followed by the `return`, for every primitive set whose calls refine
(`CallsRefine [internalToneDeclaration] functions`); the result of the call of `tone` has the type
of the `let` (`CallResultType.of_checkModule`, the Boolean check computed by the kernel). At the
root frame `⟨reserved, rootMemory, returnType⟩`, `ready` is the readiness of the returned local
at `returnType`.
-/
theorem recursive
    {runtime : Concrete.Runtime.Interface}
    {primitives : LeanCodegen.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {frame : Option RootFrame}
    (calls : CallsRefine checked runtime projectionIds [internalToneDeclaration] functions
      primitives.call)
    (continuation :
      ClightSemantics.Continuation (clightModel checked runtime))
    (entryLocals :
      ClightSemantics.LocalEnvironment (clightModel checked runtime))
    (rootAllocation : BlockAllocation)
    (sourceResult : ExecResult (LeanCodegen.Runtime.model primitives))
    (ready : RootFrame.ReturnReady frame toneOfContext internalCallLet.fvarId) :
    LocatedRecursiveWith frame none checked runtime primitives projectionIds toneOfContext
      toneOfLowered continuation continuation entryLocals rootAllocation JoinEnv.empty
      sourceResult
      (RootFrame.resultRelation frame
        (ResultRelation checked runtime primitives projectionIds continuation.callContinuation
          entryLocals rootAllocation))
      code :=
  LocatedRecursiveWith.callLet calls toneCall
    (isTailCall_let_fap toneCall.value_eq (by kernel_rfl)) toneCall_parameterTypes
    (AllocationRemainingFVarReads.callArgumentsSetups_of_variables toneCall.argumentTypes
      (by simp [toneCall]))
    (fun _ _ _ result _ => CallResultType.of_checkModule (by kernel_rfl) result) trivial
    (LocatedRecursiveWith.returnLocal ready)

/--
The exact body certificate of `toneOf`'s generated function at its entry locals and memory,
for every source execution of its body from the entry state.
-/
theorem bodyCertificate
    {runtime : Concrete.Runtime.Interface}
    (primitives : LeanCodegen.Runtime.Primitives)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (calls : CallsRefine checked runtime projectionIds [internalToneDeclaration] functions
      primitives.call)
    (continuation :
      ClightSemantics.Continuation (clightModel checked runtime))
    {v : UInt8}
    {initialMemory entryMemory : Memory.State}
    {entryLocals :
      ClightSemantics.LocalEnvironment (clightModel checked runtime)}
    {entryTemps :
      ClightSemantics.TempEnvironment (clightModel checked runtime)}
    (entry :
      ClightSemantics.FunctionEntry1 (clightModel checked runtime)
        (allocator checked runtime) toneOfLowered.function [.int v.toUInt32]
        initialMemory entryLocals entryTemps entryMemory)
    {sourceResult :
      ExecResult (LeanCodegen.Runtime.model primitives)}
    (sourceExecution :
      Exec (LeanCodegen.Runtime.model primitives) JoinEnv.empty
        (entryState v) code sourceResult) :
    Nonempty
      (BodyCertificate
        (ResultRelation checked runtime primitives projectionIds
          continuation.callContinuation entryLocals (BlockAllocation.entry entryMemory.nextBlock))
        toneOfContext LP64ClightContext.context
        (Clight1FunctionEntry checked runtime)
        toneOfLowered continuation entryLocals entryTemps entryMemory JoinEnv.empty
        (entryState v) code sourceResult (placement runtime continuation)) := by
  obtain ⟨root⟩ := locatedRoot projectionIds continuation entry
  exact
    root.body_of_located emitJoinPoints_eq fun located =>
      recursive (frame := none) calls continuation entryLocals _ sourceResult trivial located
        (entryState_typed v) (BlockAllocation.Extends.refl _) sourceExecution

/--
**The generated C function of `toneOf` refines its impure LCNF body, through the internal call
of `tone`'s generated C function.**

`toneOfLowered.function` is the Clight function that the complete program `checked`, assembled
from the C file Lean emits for `tone` and `toneOf`, defines at `toneOfIdentifier`; its body
calls `tone`'s Clight function `toneLowered.function`, which `checked` defines at
`toneIdentifier`. For every runtime interface, every primitive set whose calls refine
(`CallsRefine [internalToneDeclaration] functions primitives.call`: every source call of `tone`
or `toneOf` on arguments of the callee's parameter types keeps the caller's local reads and has
a `ClightCallRun` of the Clight function of the callee, whose result has the callee's result
type), every `v : UInt8`, memory and continuation, and
every source execution of the body `let _x.6 := tone c; return _x.6` from the entry state
binding the parameter to `v`, the call of `toneOf`'s function on the 32-bit integer of `v` in
the concrete Clight model `clightModel checked runtime` takes Clight1 steps, which run the
internal call of `tone`'s function, to a state related to the same source result by
`ResultRelation`.
-/
theorem execution
    (runtime : Concrete.Runtime.Interface)
    (primitives : LeanCodegen.Runtime.Primitives)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (calls : CallsRefine checked runtime projectionIds [internalToneDeclaration] functions
      primitives.call)
    (v : UInt8)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation (clightModel checked runtime))
    {sourceResult : ExecResult (LeanCodegen.Runtime.model primitives)}
    (sourceExecution :
      Exec (LeanCodegen.Runtime.model primitives) JoinEnv.empty
        (entryState v) code sourceResult) :
    ∃ entryLocals rootAllocation traces targetState,
      ClightSemantics.Steps (clightModel checked runtime)
          (Clight1FunctionEntry checked runtime)
          (.calling (.internal toneOfLowered.function) [.int v.toUInt32]
            continuation initialMemory)
          traces targetState ∧
        ResultRelation checked runtime primitives
          projectionIds continuation.callContinuation
          entryLocals rootAllocation sourceResult targetState :=
  BodyCertificate.exists_steps_of_singleParameter lowered_parameters (.int _ _ _)
    (by
      rw [lowered_parameters, lowered_variables]
      simp [sourceIdentifier_eq_iff, parameterName, resultName])
    (fun entry =>
      ⟨_, bodyCertificate primitives projectionIds calls continuation entry sourceExecution⟩)
    rfl

/-! ## With `tone` running its own body -/

/-- The primitives of the top half (`Source.Model.prims`: the concrete literal relation, no
primitive calls) with the calls answered by the closed call relation of the module
`[internalToneDeclaration]`. -/
def closedPrimitives : LeanCodegen.Runtime.Primitives :=
  Source.Model.prims.closeCalls [internalToneDeclaration]

/-- The calls of `closedPrimitives` refine: each runs the generated function of `tone`. -/
theorem closedPrimitives_callsRefine
    (runtime : Concrete.Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) :
    CallsRefine checked runtime projectionIds [internalToneDeclaration] functions
      closedPrimitives.call :=
  callsRefine_closeCalls
    (CallsRefine.of_eq_none fun _ _ _ _ _ primitive =>
      Source.Model.Prim.eq_none (by decide +kernel) primitive)
    (bodiesRefine_of_moduleCallees fun d member => by
      rw [List.mem_singleton] at member
      subst member
      exact toneModuleCallee runtime (fun _ _ _ _ literal => literal) projectionIds
        (by simp [functions]))

/--
**The generated C function of `toneOf` refines its impure LCNF body, with `tone` running its own
generated C function.**

`execution` for the primitives `closedPrimitives`, whose calls of `tone` are the closed calls of
`tone`'s internalized body: for every runtime interface, `v : UInt8`, memory
and continuation, and every source execution of the body `let _x.6 := tone c; return _x.6` of
`toneOf` from the entry state binding the parameter to `v`, the call of `toneOf`'s function on
the 32-bit integer of `v` in the concrete Clight model `clightModel checked runtime` takes
Clight1 steps, which run the internal call of `tone`'s function `toneLowered.function`, to a
state related to the same source result by `ResultRelation`.
-/
theorem execution_closed
    (runtime : Concrete.Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (v : UInt8)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation (clightModel checked runtime))
    {sourceResult : ExecResult (LeanCodegen.Runtime.model closedPrimitives)}
    (sourceExecution :
      Exec (LeanCodegen.Runtime.model closedPrimitives) JoinEnv.empty
        (entryState v) code sourceResult) :
    ∃ entryLocals rootAllocation traces targetState,
      ClightSemantics.Steps (clightModel checked runtime)
          (Clight1FunctionEntry checked runtime)
          (.calling (.internal toneOfLowered.function) [.int v.toUInt32]
            continuation initialMemory)
          traces targetState ∧
        ResultRelation checked runtime closedPrimitives
          projectionIds continuation.callContinuation
          entryLocals rootAllocation sourceResult targetState :=
  execution runtime closedPrimitives projectionIds
    (closedPrimitives_callsRefine runtime projectionIds)
    v initialMemory continuation
    sourceExecution

/-- The run of `toneOf`'s body on a constructor index `v < 3` under `closedPrimitives`: the call
of `tone` is the closed call of `tone`'s body, and the body returns the `UInt32` scalar
`toneWord v`. -/
theorem closedSourceExecution {v : UInt8} (index : v.toNat < 3) :
    ∃ finalState,
      Exec (LeanCodegen.Runtime.model closedPrimitives) JoinEnv.empty (entryState v) code
        (.returned (.scalar (.uint32 (toneWord v))) finalState) := by
  obtain ⟨bodyState, body⟩ := toneBody_run
    (R := Source.closedCall
      (rt := LeanCodegen.Runtime.model
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [internalToneDeclaration])))
      [internalToneDeclaration] Source.Model.prims.call Source.Model.enter Source.Model.leave)
    (Source.Model.enter (entryState v)) index
  have closed :
      Source.closedCall
        (rt := LeanCodegen.Runtime.model
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [internalToneDeclaration])))
        [internalToneDeclaration] Source.Model.prims.call Source.Model.enter Source.Model.leave
        ``tone [.scalar (.uint8 v)] (entryState v) (Source.Model.leave (entryState v) bodyState)
        (.scalar (.uint32 (toneWord v))) :=
    Source.closedCall_body (d := internalToneDeclaration) (List.mem_singleton_self _) rfl rfl
      (exec_withPartialApply
        (rt := Source.withCall (LeanCodegen.Runtime.model Source.Model.prims)
          (Source.closedCall
            (rt := LeanCodegen.Runtime.model
              (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [internalToneDeclaration])))
            [internalToneDeclaration] Source.Model.prims.call Source.Model.enter
            Source.Model.leave))
        (partialApply := LeanCodegen.Runtime.closurePartialApply
          (GlobalInfo.ofDecls [internalToneDeclaration]))
        (fun _ _ _ _ _ primitive => False.elim primitive) body)
  have read :
      (LeanCodegen.Runtime.model closedPrimitives).read (entryState v)
          internalToneOfParameter.fvarId =
        some (.scalar (.uint8 v)) := by
    simp [entryState, LeanCodegen.Runtime.model, LeanCodegen.Runtime.State.write,
      LeanCodegen.Runtime.State.read]
  exact
    ⟨_, .letStep (.fullApply (.cons (.fvar read) .nil) closed)
      (.return
        (by
          simp [LeanCodegen.Runtime.model, LeanCodegen.Runtime.State.write,
            LeanCodegen.Runtime.State.read]))⟩

/--
**The call of `toneOf`'s generated C function returns `tone`'s word.**

For every runtime interface, constructor index `v < 3` of `Color`, memory and continuation, the
call of `toneOf`'s function `toneOfLowered.function` on the 32-bit integer of `v` in the
concrete Clight model `clightModel checked runtime`, which runs the internal call of `tone`'s
function, returns `toneWord v` (`10`, `20` or `30`).
The returning state carries `continuation.callContinuation`, the given continuation without its
sequence, loop and switch frames.
-/
theorem returns
    (runtime : Concrete.Runtime.Interface)
    {v : UInt8} (index : v.toNat < 3)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation (clightModel checked runtime)) :
    ∃ traces finalMemory,
      ClightSemantics.Steps (clightModel checked runtime)
        (Clight1FunctionEntry checked runtime)
        (.calling (.internal toneOfLowered.function) [.int v.toUInt32] continuation
          initialMemory)
        traces (.returning (.int (toneWord v)) continuation.callContinuation finalMemory) := by
  obtain ⟨_, sourceRun⟩ := closedSourceExecution index
  exact Source.returns_of_source ⟨_, _, sourceRun, rfl⟩ fun projectionIds _ run =>
    execution_closed runtime projectionIds v initialMemory continuation run

/-- `returns` for the fixed runtime `dispatcher checked`, the data runtime layers over the empty
interface (`EndToEnd.dispatcher`). -/
theorem returns_dispatcher
    {v : UInt8} (index : v.toNat < 3)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation (clightModel checked (dispatcher checked))) :
    ∃ traces finalMemory,
      ClightSemantics.Steps (clightModel checked (dispatcher checked))
        (Clight1FunctionEntry checked (dispatcher checked))
        (.calling (.internal toneOfLowered.function) [.int v.toUInt32] continuation
          initialMemory)
        traces (.returning (.int (toneWord v)) continuation.callContinuation finalMemory) :=
  returns (dispatcher checked) index initialMemory continuation

end LeanCodegen.EndToEnd.ToneOf
