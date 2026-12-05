/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Data.Root
import LeanCodegen.EndToEnd.EmptyByte.Certificate
import LeanCodegen.EndToEnd.SingleParameterRoot
import LeanCodegen.EndToEnd.RefinesFrom

/-!
# End to end: a function out of `Empty`

`emptyByte : Empty → UInt8` has an uninhabited parameter. Lean 4.35 compiles
it to the impure LCNF body `⊥` (`unreach`), with the parameter a `UInt8`
scalar, and Lean's C emitter turns the one-declaration call
`emitCForDecls Source #[emptyByte]` into the C file `output`, whose function
body calls `lean_internal_panic_unreachable` (`EndToEnd.EmptyByte.Source`
checks both against the real compiler and emitter while it is built).
`EndToEnd.EmptyByte.Certificate` lowers that file, with the shared LP64
`lean.h` slice `Config.lp64Facts.header`, to the CompCert program `checked`.

`execution` is the closed theorem: for every primitive set and every source
execution of the body from the entry state binding the parameter to `v`, the
Clight function that `checked` defines for `emptyByte`, called with `v` in the
concrete CompCert-faithful model from any memory and continuation, runs to a
state related to the same source result by `ResultRelation`.
The only source result is `.unreachable`, so `reachesPanic` reads off the
concrete conclusion: the call reaches the call of the external
`lean_internal_panic_unreachable` with no arguments. That function is
noreturn, and the theorem claims nothing after the call.

The proof instantiates `LocatedRoot.body_of_located`
at the real emitted function with the terminal case
`LocatedRecursiveWith.unreachable`. The root runtime
invariant is discharged at the concrete function entry, and the typing premise
is the typing of the entry state.

Kept while `lake exe certify` proves `emptyByte` only at claim level (1)
(`emptyByte.codegen.refines`, fragment `line`): this module is the sole
evidence that an unreachable body reaches the call of
`lean_internal_panic_unreachable`.
-/

namespace LeanCodegen.EndToEnd.EmptyByte

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation

noncomputable section

/-- The impure LCNF body of `emptyByte` after internalization. -/
abbrev code : Code .impure :=
  .unreach uint8

codegen_certificate value_eq

codegen_certificate declaration_mem

/-- The source state at entry: the parameter holds `v`, the heap is empty. -/
def entryState (v : UInt8) : LeanCodegen.Runtime.State :=
  LeanCodegen.Runtime.State.empty.write internalParameter.fvarId
    (.scalar (.uint8 v))

/-- The emitter context inside `emptyByte`. -/
abbrev directContext : Direct.Context :=
  FunctionContext.forDeclaration (resolved.context runtime)
    internalDeclaration

/-- The C name of the parameter. -/
def parameterName : String := "v_e_1_"

-- The Clight type of the parameter and the result.
export LeanCodegen.EmitC.ScalarClight (uint8Type)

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
    ((definition.parameters.mapM (ToClight.addParameter clightContext)).run
      { stringTable := {} })
    (by decide +kernel)

/-- The lowering state at `_start`: the parameter is the only local. -/
abbrev startState : ToClight.State := parameterLowering.2

codegen_certificate startState_locals

/-- The Surface-C body the emitter produces for `emptyByte`. -/
def body : Surface.Statement :=
  okValue (Direct.emitCode directContext code) (by decide +kernel)

/-- The checked Clight lowering of the body at `_start`. -/
def bodyLowering : List Clight.Statement × ToClight.State :=
  okValue ((ToClight.lowerStatements clightContext [body]).run startState)
    (by decide +kernel)

/--
The emitted placement of `emptyByte`'s body inside its lowered C function:
nothing precedes `_start`, as the parameter is an ordinary C parameter.
-/
def placement
    (runtime : Concrete.Runtime.Interface)
    (continuation :
      ClightSemantics.Continuation (clightModel checked runtime)) :
    EmittedFunctionStartPlacement directContext code clightContext lowered
      continuation where
  definition := definition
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
  functionLowering := lowered_eq
  outerLabelsAbsent := by
    intro statement member
    simp at member

/-! ## Facts about the lowered function -/

theorem lowered_parameters :
    lowered.function.parameters =
      [(LP64ClightContext.sourceIdentifier parameterName, uint8Type)] := by
  kernel_rfl

codegen_certificate lowered_variables

theorem directContext_local :
    directContext.local internalParameter.fvarId =
      .ok (.local parameterName .uint8) := by
  kernel_rfl

theorem directContext_localType :
    directContext.localType internalParameter.fvarId = some uint8 := by
  kernel_rfl

codegen_certificate emitJoinPoints_eq

/-! ## The source entry state -/

theorem entryState_read {v : UInt8} {fvarId : FVarId}
    {value : LeanCodegen.Runtime.Value}
    (read : (entryState v).read fvarId = some value) :
    fvarId = internalParameter.fvarId ∧ value = .scalar (.uint8 v) := by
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
    SourceStateTyped directContext (entryState v) := by
  intro localId sourceValue read
  obtain ⟨rfl, rfl⟩ := entryState_read read
  exact ⟨uint8, directContext_localType, .scalar (.uint8 v)⟩

/-! ## The root invariant at the function entry -/

codegen_certificate parameterLookup

codegen_certificate parameterTypeTranslation (type := .uint8)

/-- The checked binding of the parameter at `_start`. -/
def parameterOrigin :
    LocalBindingOrigin directContext LP64ClightContext.context
      startState internalParameter.fvarId where
  sourceName := parameterName
  sourceSurfaceType := .uint8
  binding := parameterBinding
  localEmission := directContext_local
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
    ScopedCapturedReadBoundary checked runtime directContext
      (Scope.empty.addParams [internalParameter]) startState entryLocals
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
      argumentEmission := directContext_local
      sourceBindingLookup := parameterLookup
      sourceTypeTranslation := parameterTypeTranslation
      sourceKind := rfl
      sourceLocalLookup := lookup
      valueRelated := {
        representation := .uint8 v
        allocated := trivial }
      targetObjectCasted := fun surface => by cases surface
      evaluation := .lvalue (.local lookup) stored }

/-- The compiler readiness of the body: `unreach` needs nothing. -/
theorem codeReady :
    CodeReady GlobalInfo.empty RuntimeLimits.lean64
      (Scope.empty.addParams [internalParameter]) code :=
  .unreachable

/-- The root runtime invariant of `emptyByte` at its function entry. -/
theorem rootInvariant :
    SingleParameterRootInvariant checked directContext lowered.function startState
      (fun v : UInt8 => .int v.toUInt32) entryState code := fun _ (v : UInt8) _ _ _ _ entry =>
  AllocationRootRuntimeInvariant.ofSingleParameterEntry lowered_parameters rfl
    (by simp [Scalar.CanonicalFor, Word32.cast, Word32.ofBits, FixedWidth.zeroExtend, uint8Type])
    rfl rfl GlobalInfo.empty (Readiness.ContextCoversGlobals.empty directContext) codeReady
    (.cons parameterOrigin .nil) (parameterReads v)
    (sourceIdentifiersAgree_of_check (by decide +kernel))
    (localNamesInjective_of_nodup (locals := resolved.internalized.locals) (fun _ => rfl)
      (by decide +kernel))
    entry

/-- `emptyByte`'s generated root, entered with exactly the entry memory. -/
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
        (allocator checked runtime) lowered.function [.int v.toUInt32]
        initialMemory entryLocals entryTemps entryMemory) :
    RootEnvironment checked runtime projectionIds
      directContext lowered continuation entryLocals entryTemps
      (BlockAllocation.entry entryMemory.nextBlock) JoinEnv.empty (entryState v)
      code (placement runtime continuation)
      (fun memory => memory = entryMemory) where
  entryInvariant _ atEntry := by
    subst atEntry
    exact rootInvariant projectionIds entry

codegen_certificate requireFunction_eq

/-- The exact located root of `emptyByte`'s generated body. -/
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
        (allocator checked runtime) lowered.function [.int v.toUInt32]
        initialMemory entryLocals entryTemps entryMemory) :
    Nonempty
      (LocatedRoot checked runtime projectionIds directContext
        lowered continuation entryLocals entryTemps
        (BlockAllocation.entry entryMemory.nextBlock) entryMemory JoinEnv.empty
        (entryState v) code (placement runtime continuation)) :=
  (rootEnvironment projectionIds continuation entry).toLocatedEntry
    (outerMemory := entryMemory) rfl
    (baseContext := resolved.context EmptyByte.runtime)
    (declaration := internalDeclaration)
    rfl requireFunction_eq (by decide) value_eq definition_eq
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
    .unreachable
    ⟨.unreachable⟩
    (functionSectionCertificate.codeObjectRepresentationsReady
      declaration_mem value_eq)
    (functionSectionCertificate.codeScalarBoxingReady declaration_mem
      value_eq)
    (functionSectionCertificate.codeReturnTypesReady declaration_mem
      value_eq)
    (PartialApplicationLocalReadiness.Environment.empty
      ⟨.unreachable⟩)

/--
The emitted function of `emptyByte`, with the emission and placement data from
which its separation from runtime helper names is derived.
-/
def functionNames
    (runtime : Concrete.Runtime.Interface)
    (continuation :
      ClightSemantics.Continuation (clightModel checked runtime)) :
    OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
      (model := clightModel checked runtime)
      (clightContext := LP64ClightContext.context)
      directContext lowered.function where
  code := code
  lowered := lowered
  continuation := continuation
  placement := placement runtime continuation
  function_eq := rfl
  baseContext := resolved.context EmptyByte.runtime
  declaration := internalDeclaration
  info := information
  sourceIdentifiersInjective := LP64ClightContext.sourceIdentifiersInjective
  requireFunction := requireFunction_eq
  active := by decide
  value_eq := value_eq
  emission := definition_eq

/--
The translation-unit data of `emptyByte`'s generated function that the
unreachable terminal reads: `checked` is the program of `certified`, the
emitter context is the one of `internalDeclaration`, and `functionNames`.
-/
def programEnvironment
    (runtime : Concrete.Runtime.Interface)
    (continuation :
      ClightSemantics.Continuation (clightModel checked runtime)) :
    ErasedLetProgramEnvironment programCertificate checked
      runtime internalDeclaration directContext lowered.function :=
  ⟨checked_input, rfl, functionNames runtime continuation⟩

/-! ## The closed theorem -/

/--
The exact body certificate of `emptyByte`'s generated function at its entry
locals and memory, for every source execution of its body from the entry
state.
-/
theorem bodyCertificate
    {runtime : Concrete.Runtime.Interface}
    (primitives : LeanCodegen.Runtime.Primitives)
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
        (allocator checked runtime) lowered.function [.int v.toUInt32]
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
        directContext LP64ClightContext.context
        (Clight1FunctionEntry checked runtime)
        lowered continuation entryLocals entryTemps entryMemory JoinEnv.empty
        (entryState v) code sourceResult (placement runtime continuation)) := by
  obtain ⟨root⟩ := locatedRoot projectionIds continuation entry
  obtain ⟨header⟩ := unreachableHeader
  exact
    root.body_of_located emitJoinPoints_eq fun located =>
      LocatedRecursiveWith.unreachable (frame := none) (invariant := none)
        (programEnvironment runtime continuation) header uint8 located
        (entryState_typed v) (BlockAllocation.Extends.refl _) sourceExecution

/--
**The generated C function of `emptyByte` refines its impure LCNF body.**

`lowered.function` is the Clight function that the complete program
`checked`, assembled from the C file Lean emits for `emptyByte`, defines at
`identifier` (`function_mem`). For every primitive set and every byte `v`,
`RefinesFrom` from the entry state binding the parameter to `v`: for every
runtime interface, memory and continuation, and every source execution of
the body `⊥` from that state, the call of
that function on the 32-bit integer of `v` in the concrete Clight model
`clightModel checked runtime` takes Clight steps to a state related to the
same source result by `ResultRelation`. The source result is
`.unreachable`, and the related Clight state is the call of the external
`lean_internal_panic_unreachable` with no arguments, at a memory related to
the source state. The theorem holds for every choice of the
projection-helper identifiers, which only the empty heap mentions.
-/
theorem execution (primitives : LeanCodegen.Runtime.Primitives) (v : UInt8) :
    RefinesFrom checked lowered.function primitives (entryState v) code [.uint8 v] :=
  fun runtime projectionIds initialMemory continuation _ sourceExecution =>
  BodyCertificate.exists_steps_of_singleParameter lowered_parameters (.int _ _ _)
    (by
      rw [lowered_parameters, lowered_variables]
      simp)
    (fun entry =>
      ⟨_, bodyCertificate primitives projectionIds continuation entry sourceExecution⟩)
    rfl

/--
The call of `emptyByte`'s generated C function on any byte `v`, from every
memory and continuation of the concrete Clight model, takes Clight steps to
the call of the external function `lean_internal_panic_unreachable` with no
arguments. That function is noreturn, and nothing is claimed after the call.
-/
theorem reachesPanic
    (runtime : Concrete.Runtime.Interface)
    (v : UInt8)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation (clightModel checked runtime)) :
    ∃ traces external argumentTypes resultType convention callContinuation
        callMemory,
      ClightSemantics.Steps (clightModel checked runtime)
          (Clight1FunctionEntry checked runtime)
          (.calling (.internal lowered.function) [.int v.toUInt32]
            continuation initialMemory)
          traces
          (.calling
            (.external external argumentTypes resultType convention) []
            callContinuation callMemory) ∧
        RuntimeRefinement.NamedExternal LP64ClightContext.context
          "lean_internal_panic_unreachable" external := by
  let primitives : LeanCodegen.Runtime.Primitives := {
    byteOrder := .little
    literal := LeanCodegen.Runtime.LiteralEvaluation RuntimeLimits.lean64
    call _ _ _ _ _ := False
    partialApply _ _ _ _ _ := False
    applyClosure _ _ _ _ _ := False
    reset _ _ _ _ _ := False
    reuse _ _ _ _ _ _ _ := False
    box _ _ _ _ _ := False
    unbox _ _ _ _ _ := False
    decrement _ _ _ _ _ _ _ := False
    delete _ _ _ := False }
  let projectionIds : ProjectionHeaderClight.Identifiers :=
    ⟨.one, .one, .one, .one, .one, .one, .one, .one, .one, .one, .one, .one,
      .one, .one, .one, .one, .one, .one, .one, .one, .one, .one⟩
  have sourceExecution :
      Exec (LeanCodegen.Runtime.model primitives) JoinEnv.empty
        (entryState v) code (.unreachable (entryState v)) :=
    .unreachable
  obtain ⟨entryLocals, rootAllocation, traces, targetState, steps, related⟩ :=
    execution primitives v runtime projectionIds initialMemory continuation
      sourceExecution
  cases targetState with
  | calling function arguments callContinuation callMemory =>
      cases function with
      | external external argumentTypes resultType convention =>
          cases arguments with
          | nil =>
              obtain ⟨named, _⟩ := related
              exact
                ⟨traces, external, argumentTypes, resultType, convention,
                  callContinuation, callMemory, steps, named⟩
          | cons => cases related
      | internal => cases related
  | _ => cases related

end

end LeanCodegen.EndToEnd.EmptyByte
