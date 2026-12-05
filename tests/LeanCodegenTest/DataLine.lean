/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Data.Body

/-!
# Tests for the domain of `DataLineReady`

`DataLineReady directContext false` accepts constructors with `size_t` fields
or eight or more scalar bytes and boxes of every scalar type, and
`LocatedRoot.body_of_dataLine` applies to such bodies.
`DataLineReady directContext true`, the domain of the scalar readback, rejects
a box of a `UInt64`.
-/

namespace LeanCodegen.SimulationTests.DataLine

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation
open LeanCodegen.CompCert.V318.Concrete.Laws

/-- The boxed `UInt64` input. -/
abbrev valueId : FVarId := ⟨`y⟩

/-- The result of the body. -/
abbrev resultId : FVarId := ⟨`x⟩

/-- `let x := box (y : UInt64); return x`. -/
abbrev uint64BoxCode : Code .impure :=
  .let
    { fvarId := resultId, binderName := `x, type := ImpureType.object,
      value := .box ImpureType.uint64 valueId }
    (.return resultId)

/-- A constructor with one `size_t` field and eight scalar bytes. -/
abbrev wideInfo : CtorInfo :=
  { name := `Wide.mk, cidx := 0, size := 0, usize := 1, ssize := 8 }

/-- `let x := Wide.mk; return x`. -/
abbrev wideConstructorCode : Code .impure :=
  .let
    { fvarId := resultId, binderName := `x, type := ImpureType.object,
      value := .ctor wideInfo #[] }
    (.return resultId)

/-- A box of a `UInt64` is in the domain without the scalar readback. -/
theorem uint64Box_ready (directContext : Direct.Context) :
    DataLineReady directContext false uint64BoxCode :=
  .box rfl (fun readback_eq => nomatch readback_eq) (.return resultId)

/-- A constructor with a `size_t` field and eight scalar bytes is in the domain
without the scalar readback. -/
theorem wideConstructor_ready (directContext : Direct.Context) :
    DataLineReady directContext false wideConstructorCode :=
  .constructor rfl (by decide) (fun readback_eq => nomatch readback_eq)
    (fun readback_eq => nomatch readback_eq) .nil (.return resultId)

/-- A box of a `UInt64` is not in the domain of the scalar readback. -/
theorem not_uint64Box_ready_true (directContext : Direct.Context) :
    ¬ DataLineReady directContext true uint64BoxCode := by
  intro ready
  cases ready with
  | erased value => cases value
  | natural value => cases value
  | scalar value => cases value
  | constructor value => cases value
  | box value tagged =>
      cases value
      exact absurd (tagged rfl) (by decide)

/-- `body_of_dataLine` certifies the `UInt64` box body for
`ResultRelation`. -/
example
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface}
    {primitives : LeanCodegen.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {continuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {entryLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {entryTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {rootAllocation allocation : BlockAllocation}
    {outerMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : LeanCodegen.Runtime.State}
    {sourceResult : ExecResult (LeanCodegen.Runtime.model primitives)}
    {emitted :
      EmittedFunctionStartPlacement directContext uint64BoxCode
        LP64ClightContext.context lowered continuation}
    {importedInitializationFunctions : List String}
    (root :
      LocatedRoot program runtime projectionIds directContext
        lowered continuation entryLocals entryTemps allocation outerMemory
        sourceJoins sourceState uint64BoxCode emitted)
    (includes : DataLineIncludes runtime program projectionIds)
    (environment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (runtimeHeaderBuild :
      Clight1.RuntimeHeader.build LP64ClightContext.context
          importedInitializationFunctions =
        .ok runtimeHeader)
    (laws : DataPrimitiveLaws primitives)
    (sourceTyped :
      SourceStateTyped directContext sourceState)
    (rootExtension : rootAllocation.Extends allocation)
    (sourceExecution :
      Exec (LeanCodegen.Runtime.model primitives) sourceJoins sourceState
        uint64BoxCode sourceResult) :
    Nonempty
      (BodyCertificate
        (ResultRelation program runtime primitives projectionIds
          continuation.callContinuation entryLocals rootAllocation)
        directContext LP64ClightContext.context
        (Clight1FunctionEntry program runtime) lowered continuation
        entryLocals entryTemps outerMemory sourceJoins sourceState
        uint64BoxCode sourceResult emitted) :=
  root.body_of_dataLine (certified := certified) includes environment
    (DataLineHeader.ofBuild runtimeHeaderBuild) laws
    (uint64Box_ready directContext) sourceTyped
    rootExtension sourceExecution

end LeanCodegen.SimulationTests.DataLine
