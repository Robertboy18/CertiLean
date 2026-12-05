/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Data.Release

/-!
# The checked final `dec` of a pair cell through `checkedDecReleaseSimulation_of_keptFields`

The `example` below states the retired `LocatedEntryRelation.checkedDecReleasePairRecursive`,
`checkedDecReleaseSimulation_of_keptFields` at one heap field with the release premise
`PairCell.keptFields`, proved by that one application: the checked decrement
`dec x 1 true false none` under the runtime `IsScalarRuntimeLayer.extend base`, at the fact
`CountsAbove floor ∧ PairCell x y fieldCount` with `1 < fieldCount`. The unchecked form is in
the library as `LocatedEntryRelation.decReleasePairRecursive`.
-/

open Lean
open Lean.Compiler.LCNF
open LeanCodegen
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Simulation

namespace LeanCodegenTest.Heap.PairRelease

open LocatedEntryRelation in
/-- The exact statement of the retired `LocatedEntryRelation.checkedDecReleasePairRecursive`. -/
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
    {base : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {ids : CtorReleaseHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program (IsScalarRuntimeLayer.extend base))}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program (IsScalarRuntimeLayer.extend base))}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    (decrementRefinement : LeanCodegen.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (release :
      GeneratedMain.DataRuntimeHeaderClight.ReleaseBoundaryCertificate
        LP64ClightContext.context runtimeHeader ids)
    (includes : RefCountRuntimeLayer.Includes (IsScalarRuntimeLayer.extend base))
    (objectLayout :
      program.composites ids.projection.objectComposite =
        some (ConcreteTypeLayout.Projection.objectLayout ids.projection))
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program (IsScalarRuntimeLayer.extend base))
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    {objectId : FVarId}
    {next : Code .impure}
    {headroom : Nat}
    {floor : FVarId → Nat}
    {fieldId : FVarId}
    {fieldCount : Nat}
    (fieldCount_gt : 1 < fieldCount)
    (nextRecursive :
      CountedLocatedRecursive program (IsScalarRuntimeLayer.extend base) primitives
        ids.projection directContext lowered functionContinuation executionContinuation
        targetLocals rootAllocation sourceJoins sourceResult headroom
        (fun fvarId => floor fvarId - 1) next) :
    FactLocatedRecursive program (IsScalarRuntimeLayer.extend base) primitives
      ids.projection directContext lowered functionContinuation
      executionContinuation targetLocals rootAllocation sourceJoins sourceResult
      headroom
      (fun source => CountsAbove floor source ∧
        LeanCodegen.Runtime.PairCell objectId fieldId fieldCount source)
      (.dec objectId 1 true false none next) :=
  fun located counts holds sourceTyped rootExtension sourceExecution =>
    checkedDecReleaseSimulation_of_keptFields (certified := certified)
      (heapFields := 1) decrementRefinement checkedProgramInput release
      includes objectLayout namesNodup functionNames nextRecursive located
      counts holds.1 sourceTyped rootExtension sourceExecution
      (holds.2.keptFields fieldCount_gt)

end LeanCodegenTest.Heap.PairRelease
