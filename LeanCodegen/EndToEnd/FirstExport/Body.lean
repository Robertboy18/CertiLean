/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.FirstExport.Certificate
import LeanCodegen.Simulation.Concrete.Cases.ObjTagSlice
import LeanCodegen.Simulation.Concrete.Data.Release
import LeanCodegen.Simulation.Concrete.Heap.Counted

/-!
# The body of `firstExport` after its projection

The emitted-function data of `firstExport` (`directContext`, `placement`, `functionNames`) and
the recursive simulation of the part of its body after `let fst := p.0`:

* `objectLayout_eq`: the `lean_object` composite of `checked` at the identifiers of a release
  certificate of `DropExport.header`;
* `tailRecursive`: for every base runtime, primitive set and release certificate of
  `DropExport.header`, a `FactLocatedRecursive` simulation of `inc fst; dec p; return fst` over
  `clightModel checked (RefCountRuntimeLayer.extend base)` at headroom 1 and the fact
  `CountsAbove (fun _ => 0) ∧ PairCell p fst 1`, built from `countedIncRecursive` at no reserved
  block (`FactLocatedRecursive.of_countedLocatedRecursiveWith`), `decReleasePairRecursive` and
  `LocatedRecursiveWith.returnLocal`.
-/

namespace LeanCodegen.EndToEnd.FirstExport

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation
open LeanCodegen.EmitC.RuntimeRefinement
open LeanCodegen.EmitC.GeneratedMain

/-- The internalized body of `firstExport`. -/
abbrev internalCode : Code .impure := code (.num `fst 2)

/-- The body of `firstExport` after `let fst := p.0`. -/
abbrev tail : Code .impure :=
  .inc (uniqFVarId 2) 1 true false (.dec (uniqFVarId 1) 1 false false none (.return (uniqFVarId 2)))

/-- The internalized body is `let fst := p.0` followed by `tail`. -/
theorem internalCode_eq : internalCode = .let (projectionDecl (.num `fst 2)) tail := rfl

codegen_certificate value_eq (code := internalCode)

/-- The emitter context of `firstExport`'s body. -/
abbrev directContext : Direct.Context :=
  FunctionContext.forDeclaration (resolved.context runtime)
    internalDeclaration

/-- The emitter context targets LP64. -/
theorem directContext_target :
    directContext.target = Surface.TargetModel.lp64 := by
  kernel_rfl

codegen_certificate requireFunction_eq

/-- The lowering of the parameter list of `definition`. -/
def parameterLowering :
    List (Clight.Ident × Clight.CType) × ToClight.State :=
  okValue
    ((definition.parameters.mapM (ToClight.addParameter clightContext)).run
      { stringTable := {} })
    (by decide +kernel)

/-- The surface body that the emitter produces for `internalCode`. -/
def body : Surface.Statement :=
  okValue (Direct.emitCode directContext internalCode) (by decide +kernel)

/-- The lowering of `body` from the state after the parameters. -/
def bodyLowering : List Clight.Statement × ToClight.State :=
  okValue ((ToClight.lowerStatements clightContext [body]).run parameterLowering.2)
    (by decide +kernel)

/-- The start placement of `firstExport`'s emitted function. -/
def placement
    (runtime : Concrete.Runtime.Interface)
    (continuation :
      ClightSemantics.Continuation (clightModel checked runtime)) :
    EmittedFunctionStartPlacement directContext internalCode clightContext lowered
      continuation where
  definition := definition
  stringTable := {}
  parameters := parameterLowering.1
  parameterState := parameterLowering.2
  bodyInitialLoweringState := parameterLowering.2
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

/--
The emitted function of `firstExport`, with the emission and placement data from which its
separation from runtime helper names is derived.
-/
def functionNames
    (runtime : Concrete.Runtime.Interface)
    (continuation :
      ClightSemantics.Continuation (clightModel checked runtime)) :
    OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
      (model := clightModel checked runtime)
      (clightContext := LP64ClightContext.context)
      directContext lowered.function where
  code := internalCode
  lowered := lowered
  continuation := continuation
  placement := placement runtime continuation
  function_eq := rfl
  baseContext := resolved.context FirstExport.runtime
  declaration := internalDeclaration
  info := information
  sourceIdentifiersInjective := LP64ClightContext.sourceIdentifiersInjective
  requireFunction := requireFunction_eq
  active := by decide
  value_eq := value_eq
  emission := definition_eq

/--
The global names of `checked` are distinct, from the successful assembly of `certified`
(`Program.assemble_definitionNamesNodup`).
-/
theorem namesNodup : (checked.input.definitions.map Prod.fst).Nodup :=
  programCertificate.definitionNamesNodup

/--
The `lean_object` composite of `checked` at the identifiers `ids` of a release certificate of
`DropExport.header`: the certificate pins the composite and field identifiers to those of the
generated-main inline header.
-/
theorem objectLayout_eq {ids : CtorReleaseHeaderClight.Identifiers}
    (release :
      DataRuntimeHeaderClight.ReleaseBoundaryCertificate clightContext DropExport.header ids) :
    checked.composites ids.projection.objectComposite =
      some (ConcreteTypeLayout.Projection.objectLayout ids.projection) := by
  have composite :
      ids.projection.objectComposite =
        Program.GeneratedMainInlineHeader.identifiers.projection.objectComposite :=
    Option.some.inj (release.objectCompositeIdentifier_eq.symm.trans rfl)
  have referenceCount :
      ids.projection.referenceCountField =
        Program.GeneratedMainInlineHeader.identifiers.projection.referenceCountField :=
    Option.some.inj (release.referenceCountFieldIdentifier_eq.symm.trans rfl)
  have scalarSize :
      ids.projection.scalarSizeField =
        Program.GeneratedMainInlineHeader.identifiers.projection.scalarSizeField :=
    Option.some.inj (release.scalarSizeFieldIdentifier_eq.symm.trans rfl)
  have other :
      ids.projection.otherField =
        Program.GeneratedMainInlineHeader.identifiers.projection.otherField :=
    Option.some.inj (release.otherFieldIdentifier_eq.symm.trans rfl)
  have tag :
      ids.projection.tagField =
        Program.GeneratedMainInlineHeader.identifiers.projection.tagField :=
    Option.some.inj (release.tagFieldIdentifier_eq.symm.trans rfl)
  show Program.GeneratedMainInlineHeader.compositeEnvironment _ = _
  rw [composite,
    IsScalarRuntimeLayer.compositeEnvironment_objectComposite]
  simp only [ConcreteTypeLayout.ObjectTag.objectLayout,
    ConcreteTypeLayout.Projection.objectLayout, ProjectionHeaderClight.objectComposite,
    LeanObjectTagClight.objectComposite, referenceCount, scalarSize, other, tag]
  rfl

/--
For every base runtime `base`, primitive set `primitives` and release certificate `release` of
`DropExport.header` at identifiers `ids`, the part `inc fst; dec p; return fst` of
`firstExport`'s body has a recursive simulation over `clightModel checked
(RefCountRuntimeLayer.extend base)` with the concrete reference effects, at the projection
identifiers `ids.projection`, headroom 1 and the fact `CountsAbove (fun _ => 0) ∧ PairCell p
fst 1`, for all continuations, locals, root world, joins and source result.  The increment
carries the fact to `PairCell p fst 2` (`PairCell.increment`), which gives the release premise
of the final `dec` (`decReleasePairRecursive`).
-/
theorem tailRecursive
    (base : Concrete.Runtime.Interface)
    (primitives : LeanCodegen.Runtime.Primitives)
    {ids : CtorReleaseHeaderClight.Identifiers}
    (release :
      DataRuntimeHeaderClight.ReleaseBoundaryCertificate clightContext DropExport.header ids)
    (functionContinuation executionContinuation :
      ClightSemantics.Continuation
        (clightModel checked (RefCountRuntimeLayer.extend base)))
    (targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel checked (RefCountRuntimeLayer.extend base)))
    (rootAllocation : BlockAllocation)
    (sourceJoins : JoinEnv)
    (sourceResult :
      ExecResult (LeanCodegen.Runtime.model primitives.withConcreteReferenceEffects)) :
    FactLocatedRecursive checked (RefCountRuntimeLayer.extend base)
      primitives.withConcreteReferenceEffects ids.projection directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult 1
      (fun source => CountsAbove (fun _ => 0) source ∧
        LeanCodegen.Runtime.PairCell (uniqFVarId 1) (uniqFVarId 2) 1 source)
      tail := by
  obtain ⟨ownership⟩ := ownershipHeader
  exact
    FactLocatedRecursive.of_countedLocatedRecursiveWith
      (LocatedEntryRelation.countedIncRecursive (certified := programCertificate)
        (RefCountRuntimeLayer.includes_extend base) checked_input ownership
        directContext_target (functionNames _ functionContinuation)
        (count := 1)
        (fact := fun source => CountsAbove (fun _ => 0) source ∧
          LeanCodegen.Runtime.PairCell (uniqFVarId 1) (uniqFVarId 2) 1 source)
        (nextFact := fun source => CountsAbove (fun _ => 0) source ∧
          LeanCodegen.Runtime.PairCell (uniqFVarId 1) (uniqFVarId 2) 2 source)
        (by decide)
        (fun holds read step room =>
          ⟨holds.1.increment step room, holds.2.increment read step (by decide)⟩)
        (FactLocatedRecursive.countedLocatedRecursiveWith
          (LocatedEntryRelation.decReleasePairRecursive (certified := programCertificate)
            (LeanCodegen.Runtime.withConcreteReferenceEffects_refines primitives)
            checked_input release (RefCountRuntimeLayer.includes_extend base)
            (objectLayout_eq release) namesNodup (functionNames _ functionContinuation)
            (by decide)
            (CountedLocatedRecursive.of_locatedRecursive 0 _
              (LocatedRecursiveWith.returnLocal (frame := none) (invariant := none)
                (fvarId := uniqFVarId 2) trivial)))
          _ _))

/--
A concrete `FactLocatedRecursive`: `tailRecursive` at the release certificate of
`DropExport.releaseHeader`, for every base runtime, primitive set, continuations, locals, root
world, joins and source result.
-/
theorem exists_tailRecursive
    (base : Concrete.Runtime.Interface)
    (primitives : LeanCodegen.Runtime.Primitives)
    (functionContinuation executionContinuation :
      ClightSemantics.Continuation
        (clightModel checked (RefCountRuntimeLayer.extend base)))
    (targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel checked (RefCountRuntimeLayer.extend base)))
    (rootAllocation : BlockAllocation)
    (sourceJoins : JoinEnv)
    (sourceResult :
      ExecResult (LeanCodegen.Runtime.model primitives.withConcreteReferenceEffects)) :
    ∃ ids : CtorReleaseHeaderClight.Identifiers,
      DataRuntimeHeaderClight.ReleaseBoundaryCertificate clightContext DropExport.header ids ∧
        FactLocatedRecursive checked (RefCountRuntimeLayer.extend base)
          primitives.withConcreteReferenceEffects ids.projection directContext lowered
          functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
          sourceResult 1
          (fun source => CountsAbove (fun _ => 0) source ∧
            LeanCodegen.Runtime.PairCell (uniqFVarId 1) (uniqFVarId 2) 1 source)
          tail := by
  obtain ⟨ids, release, -⟩ := DropExport.releaseHeader
  exact ⟨ids, release,
    tailRecursive base primitives release functionContinuation executionContinuation
      targetLocals rootAllocation sourceJoins sourceResult⟩

end LeanCodegen.EndToEnd.FirstExport
