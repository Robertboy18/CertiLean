/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean
import CertiLean.Tactic.Axioms
import CertiLeanTest.EmitC
import CertiLeanTest.Certify.LinkCaller
import CertiLeanTest.Certify.ObjectCasesModuleRun
import CertiLeanTest.Certify.ModuleWrapperRun
import CertiLeanTest.Certify.LinkImport
import CertiLeanTest.Certify.LinkImportCall
import CertiLeanTest.Certify.CountedPap
import CertiLeanTest.Certify.CountedPapScalar
import CertiLeanTest.Certify.OnceRead
import CertiLeanTest.Certify.OnceCells
import CertiLeanTest.EndToEnd.EntryCheck.Calls
import CertiLeanTest.EndToEnd.EntryCheck.CallsFragment
import CertiLeanTest.EndToEnd.EntryCheck.NoIntBodies
import CertiLeanTest.EndToEnd.IncludesFor
import CertiLeanTest.Header.OfBitVecRoundTrip
import CertiLeanTest.Tactic.Kernel
import CertiLeanTest.EndToEnd.EntryCheck.ModuleReturns
import CertiLeanTest.EndToEnd.EntryCheck.Module
import CertiLeanTest.Source.ClaimCalls
import CertiLeanTest.Header.ApplicationTotal
import CertiLeanTest.Header.OwnedApplication
import CertiLeanTest.Header.SharedApplication
import CertiLeanTest.Header.StringLiteralCall
import CertiLeanTest.Source.ImageList
import CertiLeanTest.Source.StringData
import CertiLeanTest.Header.StringDataCall
import CertiLeanTest.Header.PapInitialization
import CertiLeanTest.Header.GlobalCodeClosure
import CertiLeanTest.Header.ApplyLet
import CertiLeanTest.Heap.ClosureApplicationCallRun
import CertiLeanTest.Header.ApplyBody
import CertiLean.Simulation.Concrete.Jump.Frontier
import CertiLean.Simulation.Concrete.Closure.Spine
import CertiLean.Simulation.Concrete.Closure.SpineApply
import CertiLean.Simulation.Concrete.Closure.SpineLocals
import CertiLean.Simulation.Concrete.Closure.SpineEntry
import CertiLean.Simulation.Concrete.Closure.SpineLive
import CertiLean.Tactic.Header.IntArithDropsModule
import CertiLean.Simulation.Concrete.Heap.CoveredJumps
import CertiLeanTest.EndToEnd.JoinLit.Execution
import CertiLeanTest.EndToEnd.ToneOf.Execution

/-!
# Axiom audit

Run from the repository root:

```bash
lake build CertiLean CertiLeanTest
lake env lean audit/Axioms.lean
```

The command checks 9924 declarations: each must exist
and depend on no axiom other than `propext`, `Classical.choice` and
`Quot.sound`. It fails with every deviation (through
`CertiLean.Tactic.Axioms.assertAxioms`) and otherwise reports the number of
declarations checked. A final `#assert_axioms prefix CertiLean` checks the
same for every constant under the `CertiLean` namespace that this file
imports, so a declaration missing from the list is still audited.

The instrumented-emitter theorems now live in the test library, which is why
`CertiLeanTest.EmitC` is imported.
-/

namespace CertiLean.Audit.Axioms

open Lean Elab Command

set_option maxRecDepth 65536 in
/-- The declarations whose axioms are checked. The literal has more than 2500 entries, beyond the default
recursion depth of the array-literal elaborator (hence the `maxRecDepth` above). -/
def targets : Array Name := #[
  `CertiLean.CheckScope.denote_addParams,
  `CertiLean.validateDecl_sound,
  `CertiLean.Runtime.HeapObject.Valid.tag_le_byte,
  `CertiLean.Runtime.State.WellFormed.heap_caseTag_le_byte,
  `CertiLean.Runtime.State.WellFormed.heap_caseTag_lt_uint32,
  `CertiLean.Runtime.Value.ObjectCaseTagBounded.caseTag_lt_uint32,
  `CertiLean.Runtime.State.allocateConstructor_wellFormed,
  `String.toList,
  `String.length,
  `String.length_utf8EncodeChar,
  `CertiLean.Runtime.Char.one_le_utf8Size,
  `CertiLean.Runtime.List.length_le_utf8Encode_size,
  `CertiLean.Runtime.String.length_le_utf8ByteSize,
  `CertiLean.Runtime.HeapObject.initialString_valid,
  `CertiLean.Runtime.LiteralEvaluation.deterministic,
  `CertiLean.Runtime.withConcreteLiteral_refines,
  `CertiLean.Runtime.HeapObject.initialBoxedScalar_valid,
  `CertiLean.CompCert.V318.Concrete.Runtime.NaturalLetEdge.ofLocatedEntry,
  `CertiLean.CompCert.V318.Concrete.Runtime.ErasedLetProgramEnvironment.naturalLetEdge,
  `CertiLean.CompCert.V318.Concrete.Runtime.FramedLocatedEntryRelation.afterNaturalLet,
  `CertiLean.CompCert.V318.Concrete.Runtime.AllocationEntryRelation.afterLetPrefix,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.afterLetPrefix,
  `CertiLean.CompCert.V318.Concrete.Runtime.JumpStructuralEnvironment.toJumpEdgeLaw,
  `CertiLean.Runtime.BoxEvaluation.total,
  `CertiLean.Runtime.BoxEvaluation.preserves_wellFormed,
  `CertiLean.Runtime.BoxEvaluation.unbox,
  `CertiLean.Runtime.withConcreteBoxing_refines,
  `CertiLean.Exec.adjacentIncrements_iff,
  `CertiLean.Exec.incrementsAcrossContextAt_iff,
  `CertiLean.Runtime.model_incrementAdditive,
  `CertiLean.Runtime.RefCount.sharedFlag_increment_eq_of_live,
  `CertiLean.Runtime.Increment.preserves_isShared_of_stable,
  `CertiLean.Runtime.Increment.isShared_iff,
  `CertiLean.Runtime.Increment.after_write_iff,
  `CertiLean.BlockContext.letIsShared_commutesIncrementAt,
  `CertiLean.Exec.incrementsAcrossIsSharedLet_iff,
  `CertiLean.Runtime.USizeSet.preserves_wellFormed,
  `CertiLean.Runtime.HeapObject.withScalarBytes_valid,
  `CertiLean.Runtime.ScalarSet.preserves_wellFormed,
  `CertiLean.Runtime.ScalarSet.project,
  `CertiLean.LetReady.box_type,
  `CertiLean.Runtime.Increment.preserves_wellFormed,
  `CertiLean.Runtime.DecrementNonfinal.preserves_wellFormed,
  `CertiLean.Runtime.State.replaceObject_heapOwnedCount,
  `CertiLean.Runtime.State.eraseObject_heapOwnedCount,
  `CertiLean.Runtime.SynchronousReleaseStep.final_has_no_other_owners,
  `CertiLean.Runtime.SynchronousReleaseStep.preserves_synchronousHeap,
  `CertiLean.Runtime.ExplicitObjectValuesRelation.simulateReleaseStep,
  `CertiLean.Runtime.ExplicitObjectValuesRelation.simulateRelease,
  `CertiLean.Runtime.ExplicitHeapCorrespondence.simulateSharedReset,
  `CertiLean.Runtime.withConcreteReset_explicitResetRefinement,
  `CertiLean.Runtime.ReuseEvaluation.preserves_wellFormed,
  `CertiLean.Runtime.ReuseEvaluation.preserves_heapClosed,
  `CertiLean.Runtime.concreteReuse_simulation,
  `CertiLean.Runtime.withConcreteReuse_explicitReuseRefinement,
  `CertiLean.validateCoalesceInput_sound,
  `CertiLean.Runtime.ExplicitCastPlan.Evaluation.toExec,
  `CertiLean.Runtime.ExplicitCastPlan.Evaluation.toReturnExec,
  `CertiLean.Runtime.ExplicitArgsPlan.Evaluation.toExec,
  `CertiLean.Runtime.ExplicitArgsPlan.Evaluation.toFullApplyExec,
  `CertiLean.Runtime.ExplicitArgsPlan.Evaluation.toJumpExec,
  `CertiLean.Runtime.BoxedWrapperPlan.exec,
  `CertiLean.Runtime.BoxEvaluation.preserves_heap,
  `CertiLean.Runtime.UnboxEvaluation.transport_heap,
  `CertiLean.Runtime.ScalarRepresentation.transport_heap,
  `CertiLean.Runtime.ExplicitCastPlan.scalar_evaluation_exists,
  `CertiLean.Runtime.ExplicitCastPlan.Evaluation.preserves_scalarRepresentation,
  `CertiLean.Runtime.ExplicitCastPlan.Evaluation.preserves_wellFormed,
  `CertiLean.Runtime.ExplicitResultCastPlan.Evaluation.toExec,
  `CertiLean.Runtime.ExplicitResultPlan.Evaluation.toExec,
  `CertiLean.Runtime.ExplicitLetPlan.Evaluation.toExec,
  `CertiLean.Runtime.ExplicitAltsPlan.selectAlt?_some,
  `CertiLean.Runtime.ExplicitValueRelation.unbox_of_tobject,
  `CertiLean.Runtime.ExplicitArgsPlan.ConstructorReady.closureApplyScalarSimulation_exists,
  `CertiLean.Runtime.usizeProjectionSimulation_exists,
  `CertiLean.Runtime.scalarProjectionSimulation_exists,
  `CertiLean.Runtime.ExplicitHeapCorrespondence.allocateObjects,
  `CertiLean.Runtime.State.RelatedValues.allocateBoth,
  `CertiLean.Runtime.ExplicitValueContext.SourceBelow.allocate,
  `CertiLean.Runtime.ExplicitValueContext.SourceBelow.write,
  `CertiLean.Runtime.ExplicitLiteralSourceReady.target_ready,
  `CertiLean.Runtime.explicitLiteralSimulation_exists,
  `CertiLean.Runtime.ExplicitLiteralSourceReady.simulation_exists,
  `CertiLean.Runtime.concreteUSizeSet_simulation,
  `CertiLean.Runtime.concreteScalarSet_simulation,
  `CertiLean.Runtime.ExplicitCodePlan.Simulation.toSourceExec,
  `CertiLean.Runtime.ExplicitCodePlan.Simulation.toTargetExec,
  `CertiLean.Runtime.ExplicitCodePlan.Simulation.resultsRelated,
  `CertiLean.Runtime.ExplicitValueRelation.caseTag?_some_of_isObject,
  `CertiLean.Runtime.ExplicitParamBindPlan.bindParams_exists,
  `CertiLean.Runtime.ExplicitCastPlan.Simulation.toCasesSimulation_nonempty,
  `CertiLean.Runtime.ExplicitArgsPlan.CallReady.toJumpSimulationFromEnv_nonempty,
  `CertiLean.Runtime.ExplicitCodePlan.Composition.toSimulation_nonempty,
  `CertiLean.Runtime.ExplicitCodePlan.Composition.semanticPreservation,
  `CertiLean.Runtime.ExplicitCodePlan.Preserves.semanticPreservation,
  `CertiLean.Runtime.ExplicitCodePlan.PreservationResources.toPreserves,
  `CertiLean.Runtime.ExplicitCodePlan.PreservationResources.semanticPreservation,
  `CertiLean.Runtime.ExplicitBoxingPassRun,
  `CertiLean.Runtime.ExplicitBoxingAuxiliaryDecl.exec,
  `CertiLean.Runtime.ExplicitBoxingWrapperDecl.exec,
  `CertiLean.Runtime.ExplicitBoxingCodeTranslation.semanticPreservation,
  `CertiLean.Runtime.ExplicitBoxingOutputCodeMember.semanticPreservation,
  `CertiLean.Runtime.ExplicitBoxingOutputAuxiliaryMember.exec,
  `CertiLean.Runtime.ExplicitBoxingOutputWrapperMember.exec,
  `CertiLean.Runtime.ExplicitBoxingValidatedDecl.semanticPreservation,
  `CertiLean.Runtime.DeadCodeTrace.ProtectedCertificate.observation,
  `CertiLean.Runtime.UsedLocalDecls.Live,
  `Lean.FVarIdSet,
  `Std.TreeSet,
  `Std.TreeSet.contains,
  `Std.TreeMap,
  `Std.TreeMap.contains,
  `Lean.Name.quickCmp,
  `CertiLean.Runtime.JoinEnv.AgreesOnUsed,
  `CertiLean.Runtime.JoinEnv.AgreesOnUsed.refl,
  `CertiLean.Runtime.JoinEnv.RelatedOnUsed,
  `CertiLean.Runtime.JoinEnv.RelatedOnUsed.of_agrees,
  `CertiLean.Runtime.DeadJoinDeclCompatible,
  `CertiLean.Runtime.DeadJoinDeclCompatible.refl,
  `CertiLean.Runtime.ExecResult.AgreesOnUsedOr.forgetProtected,
  `CertiLean.Runtime.ExecResult.AgreesOnUsedOr,
  `CertiLean.Runtime.ExecResult.AgreesOnUsed,
  `CertiLean.Runtime.State.AgreesOnUsedOr,
  `CertiLean.Runtime.JoinEnv.DeadCompatibleOnUsed.refl,
  `CertiLean.Runtime.State.AgreesOn.refl,
  `CertiLean.Runtime.ExplicitValueRelation.transportTargetHeap,
  `CertiLean.Runtime.ExplicitValueRelation.transportEmbedding,
  `CertiLean.Runtime.ExplicitValueRelation.transport,
  `CertiLean.Runtime.ExplicitStateRelation.forgetTargetLocals,
  `CertiLean.Runtime.ExplicitStateRelation.forgetTargetLocals_extends,
  `CertiLean.Runtime.ExplicitExecResultRelation,
  `CertiLean.Runtime.ExplicitExecResultsRelated,
  `CertiLean.Runtime.ExplicitExecResultsRelated.transportTargetAgrees,
  `CertiLean.Runtime.DeadCodeTrace.ProtectedObservation.refinement,
  `CertiLean.Runtime.ExplicitDeadEliminationEvidence.refinement,
  `CertiLean.Runtime.ExplicitDeadEliminationCertificate.simulate,
  `CertiLean.CompCert.V318.Clight.Positive.toNat_pos,
  `CertiLean.EmitC.Resolve.FunctionSection.context_localName,
  `CertiLean.EmitC.Resolve.FunctionSection.context_localType,
  `CertiLean.EmitC.Resolve.FunctionSection.context_joinInfo,
  `CertiLean.EmitC.UpstreamBridge.reconstructedFileHeader_eq_upstream,
  `CertiLean.EmitC.UpstreamBridge.reconstructedFileFooter_eq_upstream,
  `CertiLean.EmitC.UpstreamBridge.reconstructedWithErrRet_eq_upstream,
  `CertiLean.EmitC.UpstreamBridge.reconstructedEmitMarkPersistent_eq_upstream,
  `CertiLean.EmitC.UpstreamBridge.reconstructedEmitDeclInit_eq_upstream,
  `CertiLean.EmitC.UpstreamBridge.reconstructedEmitInitFn_eq_upstream,
  `CertiLean.EmitC.UpstreamBridge.reconstructedEmitLegacyInitFn_eq_upstream,
  `CertiLean.EmitC.UpstreamBridge.reconstructedEmitMainFnIfNeeded_eq_upstream,
  `CertiLean.EmitC.UpstreamBridge.reconstructedMain_eq_upstream,
  `CertiLean.EmitC.OutputComposition.emitCForDeclsViaBridge_eq,
  `CertiLean.EmitC.Public.FunctionSectionSlice.sound,
  `CertiLean.EmitC.Pipeline.FunctionSectionCertificate.sound,
  `CertiLean.EmitC.Pipeline.FunctionSectionCertificate.directTarget_eq,
  `CertiLean.EmitC.Direct.emitDefinitionList_functionDefinition_mem,
  `CertiLean.EmitC.Direct.emitFunctionSection_functionDefinition_mem,
  `CertiLean.EmitC.ToClight.lowerItems_functionDefinition_mem,
  `CertiLean.EmitC.ToClight.lowerTranslationUnit_functionDefinition_mem,
  `CertiLean.EmitC.Pipeline.FunctionSectionCertificate.emittedFunctionDefinition_mem,
  `CertiLean.EmitC.Pipeline.FunctionSectionCertificate.emittedLoweredFunction_mem,
  `CertiLean.EmitC.Pipeline.FunctionSectionCertificate.output_contains_text,
  `CertiLean.EmitC.Pipeline.FileEnvelopeCertificate.output_eq,
  `CertiLean.EmitC.Pipeline.GeneratedCTranslationUnitCertificate.output_eq,
  `CertiLean.EmitC.Pipeline.GeneratedCTranslationUnitCertificate.sound,
  `CertiLean.EmitC.Pipeline.validateGeneratedCTranslationUnit,
  `CertiLean.EmitC.Program.assemble_definitionNamesNodup,
  `CertiLean.EmitC.Program.assemble_main_eq,
  `CertiLean.EmitC.Program.assemble_loweredDefinition_mem,
  `CertiLean.EmitC.StageTrace.VerifiedStageTrace.output_eq_append,
  `CertiLean.EmitC.StageTrace.certify,
  `CertiLean.EmitC.StageTrace.VerifiedStageTrace.toGeneratedCTranslationUnitCertificate,
  `CertiLean.EmitC.StageTrace.VerifiedStageTrace.sound,
  `CertiLean.EmitC.StageTrace.HasVerifiedStageTrace.sound,
  `CertiLean.EmitC.StageTrace.Pipeline.GeneratedCTranslationUnitCertificate.hasVerifiedStageTrace,
  `CertiLean.EmitC.Instrumented.CheckedStageBuffers.output_eq,
  `CertiLean.EmitC.Instrumented.StateSnapshots.certify,
  `CertiLean.EmitC.Instrumented.CheckedExecution.output_eq,
  `CertiLean.EmitC.Instrumented.certifyExecution,
  `CertiLean.EmitC.InitializationClight.Certificate.sound,
  `CertiLean.EmitC.InitializationClight.certify,
  `CertiLean.EmitC.EntryPointClight.Certificate.sound,
  `CertiLean.EmitC.EntryPointClight.certify,
  `CertiLean.EmitC.Clight.Certificate.initializationAndMain_eq,
  `CertiLean.EmitC.Clight.Certificate.output_eq,
  `CertiLean.EmitC.Clight.Certificate.sound,
  `CertiLean.EmitC.Program.Certificate.definitionNamesNodup,
  `CertiLean.EmitC.Program.Certificate.programMain_eq,
  `CertiLean.EmitC.Program.lowerFunction_parameterCount,
  `CertiLean.EmitC.Program.Certificate.surfaceLoweredFunction_mem,
  `CertiLean.EmitC.Program.Certificate.surfaceAssembledFunction_mem,
  `CertiLean.EmitC.Program.Certificate.emittedFunctionDefinition_mem,
  `CertiLean.EmitC.Program.Certificate.emittedLoweredFunction_mem,
  `CertiLean.EmitC.Program.Certificate.emittedAssembledFunction_mem,
  `CertiLean.EmitC.Program.Certificate.functionResolutionOfMember,
  `CertiLean.EmitC.Program.Certificate.emittedFunctionResolution,
  `CertiLean.EmitC.Program.Certificate.sound,
  `CertiLean.EmitC.Program.ExecutableCertificate.mainFunctionDefinition_mem,
  `CertiLean.EmitC.Program.ExecutableCertificate.mainAssembledFunction_mem,
  `CertiLean.EmitC.Program.ExecutableCertificate.mainFunctionResolution,
  `CertiLean.EmitC.Program.ExecutableCertificate.mainResolutionIdentifier_eq,
  `CertiLean.EmitC.Program.ExecutableCertificate.mainParameterCount,
  `CertiLean.EmitC.Program.ExecutableCertificate.mainFunctionType_ne_standardInitial,
  `CertiLean.EmitC.Program.ExecutableCertificate.not_standardInitialState,
  `CertiLean.CompCert.V318.Clight.Statement.sourceSeq_append_label_ne_skip,
  `CertiLean.CompCert.V318.ClightSemantics.Steps.trans,
  `CertiLean.CompCert.V318.ClightSemantics.AllocateVariables,
  `CertiLean.CompCert.V318.ClightSemantics.AllocateVariables.preservesLookup,
  `CertiLean.CompCert.V318.ClightSemantics.AllocateVariables.lookupOfMember,
  `CertiLean.CompCert.V318.ClightSemantics.AssignmentReadback,
  `CertiLean.CompCert.V318.ClightSemantics.PointerMemoryLaws,
  `CertiLean.CompCert.V318.ClightSemantics.BindParameters,
  `CertiLean.CompCert.V318.ClightSemantics.ParameterValueMember,
  `CertiLean.CompCert.V318.ClightSemantics.BindParameters.preservesDereference,
  `CertiLean.CompCert.V318.ClightSemantics.BindParameters.dereferenceOfMember,
  `CertiLean.CompCert.V318.ClightSemantics.createUndefinedTemps,
  `CertiLean.CompCert.V318.ClightSemantics.bindParameterTemps,
  `CertiLean.CompCert.V318.ClightSemantics.FunctionEntry1,
  `CertiLean.CompCert.V318.ClightSemantics.FunctionEntry1.localLookup,
  `CertiLean.CompCert.V318.ClightSemantics.FunctionEntry1.parameterDereference,
  `CertiLean.CompCert.V318.ClightSemantics.FunctionEntry1.singletonParameterDereference,
  `CertiLean.CompCert.V318.ClightSemantics.FunctionEntry1LocalBlocksInjective,
  `CertiLean.CompCert.V318.ClightSemantics.FunctionEntry1PreexistingBlockDistinctFromLocals,
  `CertiLean.CompCert.V318.ClightSemantics.FunctionEntry1PointerLocalStoresAvailable,
  `CertiLean.CompCert.V318.ClightSemantics.FunctionEntry2,
  `CertiLean.CompCert.V318.ClightSemantics.functionEntry1,
  `CertiLean.CompCert.V318.ClightSemantics.DereferencePreservation.refl,
  `CertiLean.CompCert.V318.ClightSemantics.DereferencePreservation.trans,
  `CertiLean.CompCert.V318.ClightSemantics.AssignmentSeparation.dereferencePreservation,
  `CertiLean.CompCert.V318.ClightSemantics.Steps.sourceSeq_label_head,
  `CertiLean.CompCert.V318.ClightSemantics.Steps.sequence_then,
  `CertiLean.CompCert.V318.ClightSemantics.Steps.sequence_skip_external_call_result_then,
  `CertiLean.CompCert.V318.ClightSemantics.Steps.sequence_skip_external_call_result_assign,
  `CertiLean.CompCert.V318.ClightSemantics.Steps.sequence_skip_return_some,
  `CertiLean.CompCert.V318.ClightSemantics.Steps.goto,
  `CertiLean.EmitC.Direct.natLiteral_shape,
  `CertiLean.EmitC.Direct.ofImpureType_of_isObjectType,
  `CertiLean.EmitC.Direct.Context.local_type_of_isObjectType,
  `CertiLean.EmitC.ToClight.ofTypes_eq_mapM,
  `CertiLean.EmitC.ToClight.freshTemporary_preserves_locals,
  `CertiLean.EmitC.ToClight.lower_global_expression,
  `CertiLean.EmitC.ToClight.lower_global_expression_preserves_state,
  `CertiLean.EmitC.ToClight.lower_single_local_expression_list,
  `CertiLean.EmitC.ToClight.lowerExpr_preservesLocals,
  `CertiLean.EmitC.ToClight.lowerExprList_preservesLocals,
  `CertiLean.EmitC.ToClight.lowerLValue_preservesLocals,
  `CertiLean.EmitC.ToClight.lowerEffect_preservesLocals,
  `CertiLean.EmitC.ToClight.lowerArrayInitializers_preservesLocals,
  `CertiLean.EmitC.ToClight.lowerInitializer_preservesLocals,
  `CertiLean.EmitC.ToClight.lowerExpr_preservesVariables,
  `CertiLean.EmitC.ToClight.lowerExprList_preservesVariables,
  `CertiLean.EmitC.ToClight.lowerLValue_preservesVariables,
  `CertiLean.EmitC.ToClight.lowerEffect_preservesVariables,
  `CertiLean.EmitC.ToClight.lowerArrayInitializers_preservesVariables,
  `CertiLean.EmitC.ToClight.lowerInitializer_preservesVariables,
  `CertiLean.EmitC.ToClight.addDeclaredLocal_preservesVariable,
  `CertiLean.EmitC.ToClight.scoped_preservesVariable,
  `CertiLean.EmitC.ToClight.lowerStatement_preservesVariable,
  `CertiLean.EmitC.ToClight.lowerStatements_preservesVariable,
  `CertiLean.EmitC.ToClight.lowerStatement_preservesLocal,
  `CertiLean.EmitC.ToClight.lowerStatements_preservesLocal,
  `CertiLean.EmitC.ToClight.lower_single_integer_expression_list_preserves_state,
  `CertiLean.EmitC.ToClight.lowerStatements_append,
  `CertiLean.EmitC.ToClight.lowerStatements_cons,
  `CertiLean.EmitC.ToClight.lower_assignment_no_setup,
  `CertiLean.EmitC.ToClight.lower_call_no_setup,
  `CertiLean.EmitC.ToClight.lower_assignment_call_no_setup,
  `CertiLean.EmitC.ToClight.lower_declaration_without_initializer_output,
  `CertiLean.EmitC.ToClight.lower_declaration_without_initializer_resolves_eq,
  `CertiLean.EmitC.ToClight.lower_declaration_resolves_eq,
  `CertiLean.EmitC.ToClight.ExpressionLowersWithoutSetup.local,
  `CertiLean.EmitC.ToClight.ExpressionLowersWithoutSetup.integer,
  `CertiLean.EmitC.ToClight.ExpressionLowersWithoutSetup.subscript,
  `CertiLean.EmitC.ToClight.lower_declaration_expression_decompose,
  `CertiLean.EmitC.ToClight.lower_declaration_expression_no_setup_output,
  `CertiLean.EmitC.ToClight.lower_declaration_without_initializer_preserves_local,
  `CertiLean.EmitC.ToClight.lower_codeDeclarations_erased,
  `CertiLean.EmitC.ToClight.lowerStatements_declaration_member_resolves_eq,
  `CertiLean.EmitC.ToClight.addParameter_resolves_eq,
  `CertiLean.EmitC.ToClight.lowerParameters_member_resolves_eq,
  `CertiLean.EmitC.SemanticBridge.emit_return,
  `CertiLean.EmitC.SemanticBridge.emitLet_oproj_assignment,
  `CertiLean.EmitC.SemanticBridge.emitLet_box_assignment,
  `CertiLean.EmitC.SemanticBridge.emitLet_unbox_assignment,
  `CertiLean.EmitC.SemanticBridge.emitLet_erased_assignment,
  `CertiLean.EmitC.SemanticBridge.emitLet_scalarCtor_assignment,
  `CertiLean.EmitC.SemanticBridge.ctorAllocation_call,
  `CertiLean.EmitC.SemanticBridge.emitLet_referenceCtor_statements,
  `CertiLean.EmitC.SemanticBridge.emit_jump,
  `CertiLean.EmitC.SemanticBridge.lower_local_return,
  `CertiLean.EmitC.SemanticBridge.lower_single_local_return,
  `CertiLean.EmitC.SemanticBridge.lower_void_call,
  `CertiLean.EmitC.SemanticBridge.lower_single_void_call,
  `CertiLean.EmitC.SemanticBridge.lower_goto,
  `CertiLean.EmitC.SemanticBridge.lowerStatements_goto,
  `CertiLean.EmitC.SemanticBridge.emitBoxedArgumentEntry_noSetup,
  `CertiLean.EmitC.SemanticBridge.lower_emitBoxedArgumentEntry_scalarStore,
  `CertiLean.EmitC.SemanticBridge.lower_emitBoxedArgumentEntry_storeShape,
  `CertiLean.EmitC.SemanticBridge.lower_emitBoxedArgumentEntry_storeShape_fromArgument,
  `CertiLean.EmitC.SemanticBridge.BoxedArgumentEntryLowering.ofSuccess,
  `CertiLean.EmitC.SemanticBridge.BoxedArgumentEntryStoreLowering.ofLowering,
  `CertiLean.EmitC.SemanticBridge.BoxedArgumentListStoreLowering.ofLowering,
  `CertiLean.EmitC.SemanticBridge.BoxedArgumentListStoreLowering.destinationMembers,
  `CertiLean.EmitC.SemanticBridge.BoxedArgumentDestinationMembers.mono,
  `CertiLean.EmitC.SemanticBridge.boxedArgumentListLowering_of_success,
  `CertiLean.EmitC.SemanticBridge.boxedArgumentDeclarations_lowering,
  `CertiLean.EmitC.SemanticBridge.emitFunctionDefinition_boxed_body,
  `CertiLean.EmitC.SemanticBridge.emitFunctionDefinition_boxed_parameters,
  `CertiLean.EmitC.SemanticBridge.StatementPrefixExecution.nil,
  `CertiLean.EmitC.SemanticBridge.StatementPrefixExecution.cons,
  `CertiLean.EmitC.SemanticBridge.StatementPrefixExecution.prependScalarStore,
  `CertiLean.EmitC.SemanticBridge.StatementPrefixExecution.prependAssignment,
  `CertiLean.EmitC.SemanticBridge.StatementPrefixExecution.prependVoidExternalCall,
  `CertiLean.EmitC.SemanticBridge.StatementPrefixExecution.prependConstructorSetter,
  `CertiLean.EmitC.SemanticBridge.BoxedArgumentListExecution.nil,
  `CertiLean.EmitC.SemanticBridge.BoxedArgumentListExecution.cons,
  `CertiLean.EmitC.SemanticBridge.BoxedArgumentListExecution.ofBoxedArgumentDeclarations,
  `CertiLean.EmitC.SemanticBridge.ctorSetStatements_eq_mapM,
  `CertiLean.EmitC.SemanticBridge.ConstructorSetterExecution.nil,
  `CertiLean.EmitC.SemanticBridge.ConstructorSetterExecution.cons,
  `CertiLean.EmitC.SemanticBridge.ConstructorSetterExecution.ctorSetStatements,
  `CertiLean.EmitC.SemanticBridge.StatementPrefixExecution.prependExternalCallAssignment,
  `CertiLean.EmitC.SemanticBridge.JumpTargetExecution.lowering,
  `CertiLean.EmitC.SemanticBridge.JumpTargetExecution.targetExecution,
  `CertiLean.EmitC.SemanticBridge.lower_declareVariables_erased,
  `CertiLean.EmitC.SemanticBridge.lower_emitCode_body_components,
  `CertiLean.EmitC.SemanticBridge.lower_emitCode_body_shape,
  `CertiLean.EmitC.SemanticBridge.GeneratedCodeBodySimulation.bodyShape,
  `CertiLean.EmitC.ToClight.addParameter_result,
  `CertiLean.EmitC.ToClight.lowerParameters_member_result,
  `CertiLean.EmitC.ToClight.lowerParameters_singleton_result,
  `CertiLean.EmitC.SemanticBridge.lowerFunction_parameters,
  `CertiLean.EmitC.SemanticBridge.lowerFunction_variables,
  `CertiLean.EmitC.SemanticBridge.GeneratedFunctionJoinPlacement.functionParameters,
  `CertiLean.EmitC.SemanticBridge.GeneratedFunctionJoinPlacement.parameterMemberInFunction,
  `CertiLean.EmitC.SemanticBridge.GeneratedFunctionJoinPlacement.parameterMemberResolves_eq,
  `CertiLean.EmitC.SemanticBridge.GeneratedFunctionJoinPlacement.boxedParameter,
  `CertiLean.EmitC.SemanticBridge.GeneratedFunctionJoinPlacement.boxedFunctionParameters,
  `CertiLean.EmitC.SemanticBridge.GeneratedFunctionJoinPlacement.parameterMemberResolvesAtBasicBlock_eq,
  `CertiLean.EmitC.SemanticBridge.GeneratedFunctionJoinPlacement.parameterLocalBindingCertificate,
  `CertiLean.EmitC.SemanticBridge.GeneratedFunctionJoinPlacement.boxedParameterLocalBindingCertificate,
  `CertiLean.EmitC.SemanticBridge.GeneratedFunctionJoinPlacement.boxedParameterValueCertificate,
  `CertiLean.EmitC.SemanticBridge.GeneratedFunctionJoinPlacement.boxedOuterEmission,
  `CertiLean.EmitC.SemanticBridge.GeneratedFunctionPrefixExecution.ofBoxedOuter,
  `CertiLean.EmitC.SemanticBridge.GeneratedFunctionPrefixExecution.ofBoxedArgumentDeclarations,
  `CertiLean.EmitC.SemanticBridge.GeneratedFunctionPrefixExecution.ofEmittedBoxedFunction,
  `CertiLean.EmitC.SemanticBridge.GeneratedFunctionPrefixExecution.targetExecution,
  `CertiLean.EmitC.SemanticBridge.GeneratedFunctionPrefixExecution.bodyExecution,
  `CertiLean.EmitC.SemanticBridge.GeneratedFunctionPrefixExecution.internalFunctionExecution,
  `CertiLean.EmitC.SemanticBridge.GeneratedLocalValueCertificate.transport,
  `CertiLean.EmitC.SemanticBridge.GeneratedLocalValueCertificate.preservedByOtherAssignment,
  `CertiLean.EmitC.SemanticBridge.GeneratedLocalValueCertificate.ofAssignment,
  `CertiLean.EmitC.SemanticBridge.GeneratedLocalValueCertificate.evalBoxedArgumentRight,
  `CertiLean.EmitC.SemanticBridge.GeneratedLocalBindingCertificate.parameterValueCertificate,
  `CertiLean.EmitC.SemanticBridge.BoxedArgumentEntryLowering.statementLowering,
  `CertiLean.EmitC.SemanticBridge.BoxedArgumentListExecution.consParameterStore,
  `CertiLean.EmitC.Direct.binderName_ne_boxedArguments,
  `CertiLean.CompCert.V318.ClightSemantics.CastedValue.cast,
  `CertiLean.EmitC.RuntimeRefinement.loweredEmittedNatLiteral_eq,
  `CertiLean.EmitC.RuntimeRefinement.boxedArgumentEntry_natLiteralSupported,
  `CertiLean.EmitC.RuntimeRefinement.boxedArgumentEntry_indexExpression_eq,
  `CertiLean.EmitC.RuntimeRefinement.boxedArgumentEntry_elementType,
  `CertiLean.EmitC.RuntimeRefinement.boxedArgumentsBindingType,
  `CertiLean.EmitC.RuntimeRefinement.boxedArgumentBindingType,
  `CertiLean.EmitC.RuntimeRefinement.boxedArgumentEntry_destinationIdentifier_ne,
  `CertiLean.EmitC.RuntimeRefinement.evalBoxedArgumentEntryIndex,
  `CertiLean.EmitC.RuntimeRefinement.CompCertLp64GeneratedPointerAdditionLaws.toGeneratedPointerAdditionLaws,
  `CertiLean.EmitC.RuntimeRefinement.CompCertGeneratedPointerAdditionLaws.boxedArgumentEntry,
  `CertiLean.EmitC.RuntimeRefinement.CompCertV318BoxedEntryLaws,
  `CertiLean.EmitC.RuntimeRefinement.consParameterStoreWithEmittedIndex,
  `CertiLean.EmitC.RuntimeRefinement.consParameterStoreWithCompCertPointerAddition,
  `CertiLean.EmitC.RuntimeRefinement.consParameterStoreWithCompCertCastedValue,
  `CertiLean.EmitC.RuntimeRefinement.consGeneratedParameterStore,
  `CertiLean.EmitC.RuntimeRefinement.InitializedBoxedArgumentArray.preservedByPointerAssignment,
  `CertiLean.EmitC.RuntimeRefinement.GeneratedBoxedArgumentDestinationLocals.ofDestinationMembers,
  `CertiLean.EmitC.RuntimeRefinement.GeneratedBoxedArgumentDestinationLocals.existsStoreResources,
  `CertiLean.EmitC.RuntimeRefinement.GeneratedBoxedArgumentDestinationLocals.existsExecutionResourcesOfSingletonFunctionEntry,
  `CertiLean.EmitC.RuntimeRefinement.GeneratedBoxedArgumentStoreResources.memoryResources,
  `CertiLean.EmitC.RuntimeRefinement.GeneratedBoxedArgumentStoreResources.memoryResourcesWithPointerLaws,
  `CertiLean.EmitC.RuntimeRefinement.GeneratedBoxedArgumentStoreResources.memoryResourcesOfSingletonFunctionEntry,
  `CertiLean.EmitC.RuntimeRefinement.GeneratedBoxedArgumentStoreResources.memoryResourcesOfFunctionEntry1,
  `CertiLean.EmitC.RuntimeRefinement.GeneratedBoxedArgumentMemoryResources.executionResources,
  `CertiLean.EmitC.RuntimeRefinement.GeneratedBoxedArgumentMemoryResources.emittedExecutionResources,
  `CertiLean.EmitC.RuntimeRefinement.GeneratedBoxedArgumentExecutionResources.execution,
  `CertiLean.EmitC.RuntimeRefinement.GeneratedBoxedArgumentExecutionResources.emittedFunctionPrefix,
  `CertiLean.EmitC.RuntimeRefinement.GeneratedBoxedArgumentExecutionResources.emittedInternalFunctionExecution,
  `CertiLean.EmitC.RuntimeRefinement.GeneratedBoxedArgumentStoreResources.emittedExecutionResources,
  `CertiLean.EmitC.RuntimeRefinement.GeneratedBoxedArgumentStoreResources.emittedInternalFunctionExecution,
  `CertiLean.EmitC.SemanticBridge.emitSwitchArms_selectAlt?_some,
  `CertiLean.EmitC.SemanticBridge.SwitchArmsLowering.of_lowerArms,
  `CertiLean.EmitC.SemanticBridge.SwitchArmsLowering.selectSwitch,
  `CertiLean.EmitC.SemanticBridge.SwitchArmsLowering.cons_head,
  `CertiLean.EmitC.SemanticBridge.selectedSwitchArmLowering,
  `CertiLean.EmitC.SemanticBridge.caseAlternativesUseSwitch,
  `CertiLean.EmitC.SemanticBridge.emitCaseAlternatives_switch,
  `CertiLean.EmitC.SemanticBridge.emitCases_switch,
  `CertiLean.EmitC.SemanticBridge.selectAlt?_twoConstructors,
  `CertiLean.EmitC.SemanticBridge.selectAlt?_constructorDefault,
  `CertiLean.EmitC.SemanticBridge.emitCaseAlternatives_twoConstructors,
  `CertiLean.EmitC.SemanticBridge.emitCaseAlternatives_constructorDefault,
  `CertiLean.EmitC.SemanticBridge.emitCases_twoConstructors,
  `CertiLean.EmitC.SemanticBridge.emitCases_constructorDefault,
  `CertiLean.EmitC.SemanticBridge.emitCode_codeBlock,
  `CertiLean.EmitC.SemanticBridge.OptimizedIfLowering.of_lowerStatement,
  `CertiLean.EmitC.SemanticBridge.lower_optimizedIf_codeBlocks,
  `CertiLean.EmitC.SemanticBridge.lower_switch,
  `CertiLean.EmitC.SemanticBridge.lowerStatements_singleton,
  `CertiLean.EmitC.SemanticBridge.GeneratedCodeBodySimulation.loweredBody_eq,
  `CertiLean.EmitC.SemanticBridge.optimizedIfExecution,
  `CertiLean.EmitC.SemanticBridge.switchExecution,
  `CertiLean.EmitC.SemanticBridge.emitTag_object,
  `CertiLean.EmitC.SemanticBridge.emitTag_scalar,
  `CertiLean.EmitC.SemanticBridge.BasicBlockSimulation.optimizedCases,
  `CertiLean.EmitC.SemanticBridge.BasicBlockSimulation.switchCases,
  `CertiLean.EmitC.SemanticBridge.BasicBlockSimulation.emittedSwitchCases,
  `CertiLean.EmitC.SemanticBridge.BasicBlockSimulation.optimizedTwoConstructorCases,
  `CertiLean.EmitC.SemanticBridge.BasicBlockSimulation.optimizedConstructorDefaultCases,
  `CertiLean.EmitC.SemanticBridge.JumpLabelPlacement.ofLoweredGeneratedFunction,
  `CertiLean.EmitC.SemanticBridge.GeneratedFunctionJoinPlacement.toJumpLabelPlacement,
  `CertiLean.EmitC.SemanticBridge.BasicBlockSimulation.joinPoint,
  `CertiLean.EmitC.SemanticBridge.BasicBlockSimulation.prependStatements,
  `CertiLean.EmitC.SemanticBridge.BasicBlockSimulation.prependStatement,
  `CertiLean.EmitC.SemanticBridge.BasicBlockSimulation.ordinaryLet,
  `CertiLean.EmitC.SemanticBridge.BasicBlockSimulation.ordinaryLetExternalCallVariableAssignment,
  `CertiLean.EmitC.SemanticBridge.BasicBlockSimulation.erasedExternalCall,
  `CertiLean.EmitC.SemanticBridge.BasicBlockSimulation.scalarConstructorExternalCall,
  `CertiLean.EmitC.SemanticBridge.BasicBlockSimulation.referenceConstructor,
  `CertiLean.EmitC.SemanticBridge.BasicBlockSimulation.referenceConstructorFromPrefix,
  `CertiLean.EmitC.SemanticBridge.BasicBlockSimulation.referenceConstructorExternalAllocation,
  `CertiLean.EmitC.SemanticBridge.BasicBlockSimulation.referenceConstructorExternalCalls,
  `CertiLean.EmitC.SemanticBridge.BasicBlockSimulation.unreachableExternalCall,
  `CertiLean.EmitC.SemanticBridge.BasicBlockSimulation.jump,
  `CertiLean.EmitC.SemanticBridge.BasicBlockSimulation.jumpResolved,
  `CertiLean.EmitC.SemanticBridge.returnSimulation,
  `CertiLean.EmitC.RuntimeRefinement.ofType_unsignedInt,
  `CertiLean.EmitC.RuntimeRefinement.ConcreteScalarCaseValueRelation.tagRelation,
  `CertiLean.EmitC.RuntimeRefinement.ConcreteCaseTagRelation.ofObjectTagValue,
  `CertiLean.EmitC.RuntimeRefinement.concreteCaseValueRefinement,
  `CertiLean.EmitC.RuntimeRefinement.ConcreteObjectCaseRelations.caseValueRefinement,
  `CertiLean.EmitC.RuntimeRefinement.LeanObjectTagExternalLaws.toExternalContract,
  `CertiLean.EmitC.RuntimeRefinement.uint64_toUInt32_toNat_eq,
  `CertiLean.EmitC.RuntimeRefinement.CompCertUnsignedCaseOperatorLaws.toOperatorContract,
  `CertiLean.EmitC.RuntimeRefinement.CaseRuntimeRefinement.ofComponents_roundtrip,
  `CertiLean.EmitC.RuntimeRefinement.concreteCaseRuntimeRefinement,
  `CertiLean.EmitC.RuntimeRefinement.concreteExternalCaseRuntimeRefinementOfObjectLaws,
  `CertiLean.EmitC.RuntimeRefinement.NatLiteralTargetSupport.lp64,
  `CertiLean.EmitC.RuntimeRefinement.NatLiteralTargetSupport.llp64,
  `CertiLean.EmitC.RuntimeRefinement.NatLiteralTargetSupport.ilp32,
  `CertiLean.EmitC.RuntimeRefinement.emittedNatLiteralSupported_of_emission,
  `CertiLean.EmitC.RuntimeRefinement.emittedNatLiteralSupported_lp64_lt,
  `CertiLean.EmitC.RuntimeRefinement.emittedNatLiteralClightExpr_lp64,
  `CertiLean.EmitC.RuntimeRefinement.emittedNatLiteralValue_lp64,
  `CertiLean.EmitC.RuntimeRefinement.CompCertLp64CaseOperatorLaws.toUnsignedCaseOperatorLaws,
  `CertiLean.EmitC.RuntimeRefinement.evalEmittedNatLiteral,
  `CertiLean.EmitC.RuntimeRefinement.lowerEmittedNatLiteral,
  `CertiLean.EmitC.RuntimeRefinement.lowerTagEquality,
  `CertiLean.EmitC.RuntimeRefinement.natBEq_eq_decide,
  `CertiLean.EmitC.RuntimeRefinement.lowerObjectTagCall,
  `CertiLean.EmitC.RuntimeRefinement.InternalCalleeExecution,
  `CertiLean.EmitC.ToClight.FreshTemporaryCertificate.lower,
  `CertiLean.EmitC.ToClight.declarationType_kind_variable,
  `CertiLean.EmitC.LeanObjectTagClight.unboxFunction_type,
  `CertiLean.EmitC.LeanObjectTagClight.pointerTagFunction_type,
  `CertiLean.EmitC.LeanObjectTagClight.UnboxBodyExecution.evaluation,
  `CertiLean.EmitC.LeanObjectTagClight.PointerTagBodyExecution.evaluation,
  `CertiLean.EmitC.LeanObjectTagClight.TaggedScalarOperatorExecution.unboxBody,
  `CertiLean.EmitC.LeanObjectTagClight.ConcreteScalarHelperExecutions.toScalarHelperExecutions,
  `CertiLean.EmitC.LeanObjectTagClight.ConcreteHeapHelperExecutions.toHeapHelperExecutions,
  `CertiLean.EmitC.LeanObjectTagClight.TaggedScalarExecutionFrames.toConcreteHelpers,
  `CertiLean.EmitC.LeanObjectTagClight.scalarExecution,
  `CertiLean.EmitC.LeanObjectTagClight.heapExecution,
  `CertiLean.EmitC.LeanObjectTagClight.ConcreteScalarHelperExecutions.callee,
  `CertiLean.EmitC.LeanObjectTagClight.ConcreteHeapHelperExecutions.callee,
  `CertiLean.EmitC.LeanObjectTagClight.TaggedScalarExecutionFrames.callee,
  `CertiLean.EmitC.InternalFunctionExecution.Resolution.evaluation,
  `CertiLean.EmitC.LeanObjectTagClight.GlobalFundefResolution.evaluation,
  `CertiLean.EmitC.LeanObjectTagClight.ProgramGlobalEnvironmentLaws.internalDefinitionResolution,
  `CertiLean.EmitC.LeanObjectTagClight.ProgramGlobalEnvironmentLaws.functionDereference,
  `CertiLean.EmitC.LeanObjectTagClight.ProgramGlobalEnvironmentLaws.resolveFunctionMember,
  `CertiLean.EmitC.LeanObjectTagClight.ProgramGlobalEnvironmentLaws.toProgramGlobalEnvironment,
  `CertiLean.EmitC.LeanObjectTagClight.ProgramGlobalEnvironmentLaws.toProgramGlobalEnvironmentOfAssembly,
  `CertiLean.EmitC.LeanObjectTagClight.ProgramGlobalEnvironment.isScalarResolution,
  `CertiLean.EmitC.LeanObjectTagClight.ProgramGlobalEnvironment.unboxResolution,
  `CertiLean.EmitC.LeanObjectTagClight.ProgramGlobalEnvironment.pointerTagResolution,
  `CertiLean.EmitC.LeanObjectTagClight.lowerLeanObjectPointer,
  `CertiLean.EmitC.LeanObjectTagClight.lowerObjectTagFunction,
  `CertiLean.EmitC.AdaptedHeader.isScalarFundef_type,
  `CertiLean.EmitC.AdaptedHeader.isScalar_steps,
  `CertiLean.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer.call_deterministic,
  `CertiLean.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer.spec,
  `CertiLean.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer.boolValue_zero,
  `CertiLean.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer.objectTagHeapCallee,
  `CertiLean.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer.taggedOperators,
  `CertiLean.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer.objectTagTaggedCallee,
  `CertiLean.EmitC.RuntimeRefinement.RefinedConstructorSetterExecution.targetExecution,
  `CertiLean.EmitC.RuntimeRefinement.RefinedConstructorSetterExecution.runtimeSteps,
  `CertiLean.EmitC.RuntimeRefinement.ConstructorSetterSteps.stateRelation_and_valueRelation,
  `CertiLean.EmitC.RuntimeRefinement.RefinedReferenceConstructorCallExecution.stateRelation_and_valueRelation,
  `CertiLean.EmitC.RuntimeRefinement.referenceConstructorRefinedExternalCalls,
  `CertiLean.EmitC.RuntimeRefinement.RefinedJumpAssignmentExecution.targetExecution,
  `CertiLean.EmitC.RuntimeRefinement.RefinedJumpAssignmentExecution.emission,
  `CertiLean.EmitC.RuntimeRefinement.RefinedJumpAssignmentExecution.sourceBinding,
  `CertiLean.EmitC.RuntimeRefinement.RefinedJumpAssignmentExecution.stateRelation,
  `CertiLean.EmitC.RuntimeRefinement.erasedArgumentLowering_preserves_locals,
  `CertiLean.EmitC.RuntimeRefinement.RefinedJumpExecution.targetExecution,
  `CertiLean.EmitC.RuntimeRefinement.jumpRefinedAssignments,
  `CertiLean.EmitC.Correspondence.SupportedType.surface_ne_void,
  `CertiLean.EmitC.Correspondence.SupportedType.render_eq_cType,
  `CertiLean.EmitC.Correspondence.integerLiteral_render,
  `CertiLean.EmitC.Correspondence.scalarSizeExpression_render,
  `CertiLean.EmitC.Correspondence.offsetExpression_render,
  `CertiLean.EmitC.Readiness.ContextCoversGlobals.requireFunction_exists,
  `CertiLean.EmitC.Readiness.LetValueSelfCallReady.ofFap,
  `CertiLean.EmitC.Readiness.CodeSelfCallsReady.letValue,
  `CertiLean.Passes.ToImpureReadiness.checkDeclaration_sound,
  `CertiLean.Passes.ToImpureReadiness.DeclarationCertificate.codeSelfCallsReady,
  `CertiLean.Passes.ToImpureReadiness.certifyLetValue,
  `CertiLean.Passes.ToImpureReadiness.certifyAlternatives,
  `CertiLean.Passes.ToImpureReadiness.certifyAlternative,
  `CertiLean.Passes.ToImpureReadiness.certifyCases,
  `CertiLean.Passes.ToImpureReadiness.certifyCode,
  `CertiLean.Passes.ToImpureReadiness.certifyDeclaration,
  `CertiLean.EmitC.RuntimeRefinement.TailCallReadinessCertificate.ofCodeSelfCallsReady,
  `CertiLean.EmitC.RuntimeRefinement.TailCallReadinessCertificate.ofDeclarationCertificate,
  `CertiLean.EmitC.RuntimeRefinement.TailCallReadinessCertificate.triplesReady,
  `CertiLean.EmitC.RuntimeRefinement.BufferedTailDeclarationHeadResources.erased,
  `CertiLean.EmitC.RuntimeRefinement.BufferedTailDeclarationStatementResources.toExecution,
  `CertiLean.EmitC.RuntimeRefinement.BufferedTailDeclarationStatementResources.preserveEarlier,
  `CertiLean.EmitC.RuntimeRefinement.BufferedTailDeclarationStatementResources.reads,
  `CertiLean.EmitC.RuntimeRefinement.selfTailCallBufferedFromValidatedImpureDeclaration,
  `CertiLean.EmitC.RecursiveSimulation.BasicBlockSuccessor.Resources.ordinaryLet,
  `CertiLean.EmitC.RecursiveSimulation.BasicBlockSuccessor.Resources.externalCall,
  `CertiLean.EmitC.RecursiveSimulation.BasicBlockSuccessor.Resources.nonpersistentIncrement,
  `CertiLean.EmitC.RecursiveSimulation.BasicBlockSuccessor.Resources.usizeSet,
  `CertiLean.EmitC.RecursiveSimulation.BasicBlockSuccessor.Resources.scalarSet,
  `CertiLean.EmitC.RecursiveSimulation.BasicBlockSuccessor.Resources.persistentIncrement,
  `CertiLean.EmitC.RecursiveSimulation.BasicBlockSuccessor.Resources.persistentDecrement,
  `CertiLean.EmitC.RecursiveSimulation.BasicBlockSuccessor.Resources.toSimulation,
  `CertiLean.EmitC.RecursiveSimulation.BasicBlockJump.Resources.toSimulation,
  `CertiLean.EmitC.RecursiveSimulation.BasicBlockDerivation.selfTail,
  `CertiLean.EmitC.RecursiveSimulation.BasicBlockDerivation.jump,
  `CertiLean.EmitC.RecursiveSimulation.BasicBlockDerivation.cases,
  `CertiLean.EmitC.RecursiveSimulation.BasicBlockDerivation.return,
  `CertiLean.EmitC.RecursiveSimulation.BasicBlockDerivation.unreachable,
  `CertiLean.EmitC.RecursiveSimulation.BasicBlockDerivation.joinPoint,
  `CertiLean.EmitC.RecursiveSimulation.BasicBlockDerivation.successor,
  `CertiLean.EmitC.AssembledSimulation.selectedGlobalFunctionResolution,
  `CertiLean.EmitC.SemanticBridge.GeneratedLocalBindingCertificate.ofResolution,
  `CertiLean.EmitC.DeclarationSimulation.GeneratedFunctionStartPrefixExecution.targetExecution,
  `CertiLean.EmitC.DeclarationSimulation.GeneratedFunctionStartPrefixExecution.bodyExecution,
  `CertiLean.EmitC.DeclarationSimulation.GeneratedFunctionStartPrefixExecution.internalFunctionExecution,
  `CertiLean.EmitC.DeclarationSimulation.EmittedFunctionStartPlacement.existsBoxedExecutionResourcesWithCompCertMemoryLaws,
  `CertiLean.EmitC.DeclarationSimulation.GeneratedCodeBodySimulation.alignsWithEmittedFunctionStart,
  `CertiLean.EmitC.DeclarationSimulation.GeneratedFunctionStartPlacement.ofEmittedFunctionStart,
  `CertiLean.EmitC.DeclarationSimulation.EmittedFunctionStartPlacement.internalExecutionConstructedWithCompCertMemoryLaws,
  `CertiLean.EmitC.DeclarationAssembledSimulation.AssembledDeclarationExecution.sourceExecution,
  `CertiLean.EmitC.DeclarationAssembledSimulation.AssembledDeclarationExecution.resultRelated,
  `CertiLean.EmitC.DeclarationAssembledSimulation.EmittedFunctionStartPlacement.emittedAssembledDeclarationExecution,
  `CertiLean.EmitC.ProgramSimulation.EmittedDeclarationOccurrence.selection,
  `CertiLean.EmitC.ProgramSimulation.EmittedFunctionStartPlacement.emittedProgramDeclarationExecution,
  `CertiLean.EmitC.EntryAdapter.MainOccurrence.select,
  `CertiLean.EmitC.EntryAdapter.MainOccurrence.parameterCount,
  `CertiLean.EmitC.EntryAdapter.Certificate.wrapperFunctionType,
  `CertiLean.EmitC.EntryAdapter.Certificate.definitionNamesNodup,
  `CertiLean.EmitC.EntryAdapter.Certificate.wrapperResolution,
  `CertiLean.EmitC.EntryAdapter.Certificate.mainResolution,
  `CertiLean.EmitC.EntryAdapter.Certificate.wrapperFunctionEntry,
  `CertiLean.EmitC.EntryAdapter.Certificate.standardWholeProgramExecution,
  `CertiLean.EmitC.GeneratedMain.sourceBody_eq_mainDefinition,
  `CertiLean.EmitC.GeneratedMain.StatementChain.ofLowering,
  `CertiLean.EmitC.GeneratedMain.StatementChain.lowering,
  `CertiLean.EmitC.GeneratedMain.BodyLowering.ofChain,
  `CertiLean.EmitC.GeneratedMain.addParameter_decompose,
  `CertiLean.EmitC.GeneratedMain.lowerParameters_two_decompose,
  `CertiLean.EmitC.GeneratedMain.lowerFunction_decompose,
  `CertiLean.EmitC.GeneratedMain.Certificate.nonempty,
  `CertiLean.EmitC.GeneratedMain.Certificate.bodyLowering,
  `CertiLean.EmitC.GeneratedMain.Certificate.parametersLowering,
  `CertiLean.EmitC.GeneratedMain.Certificate.functionParameters,
  `CertiLean.EmitC.GeneratedMain.Certificate.functionBody,
  `CertiLean.EmitC.GeneratedMain.Certificate.callingConvention,
  `CertiLean.EmitC.GeneratedMain.Certificate.returnType,
  `CertiLean.EmitC.GeneratedMain.Certificate.evaluateWrapperArguments,
  `CertiLean.EmitC.GeneratedMainSimulation.InitializationPrefixLoweringData.nonempty,
  `CertiLean.EmitC.GeneratedMainSimulation.InitializationPrefixLoweringData.suffix_ne_skip,
  `CertiLean.EmitC.GeneratedMainSimulation.ResolvedVoidCallResources.steps,
  `CertiLean.EmitC.GeneratedMainSimulation.ResolvedCallAssignmentResources.steps,
  `CertiLean.EmitC.GeneratedMainSimulation.ResolvedSequentialCallAssignmentResources.steps,
  `CertiLean.EmitC.GeneratedMainSimulation.ReturnResultExitCodeLoweringData.thenStatement_eq_named,
  `CertiLean.EmitC.GeneratedMainSimulation.ReturnResultExitCodeExecutionResources.steps,
  `CertiLean.EmitC.GeneratedMainSimulation.RunAfterInitializationPathResources.steps,
  `CertiLean.EmitC.GeneratedMainSimulation.ReturnResultPathResources.steps,
  `CertiLean.EmitC.GeneratedMainSimulation.InitializationPrefixExecutionResources.statementPrefix,
  `CertiLean.EmitC.GeneratedMainSimulation.InitializationPrefixExecutionResources.functionBody_eq,
  `CertiLean.EmitC.GeneratedMainSimulation.InitializationPrefixExecutionResources.generatedMainExecution,
  `CertiLean.EmitC.GeneratedMainSimulation.GeneratedMainSuffixExecutionResources.steps,
  `CertiLean.EmitC.GeneratedMainSimulation.GeneratedMainBodyExecutionResources.steps,
  `CertiLean.EmitC.GeneratedMainSimulation.GeneratedMainInternalExecutionResources.steps,
  `CertiLean.EmitC.GeneratedMainSimulation.AdaptedProgramExecutionResources.executeMain,
  `CertiLean.EmitC.GeneratedMainSimulation.AdaptedProgramExecutionResources.standardWholeProgramExecution,
  `CertiLean.CompCert.V318.BackendBridge.Star.ofClightSteps,
  `CertiLean.CompCert.V318.BackendBridge.Terminates.ofClightSteps,
  `CertiLean.EmitC.BackendComposition.adaptedProgramClightTerminates,
  `CertiLean.CompCert.V318.ClightSemantics.LocalAllocator.Total,
  `CertiLean.CompCert.V318.ClightSemantics.ByValueType,
  `CertiLean.CompCert.V318.ClightSemantics.ByValueAssignmentLaws,
  `CertiLean.CompCert.V318.ClightSemantics.ByValueLocalStoreAvailable,
  `CertiLean.CompCert.V318.ClightSemantics.AllocateVariables.nonempty,
  `CertiLean.CompCert.V318.ClightSemantics.FunctionEntry1MemoryLaws,
  `CertiLean.EmitC.ToClight.scoped_preservesVariables,
  `CertiLean.EmitC.ToClight.DeclarationFreeStatement.lowering_preservesVariables,
  `CertiLean.EmitC.ToClight.addParameter_preservesVariables,
  `CertiLean.EmitC.ToClight.lower_declaration_without_initializer_variables_eq,
  `CertiLean.EmitC.ToClight.lower_declaration_expression_variables_eq,
  `CertiLean.EmitC.GeneratedMainSimulation.certificate_parameterState_variables_eq,
  `CertiLean.EmitC.GeneratedMainSimulation.InitializationPrefixLoweringData.afterFinalizeTaskManager_variables_eq,
  `CertiLean.EmitC.GeneratedMainSimulation.GeneratedMainVariableLoweringData.nonempty,
  `CertiLean.EmitC.GeneratedMainSimulation.GeneratedMainVariableLoweringData.allocationNamesNodup,
  `CertiLean.EmitC.GeneratedMainSimulation.GeneratedMainAllocationResources.namesNodup,
  `CertiLean.EmitC.GeneratedMainSimulation.GeneratedMainFunctionEntryResources.nonempty,
  `CertiLean.EmitC.GeneratedMainSimulation.GeneratedMainFunctionEntryResources.entry,
  `CertiLean.EmitC.GeneratedMainSimulation.CompCertV318ProcessEntryLaws,
  `CertiLean.EmitC.GeneratedMainSimulation.CompCertV318ProcessEntryLaws.invocation,
  `CertiLean.EmitC.GeneratedMainSimulation.AdaptedProgramExecutionResources.invocationLaws,
  `CertiLean.EmitC.Simulation.PinnedResultRelation,
  `CertiLean.EmitC.Simulation.PinnedResultRelation.resultRelated,
  `CertiLean.EmitC.Simulation.UniversalBodyCorrespondence,
  `CertiLean.EmitC.Simulation.BodyCertificate.resultRelated,
  `CertiLean.EmitC.Simulation.GeneratedCodeBodySimulation.ofNoDeclarationsOrJoins,
  `CertiLean.EmitC.Simulation.ReturnLeafResources.simulation,
  `CertiLean.EmitC.Simulation.ReturnLeafResources.recursive,
  `CertiLean.EmitC.Simulation.ReturnBodyResources.toBodyCertificate,
  `CertiLean.EmitC.Simulation.ReturnResourceProvider.toUniversalBodyProvider,
  `CertiLean.EmitC.Simulation.UnreachableLeafResources.simulation,
  `CertiLean.EmitC.Simulation.UnreachableLeafResources.recursive,
  `CertiLean.EmitC.Simulation.UnreachableBodyResources.toBodyCertificate,
  `CertiLean.EmitC.Simulation.UnreachableResourceProvider.toUniversalBodyProvider,
  `CertiLean.EmitC.Simulation.emittedProgramDeclarationExecutionOfSourceExecution,
  `CertiLean.EmitC.Simulation.RecursiveSimulationExistence.successor,
  `CertiLean.Runtime.model_persistent_increment_state_eq,
  `CertiLean.EmitC.Simulation.parameterExpression_type,
  `CertiLean.EmitC.Simulation.generatedLocal_byValue_of_impureType,
  `CertiLean.EmitC.Simulation.JumpParameterAssignment.ofScalarStore,
  `CertiLean.EmitC.Simulation.JumpScalarStore.toParameterAssignment,
  `CertiLean.EmitC.Simulation.JumpScalarStore.castLocal,
  `CertiLean.EmitC.Simulation.EmittedProgressiveJumpArgumentsExecution.sourceBinding,
  `CertiLean.EmitC.Simulation.EmittedProgressiveJumpArgumentsExecution.finalStateRelation,
  `CertiLean.EmitC.Readiness.JumpArgumentTypesReady.fvarHead,
  `CertiLean.EmitC.Readiness.JumpArgumentTypesReady.erasedHeadEmission,
  `CertiLean.EmitC.Readiness.sameImpureSurfaceType_eq,
  `CertiLean.EmitC.Readiness.sameImpureSurfaceType_self_of_emission,
  `CertiLean.EmitC.Readiness.validateFunctionSection_sound,
  `CertiLean.EmitC.Simulation.JumpArgumentResourceLaws.execute,
  `CertiLean.EmitC.Simulation.arguments_size_eq_of_bindParams,
  `CertiLean.EmitC.Simulation.JumpEdgeSetup.ofArgumentResources,
  `CertiLean.EmitC.Simulation.JumpEdgeSetup.bodyEntry,
  `CertiLean.EmitC.Simulation.JumpBodyPlacement.toTargetExecution,
  `CertiLean.EmitC.Simulation.JumpEdgeSetup.toJumpEdgeResources,
  `CertiLean.EmitC.Simulation.JumpEdgeProvider.toJumpEdgeLaw,
  `CertiLean.EmitC.Direct.Context.objectLocal_certificate,
  `CertiLean.EmitC.OwnershipIncrement.emissionCertificate_of_emission,
  `CertiLean.EmitC.OwnershipIncrement.loweringCertificate_of_emission,
  `CertiLean.EmitC.SetTag.loweringCertificate_of_emission,
  `CertiLean.EmitC.USizeSet.loweringCertificate_of_emission,
  `CertiLean.EmitC.ScalarSet.loweringCertificate_of_emission,
  `CertiLean.EmitC.Delete.loweringCertificate_of_emission,
  `CertiLean.EndToEnd.NameText.toString_eq,
  `CertiLean.EmitC.Mangle.name_eq,
  `CertiLean.EmitC.Mangle.moduleInitializationFunctionName_eq,
  `CertiLean.EmitC.Simulation.BodyCertificate.internalExecution,
  `CertiLean.CompCert.V318.Concrete.Runtime.AllocationRootRuntimeInvariant.ofFunctionEntry,
  `CertiLean.CompCert.V318.Concrete.Runtime.SourceStateTyped.afterLet,
  -- Scalar switches on a byte, `colorCode` and `pick`.
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.scalarSwitchSimulation,
  -- Optimized ifs on a byte, bodies of lets and ifs, `choose`.
  `CertiLean.CompCert.V318.Concrete.Runtime.AllocationLexicalEntry.casesSelected,
  `CertiLean.CompCert.V318.Concrete.Runtime.AllocationEntryRelation.selectedCase,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.selectedCase,
  `CertiLean.CompCert.V318.Concrete.Runtime.uint8Condition,
  `CertiLean.CompCert.V318.Concrete.Runtime.lowerExpr_uint8Condition,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.uint8Tag,
  `CertiLean.CompCert.V318.Concrete.Runtime.CasesLineReady.emitJoinPoints_eq,
  `CertiLean.CompCert.V318.Concrete.Runtime.CasesLineReady.ofStraightLine,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.casesLineRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRoot.body_of_casesLine,
  -- Object-tag ifs through `lean_obj_tag` under `IsScalarRuntimeLayer.extend`, `isSome'`.
  -- These declarations take `IsScalarRuntimeLayer.Call` as a
  -- hypothesis or structure field; it is not an axiom.
  `CertiLean.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer.tagFieldOffset_of_layout,
  `CertiLean.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer.ObjectTagSlice.tagFieldOffset,
  `CertiLean.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer.tagRead_lt,
  `CertiLean.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer.cast_tag_uint8,
  `CertiLean.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer.cast_uint8_uint32,
  `CertiLean.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer.ObjectTagSlice.objectTagEntry,
  `CertiLean.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer.objectTagEntryTemps_parameter,
  `CertiLean.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer.pointerTagBody,
  `CertiLean.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer.taggedFrames,
  `CertiLean.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer.clight1ObjectTagFunction_body,
  `CertiLean.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer.clight1_objectTag_heap_steps,
  `CertiLean.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer.clight1_objectTag_scalar_steps,
  `CertiLean.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer.tagRead_preserved,
  `CertiLean.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer.exists_clight1PointerTagExecution,
  `CertiLean.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer.exists_clight1UnboxExecution,
  `CertiLean.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer.taggedWord_readback,
  `CertiLean.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer.exists_clight1ObjectTagHeapCallee,
  `CertiLean.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer.exists_clight1ObjectTagTaggedCallee,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.preserveTarget,
  `CertiLean.CompCert.V318.Concrete.Runtime.exists_equal_uint32_literal,
  `CertiLean.CompCert.V318.Concrete.Runtime.exists_clight1ObjectTagCallee,
  `CertiLean.CompCert.V318.Concrete.Runtime.exists_objectTagCondition,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.objectTagIfSimulation,
  `CertiLean.CompCert.V318.Concrete.Runtime.objectSource,
  `CertiLean.CompCert.V318.Concrete.Runtime.objectArgument,
  `CertiLean.CompCert.V318.Concrete.Runtime.exists_objectArgument_allocation,
  `CertiLean.CompCert.V318.Concrete.Runtime.AllocationStateRelation.ofSameHeap,
  `CertiLean.CompCert.V318.Concrete.Runtime.AllocationStateRelation.reserveFrontier,
  `CertiLean.CompCert.V318.Concrete.Runtime.functionEntry1_frame,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedFunctionStateRelation.ofSingleObject,
  `CertiLean.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer.compositeEnvironment_objectComposite,
  `CertiLean.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer.clight1ObjectTagSlice_of_certificate,
  `CertiLean.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer.objectTag_identifier,
  `CertiLean.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer.leanObjectType_eq_objectType,
  `CertiLean.EmitC.GeneratedMain.InlineRuntimeHeaderClight.buildWitness_nonempty,
  `CertiLean.EmitC.GeneratedMain.InlineRuntimeHeaderClight.initializationBoundaryCertificate_of_build,
  `CertiLean.EmitC.GeneratedMain.InlineRuntimeHeaderClight.boxCertificate_of_build,
  `CertiLean.EmitC.GeneratedMain.InlineRuntimeHeaderClight.externalBoundaryCertificate_of_build,
  `CertiLean.EmitC.GeneratedMain.InlineRuntimeHeaderClight.literalCertificate_of_build,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.objectTagIfStraightLineRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRoot.body_of_objectTagStraightLine,
  `CertiLean.EndToEnd.IsSome.execution,
  -- Switch bodies: switches on bytes in cases-line bodies, `classify`.
  `CertiLean.CompCert.V318.Concrete.Runtime.CasesLineReady.scalarSwitch,
  -- lean.h constructor headers and blocks, the explicit-boxing and layout checkers.
  `CertiLean.CompCert.V318.Concrete.Runtime.extractBitfield_setHeaderTagOther,
  `CertiLean.CompCert.V318.Concrete.Runtime.extractBitfield_packedConstructorHeader,
  `CertiLean.CompCert.V318.Concrete.Runtime.le_alignObjectSize,
  `CertiLean.CompCert.V318.Concrete.Runtime.alignObjectSize_emod,
  `CertiLean.CompCert.V318.Concrete.Runtime.constructorAllocationBytes_le_blockBytes,
  `CertiLean.CompCert.V318.Concrete.Runtime.eight_le_constructorAllocationBytes,
  `CertiLean.CompCert.V318.Concrete.Runtime.exists_constructorBlockMemory,
  `CertiLean.CompCert.V318.Concrete.Runtime.constructorBlockMemory_nextBlock,
  `CertiLean.CompCert.V318.Concrete.Runtime.constructorBlockMemory_preservesExistingBlocks,
  `CertiLean.CompCert.V318.Concrete.Runtime.constructorBlockMemory_validAccess,
  `CertiLean.CompCert.V318.Concrete.Runtime.constructorBlockMemory_currentPermission,
  `CertiLean.CompCert.V318.Concrete.Runtime.constructorBlockMemory_sizeFieldRead,
  `CertiLean.CompCert.V318.Concrete.Runtime.constructorBlockMemory_lastWordRead,
  `CertiLean.CompCert.V318.Concrete.Runtime.constructorBlockMemory_of_aligned,
  `CertiLean.CompCert.V318.Concrete.Runtime.ConstructorAllocationMemoryCore.exists_blockMemory,
  `CertiLean.CompCert.V318.Concrete.Runtime.ConstructorAllocationMemory.exists_stores,
  `CertiLean.CompCert.V318.Concrete.Runtime.ConstructorAllocationMemory.exists_transition,
  `CertiLean.CompCert.V318.Concrete.Runtime.ConstructorAllocationMemory.preservesExistingBlocks,
  `CertiLean.CompCert.V318.Concrete.Runtime.ConstructorAllocationMemory.validAccess_nextBlock,
  `CertiLean.CompCert.V318.Concrete.Runtime.ConstructorAllocationMemory.currentPermission_nextBlock,
  `CertiLean.CompCert.V318.Concrete.Runtime.ConstructorAllocationMemory.objectFieldWritable,
  `CertiLean.CompCert.V318.Concrete.Runtime.ConstructorAllocationMemory.scalarSuffixWritable,
  `CertiLean.CompCert.V318.Concrete.Runtime.ConstructorAllocationMemory.referenceCountRead,
  `CertiLean.CompCert.V318.Concrete.Runtime.ConstructorAllocationMemory.headerRead,
  `CertiLean.CompCert.V318.Concrete.Runtime.ConstructorAllocationMemory.lastWordRead,
  `CertiLean.CompCert.V318.Concrete.Runtime.ConstructorAllocationMemory.tagRead,
  `CertiLean.CompCert.V318.Concrete.Runtime.AllocatingBoxedScalar.blockBytes_eq,
  `CertiLean.CompCert.V318.Concrete.Runtime.AllocatingBoxedScalar.header_eq,
  `CertiLean.CompCert.V318.Concrete.Runtime.BoxedScalarAllocationMemory.exists_transition,
  `CertiLean.CompCert.V318.Concrete.Runtime.BoxedScalarAllocationMemory.headerRead,
  `CertiLean.CompCert.V318.Concrete.Runtime.BoxedScalarAllocationMemory.currentPermission_nextBlock,
  `CertiLean.CompCert.V318.Concrete.Runtime.BoxedScalarAllocationMemory.tagRead,
  `CertiLean.CompCert.V318.Concrete.Runtime.optionSome_allocationBytes,
  `CertiLean.CompCert.V318.Concrete.Runtime.optionSome_blockBytes,
  `CertiLean.CompCert.V318.Concrete.Runtime.optionSome_sizeField,
  `CertiLean.CompCert.V318.Concrete.Runtime.optionSome_header,
  `CertiLean.checkExplicitBoxingDecl,
  `CertiLean.validateExplicitBoxingInput_sound,
  `CertiLean.checkCtorLayout,
  `CertiLean.validateCtorLayout_sound,
  -- cases tags from the alternatives' constructors, `mixed`.
  `CertiLean.CasesReady.selectAlt?_ctorAlt,
  -- runtime layers included in a generic runtime, the data runtime,
  -- and exact bodies from a recursive simulation of the root code.
  `CertiLean.CompCert.V318.Concrete.Runtime.ConstructorRuntimeLayer.includes_extend,
  `CertiLean.CompCert.V318.Concrete.Runtime.ConstructorRuntimeLayer.Includes.lift,
  `CertiLean.CompCert.V318.Concrete.Runtime.ConstructorRuntimeLayer.extend_eq_of_includes,
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarBoxingRuntimeLayer.includes_extend,
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarBoxingRuntimeLayer.Includes.lift,
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarBoxingRuntimeLayer.extend_eq_of_includes,
  `CertiLean.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer.includes_extend,
  `CertiLean.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer.Includes.lift,
  `CertiLean.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer.extend_eq_of_includes,
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarSetRuntimeLayer.includes_extend,
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarSetRuntimeLayer.Includes.lift,
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarSetRuntimeLayer.extend_eq_of_includes,
  `CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.includes_extend,
  `CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.Includes.lift,
  `CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.extend_eq_of_includes,
  `CertiLean.CompCert.V318.Concrete.Runtime.externalUnion_eq_of_included,
  `CertiLean.CompCert.V318.Concrete.Runtime.includes_externalUnion,
  `CertiLean.CompCert.V318.Concrete.Runtime.Includes.lift,
  `CertiLean.CompCert.V318.Concrete.Runtime.Includes.externalUnion_eq,
  `CertiLean.CompCert.V318.Concrete.Runtime.ConstructorRuntimeLayer.call_transported,
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarBoxingRuntimeLayer.call_transported,
  `CertiLean.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer.call_transported,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureRuntimeLayer.call_transported,
  `CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.call_transported,
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarSetRuntimeLayer.call_transported,
  `CertiLean.CompCert.V318.Concrete.Runtime.DataRuntimeIncludes.lift,
  `CertiLean.CompCert.V318.Concrete.Runtime.DataRuntimeIncludes.dataRuntime,
  -- decrement refinement
  `CertiLean.Runtime.withConcreteReferenceEffects_refines,
  `CertiLean.Runtime.DecrementRefinement.decrement_preserves_read,
  `CertiLean.Runtime.DecrementRefinement.persistent_state_eq,
  -- reference-count runtime layer transitions
  `CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.exists_incrementMemory,
  -- keepOpt certificates
  `CertiLean.EndToEnd.KeepOpt.programCertificate,
  `CertiLean.EndToEnd.KeepOpt.header_eq,
  `CertiLean.EndToEnd.KeepOpt.checked_input,
  `CertiLean.EndToEnd.KeepOpt.ownershipHeader,
  `CertiLean.EndToEnd.KeepOpt.lowered_body,
  `CertiLean.EndToEnd.KeepOpt.function_mem,
  -- data runtime header
  `CertiLean.EmitC.GeneratedMain.DataRuntimeHeaderClight.boxCertificate_of_build,
  `CertiLean.EmitC.GeneratedMain.DataRuntimeHeaderClight.literalCertificate_of_build,
  `CertiLean.EmitC.GeneratedMain.DataRuntimeHeaderClight.inlineBoundaryCertificate_of_build,
  `CertiLean.EmitC.GeneratedMain.DataRuntimeHeaderClight.ownershipCertificate_of_build,
  `CertiLean.EmitC.GeneratedMain.DataRuntimeHeaderClight.releaseBoundaryCertificate_of_build,
  `CertiLean.EmitC.GeneratedMain.DataRuntimeHeaderClight.buildWitness_nonempty,
  `CertiLean.EmitC.GeneratedMain.DataRuntimeHeaderClight.lp64Header_eq,
  -- reference-count increment step
  `CertiLean.CompCert.V318.Concrete.Runtime.ConstructorRelation.store_int32_zero,
  `CertiLean.CompCert.V318.Concrete.Runtime.AllocationStateRelation.increment,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedFunctionStateRelation.increment,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.afterIncrement,
  -- keepOpt end to end
  `CertiLean.EndToEnd.KeepOpt.entryCounts,
  `CertiLean.EndToEnd.KeepOpt.rootInvariant,
  `CertiLean.EndToEnd.KeepOpt.locatedRoot,
  `CertiLean.EndToEnd.KeepOpt.bodyCertificate,
  `CertiLean.EndToEnd.KeepOpt.execution,
  `CertiLean.EndToEnd.KeepOpt.exists_sourceExecution,
  `CertiLean.EndToEnd.KeepOpt.returns,
  -- dropExport certificate
  `CertiLean.EndToEnd.DropExport.programCertificate,
  `CertiLean.EndToEnd.DropExport.header_eq,
  `CertiLean.EndToEnd.DropExport.checked_input,
  `CertiLean.EndToEnd.DropExport.headerCertificates,
  `CertiLean.EndToEnd.DropExport.releaseHeader,
  `CertiLean.EndToEnd.DropExport.lowered_body,
  `CertiLean.EndToEnd.DropExport.function_mem,
  -- heap images at a function entry.
  `CertiLean.CompCert.V318.Concrete.Runtime.ConstructorAllocationMemory.unique,
  `CertiLean.CompCert.V318.Concrete.Runtime.ConstructorImage.allocate,
  `CertiLean.CompCert.V318.Concrete.Runtime.ConstructorImage.allocate_transition,
  `CertiLean.CompCert.V318.Concrete.Runtime.storeObjectFields,
  `CertiLean.CompCert.V318.Concrete.Runtime.HeapImage.source,
  `CertiLean.CompCert.V318.Concrete.Runtime.HeapImage.target,
  `CertiLean.CompCert.V318.Concrete.Runtime.HeapImage.WellFormed,
  `CertiLean.CompCert.V318.Concrete.Runtime.HeapImage.length_targetFrom,
  `CertiLean.CompCert.V318.Concrete.Runtime.HeapImage.length_target,
  `CertiLean.CompCert.V318.Concrete.Runtime.PendingConstructorRelationCore.advanceObjectFields,
  `CertiLean.CompCert.V318.Concrete.Runtime.HeapImage.exists_stateRelation_targetFrom,
  `CertiLean.CompCert.V318.Concrete.Runtime.HeapImage.exists_stateRelation,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedFunctionStateRelation.ofHeapImage,
  `CertiLean.CompCert.V318.Concrete.Runtime.objectImage,
  `CertiLean.CompCert.V318.Concrete.Runtime.objectImage_wellFormed,
  `CertiLean.CompCert.V318.Concrete.Runtime.objectSource_eq,
  `CertiLean.CompCert.V318.Concrete.Runtime.objectArgument_eq,
  -- constructor field projection and tagged UInt32 unbox callees.
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedFunctionStateRelation.objectProjection,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedFunctionStateRelation.objectProjectionAssignment,
  `CertiLean.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Layout.objectPointerIndex,
  `CertiLean.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Represented.Projection.objectGetField,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedFunctionStateRelation.objectProjection_objectGet,
  `CertiLean.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Scalar.taggedPointerCast,
  `CertiLean.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Scalar.taggedShift,
  `CertiLean.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Scalar.untaggedLongCast,
  `CertiLean.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Scalar.untaggedUInt32ResultCast,
  `CertiLean.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Represented.ObjectTag.unboxTagged,
  `CertiLean.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Represented.Inline.unboxUInt32Tagged,
  `CertiLean.CompCert.V318.Concrete.Runtime.BlockAllocation.ValueRelation.unboxUInt32,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedFunctionStateRelation.unboxUInt32Assignment,
  -- located entries after a helper-call let.
  `CertiLean.Runtime.ObjectProjection.isObject_of_wellFormed,
  `CertiLean.CompCert.V318.Concrete.Runtime.LetCallOutcome.decayArray_localExpr,
  `CertiLean.CompCert.V318.Concrete.Runtime.LetCallOutcome.capturedRead,
  `CertiLean.CompCert.V318.Concrete.Runtime.LetCallOutcome.afterCapturedReads,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.afterLetCall,
  -- object projection lets in recursive simulations.
  `CertiLean.CompCert.V318.Concrete.Runtime.isTailCall_let_oproj,
  `CertiLean.CompCert.V318.Concrete.Runtime.ofType_objectPointer_generatedMain,
  `CertiLean.CompCert.V318.Concrete.Runtime.lowerObjectFunction_generatedMain,
  `CertiLean.CompCert.V318.Concrete.Runtime.objectProjectionLowering,
  `CertiLean.CompCert.V318.Concrete.Runtime.objectProjectionArguments,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedValueType.of_isObject,
  -- runtime layers included in a generic runtime, the data runtime,
  -- exact bodies from a recursive simulation of the root code, and the
  -- reference-constructor and scalar-boxing let steps of recursive simulations.
  `CertiLean.CompCert.V318.Concrete.Runtime.isTailCall_let_constructor,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.referenceConstructorLetRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.isTailCall_let_box,
  `CertiLean.CompCert.V318.Concrete.Runtime.SourceStateTyped.afterBox,
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarBoxingAssignmentExecution.targetStepsAt,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.boxLetRecursive,
  -- the reference count and header word of represented constructor blocks.
  `CertiLean.CompCert.V318.Concrete.Runtime.ConstructorHeaderRelation.ofAgreesAt,
  `CertiLean.CompCert.V318.Concrete.Runtime.ConstructorHeaderRelation.transport,
  `CertiLean.CompCert.V318.Concrete.Runtime.ConstructorHeaderRelation.assignOther,
  `CertiLean.CompCert.V318.Concrete.Runtime.ConstructorHeaderRelation.objectFieldAssignment,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedConstructorBlockRelation.objectField,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedConstructorBlockRelation.assignOther,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedConstructorBlockRelation.ofAgreesAt,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedConstructorBlockRelation.transport,
  `CertiLean.CompCert.V318.Concrete.Runtime.BoxedScalarAllocationMemory.referenceCountRead,
  -- bodies with constructors and scalar boxing.
  `CertiLean.CompCert.V318.Concrete.Runtime.DataLineReady.emitJoinPoints_eq,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.dataLineRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRoot.body_of_dataLine,
  -- `m_other` from the header word, and the data relation of object-only blocks.
  `CertiLean.CompCert.V318.Concrete.Runtime.extractBitfield_otherByte_setHeaderTagOther,
  `CertiLean.CompCert.V318.Concrete.Runtime.extractBitfield_otherByte_packedConstructorHeader,
  `CertiLean.CompCert.V318.Concrete.Runtime.ConstructorHeaderRelation.otherRead,
  -- source typing after constructor, projection and `isShared` lets.
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedValueType.ofEvalLet,
  -- scalar and `size_t` setter stores keep a represented constructor block.
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarSetRuntimeLayer.scalarOffset_intOfNat,
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarSetRuntimeLayer.usizeOffset_intOfNat,
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarSetRuntimeLayer.scalarAssignment_store,
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarSetRuntimeLayer.usizeAssignment_store,
  `CertiLean.CompCert.V318.Concrete.Runtime.ConstructorRelation.storeBeyondObjectFields,
  `CertiLean.CompCert.V318.Concrete.Runtime.ConstructorHeaderRelation.storeBeyondHeader,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedConstructorBlockRelation.storeBeyondObjectFields,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedConstructorBlockRelation.scalarAssignment,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedConstructorBlockRelation.usizeAssignment,
  -- counted reference-count increment and decrement, and Clight1 lean_dec_ref
  `CertiLean.Runtime.RefCount.IncrementFits.mono,
  `CertiLean.Runtime.RefCount.IncrementFits.increment,
  `CertiLean.Runtime.RefCount.Encodes.incRefN_of_incrementFits,
  `CertiLean.CompCert.V318.Concrete.Runtime.DecRef.CountAt.unique,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedConstructorBlockRelation.store_int32_zero_of_ne,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedConstructorBlockRelation.withReferences,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedConstructorBlockRelation.storeCount,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedConstructorHeapRelation.increment,
  `CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.IncrementMemory.nextBlock_eq,
  `CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.IncrementMemory.validAccess_eq,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsReady.increment,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedLocatedRecursive.of_locatedRecursive,
  `CertiLean.EndToEnd.KeepOpt.returns_count,
  -- byte readback, constructor scalar area, setter bodies and locations
  `CertiLean.CompCert.V318.Concrete.Memory.setCells_inside,
  `CertiLean.CompCert.V318.Concrete.Memory.decode_byte,
  `CertiLean.CompCert.V318.Concrete.Memory.State.load_int8Unsigned_store,
  `CertiLean.CompCert.V318.Concrete.Memory.bytesOfNat_uint32,
  `CertiLean.CompCert.V318.Concrete.Memory.bytesOfNat_uint64,
  `CertiLean.CompCert.V318.Concrete.Memory.bytesOfNat_uint16,
  `CertiLean.CompCert.V318.Concrete.Memory.bytesOfNat_uint8,
  `CertiLean.CompCert.V318.Concrete.Runtime.ConstructorScalarRelation.toDataRelation,
  `CertiLean.CompCert.V318.Concrete.Runtime.BytesRead.none,
  `CertiLean.CompCert.V318.Concrete.Runtime.WordsRead.none,
  `CertiLean.CompCert.V318.Concrete.Runtime.BytesRead.store,
  `CertiLean.CompCert.V318.Concrete.Runtime.WordsRead.store,
  `CertiLean.CompCert.V318.Concrete.Runtime.WordsRead.storeWord,
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarInitRun.read,
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarInitRun.blockRelation,
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarInitRun.scalarRelation,
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarInitRun.dataRelation,
  `CertiLean.CompCert.V318.Concrete.Runtime.writeBytes,
  `CertiLean.CompCert.V318.Concrete.Runtime.ConstructorScalarRelation.scalarAssignment,
  `CertiLean.CompCert.V318.Concrete.Runtime.ConstructorScalarRelation.usizeAssignment,
  `CertiLean.CompCert.V318.Concrete.Runtime.dataOffset_add_scaledOffset,
  `CertiLean.CompCert.V318.Concrete.Runtime.scalarLocation_evalLValue,
  `CertiLean.CompCert.V318.Concrete.Runtime.usizeLocation_evalLValue,
  `CertiLean.CompCert.V318.Concrete.Runtime.scalarLocation_evalLValue_scalarOffset,
  `CertiLean.CompCert.V318.Concrete.Runtime.usizeLocation_evalLValue_fieldOffset,
  `CertiLean.CompCert.V318.Concrete.Runtime.scalarSetter_steps,
  `CertiLean.CompCert.V318.Concrete.Runtime.usizeSetter_steps,
  -- the UInt32 unbox step of recursive generated-body simulations, object `cases` with
  -- recursively simulated arms, and the closed example `getOr0` (object entry, oproj, unbox).
  `CertiLean.CompCert.V318.Concrete.Runtime.isTailCall_let_unbox,
  `CertiLean.CompCert.V318.Concrete.Runtime.UnboxEvaluation.tagged_of_uint32,
  `CertiLean.CompCert.V318.Concrete.Runtime.SourceStateTyped.surfaceType_of_tagged,
  `CertiLean.CompCert.V318.Concrete.Runtime.ofType_uint32_generatedMain,
  `CertiLean.CompCert.V318.Concrete.Runtime.lowerUnboxUInt32Function_generatedMain,
  `CertiLean.CompCert.V318.Concrete.Runtime.unboxUInt32Lowering,
  `CertiLean.CompCert.V318.Concrete.Runtime.unboxUInt32Argument,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.objectTagIfLocatedRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRoot.body_of_objectTagRecursive,
  `CertiLean.EndToEnd.GetOr0.execution,
  `CertiLean.CompCert.V318.Concrete.Runtime.writeBytes_eq_replaceRange,
  `CertiLean.CompCert.V318.Concrete.Runtime.withScalarBytes_payload,
  -- Boolean equality of free-variable identifiers is lawful.
  `CertiLean.instLawfulBEqFVarId,
  -- the top half (CertiLean.Source): adequacy, guard soundness, checks, the pinned
  -- model and its extern contracts, the negative results, answer_clight and the isEven checks.
  `CertiLean.Source.closedCall_prim,
  `CertiLean.Source.closedCall_body,
  `CertiLean.Source.exec_mono,
  `CertiLean.Source.adequacy,
  `CertiLean.Source.adequacy_body,
  `CertiLean.Source.adequacy_at,
  `CertiLean.Source.Guard.check_sound,
  `CertiLean.Source.Check.wf,
  `CertiLean.Source.Check.root_returns,
  `CertiLean.Source.verifiedDecide,
  `CertiLean.Source.wp_let_lit,
  `CertiLean.Source.wp_let_fap,
  `CertiLean.Source.wp_cases,
  `CertiLean.Source.wp_return,
  `CertiLean.Source.wp_jp,
  `CertiLean.Source.wp_jmp,
  `CertiLean.Source.Model.natLiteral_contract,
  `CertiLean.Source.Model.Prim.frame,
  `CertiLean.Source.Model.Prim.mem_primNames,
  `CertiLean.Source.Model.natAdd_contract,
  `CertiLean.Source.Model.natSub_contract,
  `CertiLean.Source.Model.natMul_contract,
  `CertiLean.Source.Model.natDecEq_contract,
  `CertiLean.Source.Model.natDecLt_contract,
  `CertiLean.Source.Model.natDecLe_contract,
  `CertiLean.Source.Model.Certificate.topHalf,
  `CertiLean.Source.Negative.dup_not_det,
  `CertiLean.Source.Negative.v1_unsound,
  `CertiLean.Source.Negative.v2_rejects,
  `CertiLean.Source.Negative.negAbi_check,
  `CertiLean.Source.Negative.v2_rejects_check,
  `CertiLean.Source.Answer.answer_source,
  `CertiLean.Source.Answer.answer_clight,
  `CertiLean.Source.Corpus.IsEvenCheck.program10_guard,
  `CertiLean.Source.Corpus.IsEvenCheck.program7_guard,
  `CertiLean.Source.Corpus.IsEvenCheck.step_isEven,
  `CertiLean.Source.Corpus.ArithCheck.step_count,
  `CertiLean.Source.Corpus.ArithCheck.step_sumTo,
  `CertiLean.Source.Corpus.ArithCheck.programCount10_guard,
  `CertiLean.Source.Corpus.ArithCheck.programCount0_guard,
  `CertiLean.Source.Corpus.ArithCheck.programSumTo100_guard,
  -- Clight1 lean_internal_get_rc, lean_internal_sub_rc and lean_dec_ref executions, and
  -- the source non-final decrement paired with its count write and with the lean_dec_ref call.
  `CertiLean.EmitC.GeneratedMain.Clight1Execution.RefCount.getRcFunction_body,
  `CertiLean.EmitC.GeneratedMain.Clight1Execution.RefCount.subRcFunction_body,
  `CertiLean.EmitC.GeneratedMain.Clight1Execution.RefCount.decRefFunction_body,
  `CertiLean.EmitC.GeneratedMain.Clight1Execution.RefCount.getRcFunction_type,
  `CertiLean.EmitC.GeneratedMain.Clight1Execution.RefCount.subRcFunction_type,
  `CertiLean.EmitC.GeneratedMain.Clight1Execution.RefCount.externalUnaryVoid_type,
  `CertiLean.EmitC.GeneratedMain.Clight1Execution.RefCount.objectArgumentList,
  `CertiLean.EmitC.GeneratedMain.Clight1Execution.RefCount.ReferenceCountRead.objectDereference,
  `CertiLean.EmitC.GeneratedMain.Clight1Execution.RefCount.ReferenceCountRead.lvalue,
  `CertiLean.EmitC.GeneratedMain.Clight1Execution.RefCount.ReferenceCountRead.evaluation,
  `CertiLean.EmitC.GeneratedMain.Clight1Execution.RefCount.GetRcExecution.callee,
  `CertiLean.EmitC.GeneratedMain.Clight1Execution.RefCount.SubRcExecution.step,
  `CertiLean.EmitC.GeneratedMain.Clight1Execution.RefCount.SubRcExecution.steps,
  `CertiLean.EmitC.GeneratedMain.Clight1Execution.RefCount.SubRcExecution.callee,
  `CertiLean.EmitC.GeneratedMain.Clight1Execution.RefCount.DecRefPrefixExecution.conditionEvaluation,
  `CertiLean.EmitC.GeneratedMain.Clight1Execution.RefCount.DecRefPrefixExecution.callSteps,
  `CertiLean.EmitC.GeneratedMain.Clight1Execution.RefCount.DecRefDecrementExecution.steps,
  `CertiLean.EmitC.GeneratedMain.Clight1Execution.RefCount.DecRefDecrementExecution.callee,
  `CertiLean.EmitC.GeneratedMain.Clight1Execution.RefCount.InnerTestExecution.conditionEvaluation,
  `CertiLean.EmitC.GeneratedMain.Clight1Execution.RefCount.InnerTestExecution.callSteps,
  `CertiLean.EmitC.GeneratedMain.Clight1Execution.RefCount.DecRefZeroExecution.steps,
  `CertiLean.EmitC.GeneratedMain.Clight1Execution.RefCount.DecRefZeroExecution.callee,
  `CertiLean.EmitC.GeneratedMain.Clight1Execution.RefCount.DecRefColdExecution.steps,
  `CertiLean.EmitC.GeneratedMain.Clight1Execution.RefCount.DecRefColdExecution.callee,
  `CertiLean.CompCert.V318.Concrete.Runtime.DecRef.referenceCountFieldOffset,
  `CertiLean.CompCert.V318.Concrete.Runtime.DecRef.CountAt.of_preservesExistingBlocks,
  `CertiLean.CompCert.V318.Concrete.Runtime.DecRef.exists_getRcExecution,
  `CertiLean.Runtime.RefCount.IncrementFits.decrementNonfinal,
  `CertiLean.Runtime.RefCount.Encodes.decrementNonfinal_of_decRef,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedConstructorHeapRelation.decrement,
  `CertiLean.CompCert.V318.Concrete.Runtime.AllocationStateRelation.decrement,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsReady.decrement,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedFunctionStateRelation.decrement,
  `CertiLean.CompCert.V318.Concrete.Memory.State.PreservesExistingBlocks.storeExisting,
  `CertiLean.CompCert.V318.Concrete.Runtime.DecRef.signedIntReadback,
  `CertiLean.CompCert.V318.Concrete.Runtime.DecRef.exists_subRcExecution,
  `CertiLean.CompCert.V318.Concrete.Runtime.DecRef.exists_decRefDecrementExecution,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsReady.preserveTarget,
  -- duplicates merged into their home modules
  `CertiLean.bindParams_length_eq_of_some,
  -- sset and uset across the source heap
  `CertiLean.CompCert.V318.Concrete.Runtime.length_writeBytes,
  `CertiLean.CompCert.V318.Concrete.Runtime.withUSizeField_payload,
  `CertiLean.CompCert.V318.Concrete.Runtime.withScalarBytes_header,
  `CertiLean.CompCert.V318.Concrete.Runtime.withUSizeField_header,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedConstructorBlockRelation.ofLengths,
  `CertiLean.CompCert.V318.Concrete.Runtime.ConstructorScalarRelation.ofAgreesAt,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedConstructorScalarHeapRelation,
  `CertiLean.CompCert.V318.Concrete.Runtime.BlockEmbedding.ne_of_heapBelow,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedConstructorHeapRelation.scalarSet,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedConstructorHeapRelation.usizeSet,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedConstructorScalarHeapRelation.scalarSet,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedConstructorScalarHeapRelation.usizeSet,
  `CertiLean.CompCert.V318.Concrete.Runtime.ValueRelation.encode_storedBytes,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedConstructorScalarHeapRelation.ofScalarSet,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedConstructorScalarHeapRelation.ofUSizeSet,
  `CertiLean.CompCert.V318.Concrete.Runtime.AllocationStateRelation.scalarSet,
  `CertiLean.CompCert.V318.Concrete.Runtime.AllocationStateRelation.usizeSet,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedFunctionStateRelation.scalarSet,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedFunctionStateRelation.usizeSet,
  `CertiLean.CompCert.V318.Concrete.Runtime.AllocationLexicalEntry.decrementNext,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.afterDecrement,
  `CertiLean.EmitC.GeneratedMain.Clight1Execution.RefCount.decRefFunction_type,
  `CertiLean.EmitC.GeneratedMain.Clight1Execution.RefCount.decFunction_body,
  `CertiLean.EmitC.GeneratedMain.Clight1Execution.RefCount.DecHeapExecution.steps,
  `CertiLean.EmitC.GeneratedMain.Clight1Execution.RefCount.DecHeapExecution.callee,
  `CertiLean.CompCert.V318.Concrete.Runtime.DecRef.exists_decHeapExecution,
  -- the certificate constructors from the emitter's checks (translation unit,
  -- complete Clight unit, complete program).
  `CertiLean.EmitC.Pipeline.GeneratedCTranslationUnitCertificate.ofChecks,
  `CertiLean.EmitC.Clight.Certificate.ofChecks,
  `CertiLean.EmitC.Program.Certificate.ofChecks,
  -- declarations named like a modeled extern are rejected.
  `CertiLean.Source.Negative.clashProgram_check,
  `CertiLean.Source.Negative.clash_not_det,
  -- determinism of the closed relation of guard-accepted programs on the concrete model
  -- (`Program.det`), and the observation step `Model.Certificate.sound` that replaces
  -- `Check.sound`.
  `CertiLean.Source.closedCall_cases,
  `CertiLean.selectAlt?_mem,
  `CertiLean.Source.eq_of_mem_of_name_eq,
  `CertiLean.Source.evalLet_fap_inv,
  `CertiLean.Source.evalLet_agree,
  `CertiLean.Source.exec_agree,
  `CertiLean.Source.closedCall_det,
  `CertiLean.Source.Program.closedCall_det,
  `CertiLean.Source.Model.NatRep.unique,
  `CertiLean.Source.Model.Prim.det,
  `CertiLean.Source.Model.literal_det,
  `CertiLean.Source.Program.det,
  `CertiLean.Source.Model.Certificate.sound,
  -- corpus checks on recorded Lean 4.35 output (RC-off configuration): `pow3 5 = 243`,
  -- `2 ≤ count 3 ∧ count 3 < 5`, `subOne (addOne (2 ^ 64)) = 2 ^ 64` and `evenM 7 = false`.
  `CertiLean.Source.Corpus.Pow3Check.step_pow3,
  `CertiLean.Source.Corpus.Pow3Check.programPow3_guard,
  `CertiLean.Source.Corpus.ArithCheck.step_addOne,
  `CertiLean.Source.Corpus.ArithCheck.step_subOne,
  `CertiLean.Source.Corpus.ArithCheck.programCountBounds_guard,
  `CertiLean.Source.Corpus.ArithCheck.programSubOneAddOne_guard,
  `CertiLean.Source.Corpus.EvenMCheck.step_evenM,
  `CertiLean.Source.Corpus.EvenMCheck.step_oddM,
  `CertiLean.Source.Corpus.EvenMCheck.programEvenM7_guard,
  -- `identity` from its definition to Clight through the top half, and the shared
  -- closed run of a one-declaration `UInt32 → UInt32` program.
  `CertiLean.Source.Model.uint32_source,
  `CertiLean.Source.Identity.identity_source,
  `CertiLean.Source.Identity.identity_clight,
  -- Clight1 setter bodies (parameters in blocks, nested lean_ctor_obj_cptr, cleanup) and
  -- complete concrete calls of lean_ctor_set_<T> and lean_ctor_set_usize.
  `CertiLean.EmitC.GeneratedMain.Clight1Execution.Setter.objectPointerDataFunction_type,
  `CertiLean.EmitC.GeneratedMain.Clight1Execution.Setter.scalarSetFunction_type,
  `CertiLean.EmitC.GeneratedMain.Clight1Execution.Setter.usizeSetFunction_type,
  `CertiLean.EmitC.GeneratedMain.Clight1Execution.Setter.scalarSetFunction_body,
  `CertiLean.EmitC.GeneratedMain.Clight1Execution.Setter.usizeSetFunction_body,
  `CertiLean.EmitC.GeneratedMain.Clight1Execution.Setter.SetterExecution.steps,
  `CertiLean.EmitC.GeneratedMain.Clight1Execution.Setter.SetterExecution.callee,
  `CertiLean.CompCert.V318.Concrete.Memory.assign_full_iff_store,
  `CertiLean.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Entry.ternary_nonempty,
  `CertiLean.CompCert.V318.Concrete.Runtime.ConstructorSetter.objectParameter_ne_temporary,
  `CertiLean.CompCert.V318.Concrete.Runtime.ConstructorSetter.scalarSetFunction_body,
  `CertiLean.CompCert.V318.Concrete.Runtime.ConstructorSetter.usizeSetFunction_body,
  `CertiLean.CompCert.V318.Concrete.Runtime.ConstructorSetter.valueType_byValue,
  `CertiLean.CompCert.V318.Concrete.Runtime.ConstructorSetter.valueType_accessMode,
  `CertiLean.CompCert.V318.Concrete.Runtime.ConstructorSetter.canonicalReadback,
  `CertiLean.CompCert.V318.Concrete.Runtime.ConstructorSetter.exists_scalarSetExecution,
  `CertiLean.CompCert.V318.Concrete.Runtime.ConstructorSetter.exists_usizeSetExecution,
  -- generated sset/uset calls (offset evaluation, setter externals, call with the
  -- generated-function state and scalar-area relations).
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarSetRuntimeLayer.scalarAssignment_of_store,
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarSetRuntimeLayer.usizeAssignment_of_store,
  `CertiLean.CompCert.V318.Concrete.Runtime.evalVoidPointerSizeOf,
  `CertiLean.CompCert.V318.Concrete.Runtime.evalScalarSetOffset,
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarSetRuntimeLayer.scalarExternal_eq,
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarSetRuntimeLayer.usizeExternal_eq,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedFunctionStateRelation.exists_scalarSetCall,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedFunctionStateRelation.exists_usizeSetCall,
  -- captured reads across a non-local store; lexical entries across sset/uset.
  `CertiLean.CompCert.V318.Concrete.Runtime.AllocationCapturedLocalRead.afterStore,
  `CertiLean.CompCert.V318.Concrete.Runtime.ScopedCapturedReadBoundary.afterStore,
  `CertiLean.CompCert.V318.Concrete.Runtime.AllocationLexicalEntry.scalarSetNext,
  `CertiLean.CompCert.V318.Concrete.Runtime.AllocationLexicalEntry.usizeSetNext,
  -- argument evaluation of generated sset/uset calls.
  `CertiLean.CompCert.V318.Concrete.Runtime.ValueRelation.canonical_clightValueType,
  `CertiLean.CompCert.V318.Concrete.Runtime.scalarSetArguments_evaluate,
  `CertiLean.CompCert.V318.Concrete.Runtime.usizeSetArguments_evaluate,
  `CertiLean.CompCert.V318.Concrete.Runtime.SourceStateTyped.localType_of_scalar,
  `CertiLean.EmitC.RuntimeRefinement.CapturedLocalRead.scalarFieldType_typeOf,
  `CertiLean.EmitC.RuntimeRefinement.CapturedLocalRead.usizeType_typeOf,
  -- scalar setters after a constructor (scalar-area writability, sset and uset steps, chains).
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarSetRuntimeLayer.storeAlignment_supported,
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarAreaWritable.replaceObject_withScalarBytes,
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarAreaWritable.replaceObject_withUSizeField,
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarSetChain.emitJoinPoints_eq,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.scalarSetRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.usizeSetRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarSetChain.writableRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.DataRuntimeIncludes.dataLine,
  -- the closed `mkPair32` example (a constructor, then an sset on its scalar area).
  `CertiLean.EndToEnd.MkPair32.emit_eq,
  `CertiLean.EndToEnd.MkPair32.build_eq,
  `CertiLean.EndToEnd.MkPair32.render_eq,
  `CertiLean.EndToEnd.MkPair32.header_eq,
  `CertiLean.EndToEnd.MkPair32.checked_input,
  `CertiLean.EndToEnd.MkPair32.lowered_eq,
  `CertiLean.EndToEnd.MkPair32.function_mem,
  `CertiLean.EndToEnd.MkPair32.codeReady,
  `CertiLean.EndToEnd.MkPair32.rootInvariant,
  `CertiLean.EndToEnd.MkPair32.locatedRoot,
  `CertiLean.EndToEnd.MkPair32.dataLineReady,
  `CertiLean.EndToEnd.MkPair32.bodyCertificate,
  `CertiLean.EndToEnd.MkPair32.execution,
  `CertiLean.EndToEnd.MkPair32.finalState_heap,
  `CertiLean.EndToEnd.MkPair32.pair_header,
  `CertiLean.EndToEnd.MkPair32.literalPrimitives_dataLaws,
  `CertiLean.EndToEnd.MkPair32.returns,
  -- CountsAbove floor premise and the non-final dec step through lean_dec_ref
  -- and lean_dec
  `CertiLean.Exec.decrement_iff,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsAbove.zero,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsAbove.mono,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsAbove.replaceObject,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsAbove.increment,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsAbove.decrementNonfinal,
  `CertiLean.CompCert.V318.Concrete.Runtime.DecRef.freshIdentifier_ne_identifier,
  `CertiLean.CompCert.V318.Concrete.Runtime.DecRef.objectPointerType_eq,
  `CertiLean.CompCert.V318.Concrete.Runtime.DecRef.decrementCall_lowering,
  `CertiLean.CompCert.V318.Concrete.Runtime.SourceStateTyped.surfaceType_of_object,
  `CertiLean.EmitC.GeneratedMain.Clight1Execution.RefCount.decFunction_type,
  `CertiLean.EmitC.GeneratedMain.Clight1Execution.RefCount.unaryVoidCall_steps,
  `CertiLean.EmitC.GeneratedMain.Clight1Execution.RefCount.DecScalarExecution.steps,
  `CertiLean.EmitC.GeneratedMain.Clight1Execution.RefCount.DecScalarExecution.callee,
  `CertiLean.CompCert.V318.Concrete.Runtime.DecRef.unaryVoidCall_steps_of_member,
  `CertiLean.CompCert.V318.Concrete.Runtime.DecRef.exists_decScalarExecution,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.exists_nonfinalDecrementStep,
  -- the lean_dec_ref_cold deletion loop of Lean 4.35 object.cpp
  `CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.FieldDrop.decRef,
  `CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.FieldDrops.of_tagged,
  -- the join-point stretch of the fragment (`jp`, `jmp`) and the corpus check
  -- `jpEx 7 = 3`, one join point jumped to from both alternatives.
  `CertiLean.Source.JoinsInFragment.insert,
  `CertiLean.Source.Corpus.JpExCheck.step_jpEx,
  `CertiLean.Source.Corpus.JpExCheck.programJpEx7_guard,
  -- the pipeline evaluation `EndToEnd.evaluate`, its stage facts, the certificates
  -- built from them, the facts of the two LP64 configurations, the certificates of
  -- `answer` and `getOr0` over them, and the straight-line shape check.
  `CertiLean.EndToEnd.evaluateFunctions_valid,
  `CertiLean.EndToEnd.evaluateSection_stages,
  `CertiLean.EndToEnd.evaluate_valid,
  `CertiLean.EndToEnd.Evaluation.Valid.render_eq_of_build,
  `CertiLean.EndToEnd.Evaluation.Valid.translationUnit,
  `CertiLean.EndToEnd.Evaluation.Valid.clightFile,
  `CertiLean.EndToEnd.Evaluation.Valid.programCertificate,
  `CertiLean.EndToEnd.Evaluation.Valid.program,
  `CertiLean.EndToEnd.Evaluation.Valid.program_input,
  `CertiLean.EndToEnd.Evaluation.Valid.mem_program,
  `CertiLean.EndToEnd.lp64Header_eq,
  `CertiLean.EndToEnd.lp64Helpers_eq,
  `CertiLean.EndToEnd.lp64Prelude_nodup,
  `CertiLean.EndToEnd.Config.lp64Facts,
  `CertiLean.EmitC.Program.assemble_eq_ok,
  `CertiLean.EmitC.Program.mem_assembled_of_mem_lowered,
  `CertiLean.EmitC.Program.nodup_of_prelude,
  `CertiLean.EndToEnd.lp64InlineClosureHeader_eq,
  `CertiLean.EndToEnd.lp64InlineClosurePrelude_nodup,
  `CertiLean.EndToEnd.Config.lp64InlineClosureFacts,
  `CertiLean.EmitC.LiteralLowering.isScalarLiteral_iff,
  `CertiLean.CompCert.V318.Concrete.Runtime.StraightLineReady.of_check,
  -- the final dec of a constructor with tagged fields (source erasure, target free,
  -- cold-release lean_dec_ref), captured reads across frame-agreeing memory changes, and the
  -- freeable range of fresh constructor blocks
  `CertiLean.CompCert.V318.Concrete.Memory.State.PreservesExistingBlocks.freeExisting,
  `CertiLean.CompCert.V318.Concrete.Memory.LocalAllocationInvariant.free_of_ne,
  `CertiLean.CompCert.V318.Concrete.Runtime.AllocationStateRelation.release,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedFunctionStateRelation.release,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsReady.release,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsAbove.eraseObject,
  `CertiLean.CompCert.V318.Concrete.Runtime.constructorBlockBytes_toNat_lt,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountWrite.agreesAt,
  `CertiLean.CompCert.V318.Concrete.Runtime.AllocationCapturedLocalRead.frameAgrees,
  `CertiLean.CompCert.V318.Concrete.Runtime.ScopedCapturedReadBoundary.frameAgrees,
  `CertiLean.CompCert.V318.Concrete.Runtime.ConstructorAllocationMemory.rangePermission_nextBlock,
  `CertiLean.CompCert.V318.Concrete.Runtime.BoxedScalarAllocationMemory.rangePermission_nextBlock,
  -- the closed scalar examples from their definitions to Clight: the composition of a
  -- top-half run with an `EndToEnd` execution, the `Step` of a call-free `UInt32` body, and per
  -- example the Clight call (for the `casesLine` bodies, from the generated `returns`).
  -- example the body's `Step`, its closed run and the Clight call.
  `CertiLean.Source.returning_of_resultRelation,
  `CertiLean.Source.returns_of_source,
  `CertiLean.Source.Model.uint32_step,
  `CertiLean.Source.Choose.choose_clight,
  `CertiLean.Source.ColorCode.colorCode_clight,
  `CertiLean.Source.Pick.pick_clight,
  `CertiLean.Source.Classify.classify_clight,
  `CertiLean.Source.Mixed.mixed_clight,
  -- `isSome'` and `getOr0` from their definitions to Clight, with the argument object in
  -- the caller's heap (`OptionHeld`); the composition for a simulation at one choice of the
  -- projection-helper identifiers; the general `let` rule.
  `CertiLean.Source.inv_objectSource,
  `CertiLean.Source.returns_of_execution,
  `CertiLean.Source.wp_let,
  `CertiLean.Source.IsSome.step_isSome,
  `CertiLean.Source.IsSome.isSome_source,
  `CertiLean.Source.IsSome.isSome_clight,
  `CertiLean.Source.GetOr0.step_getOr0,
  `CertiLean.Source.GetOr0.getOr0_source,
  `CertiLean.Source.GetOr0.getOr0_clight,
  -- the guard's lexical join-point scoping (`Program.JoinScoped`, a field of
  -- `Program.WF`): every jump names an enclosing join point, and no join-point body jumps to
  -- itself.
  `CertiLean.Source.Guard.scopedOk_sound,
  `CertiLean.Source.Guard.altsScopedOk_sound,
  `CertiLean.Source.Guard.altListScopedOk_sound,
  `CertiLean.Source.Guard.altScopedOk_sound,
  -- the fixed runtime `dispatcher` of the closed theorems (the data runtime layers over
  -- the empty interface), its call characterization, its exclusion of
  -- `lean_internal_panic_unreachable`, and the closed theorems stated over it.
  `CertiLean.EndToEnd.dataRuntimeIncludes_dispatcher,
  `CertiLean.EndToEnd.externalCall_dispatcher_iff,
  `CertiLean.EndToEnd.not_externalCall_dispatcher_unreachable,
  `CertiLean.EndToEnd.MkPair32.returns_dispatcher,
  -- the checked final dec through the heap path of lean_dec and the cold release
  -- the scalar area of a fresh constructor without `size_t` fields and with fewer than 8
  -- scalar bytes reads back the source zeros right after `lean_alloc_ctor`, across the
  -- `lean_ctor_set` object-field stores, and over the whole heap in the extended world
  `CertiLean.CompCert.V318.Concrete.Runtime.constructorBlockBytes_of_scalarBytes_lt,
  `CertiLean.CompCert.V318.Concrete.Runtime.encode_int64_zero,
  `CertiLean.CompCert.V318.Concrete.Runtime.ConstructorScalarRelation.ofConstructorAllocation,
  `CertiLean.CompCert.V318.Concrete.Runtime.ConstructorScalarRelation.objectFieldAssignment,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedConstructorScalarHeapRelation.ofConstructorAllocation,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedConstructorScalarHeapRelation.objectFieldAssignment,
  -- the scalar readback relation carried through the recursive simulation: transports across calls, local stores and the frame free, and the return, let and two-way cases steps under ScalarResultRelation
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedConstructorScalarHeapRelation.transport,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedConstructorScalarHeapRelation.assignOther,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedConstructorScalarHeapRelation.callAssignLocal,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedConstructorScalarHeapRelation.freeLocals,
  `CertiLean.CompCert.V318.Concrete.Runtime.AllocationEntryRelation.scalarReturnLeafResources,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.returnScalarRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.naturalLetScalarRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.scalarLetScalarRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.scalarIfScalarRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedConstructorScalarHeapRelation.transportFrontier,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedConstructorScalarHeapRelation.empty,
  `CertiLean.CompCert.V318.Concrete.Runtime.PendingConstructorRelationCore.sourceHeapBelow,
  `CertiLean.CompCert.V318.Concrete.Runtime.PendingConstructorRelationCore.scalarHeap_ofAllocation,
  `CertiLean.CompCert.V318.Concrete.Runtime.PendingConstructorRelationCore.scalarHeap_transport,
  `CertiLean.CompCert.V318.Concrete.Runtime.PendingConstructorRelationCore.scalarHeap_fieldAssignment,
  `CertiLean.CompCert.V318.Concrete.Runtime.PendingConstructorRelationCore.scalarHeap_assignLocal,
  `CertiLean.CompCert.V318.Concrete.Runtime.state_eq_of_taggedBoxType,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRoot.body_of_located,
  -- the runtime header with the integer and size_t setter bodies (float setters stay external) and its LP64 setter certificate
  `CertiLean.EmitC.GeneratedMain.DataSetterRuntimeHeaderClight.mem_externalSpecs,
  `CertiLean.EmitC.GeneratedMain.DataSetterRuntimeHeaderClight.mem_externalSpecs_of_mem_runtime,
  `CertiLean.EmitC.GeneratedMain.DataSetterRuntimeHeaderClight.floatSetSpec_mem_externalSpecs,
  `CertiLean.EmitC.GeneratedMain.DataSetterRuntimeHeaderClight.build_compositeTypes_eq,
  `CertiLean.EmitC.GeneratedMain.DataSetterRuntimeHeaderClight.initializationBoundaryCertificate_of_build,
  `CertiLean.EmitC.GeneratedMain.DataSetterRuntimeHeaderClight.boxCertificate_of_build,
  `CertiLean.EmitC.GeneratedMain.DataSetterRuntimeHeaderClight.externalBoundaryCertificate_of_build,
  `CertiLean.EmitC.GeneratedMain.DataSetterRuntimeHeaderClight.literalCertificate_of_build,
  `CertiLean.EmitC.GeneratedMain.DataSetterRuntimeHeaderClight.inlineBoundaryCertificate_of_build,
  `CertiLean.EmitC.GeneratedMain.DataSetterRuntimeHeaderClight.SetterBoundaryCertificate.scalarSetIdentifier_eq,
  `CertiLean.EmitC.GeneratedMain.DataSetterRuntimeHeaderClight.SetterBoundaryCertificate.scalarSetMember,
  `CertiLean.EmitC.GeneratedMain.DataSetterRuntimeHeaderClight.SetterBoundaryCertificate.usizeSetMember,
  `CertiLean.EmitC.GeneratedMain.DataSetterRuntimeHeaderClight.setterBoundaryCertificate_of_build,
  `CertiLean.EmitC.GeneratedMain.DataSetterRuntimeHeaderClight.lp64Header_eq,
  `CertiLean.CompCert.V318.Concrete.Runtime.ConstructorSetter.identifiers_eq,
  `CertiLean.CompCert.V318.Concrete.Runtime.ConstructorSetter.setterBoundaryCertificate,
  -- the call of the integer and size_t setter bodies from a caller statement
  `CertiLean.CompCert.V318.Concrete.Runtime.scalarSetCall_steps,
  `CertiLean.CompCert.V318.Concrete.Runtime.usizeSetCall_steps,
  -- mkPair32 on the setter header: its exact-program certificate, setter bodies and setter calls
  `CertiLean.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate.ofHeaderBoundary,
  `CertiLean.EndToEnd.MkPair32.Setters.emittedProgram,
  `CertiLean.EndToEnd.MkPair32.Setters.scalarSetMember,
  `CertiLean.EndToEnd.MkPair32.Setters.usizeSetMember,
  `CertiLean.EndToEnd.MkPair32.Setters.scalarSetCall_steps,
  `CertiLean.EndToEnd.MkPair32.Setters.usizeSetCall_steps,
  -- the sset and uset store without the runtime layer, as the assignment of the setter body
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedFunctionStateRelation.exists_scalarSetStore,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedFunctionStateRelation.exists_usizeSetStore,
  -- the executable cold release that the dec-ref-cold harness evaluates is sound for
  -- `ColdRelease`
  `CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.countAt?_sound,
  `CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.fieldDrop?_sound,
  `CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.fieldDrops?_sound,
  `CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.headerField?_sound,
  `CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.constructorRelease?_sound,
  `CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.cascade?_sound,
  `CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.coldRelease?_sound,
  -- and the final `dec` of a constructor whose object fields stay alive
  `CertiLean.Runtime.heapCount_eq_zero_of_tagged,
  `CertiLean.Runtime.KeptFields.of_tagged,
  `CertiLean.Runtime.KeptFields.tail,
  `CertiLean.Runtime.KeptFields.decrementNonfinal,
  `CertiLean.Runtime.State.eraseObject_heap_some,
  `CertiLean.Runtime.State.replaceObject_withReferences_self,
  `CertiLean.CompCert.V318.Concrete.Runtime.AllocationStateRelation.objectFieldLoad,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedFunctionStateRelation.exists_fieldDrops,
  `CertiLean.CompCert.V318.Concrete.Memory.LocalAllocationInvariant.ofAgreesAt,
  `CertiLean.CompCert.V318.Concrete.Runtime.DecRef.exists_decRefColdExecution_of_coldRelease,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.exists_finalReleaseStep_of_keptFields,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.decReleaseSimulation_of_keptFields,
  `CertiLean.CompCert.V318.Concrete.Runtime.DecRef.coldRelease_of_preservesExistingBlocks,
  `CertiLean.CompCert.V318.Concrete.Runtime.DecRef.exists_decHeapColdExecution_of_coldRelease,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.checkedDecReleaseSimulation_of_keptFields,
  -- and the checked program generated for `firstExport`, whose final `dec` keeps a field
  `CertiLean.EndToEnd.FirstExport.programCertificate,
  `CertiLean.EndToEnd.FirstExport.checked_input,
  `CertiLean.EndToEnd.FirstExport.ownershipHeader,
  `CertiLean.EndToEnd.FirstExport.lowered_body,
  `CertiLean.EndToEnd.FirstExport.function_mem,
  -- and a source-state fact carried through `inc` to the final `dec` of a pair: the pair
  -- cell, `FactLocatedRecursive` and its concrete instance on the tail of `firstExport`
  `CertiLean.Runtime.PairObject.objectProjection,
  `CertiLean.Runtime.PairObject.write,
  `CertiLean.Runtime.PairCell.increment,
  `CertiLean.Runtime.PairCell.keptFields,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.decReleasePairRecursive,
  `CertiLean.EndToEnd.FirstExport.directContext_target,
  `CertiLean.EndToEnd.FirstExport.objectLayout_eq,
  `CertiLean.EndToEnd.FirstExport.tailRecursive,
  -- the counted `oproj` step and the pair argument image of `firstExport`
  `CertiLean.CompCert.V318.Concrete.Runtime.LetCallOutcome.countsReady,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.projectionLetFactRecursive,
  `CertiLean.EndToEnd.FirstExport.argumentImage_wellFormed,
  `CertiLean.EndToEnd.FirstExport.directContext_localType,
  `CertiLean.EndToEnd.FirstExport.obj_emission,
  `CertiLean.EndToEnd.FirstExport.argumentImage_source_locals,
  `CertiLean.EndToEnd.FirstExport.entryState_read,
  `CertiLean.EndToEnd.FirstExport.entryState_typed,
  -- and `CountsReady 1` at the heap-image entry: every stored image pointer is writable at its
  -- `int32` header
  `CertiLean.CompCert.V318.Concrete.Runtime.validAccess_storeObjectFields,
  `CertiLean.CompCert.V318.Concrete.Runtime.nextBlock_storeObjectFields,
  `CertiLean.CompCert.V318.Concrete.Runtime.preservesExistingBlocks_storeObjectFields,
  `CertiLean.CompCert.V318.Concrete.Runtime.HeapImage.writable_targetFrom,
  `CertiLean.CompCert.V318.Concrete.Runtime.HeapImage.writable_target,
  `CertiLean.EndToEnd.FirstExport.argumentImage_source_heap,
  `CertiLean.EndToEnd.FirstExport.entryCounts,
  `CertiLean.EndToEnd.FirstExport.exists_entryRelation,
  `CertiLean.EndToEnd.FirstExport.entryState_pairObject,
  `CertiLean.EndToEnd.FirstExport.pairCell_of_projection,
  `CertiLean.EndToEnd.FirstExport.compatibility,
  `CertiLean.EndToEnd.FirstExport.emittedProgram,
  `CertiLean.EndToEnd.FirstExport.bodyRecursive,
  -- and the root and closed theorem of `firstExport`: the parameter reads, the located root,
  -- the fact-carrying exact body, and the refinement over `Concrete.clightModel`
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRoot.body_of_factRecursive,
  `CertiLean.EndToEnd.FirstExport.argumentImage_target_pointer,
  `CertiLean.EndToEnd.FirstExport.lowered_parameters,
  `CertiLean.EndToEnd.FirstExport.directContext_local,
  `CertiLean.EndToEnd.FirstExport.parameterLowering_locals,
  `CertiLean.EndToEnd.FunctionEntry1.singleParameter_readback,
  `CertiLean.EndToEnd.AllocationRootRuntimeInvariant.ofSingleParameterEntry,
  `CertiLean.EndToEnd.BodyCertificate.exists_steps_of_singleParameter,
  `CertiLean.EndToEnd.FirstExport.parameterTypeTranslation,
  `CertiLean.EndToEnd.FirstExport.parameterOrigin,
  `CertiLean.EndToEnd.FirstExport.parameterReads,
  `CertiLean.EndToEnd.FirstExport.codeReady,
  `CertiLean.EndToEnd.FirstExport.rootInvariant,
  `CertiLean.EndToEnd.FirstExport.declaration_mem,
  `CertiLean.EndToEnd.FirstExport.selfCallsReady,
  `CertiLean.EndToEnd.FirstExport.programPartialApplicationsReady,
  `CertiLean.EndToEnd.FirstExport.partialApplicationsReady,
  `CertiLean.EndToEnd.FirstExport.locatedRoot,
  `CertiLean.EndToEnd.FirstExport.emitJoinPoints_eq,
  `CertiLean.EndToEnd.FirstExport.lowered_variables,
  `CertiLean.EndToEnd.FirstExport.bodyCertificate,
  `CertiLean.EndToEnd.FirstExport.execution,
  -- the unreachable terminal reaches the Clight call of the noreturn
  -- `lean_internal_panic_unreachable` on the concrete model; nothing is assumed about its return
  `CertiLean.CompCert.V318.Concrete.Runtime.ResultRelation.unreachable,
  `CertiLean.CompCert.V318.Concrete.Runtime.AllocationEntryRelation.unreachableLeafResources,
  `CertiLean.CompCert.V318.Concrete.Runtime.AllocationEntryRelation.unreachableSimulation,
  -- `emptyByte : Empty → UInt8`, whose impure LCNF body is `⊥`; its generated C call
  -- reaches the call of `lean_internal_panic_unreachable`
  `CertiLean.EndToEnd.EmptyByte.execution,
  `CertiLean.EndToEnd.EmptyByte.reachesPanic,
  `CertiLean.EndToEnd.EmptyByte.programCertificate,
  `CertiLean.EndToEnd.EmptyByte.checked_input,
  `CertiLean.EndToEnd.EmptyByte.evaluation_eq,
  `CertiLean.EndToEnd.EmptyByte.valid,
  `CertiLean.EndToEnd.EmptyByte.sections_eq,
  `CertiLean.EndToEnd.EmptyByte.render_eq,
  `CertiLean.EndToEnd.EmptyByte.checks,
  `CertiLean.EndToEnd.EmptyByte.functionEvaluation_valid,
  `CertiLean.EndToEnd.EmptyByte.unreachableHeader,
  -- induction over closed calls, the call knot from body simulations to Clight runs
  -- of the lowered functions, and the target outcome of `let x := g args` from one callee run
  `CertiLean.Source.closedCall_induction,
  `CertiLean.CompCert.V318.Concrete.Runtime.moduleCallRun_of_closedCall,
  `CertiLean.CompCert.V318.Concrete.Runtime.callsRefine_closeCalls,
  `CertiLean.CompCert.V318.Concrete.Runtime.evalExprList_casted,
  -- the recorded module `tone`/`toneOf`, its checked program and the Clight body of
  -- `toneOf`, which calls `tone`'s lowered function
  `CertiLean.EndToEnd.ToneOf.render_eq,
  `CertiLean.EndToEnd.ToneOf.toneFunction_mem,
  `CertiLean.EndToEnd.ToneOf.toneOfFunction_mem,
  -- the compiler side of `let x := g args` for a module function `g`, its emitted and
  -- lowered statement and arguments, the recursive body step of the call, and its instance for
  -- the call of `tone` in `toneOf`
  `CertiLean.CompCert.V318.Concrete.Runtime.filterArguments_of_present,
  `CertiLean.CompCert.V318.Concrete.Runtime.AllocationRemainingFVarReads.callArguments,
  `CertiLean.EndToEnd.ToneOf.toneLowered_parameterTypes,
  `CertiLean.EndToEnd.ToneOf.toneCall,
  -- a join declaration in the located recursion: the relations move to the
  -- continuation under the extended join environment, and `LocatedRecursive` of the
  -- continuation gives `LocatedRecursive` of the declaration
  `CertiLean.CompCert.V318.Concrete.Runtime.AllocationEntryRelation.joinPoint,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.joinPoint,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.joinPointRecursive,
  -- `joinLit`, whose impure LCNF keeps a join point reached by two jumps and whose join
  -- body calls the extern `lean_uint8_dec_eq`: the recorded data, the complete-program
  -- certificate, the lowered C function, the placement of the join label in it, the
  -- emitted origins of the lexical history at the join declaration and of the join
  -- parameter, and the structural setup of a jump to the join point at every lowering state
  `CertiLean.EndToEnd.JoinLit.programCertificate,
  `CertiLean.EndToEnd.JoinLit.checked_input,
  `CertiLean.EndToEnd.JoinLit.function_mem,
  `CertiLean.EndToEnd.JoinLit.lookup_identifier,
  `CertiLean.EndToEnd.JoinLit.definition_eq,
  `CertiLean.EndToEnd.JoinLit.lowered_eq,
  `CertiLean.EndToEnd.JoinLit.placement,
  `CertiLean.EndToEnd.JoinLit.joinCore,
  `CertiLean.EndToEnd.JoinLit.declareVariables_eq,
  `CertiLean.EndToEnd.JoinLit.b_local,
  `CertiLean.EndToEnd.JoinLit.x_local,
  `CertiLean.EndToEnd.JoinLit.y_local,
  `CertiLean.EndToEnd.JoinLit.captureHistory,
  `CertiLean.EndToEnd.JoinLit.captureOrigins,
  `CertiLean.EndToEnd.JoinLit.captureJoinOrigins,
  `CertiLean.EndToEnd.JoinLit.sectionMember,
  `CertiLean.EndToEnd.JoinLit.jumpSetup,
  -- the structural setup of a jump from a certified function section, for the
  -- selected join's lexical history at its declaration
  `CertiLean.EmitC.Simulation.LocalOriginHistoryBoundary.relocateBindingsAtDeclaredJoin,
  `CertiLean.EmitC.Simulation.LexicalJoinParameterLocals.relocateAtDeclaredJoin,
  `CertiLean.EmitC.Simulation.EmittedFunctionDeclaredJoinCorePlacement.currentFunctionParameterLocals,
  `CertiLean.CompCert.V318.Concrete.Runtime.AllocationJumpStructuralSetup.ofSectionMember,
  -- the source runs of `tone`'s body and the generated function of `toneOf` with
  -- `tone` running its own body, with its returned word
  -- the source runs of `tone`'s body, its call runs and body simulation, and the
  -- generated function of `toneOf` with `tone` running its own body, with its returned word
  `CertiLean.EndToEnd.ToneOf.toneBody_run,
  `CertiLean.EndToEnd.ToneOf.closedPrimitives_callsRefine,
  `CertiLean.EndToEnd.ToneOf.returns,
  `CertiLean.EndToEnd.ToneOf.returns_dispatcher,
  -- the short path (EndToEnd/ToneOf/Entry.lean): the int (void) entry appended to the
  -- program of `tone` and `toneOf` and the run from every initial state to the final state with
  -- result 20, at every runtime interface (one application of
  -- `EndToEnd.entryProgram_runs`)
  `CertiLean.EndToEnd.ToneOf.entryIdentifier_fresh,
  `CertiLean.EndToEnd.ToneOf.assembled_namesNodup,
  `CertiLean.EndToEnd.ToneOf.entry_runs,
  -- the recorded module with `main : IO UInt32 := pure 7`, its checked complete
  -- program and its executable certificate with the generated process entry
  `CertiLean.EndToEnd.ExitSeven.evaluation_eq,
  `CertiLean.EndToEnd.ExitSeven.valid,
  `CertiLean.EndToEnd.ExitSeven.sections_eq,
  `CertiLean.EndToEnd.ExitSeven.render_eq,
  `CertiLean.EndToEnd.ExitSeven.checks,
  `CertiLean.EndToEnd.ExitSeven.programCertificate,
  `CertiLean.EndToEnd.ExitSeven.checked_input,
  `CertiLean.EndToEnd.ExitSeven.entryPoint_isSome,
  `CertiLean.EndToEnd.ExitSeven.entryPoint_hasExitCode,
  `CertiLean.EndToEnd.ExitSeven.entryPoint_eq,
  `CertiLean.EndToEnd.ExitSeven.mainIdentifier_eq,
  `CertiLean.EndToEnd.ExitSeven.executable,
  -- the recorded module with a partial application and a closure application,
  -- its translation unit, complete Clight, complete program and the lowered `pairWith`
  `CertiLean.EndToEnd.PairWith.translationUnit,
  `CertiLean.EndToEnd.PairWith.clight,
  `CertiLean.EndToEnd.PairWith.programCertificate,
  `CertiLean.EndToEnd.PairWith.checked_input,
  `CertiLean.EndToEnd.PairWith.partialApplicationHeader,
  `CertiLean.EndToEnd.PairWith.applicationHeader,
  -- the closure-helper declarations of the source-stage header and their call targets
  -- in the concrete Clight model
  `CertiLean.EmitC.Clight1.RuntimeHeader.partialApplicationCertificate_of_build,
  `CertiLean.EmitC.Clight1.RuntimeHeader.closureApplicationCertificate_of_build,
  `CertiLean.CompCert.V318.Concrete.Closure.allocationTarget_of_function_entry,
  `CertiLean.CompCert.V318.Concrete.Closure.setterTarget_of_function_entry,
  `CertiLean.CompCert.V318.Concrete.Closure.applicationTarget_of_function_entry,
  -- the frame of an internal call is the caller's reserved blocks: the
  -- local-allocation invariant and the captured local reads survive a memory that preserves the
  -- local blocks, and the block-world relation passes to `leave state bodyState`
  `CertiLean.CompCert.V318.Concrete.Memory.State.PreservesExistingBlocks.preservesReservedBlocks,
  `CertiLean.CompCert.V318.Concrete.Memory.State.PreservesReservedBlocks.validBlock,
  `CertiLean.CompCert.V318.Concrete.Memory.LocalAllocationInvariant.ofPreservesReservedBlocks,
  `CertiLean.CompCert.V318.Concrete.Runtime.AllocationCapturedLocalRead.transportReserved,
  `CertiLean.CompCert.V318.Concrete.Runtime.ScopedCapturedReadBoundary.transportReserved,
  `CertiLean.CompCert.V318.Concrete.Runtime.AllocationStateRelation.leave,
  `CertiLean.EndToEnd.ExitSeven.header_eq,
  `CertiLean.EndToEnd.ExitSeven.runtimeDeclarationSeparation,
  `CertiLean.EndToEnd.ExitSeven.checkedExecutable,
  `CertiLean.EndToEnd.ExitSeven.wrapperFresh,
  `CertiLean.EndToEnd.ExitSeven.adapter,
  `CertiLean.EndToEnd.ExitSeven.adaptedProgram,
  -- the partial-application helpers of `pairWith` resolved in its concrete program
  `CertiLean.EndToEnd.PairWith.allocationIdentifier_not_mem,
  `CertiLean.EndToEnd.PairWith.setterIdentifier_not_mem,
  `CertiLean.EndToEnd.ExitSeven.generatedMain,
  `CertiLean.EndToEnd.ExitSeven.loweringData,
  -- the runtime layer of `lean_alloc_closure` and `lean_closure_set` and its inclusion
  -- in the dispatcher
  `CertiLean.CompCert.V318.Concrete.Runtime.closureAllocationMemory_stores,
  `CertiLean.CompCert.V318.Concrete.Runtime.exists_closureAllocationMemory,
  `CertiLean.CompCert.V318.Concrete.Runtime.closureAllocationMemory_nextBlock,
  `CertiLean.CompCert.V318.Concrete.Runtime.closureAllocationMemory_validBlock,
  `CertiLean.CompCert.V318.Concrete.Runtime.closureAllocationMemory_preservesExistingBlocks,
  `CertiLean.CompCert.V318.Concrete.Runtime.closureAllocationMemory_validAccess,
  `CertiLean.CompCert.V318.Concrete.Runtime.closureAllocationMemory_argumentWritable,
  `CertiLean.CompCert.V318.Concrete.Runtime.closureAllocationMemory_referenceCountRead,
  `CertiLean.CompCert.V318.Concrete.Runtime.closureAllocationMemory_headerRead,
  `CertiLean.CompCert.V318.Concrete.Runtime.extractBitfield_closureHeaderWord,
  `CertiLean.CompCert.V318.Concrete.Runtime.closureAllocationMemory_functionRead,
  `CertiLean.CompCert.V318.Concrete.Runtime.closureAllocationMemory_arityRead,
  `CertiLean.CompCert.V318.Concrete.Runtime.closureAllocationMemory_fixedCountRead,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureRuntimeLayer.Call.transport,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureRuntimeLayer.includes_extend,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureRuntimeLayer.Includes.lift,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureRuntimeLayer.Includes.allocation,
  `CertiLean.CompCert.V318.Concrete.Runtime.stringHeaderWord_eq,
  `CertiLean.CompCert.V318.Concrete.Runtime.stringAllocationMemory_headerReads,
  `CertiLean.CompCert.V318.Concrete.Runtime.stringAllocationMemory_terminatorRead,
  `CertiLean.CompCert.V318.Concrete.Runtime.exists_stringAllocationMemory_of_literal,
  `CertiLean.CompCert.V318.Concrete.Runtime.StringRuntimeLayer.string_external_of_stringAllocationMemory,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureRuntimeLayer.Includes.setter,
  `CertiLean.EndToEnd.closureRuntimeIncludes_dispatcher,
  -- the concrete partial application `closurePartialApply` and the `pap` rule
  `CertiLean.Runtime.closurePartialApply_iff,
  `CertiLean.Runtime.closurePartialApply_of_ready,
  `CertiLean.EvalLet.partialApply_iff,
  `CertiLean.Runtime.evalLet_pap_of_ready,
  -- the call continuation of a Clight continuation drops its sequence, loop and switch
  -- frames
  `CertiLean.CompCert.V318.ClightSemantics.Continuation.callContinuation_sequence,
  `CertiLean.CompCert.V318.ClightSemantics.Continuation.callContinuation_loopBody,
  `CertiLean.CompCert.V318.ClightSemantics.Continuation.callContinuation_loopIncrement,
  `CertiLean.CompCert.V318.ClightSemantics.Continuation.callContinuation_switch,
  `CertiLean.CompCert.V318.ClightSemantics.Continuation.callContinuation_callContinuation,
  -- and one proof of the data-line bodies, with or without the scalar readback
  `CertiLean.CompCert.V318.Concrete.Runtime.DataResultRelation,
  `CertiLean.CompCert.V318.Concrete.Runtime.DataLocatedRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.DataLocatedRecursive.toScalarLocatedRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.DataLocatedRecursive.toLocatedRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.WritableLocatedRecursive.of_dataLocatedRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRoot.scalarBody_of_dataLine,
  -- and the source execution and return of `firstExport`, through the release of a pair whose
  -- fields are kept
  `CertiLean.Runtime.KeptFields.eraseObject,
  `CertiLean.Runtime.KeptFields.exists_release,
  `CertiLean.Runtime.SynchronousRelease.exists_of_keptFields,
  `CertiLean.Runtime.PairCell.exists_increment,
  `CertiLean.Runtime.PairCell.exists_release,
  `CertiLean.EndToEnd.FirstExport.argumentImage_field_wellFormed,
  `CertiLean.EndToEnd.FirstExport.exists_sourceExecution,
  `CertiLean.EndToEnd.FirstExport.returns,
  -- and the integer and `size_t` setter calls of a data line run on their Clight1 bodies when the
  -- header defines them; `mkPair32` runs on that header
  `CertiLean.CompCert.V318.Concrete.Runtime.scalarSetFunctionType_lp64,
  `CertiLean.CompCert.V318.Concrete.Runtime.usizeSetFunctionType_lp64,
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarAreaWritable.transport,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.scalarSetInternalRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.usizeSetInternalRecursive,
  `CertiLean.EmitC.Correspondence.ScalarFieldType.supported_expr_injective,
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarSetters,
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarSetters.ofBuild,
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarSetters.ofSetterBuild,
  `CertiLean.EmitC.GeneratedMain.DataSetterRuntimeHeaderClight.scalarBoxCertificate_of_build,
  `CertiLean.CompCert.V318.Concrete.Runtime.DataLineHeader,
  `CertiLean.CompCert.V318.Concrete.Runtime.DataLineHeader.ofBuild,
  `CertiLean.CompCert.V318.Concrete.Runtime.DataLineHeader.ofSetterBuild,
  -- a generated prototype of `lean_uint8_dec_eq`, which `lean.h` defines `static inline`,
  -- lowers to no external; the lowered unit defines it by its table body, and the
  -- program of `joinLit` has that definition and no other of the name
  `CertiLean.EmitC.ToClight.headerFunctionNames,
  `CertiLean.EmitC.ToClight.definedFunctionNames,
  `CertiLean.EmitC.Program.ExecutableCertificate.definedFunctionNames,
  `CertiLean.EndToEnd.JoinLit.uint8DecEq_mem,
  `CertiLean.EndToEnd.JoinLit.uint8DecEq_count,
  -- the global information of a module that calls no function, with given constructor
  -- tags, is covered by every compiler context
  `CertiLean.EmitC.Readiness.ContextCoversGlobals.ofConstructorTags,
  -- Clight runs rebased onto a caller frame, functions that write only their
  -- locals, and the generic internal call of a generated function
  `CertiLean.CompCert.V318.ClightSemantics.Continuation.callContinuation_rebase,
  `CertiLean.CompCert.V318.ClightSemantics.findLabel_rebase,
  `CertiLean.CompCert.V318.ClightSemantics.Step.rebase,
  `CertiLean.CompCert.V318.ClightSemantics.Steps.rebase,
  `CertiLean.CompCert.V318.ClightSemantics.Steps.callReturn,
  `CertiLean.CompCert.V318.ClightSemantics.findLabel_writesOnlyLocals,
  `CertiLean.CompCert.V318.ClightSemantics.selectSwitch_writesOnlyLocals,
  `CertiLean.CompCert.V318.Concrete.LocalRun.steps,
  `CertiLean.CompCert.V318.Concrete.returnsPreservingBlocks_of_writesOnlyLocals,
  `CertiLean.Runtime.State.heap_next_of_bindParams,
  `CertiLean.CompCert.V318.Concrete.Runtime.ArgumentsCasted.length_eq,
  `CertiLean.CompCert.V318.Concrete.Runtime.BlockAllocation.ArgumentsRelation.transport,
  `CertiLean.CompCert.V318.Concrete.Runtime.capturedRead_of_bindParams,
  `CertiLean.CompCert.V318.Concrete.Runtime.ScopedCapturedReadBoundary.nonempty_of_bindParams,
  -- the closure block relation, the fixed-argument stores and the initialization of a
  -- closure through the closure layer
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureBlockRelation.ofAgreesAt,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureBlockRelation.transport,
  `CertiLean.CompCert.V318.Concrete.Runtime.closureSetMemory_cons,
  `CertiLean.CompCert.V318.Concrete.Runtime.closureSetMemory_nextBlock,
  `CertiLean.CompCert.V318.Concrete.Runtime.closureSetMemory_validAccess,
  `CertiLean.CompCert.V318.Concrete.Runtime.closureSetMemory_rangePermission,
  `CertiLean.CompCert.V318.Concrete.Runtime.closureSetMemory_load_below,
  `CertiLean.CompCert.V318.Concrete.Runtime.closureSetMemory_load_argument,
  `CertiLean.CompCert.V318.Concrete.Runtime.closureSetMemory_preservesExistingBlocks,
  `CertiLean.CompCert.V318.Concrete.Runtime.exists_closureSetMemory,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedValueRelation.canonical_of_isObject,
  `CertiLean.CompCert.V318.Concrete.Runtime.closureAllocationMemory_freeable,
  `CertiLean.CompCert.V318.Concrete.Runtime.closureBlockRelation_of_initialization,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedClosureHeapRelation.transport,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedClosureHeapRelation.allocate,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureRuntimeLayer.Includes.setterCalls,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureRuntimeLayer.Includes.initialization,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureRuntimeLayer.closureInitialization_memory,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureRuntimeLayer.stateRelation_of_closureBlock,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureRuntimeLayer.Includes.stateRelation_of_initialization,
  -- the call and the release of the exclusive saturating case of `lean_apply_1`
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureBlockRelation.exists_closureArgumentLoads,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureBlockRelation.exists_applyExclusiveCall,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureBlockRelation.exists_applyOneExclusiveRelease,
  `CertiLean.CompCert.V318.Concrete.Runtime.decode_exclusiveApplyClosure,
  `CertiLean.CompCert.V318.Concrete.Runtime.ApplyOneExclusiveRelease.agreesAt_of_ne,
  `CertiLean.CompCert.V318.Concrete.Runtime.ApplyOneExclusiveRelease.nextBlock_eq,
  -- the closure of `pairWith` in the dispatcher runtime
  -- the static inline `lean_uint8_dec_eq` of `UInt8.decEq` runs in the concrete model
  `CertiLean.CompCert.V318.Concrete.Runtime.UInt8DecEq.exists_of_prim,
  `CertiLean.CompCert.V318.Concrete.Runtime.UInt8DecEq.clightCallRun,
  -- the generated-main body setting and run records, the LP64 body producer,
  -- exact-header initial memory, ExitSeven's setting and initial memory; the
  -- lean_setup_args and runtime-initializer rules, the callees of the initialization
  -- calls, the derived initializer resources, and ExitSeven's runtime and initializer data;
  -- the imported-initializer rule, its header declaration and call, and ExitSeven's
  -- imported initializers and configuration; the lean_io_result_is_error rules, their
  -- header declaration, and the imported initializer guard, also right after the assignment;
  -- the lean_dec_ref layer, the release of a fresh imported-initializer result, its header
  -- declaration and call, and one imported initializer group; the effect of one group, every
  -- imported group from the flag write, and ExitSeven's imported initializer groups; the
  -- zero-initialized writable _Bool global in initial and preserving memories, the
  -- initializer flag from such a memory, and ExitSeven's imported groups from it; such a
  -- memory at the initializer's call in generated main, and its ExitSeven instance; the
  -- source-stage lean_box(0) call of the initializer terminal in the concrete model, and
  -- its ExitSeven instance at the exact header
  -- its ExitSeven instance at the exact header; the source-stage
  -- lean_io_result_mk_ok body and its execution; the data and constructor layers in
  -- ExitSeven's runtime, and the lean_alloc_ctor and lean_ctor_set targets of that body,
  -- generic and in ExitSeven's concrete model; the runs of those two calls in the concrete
  -- model over a runtime that includes the constructor rules, and in ExitSeven's runtime;
  -- the casts of that body and the absence of its callees from its locals; the store of
  -- its result local, the reads back, and the first object field across that store; the
  -- locals of that body after function entry and the read of its argument across the store
  -- the casts of that body and the absence of its callees from its locals
  -- lean_io_result_mk_ok body and its execution
  `CertiLean.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Caller.GeneratedMain.Body.Setting,
  `CertiLean.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Caller.GeneratedMain.Body.headerBoundary_nonempty,
  `CertiLean.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Caller.GeneratedMain.Body.Setting.ofHeaderBuild,
  `CertiLean.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Caller.GeneratedMain.Body.InitializedRun,
  `CertiLean.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Caller.GeneratedMain.Body.exists_execution_returns,
  `CertiLean.EmitC.EntryAdapter.Certificate.lp64_functionEntryResources,
  `CertiLean.EmitC.EntryAdapter.Certificate.lp64_generatedMainBodyExecution_exists,
  `CertiLean.EmitC.GeneratedMain.InlineRuntimeHeaderClight.build_initializersReady,
  `CertiLean.EmitC.Program.Certificate.initialMemoryReady_of_runtimeHeader,
  `CertiLean.EmitC.Program.Certificate.lp64_initialMemory_exists,
  `CertiLean.EmitC.Program.Certificate.lp64_initialMemory_exists_withoutDefined,
  `CertiLean.EmitC.EntryAdapter.Certificate.lp64_initialMemoryReady,
  `CertiLean.EmitC.EntryAdapter.Certificate.lp64_initialMemory_exists,
  `CertiLean.EndToEnd.ExitSeven.bodySetting,
  `CertiLean.EndToEnd.ExitSeven.initialMemory,
  `CertiLean.EndToEnd.ExitSeven.initialMemory_eq,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedMain.setupArgumentsExternal,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedMain.runtimeInitializationExternal,
  `CertiLean.EmitC.Program.AssembledFunctionDeclarationResolution.function_eq_external,
  `CertiLean.EmitC.InitializationSimulation.RuntimeInitializationLoweringData.targetInAdapter_calledFunction,
  `CertiLean.EmitC.GeneratedMainSimulation.GeneratedMainAllocationResources.setupArgumentsTargetInAdapter_calledFunction,
  `CertiLean.EmitC.GeneratedMainSimulation.GeneratedMainFunctionEntryResources.markEndInitializationTargetInAdapter_calledFunction,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedMain.Configuration.call_runtimeInitialization,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedMain.Configuration.Config.runtimeInitialization,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedMain.Configuration.Config.initializationPrefix,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedMain.Configuration.Config.lp64_initializerEntry,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedMain.Configuration.Config.lp64_flagResolution,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedMain.Configuration.Config.lp64_initializerBody,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedMain.Configuration.Config.lp64_initializerEntry_agreesAt,
  `CertiLean.EmitC.InitializationSimulation.InitializationFlagFalseReadResources.ofLoad,
  `CertiLean.EmitC.InitializationSimulation.InitializationFlagWriteResources.ofStore,
  `CertiLean.EndToEnd.ExitSeven.runtimeConfiguration,
  `CertiLean.EndToEnd.ExitSeven.runtimeInterface,
  `CertiLean.EndToEnd.ExitSeven.runtimeContract,
  `CertiLean.EndToEnd.ExitSeven.showError,
  `CertiLean.EndToEnd.ExitSeven.initializerOccurrence,
  `CertiLean.EndToEnd.ExitSeven.initializerData,
  `CertiLean.EndToEnd.ExitSeven.initializerShape,
  `CertiLean.EndToEnd.ExitSeven.initializer,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedCallee.functionNames,
  -- `tone` as a generated callee and the C local names of the module `ToneOf`
  -- `tone` as a generated callee, the typed entry state of its body, and the
  -- C local names of the module `ToneOf`
  `CertiLean.EndToEnd.ToneOf.toneCallee,
  -- a captured read transported to a later memory that agrees on its local blocks
  `CertiLean.CompCert.V318.Concrete.Runtime.AllocationCapturedLocalRead.transportOfAgreesAt,
  -- the recorded module `WrapOf` (`wrapOf x := wrap x`, `wrap` allocates `some x`)
  `CertiLean.EndToEnd.WrapOf.evaluation_eq,
  `CertiLean.EndToEnd.WrapOf.valid,
  `CertiLean.EndToEnd.WrapOf.sections_eq,
  `CertiLean.EndToEnd.WrapOf.checks,
  `CertiLean.EndToEnd.WrapOf.programCertificate,
  `CertiLean.EndToEnd.WrapOf.checked_input,
  `CertiLean.EndToEnd.WrapOf.definitions_length,
  `CertiLean.EndToEnd.WrapOf.lookup_wrap,
  `CertiLean.EndToEnd.WrapOf.wrap_mem,
  -- the LP64 header helpers and the empty global information
  `CertiLean.EndToEnd.lp64BoxHeader,
  `CertiLean.EndToEnd.lp64LiteralHeader,
  `CertiLean.EmitC.Readiness.ContextCoversGlobals.empty,
  -- the closing theorem for return and straight-line bodies, the theorems
  -- `certilean` adds for the examples, and the C file of `identity`
  `CertiLean.EndToEnd.Closing.Input.of_check,
  `CertiLean.EndToEnd.Closing.Input.refines,
  `CertiLean.EndToEnd.Closing.Input.returns,
  `CertiLean.EndToEnd.Closing.Input.function_mem,
  -- the closing theorem for return and straight-line bodies, the theorems
  -- `certilean` adds for the examples, and the C file of `identity`
  `CertiLean.Scope.addParams_joins,
  `CertiLean.EndToEnd.Closing.selfCallsReady_of_joinBodyReady,
  `CertiLean.EndToEnd.Closing.partialApplicationsReady_of_joinBodyReady,
  `CertiLean.EndToEnd.Closing.joins_of_joinDeclared,
  `CertiLean.EndToEnd.Closing.paramsReady_of_joinParamsCheck,
  `CertiLean.EndToEnd.Closing.joinLexicalCheckAlternativeList_of_mem,
  `CertiLean.EndToEnd.Closing.codeReady_of_joinLexicalCheck,
  `CertiLean.EndToEnd.Closing.codeReady_of_joinLexicalCheck_parameters,
  `CertiLean.EndToEnd.Closing.Input.of_joinsCheck,
  `CertiLean.EndToEnd.Closing.Input.of_joinsCheck_of_evaluation_eq,
  `CertiLean.EndToEnd.Closing.Input.JoinsReady.refines,
  `CertiLean.EndToEnd.Closing.bodyCertificate,
  `CertiLean.EndToEnd.Refines.returns,
  `CertiLean.EndToEnd.Fragment.contract_literalPrimitives,
  `CertiLean.EndToEnd.run_sound,
  `CertiLean.EndToEnd.Examples.identity.certified.refines,
  `CertiLean.EndToEnd.Examples.identity.certified.returns,
  `CertiLean.EndToEnd.Examples.answer.certified.refines,
  `CertiLean.EndToEnd.Examples.answer.certified.returns,
  `CertiLean.EndToEnd.Examples.second.certified.refines,
  `CertiLean.EndToEnd.Examples.second.certified.returns,
  `CertiLean.EndToEnd.Examples.mask.certified.refines,
  `CertiLean.EndToEnd.Examples.mask.certified.returns,
  `CertiLean.EndToEnd.Examples.identity.certified.total,
  `CertiLean.EndToEnd.Examples.answer.certified.total,
  `CertiLean.EndToEnd.Examples.second.certified.total,
  `CertiLean.EndToEnd.Examples.mask.certified.total,
  `CertiLean.EndToEnd.Examples.identity.certified.returnsValue,
  `CertiLean.EndToEnd.Examples.answer.certified.returnsValue,
  `CertiLean.EndToEnd.Examples.second.certified.returnsValue,
  `CertiLean.EndToEnd.Examples.mask.certified.returnsValue,
  `CertiLean.EndToEnd.Examples.identity.certified.output_eq,
  `CertiLean.EndToEnd.Examples.identity.certified.file_certificate,
  `CertiLean.EndToEnd.PairWith.closure_applyOneCall,
  `CertiLean.EndToEnd.PairWith.closure_stateRelation,
  -- the scalar-field relation of the constructors survives a closure allocation
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedConstructorScalarHeapRelation.allocateClosure,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedMain.importedInitializerExternal,
  `CertiLean.EmitC.GeneratedMain.InlineRuntimeHeaderClight.importedInitializerMember_of_build,
  `CertiLean.EmitC.InitializationSimulation.ne_initializerLocals_of_startsWith,
  `CertiLean.EmitC.InitializationSimulation.ImportedAssignmentLoweringData.targetInAdapter,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedMain.Configuration.exists_importedInitializerMemory,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedMain.Configuration.Config.importedAssignment,
  `CertiLean.EndToEnd.ExitSeven.importedInitializers,
  `CertiLean.EndToEnd.ExitSeven.config,
  `CertiLean.EndToEnd.ExitSeven.configHeader,
  `CertiLean.EndToEnd.ExitSeven.configPrelude_nodup,
  `CertiLean.EndToEnd.ExitSeven.configComposites,
  `CertiLean.EndToEnd.ExitSeven.configFacts,
  `CertiLean.EndToEnd.ExitSeven.importedInitializers_eq,
  `CertiLean.EndToEnd.ExitSeven.importedInitializers_startsWith,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedMain.resultIsErrorExternal,
  `CertiLean.EmitC.GeneratedMain.InlineRuntimeHeaderClight.externalSpecMember_of_build,
  `CertiLean.EmitC.GeneratedMain.InlineRuntimeHeaderClight.resultIsErrorMember_of_build,
  `CertiLean.EmitC.InitializationSimulation.ImportedGuardLoweringData.targetInAdapter,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedMain.Configuration.Config.importedGuard,
  -- callee bodies that keep the caller's reserved blocks, and the call run from them
  `CertiLean.CompCert.V318.Concrete.Memory.State.PreservesReservedBlocks.trans,
  `CertiLean.CompCert.V318.Concrete.Memory.State.PreservesReservedBlocks.assignLocation,
  `CertiLean.CompCert.V318.Concrete.Memory.State.PreservesReservedBlocks.freeList,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.boxLetFramedRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClightCallRun.of_framedLocatedRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.BlockAllocation.Extends.avoids,
  `CertiLean.CompCert.V318.Concrete.Runtime.LetCallOutcome.nonempty_of_callRun_of_avoids,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.framedScalarSwitchRecursive,
  `CertiLean.CompCert.V318.Concrete.Memory.State.PreservesReservedBlocks.refl,
  `CertiLean.CompCert.V318.Concrete.Memory.State.PreservesReservedBlocks.mono,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.referenceConstructorLetFramedRecursive,
  -- the body of `wrap` (box, then `Option.some`, then return) as a framed callee body
  `CertiLean.EndToEnd.WrapOf.wrapValue_eq,
  `CertiLean.EndToEnd.WrapOf.wrapRequireFunction_eq,
  `CertiLean.EndToEnd.WrapOf.wrapDefinition_eq,
  `CertiLean.EndToEnd.WrapOf.wrapLowered_eq,
  -- `wrap` as a generated callee and the C local names of the module `WrapOf`
  `CertiLean.EndToEnd.WrapOf.wrapDeclaration_mem,
  `CertiLean.EndToEnd.WrapOf.wrapCodeReady,
  `CertiLean.EndToEnd.WrapOf.wrapCallee,
  -- the source runs of `wrap`'s body
  `CertiLean.EndToEnd.WrapOf.wrapBody_run,
  -- the call knot for `wrap`
  `CertiLean.EndToEnd.WrapOf.wrapDeclaration_name,
  `CertiLean.EndToEnd.WrapOf.prims_withPartialApply_boxingRefinement,
  `CertiLean.EndToEnd.WrapOf.closedPrimitives_callsRefine,
  -- the root of `wrapOf`
  `CertiLean.EndToEnd.WrapOf.wrapOfStartState_locals,
  `CertiLean.EndToEnd.WrapOf.wrapOfEntryState_read,
  `CertiLean.EndToEnd.WrapOf.wrapOfRootEntryState_typed,
  `CertiLean.EndToEnd.WrapOf.wrapOfGlobalsCovered,
  `CertiLean.EndToEnd.WrapOf.wrapOfParameterLookup,
  `CertiLean.EndToEnd.WrapOf.wrapOfParameterTypeTranslation,
  `CertiLean.EndToEnd.WrapOf.wrapOfParameterOrigin,
  `CertiLean.EndToEnd.WrapOf.wrapOfParameterReads,
  `CertiLean.EndToEnd.WrapOf.wrapOfCodeReady,
  `CertiLean.EndToEnd.WrapOf.wrapOfLoweringIdentifiers,
  `CertiLean.EndToEnd.WrapOf.wrapOfRootInvariant,
  `CertiLean.EndToEnd.WrapOf.wrapOfRootEnvironment,
  `CertiLean.EndToEnd.WrapOf.wrapOfSelfCallsReady,
  `CertiLean.EndToEnd.WrapOf.wrapOfPartialApplicationsReady,
  `CertiLean.EndToEnd.WrapOf.wrapOfPartialApplicationLocalsReady,
  `CertiLean.EndToEnd.WrapOf.wrapOfLocatedRoot,
  -- the execution of `wrapOf`
  `CertiLean.EndToEnd.WrapOf.wrapOfRecursive,
  `CertiLean.EndToEnd.WrapOf.wrapOfBodyCertificate,
  `CertiLean.EndToEnd.WrapOf.wrapOfExecution,
  `CertiLean.EndToEnd.WrapOf.wrapOfExecution_closed,
  `CertiLean.EndToEnd.WrapOf.wrap_closedCall,
  `CertiLean.EndToEnd.WrapOf.wrapOfFinalState_heap,
  `CertiLean.EndToEnd.WrapOf.wrapOfClosedSourceRun,
  `CertiLean.EndToEnd.WrapOf.wrapOfReturns_some,
  `CertiLean.EndToEnd.WrapOf.wrapOfReturns_some_dispatcher,
  -- the generated function of `wrapOf`, the caller of `wrap`
  `CertiLean.EndToEnd.WrapOf.wrapOfValue_eq,
  `CertiLean.EndToEnd.WrapOf.wrapOfDeclaration_mem,
  `CertiLean.EndToEnd.WrapOf.wrapOfRequireFunction_eq,
  `CertiLean.EndToEnd.WrapOf.wrapOfDefinition_eq,
  `CertiLean.EndToEnd.WrapOf.wrapOfLowered_eq,
  `CertiLean.EndToEnd.WrapOf.wrapOfFunctionNames,
  `CertiLean.EndToEnd.WrapOf.wrapOfLowered_parameters,
  `CertiLean.EndToEnd.WrapOf.wrapOfLowered_variables,
  `CertiLean.EndToEnd.WrapOf.wrapOfEmitJoinPoints_eq,
  `CertiLean.EndToEnd.WrapOf.wrapLowered_parameterTypes,
  `CertiLean.EndToEnd.WrapOf.wrapCall,
  -- the closed module models answer `pap` with the closure allocation
  `CertiLean.evalLet_withPartialApply,
  `CertiLean.exec_withPartialApply,
  -- the emitted statements of a partial-application let and the lowering of its
  -- allocation statement
  `CertiLean.EmitC.Simulation.PapLetLowering.ofEmission,
  `CertiLean.EmitC.Simulation.PartialApplicationSourceFunction.lowerPointer,
  `CertiLean.EmitC.Simulation.PartialApplicationSourceFunction.functionGlobal,
  `CertiLean.EmitC.PartialApplicationHeaderClight.ofType_allocation,
  `CertiLean.EmitC.PartialApplicationHeaderClight.lowerAllocationFunction,
  -- the lexical spine from a root body to every lexical entry, the joins it declares,
  -- joinLit's jump environment and jump edge law under entries anchored at its body, the
  -- `jmp` step of the located recursion, and the lift of unanchored recursions to every root
  -- `jmp` step of the located recursion, the lift of unanchored recursions to every root, and
  -- the call refinement of `UInt8.decEq` by the header's `lean_uint8_dec_eq`
  `CertiLean.EmitC.Simulation.JoinHistory.Declares,
  `CertiLean.EmitC.Simulation.JoinHistory.declares_addParams,
  `CertiLean.EmitC.Simulation.JoinHistory.not_declares_empty_addParams,
  `CertiLean.EmitC.Simulation.LexicalRoot,
  `CertiLean.EmitC.Simulation.LexicalSpine,
  `CertiLean.EmitC.Simulation.LexicalSpine.declares,
  `CertiLean.EmitC.Simulation.LexicalSpine.joinBody,
  `CertiLean.EmitC.Simulation.CodeJoinFree,
  `CertiLean.EmitC.Simulation.CodeJoinFree.selected,
  -- The joins of a lexical spine are on the declaration spines of the emitted blocks of the body
  -- (Simulation/Lexical/Blocks.lean)
  `CertiLean.EmitC.Simulation.LexicalSpine.blockPosition,
  `CertiLean.EmitC.Simulation.BlockPosition.declaredJoinOnSpine,
  -- (Simulation/Lexical/Nested.lean)
  `CertiLean.EmitC.Simulation.BlockPosition.emission,
  `CertiLean.EmitC.Simulation.BlockPosition.joinLabel,
  `CertiLean.EmitC.Simulation.LexicalSpine.joinLabel,
  -- A label nested in a statement whose labels are distinct is found at its body
  -- (Simulation/SubStatement.lean)
  `CertiLean.EmitC.Simulation.SwitchArm.subregion,
  `CertiLean.EmitC.Simulation.SubStatement.trans,
  `CertiLean.EmitC.Simulation.SubStatement.sourceSeq,
  `CertiLean.EmitC.Simulation.SubStatement.subregion,
  `CertiLean.EmitC.Simulation.SubStatement.labelLookup,
  `CertiLean.EmitC.Simulation.SubStatement.resolvedLabelPlacement,
  `CertiLean.EmitC.Simulation.SwitchArm.nodup,
  `CertiLean.EmitC.Simulation.SubStatement.nodup,
  `CertiLean.EmitC.Simulation.SubStatement.labelRegion,
  -- A jump goes to a resolved join label anywhere in the function (Simulation/Jump/Resolved.lean)
  `CertiLean.EmitC.SemanticBridge.JumpLabelPlacement.nested,
  `CertiLean.EmitC.SemanticBridge.LoweredFunctionJoinPlacement.toResolvedJoin,
  `CertiLean.EmitC.Simulation.ResolvedJoinPlacement.locatedBodyCodeRegion,
  -- the lexical spine from a root body to every lexical entry, the joins it declares,
  -- joinLit's jump environment and jump edge law under entries anchored at its body, the
  -- `jmp` step of the located recursion, and the lift of unanchored recursions to every root
  -- `jmp` step of the located recursion, the lift of unanchored recursions to every root, and
  -- the call refinement of `UInt8.decEq` by the header's `lean_uint8_dec_eq`
  `CertiLean.EmitC.ToClight.lowerStatements_member,
  `CertiLean.EmitC.ToClight.lowerArms_member,
  `CertiLean.EmitC.ToClight.lowerStatements_keeps,
  `CertiLean.EmitC.ToClight.lowerArms_keeps,
  `CertiLean.EmitC.Simulation.SurfaceNested.lowered,
  `CertiLean.EmitC.Simulation.SurfaceNested.loweredLabel,
  `CertiLean.EmitC.Simulation.SurfaceNested.labelPlacement,
  `CertiLean.EmitC.Simulation.SurfaceNested.trans,
  `CertiLean.EmitC.ToClight.State.ScopeResolves.of_keeps,
  `CertiLean.EmitC.ToClight.State.ScopeResolves.lowerStatements,
  `CertiLean.EmitC.Simulation.BlockPosition.enclosedJoinLabel,
  `CertiLean.EmitC.SemanticBridge.EmittedFunctionStartPlacement.nestedJoinPlacement,
  `CertiLean.EmitC.Simulation.NestedJoinPlacement.resolvedLabel,
  `CertiLean.EmitC.Simulation.NestedJoinPlacement.scopeResolves_eq,
  `CertiLean.EmitC.Simulation.NestedJoinPlacement.localResolves,
  `CertiLean.CompCert.V318.ClightSemantics.findLabel_callContinuation,
  `CertiLean.CompCert.V318.ClightSemantics.findLabelInLabeled_callContinuation,
  `CertiLean.EmitC.SemanticBridge.EmittedFunctionStartPlacement.sourceIdentifiersAgree,
  `CertiLean.EmitC.Simulation.NestedJoinPlacement.toResolvedJoin,
  `CertiLean.EmitC.Simulation.SurfaceNested.of_scope,
  `CertiLean.EmitC.Simulation.SurfaceNested.declarationVariable,
  `CertiLean.EmitC.Simulation.NestedJoinPlacement.parameterLocalMember,
  `CertiLean.EmitC.Simulation.NestedJoinPlacement.scopedResolves,
  `CertiLean.EmitC.Simulation.ScopedLocalOrigin.resolves,
  `CertiLean.EmitC.SemanticBridge.EmittedFunctionStartPlacement.labelPlacement,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmittedFunctionNestedJoinOrigins.ofCertified,
  `CertiLean.CompCert.V318.Concrete.Runtime.JumpStructuralEnvironment.ofCertified,
  `CertiLean.EmitC.Simulation.NestedJoinPlacement.relocateBindings,
  `CertiLean.EmitC.Simulation.LexicalJoinParameterLocals.relocateAtNestedJoin,
  `CertiLean.EmitC.Simulation.NestedJoinPlacement.currentFunctionParameterLocals,
  `CertiLean.CompCert.V318.Concrete.Runtime.AllocationJumpStructuralSetup.ofNestedJoin,
  `CertiLean.CompCert.V318.Concrete.Runtime.JumpStructuralEnvironment.ofNestedJoinOrigins,
  `CertiLean.EmitC.Simulation.LexicalSpine.declares_eq_of_singleJoin,
  `CertiLean.EndToEnd.JoinLit.lexicalRoot,
  `CertiLean.EndToEnd.JoinLit.lexicalRoot_body,
  `CertiLean.EndToEnd.JoinLit.functionNames,
  `CertiLean.EndToEnd.JoinLit.programEnvironment,
  `CertiLean.CompCert.V318.Concrete.Runtime.JumpStructuralEnvironment.jumpRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.AllocationLexicalEntry.unanchored,
  `CertiLean.CompCert.V318.Concrete.Runtime.AllocationEntryInvariant.unanchored,
  `CertiLean.CompCert.V318.Concrete.Runtime.AllocationEntryRelation.unanchored,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.unanchored,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRecursive.anchor,
  `CertiLean.CompCert.V318.Concrete.Runtime.UInt8DecEq.functions,
  `CertiLean.CompCert.V318.Concrete.Runtime.UInt8DecEq.eq_of_functions_eq_some,
  `CertiLean.CompCert.V318.Concrete.Runtime.UInt8DecEq.callsRefine,
  `CertiLean.CompCert.V318.Concrete.Runtime.UInt8DecEq.callsRefine_prim,
  -- the `let` of a call of a standard extern (`ExternCallLet`), its emitted and lowered
  -- statement, the `LetCall` of a call `let` from its located entry, the recursive body
  -- step of a call `let` from its lowering, the extern step, and its instance for the call of
  -- `UInt8.decEq` in `joinLit`'s join body over the header's `lean_uint8_dec_eq`, and the
  -- primitives of `joinLit`'s execution, whose calls are the modeled externs
  -- statement, the recursive body step of a call `let` from its lowering, the extern step, and
  -- its instance for the call of `UInt8.decEq` in `joinLit`'s join body over the header's
  -- `lean_uint8_dec_eq`, and the primitives of `joinLit`'s execution, whose calls are the
  -- modeled externs
  -- `lean_uint8_dec_eq`
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.exists_letCall,
  `CertiLean.EndToEnd.JoinLit.decEqCall,
  `CertiLean.EndToEnd.JoinLit.primitives,
  `CertiLean.EndToEnd.JoinLit.primitives_call,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedMain.Representation.Result.ofAgreesAt,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedMain.Representation.Result.ofImportedInitializer,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedMain.Configuration.Config.importedGuardAfterAssignment,
  `CertiLean.CompCert.V318.Concrete.Runtime.DecRefRuntimeLayer.external,
  `CertiLean.CompCert.V318.Concrete.Runtime.DecRefRuntimeLayer.Release,
  `CertiLean.CompCert.V318.Concrete.Runtime.DecRefRuntimeLayer.exists_release_ofImportedInitializer,
  `CertiLean.EmitC.GeneratedMain.InlineRuntimeHeaderClight.decRefMember_of_build,
  `CertiLean.EmitC.InitializationSimulation.ImportedDecrementLoweringData.targetInAdapter,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedMain.Configuration.Config.decRef_externalCall,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedMain.Configuration.Config.importedDecrement,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedMain.Configuration.Config.importedGroup,
  `CertiLean.CompCert.V318.Concrete.Runtime.DecRefRuntimeLayer.exists_importedInitializerStep,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedMain.Configuration.Config.importedInitialization_nonempty,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedMain.Configuration.Config.lp64_importedInitialization_nonempty,
  `CertiLean.EndToEnd.ExitSeven.initializerImportedFunctions_mem,
  `CertiLean.EndToEnd.ExitSeven.importedInitialization_nonempty,
  `CertiLean.CompCert.V318.Concrete.Global.allocateGlobal_load_bool_zero,
  `CertiLean.CompCert.V318.Concrete.Global.allocateGlobals_mem_allocateGlobal,
  `CertiLean.CompCert.V318.Concrete.Global.initialMemory_load_bool_zero,
  `CertiLean.CompCert.V318.Concrete.Global.ProgramMemoryBaseline.load_bool_zero,
  `CertiLean.CompCert.V318.Concrete.Global.allocateGlobal_validAccess_writable,
  `CertiLean.CompCert.V318.Concrete.Global.initialMemory_validAccess_writable,
  `CertiLean.CompCert.V318.Concrete.Global.ProgramMemoryBaseline.validAccess_writable,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedMain.Configuration.Config.lp64_flagResolution_of_programMemoryBaseline,
  `CertiLean.EndToEnd.ExitSeven.importedInitialization_of_programMemoryBaseline,
  `CertiLean.EmitC.GeneratedMainSimulation.GeneratedMainFunctionEntryResources.programMemoryBaseline,
  `CertiLean.EndToEnd.ExitSeven.setupAssignmentBaseline,
  `CertiLean.EmitC.InitializationTerminalExecution.lp64_finalReturnBoxCall_nonempty,
  `CertiLean.EmitC.Clight1.MkOkExecution.mkOkFunction_body,
  `CertiLean.EmitC.Clight1.MkOkExecution.BodyExecution.steps,
  `CertiLean.EmitC.InitializationTerminalExecution.allocationTargetInAdapter,
  `CertiLean.EmitC.InitializationTerminalExecution.setterTargetInAdapter,
  `CertiLean.EndToEnd.ExitSeven.runMainDecRefIncludes,
  `CertiLean.EndToEnd.ExitSeven.dataRuntimeIncludes,
  `CertiLean.EndToEnd.ExitSeven.constructorRuntimeIncludes,
  `CertiLean.EndToEnd.ExitSeven.globalEnvironmentLaws,
  `CertiLean.EndToEnd.ExitSeven.mkOkAllocationTarget,
  `CertiLean.EndToEnd.ExitSeven.mkOkSetterTarget,
  `CertiLean.EmitC.InitializationTerminalExecution.lp64_mkOkAllocation_steps,
  `CertiLean.EmitC.InitializationTerminalExecution.lp64_mkOkSetter_steps,
  `CertiLean.EmitC.InitializationTerminalExecution.exists_mkOkSetterAssignment,
  `CertiLean.EmitC.InitializationTerminalExecution.lp64_mkOkIntegerCasts,
  `CertiLean.EmitC.InitializationTerminalExecution.lp64_objectPointerCast_pointer,
  `CertiLean.EmitC.InitializationTerminalExecution.lp64_objectPointerCast_long,
  `CertiLean.EmitC.InitializationTerminalExecution.lp64_mkOkSave,
  `CertiLean.EmitC.InitializationTerminalExecution.lp64_objectLocalReadOfAssign,
  `CertiLean.EmitC.InitializationTerminalExecution.localReadOfOtherAssign,
  `CertiLean.EmitC.InitializationTerminalExecution.lp64_mkOkParameter_ne_result,
  `CertiLean.EmitC.InitializationTerminalExecution.lp64_mkOkEntry_locals,
  `CertiLean.EmitC.InitializationTerminalExecution.lp64_mkOkArgumentRead_nonempty,
  `CertiLean.EmitC.InitializationTerminalExecution.localReadOfAllocationAndOtherAssign,
  -- the lowering of the lean_closure_set statements of a partial-application let
  `CertiLean.EmitC.PartialApplicationHeaderClight.ofType_setter,
  `CertiLean.EmitC.PartialApplicationHeaderClight.lowerSetterFunction,
  `CertiLean.EmitC.Simulation.lowerClosureSetEntry,
  `CertiLean.EmitC.Simulation.lowerClosureSetEntries,
  -- the setter arguments of a pap let lowering without setup
  `CertiLean.EmitC.Simulation.ClosureSetArgumentsLowering.of_forall,
  -- the run of one lowered lean_closure_set statement in a generic Clight model
  `CertiLean.EmitC.Simulation.PapSetterExecution.steps,
  -- the run of one lean_closure_set statement in the concrete Clight model
  `CertiLean.CompCert.V318.Concrete.Closure.exists_papSetterExecution,
  -- the setter calls of a closure block after the assignment of the allocator result
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureRuntimeLayer.Includes.setterCalls_of_assign,
  -- the destination local of a partial-application let after its assignment
  `CertiLean.CompCert.V318.Concrete.Closure.evalLocal_of_assign,
  -- the destination local of a partial-application let across its setter stores
  `CertiLean.CompCert.V318.Concrete.Closure.closureSetMemory_agreesAt_of_ne,
  `CertiLean.CompCert.V318.Concrete.Closure.evalLocal_of_assign_of_closureSetMemory,
  -- the lean_object * variable arguments of the setter statements of a pap let
  `CertiLean.CompCert.V318.Concrete.Closure.cast_objectPointer_self,
  -- the run of the source sequence of the setter statements of a pap let
  `CertiLean.CompCert.V318.Concrete.Closure.exists_papSetterRuns,
  -- temporary arguments and the zipIdx positions of the setter statements of a pap let
  `CertiLean.EmitC.Simulation.zipIdx_zip_indices,
  `CertiLean.EmitC.Simulation.lowerClosureSetEntries_zipIdx,
  `CertiLean.CompCert.V318.Concrete.Closure.exists_papSetterRuns_zipIdx,
  -- the setter runs of a pap let from the memory after its allocation statement
  `CertiLean.CompCert.V318.Concrete.Closure.exists_papSetterRuns_of_assign,
  `CertiLean.CompCert.V318.Concrete.Closure.exists_papSetterRuns_of_papAllocationExecution,
  -- the run of the allocation statement of a partial-application let, generic and in
  -- the concrete Clight model
  `CertiLean.EmitC.Simulation.PapAllocationExecution.steps,
  `CertiLean.CompCert.V318.Concrete.Closure.evalFunctionPointer,
  `CertiLean.CompCert.V318.Concrete.Closure.exists_papAllocationExecution,
  -- the anchored root invariant at a function entry and the exact body from a located
  -- simulation at any root and join tail
  `CertiLean.CompCert.V318.Concrete.Runtime.AllocationRootRuntimeInvariant.ofFunctionEntryAt,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRoot.body_of_locatedJoins,
  -- the module theorem: typed entry states from typed arguments, the parameter types of
  -- a call let, and the body simulations of a module from its declarations as module callees
  `CertiLean.CompCert.V318.Concrete.Runtime.SourceStateTyped.enter,
  `CertiLean.CompCert.V318.Concrete.Runtime.SourceStateTyped.of_bindParams,
  `CertiLean.CompCert.V318.Concrete.Runtime.CallParameterTypes.parametersTyped,
  `CertiLean.CompCert.V318.Concrete.Runtime.bodiesRefine_of_moduleCallees,
  -- `tone` and `wrap` as module callees and the parameter types of their call lets
  `CertiLean.EndToEnd.ToneOf.toneModuleCallee,
  `CertiLean.EndToEnd.ToneOf.toneCall_parameterTypes,
  `CertiLean.EndToEnd.WrapOf.wrapModuleCallee,
  `CertiLean.EndToEnd.WrapOf.wrapCall_parameterTypes,
  -- the recorded module `CallChain` (`top x := mid x`, `mid x := leaf x`, `leaf`
  -- allocates `some x`): its certificate, `leaf` and `mid` as module callees, and `top`'s closed
  -- execution and return through both calls
  `CertiLean.EndToEnd.lp64ObjectSetHeader,
  `CertiLean.EndToEnd.CallChain.valid,
  `CertiLean.EndToEnd.CallChain.checks,
  `CertiLean.EndToEnd.CallChain.programCertificate,
  `CertiLean.EndToEnd.CallChain.checked_input,
  `CertiLean.EndToEnd.CallChain.definitions_length,
  `CertiLean.EndToEnd.CallChain.lookup_leaf,
  `CertiLean.EndToEnd.CallChain.leafValue_eq,
  `CertiLean.EndToEnd.CallChain.leafRequireFunction_eq,
  `CertiLean.EndToEnd.CallChain.leafDefinition_eq,
  `CertiLean.EndToEnd.CallChain.leafLowered_eq,
  `CertiLean.EndToEnd.CallChain.leafDeclaration_mem,
  `CertiLean.EndToEnd.CallChain.leafCodeReady,
  `CertiLean.EndToEnd.CallChain.leafCallee,
  `CertiLean.EndToEnd.CallChain.midValue_eq,
  `CertiLean.EndToEnd.CallChain.midRequireFunction_eq,
  `CertiLean.EndToEnd.CallChain.midDefinition_eq,
  `CertiLean.EndToEnd.CallChain.midLowered_eq,
  `CertiLean.EndToEnd.CallChain.midDeclaration_mem,
  `CertiLean.EndToEnd.CallChain.midCodeReady,
  `CertiLean.EndToEnd.CallChain.midCallee,
  -- erased call arguments: statement runs, the lowering of an argument list and of
  -- the `lean_box(0)` call, its execution, and the setup run of erased and variable arguments
  `CertiLean.CompCert.V318.Concrete.Runtime.StatementRuns,
  `CertiLean.CompCert.V318.Concrete.Runtime.StatementRuns.skip,
  `CertiLean.CompCert.V318.Concrete.Runtime.StatementRuns.sequence,
  `CertiLean.CompCert.V318.Concrete.Runtime.lowerExprList_cons_run,
  `CertiLean.CompCert.V318.Concrete.Runtime.lowerExpr_boxCall_zero,
  `CertiLean.CompCert.V318.Concrete.Runtime.clight1BoxErasedCallRuns,
  `CertiLean.CompCert.V318.Concrete.Runtime.CallArgumentsSetup,
  `CertiLean.CompCert.V318.Concrete.Runtime.CallArgumentsSetup.setup_runs,
  `CertiLean.CompCert.V318.Concrete.Runtime.AllocationRemainingFVarReads.callArgumentsSetup,
  -- the lowering of a call let after the setup of its arguments and its run after
  -- any setup statement that runs
  `CertiLean.CompCert.V318.Concrete.Runtime.makeSeqFrom_append,
  `CertiLean.CompCert.V318.Concrete.Runtime.makeSeq_append_pair,
  `CertiLean.CompCert.V318.Concrete.Runtime.lowerExpr_call_of_argumentSetup,
  `CertiLean.CompCert.V318.Concrete.Runtime.lowerStatement_assign_call_of_argumentSetup,
  `CertiLean.CompCert.V318.Concrete.Runtime.CallLet.lowering_setup,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedFunctionStateRelation.moduleCallAssignment_after_of_avoids,
  -- call lets after the setup of their arguments: the advance of the entries of the
  -- `let` from the temporaries, world and memory after the setup, the destination local after the
  -- setup, the argument setups of a call with their box-target and variable-argument instances,
  -- and the extern call lowering after the setup
  `CertiLean.CompCert.V318.Concrete.Runtime.LetCallOutcome.afterSetupLexicalEntry,
  `CertiLean.CompCert.V318.Concrete.Runtime.AllocationEntryInvariant.afterSetupLetCall,
  `CertiLean.CompCert.V318.Concrete.Runtime.AllocationEntryRelation.afterSetupLetCall,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.afterSetupLetCall,
  `CertiLean.CompCert.V318.Concrete.Runtime.CallArgumentsSetup.rebaseDestination,
  `CertiLean.CompCert.V318.Concrete.Runtime.CallArgumentsSetups,
  `CertiLean.CompCert.V318.Concrete.Runtime.AllocationRemainingFVarReads.callArgumentsSetups,
  `CertiLean.CompCert.V318.Concrete.Runtime.AllocationRemainingFVarReads.callArgumentsSetups_of_variables,
  `CertiLean.CompCert.V318.Concrete.Runtime.ExternCallLet.lowering_setup,
  -- the owned-object lean_dec_ref decrement of the generated-main result in the
  -- concrete model, its execution and caller frame, its shared and leaf instances, the
  -- generated-main runtime's inclusion of the lean_dec_ref rule, and ExitSeven's instance
  `CertiLean.CompCert.V318.Concrete.Memory.State.AgreesAt.dereferencePreservation,
  `CertiLean.CompCert.V318.Concrete.Runtime.DecRefRuntimeLayer.tagRead_of_headerLoad,
  `CertiLean.CompCert.V318.Concrete.Runtime.DecRefRuntimeLayer.Includes,
  `CertiLean.CompCert.V318.Concrete.Runtime.DecRefRuntimeLayer.OwnedDecrement,
  `CertiLean.CompCert.V318.Concrete.Runtime.DecRefRuntimeLayer.OwnedDecrement.owned_of_preservesExistingBlocks,
  `CertiLean.CompCert.V318.Concrete.Runtime.DecRefRuntimeLayer.OwnedDecrement.exists_execution,
  `CertiLean.CompCert.V318.Concrete.Runtime.DecRefRuntimeLayer.OwnedDecrement.ofShared,
  `CertiLean.CompCert.V318.Concrete.Runtime.DecRefRuntimeLayer.OwnedDecrement.ofLeaf,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedMain.Configuration.Config.decRefIncludes,
  `CertiLean.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Caller.GeneratedMain.SuccessfulTail.Finalized.finalMemory_eq,
  `CertiLean.EndToEnd.ExitSeven.resultDecrement,
  -- the execution of the source-stage lean_io_result_mk_ok and of the successful initializer
  -- terminal in the concrete model, and ExitSeven's header slice, callees and terminal
  `CertiLean.EmitC.InitializationTerminalExecution.lp64_mkOkTemporary_ne,
  `CertiLean.EmitC.InitializationTerminalExecution.lp64_mkOkEntry_nonempty,
  `CertiLean.EmitC.InitializationTerminalExecution.lp64_objectPointerCast_of_canonical,
  `CertiLean.EmitC.InitializationTerminalExecution.MkOkCalls,
  `CertiLean.EmitC.InitializationTerminalExecution.lp64_mkOkBodyExecution_nonempty,
  `CertiLean.EmitC.InitializationTerminalExecution.lp64_finalReturnExecution_nonempty,
  `CertiLean.EndToEnd.ExitSeven.initializationIds,
  `CertiLean.EndToEnd.ExitSeven.initializationIdentifiers_eq,
  `CertiLean.EndToEnd.ExitSeven.initializationBoundary,
  `CertiLean.EndToEnd.ExitSeven.mkOkCalls,
  `CertiLean.EndToEnd.ExitSeven.initializerTerminal_nonempty,
  -- the local-allocation invariant of a frame kept by a later memory that agrees off one block
  `CertiLean.CompCert.V318.Concrete.Memory.LocalAllocationInvariant.ofAgreesExcept,
  -- the argc/argv/res cells of generated main kept across a framed call, and the success branch
  -- before lean_run_main (result test, lean_dec_ref, lean_init_task_manager) in the concrete model
  `CertiLean.EmitC.GeneratedMainArgumentPreservation.CellPreservation,
  `CertiLean.EmitC.GeneratedMainArgumentPreservation.CellPreservation.ofMemoryPreservesDereferences,
  `CertiLean.EmitC.GeneratedMainArgumentPreservation.CellPreservation.ofLocalFrame,
  `CertiLean.EmitC.GeneratedMainArgumentPreservation.CellPreservation.ofPreservesExistingBlocks,
  `CertiLean.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Caller.GeneratedMain.Condition.ofRepresentation,
  `CertiLean.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Caller.GeneratedMain.Body.Setting.beforeRunMain_exists,
  -- the trace algebra of a Clight model with at most one trace, and ExitSeven's
  `CertiLean.CompCert.V318.BackendBridge.ClightTraceAlgebra.ofSubsingleton,
  `CertiLean.EndToEnd.ExitSeven.traceSubsingleton,
  `CertiLean.EndToEnd.ExitSeven.traceAlgebra,
  -- the result cell of lean_io_result_mk_ok after the initializer's return, and ExitSeven's
  -- success branch before lean_run_main on that cell
  `CertiLean.CompCert.V318.Concrete.Runtime.ConstructorAllocationMemory.constructorHeaderRelation,
  `CertiLean.CompCert.V318.Concrete.Memory.LocalAllocationInvariant.ne_of_mem_blocksOfLocals,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedMain.Representation.Result.ok_of_constructorCell,
  `CertiLean.EndToEnd.ExitSeven.beforeRunMain_exists,
  -- the initializer's imported calls prepended to its local declaration actions, which run
  -- under the run's function-entry relation
  `CertiLean.EmitC.SemanticBridge.StatementPrefixExecution.prependGenerated,
  -- the local declaration actions of ExitSeven's module initializer
  `CertiLean.EndToEnd.ExitSeven.initializerLocalStatements_eq,
  -- the representation of the result of `main : IO α` on the concrete source model, read by the
  -- exit status of Lean 4.35's generated `main`
  `CertiLean.Source.Model.mainAbi,
  -- the closed source run of ExitSeven's `main` with exit status 7, and the Clight termination
  -- with result 7 from that program's `MainReturns`
  `CertiLean.EndToEnd.ExitSeven.withCall_read_write,
  `CertiLean.EndToEnd.ExitSeven.boxedConstant_closedCall,
  `CertiLean.EndToEnd.ExitSeven.main_exitStatus,
  `CertiLean.EndToEnd.ExitSeven.clightBehaves,
  `CertiLean.EndToEnd.ExitSeven.main_terminates_seven,
  -- the scalar rule of `lean_mark_persistent`, and the runtime calls of ExitSeven's boxed
  -- constant in its module initializer
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedMain.markPersistentExternal,
  `CertiLean.EndToEnd.ExitSeven.boxUInt32_external,
  `CertiLean.EndToEnd.ExitSeven.markPersistent_external,
  `CertiLean.EndToEnd.ExitSeven.boxedConstantIdentifier,
  `CertiLean.EndToEnd.ExitSeven.boxedConstantIdentifier_eq,
  `CertiLean.EndToEnd.ExitSeven.boxedConstantVariable,
  `CertiLean.EndToEnd.ExitSeven.boxedConstant_mem,
  `CertiLean.EndToEnd.ExitSeven.boxedConstantResolution,
  -- assembly rejects a call of a function whose prototype the lowering drops when no
  -- definition of the program names it
  `CertiLean.EmitC.Program.exists_mem_of_unresolvedHeaderCallees_eq_nil,
  `CertiLean.EmitC.Program.assemble_exists_callee_mem,
  -- the casesLine fragment: the kernel check of `CasesLineReady`, the readiness facts
  -- of cases bodies that the closing theorem uses, the lexical check, the theorems
  -- of cases bodies that the closing theorem uses, the lexical check, the entry state that
  -- `bindParams` builds, and the theorems
  -- `certilean` adds for the cases examples of `EndToEnd.Examples.Cases`, and
  -- `choose_clight` over the fixed runtime `EndToEnd.dispatcher`
  -- `certilean` adds for the cases examples of `EndToEnd.Examples.Cases`
  `CertiLean.CompCert.V318.Concrete.Runtime.CasesLineReady.of_check,
  `CertiLean.EndToEnd.Fragment.casesLine_of_accepts,
  `CertiLean.EndToEnd.CasesLineReady.selfCallsReady,
  `CertiLean.EndToEnd.CasesLineReady.partialApplicationsReady,
  `CertiLean.EndToEnd.CasesLineReady.localPartialApplicationsReady,
  `CertiLean.EndToEnd.casesReady_of_casesCheck,
  `CertiLean.EndToEnd.codeReady_of_lexicalCheck,
  `CertiLean.EndToEnd.codeReady_of_lexicalCheck_parameters,
  `CertiLean.EndToEnd.Examples.choose.certified.refines,
  `CertiLean.EndToEnd.Examples.colorCode.certified.refines,
  `CertiLean.EndToEnd.Examples.pick.certified.refines,
  `CertiLean.EndToEnd.Examples.classify.certified.refines,
  `CertiLean.EndToEnd.Examples.mixed.certified.refines,
  `CertiLean.EndToEnd.Examples.choose.certified.returns,
  `CertiLean.EndToEnd.Examples.colorCode.certified.returns,
  `CertiLean.EndToEnd.Examples.pick.certified.returns,
  `CertiLean.EndToEnd.Examples.classify.certified.returns,
  `CertiLean.EndToEnd.Examples.mixed.certified.returns,
  `CertiLean.EndToEnd.Examples.choose.certified.total,
  `CertiLean.EndToEnd.Examples.colorCode.certified.total,
  `CertiLean.EndToEnd.Examples.pick.certified.total,
  `CertiLean.EndToEnd.Examples.classify.certified.total,
  `CertiLean.EndToEnd.Examples.mixed.certified.total,
  `CertiLean.EndToEnd.Examples.choose.certified.returnsValue,
  `CertiLean.EndToEnd.Examples.colorCode.certified.returnsValue,
  `CertiLean.EndToEnd.Examples.pick.certified.returnsValue,
  `CertiLean.EndToEnd.Examples.classify.certified.returnsValue,
  `CertiLean.EndToEnd.Examples.mixed.certified.returnsValue,
  -- the let step of a partial application with variable arguments (setter target,
  -- argument reads, memory run, state relation after the setters)
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedClosureHeapRelation.ofAgreesAt,
  `CertiLean.CompCert.V318.Concrete.Memory.State.AgreesAt.store,
  `CertiLean.CompCert.V318.Concrete.Runtime.closureSetMemory_agreesAt,
  `CertiLean.EmitC.Simulation.LetLocal.lowerPapSetterTarget,
  `CertiLean.EmitC.Simulation.PapLetLowering.setterLowering,
  `CertiLean.CompCert.V318.Concrete.Runtime.getElem?_of_mem_zipIdx_zip_zip,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedValueRelation.pointer_or_long_of_isObject,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedFunctionStateRelation.ofAgreesAtOutside,
  `CertiLean.CompCert.V318.Concrete.Runtime.PapLetMemoryRun,
  `CertiLean.CompCert.V318.Concrete.Runtime.stateRelation_of_papLetMemoryRun,
  `CertiLean.CompCert.V318.Concrete.Runtime.PapLetMemoryRun.ofPapAllocationExecution,
  `CertiLean.CompCert.V318.Concrete.Runtime.AllocationCapturedLocalRead.objectPointerVariable,
  `CertiLean.CompCert.V318.Concrete.Runtime.AllocationRemainingFVarReads.papSetterArguments,
  -- the worklist condition of the cold release, and the loop with its worklist links
  `CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.fieldFresh_pointer,
  `CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.LinkAgree.load,
  `CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.LinkAgree.store,
  `CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.LinkAgree.free,
  `CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.LinkAgree.link,
  `CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.LinkAgree.storeCount,
  `CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.HeaderFreed.of_free,
  `CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.HeaderFreed.not_countAt,
  `CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.LinkedFieldDrop.simulate,
  `CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.LinkedFieldDrops.simulate,
  `CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.LinkedConstructorRelease.simulate,
  `CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.LinkedCascade.simulate,
  `CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.LinkedColdRelease.coldRelease,
  -- the generated function of joinLit runs its join point and the call of
  -- lean_uint8_dec_eq: the anchored root at its entry, the located recursive simulations of the
  -- join body and of the whole body, the exact body certificate, the closed theorem, the source run
  -- of the body and the returned byte, with their dispatcher forms
  `CertiLean.EndToEnd.JoinLit.codeReady,
  `CertiLean.EndToEnd.JoinLit.parameterReads,
  `CertiLean.EndToEnd.JoinLit.rootInvariant,
  `CertiLean.EndToEnd.JoinLit.rootEnvironment,
  `CertiLean.EndToEnd.JoinLit.locatedRoot,
  `CertiLean.EndToEnd.JoinLit.returns,
  -- the self tail call flipLoop recorded from Lean's compiler, and its checked complete
  -- program
  `CertiLean.EndToEnd.FlipLoop.evaluation_eq,
  `CertiLean.EndToEnd.FlipLoop.valid,
  `CertiLean.EndToEnd.FlipLoop.sections_eq,
  `CertiLean.EndToEnd.FlipLoop.checks,
  `CertiLean.EndToEnd.FlipLoop.programCertificate,
  `CertiLean.EndToEnd.FlipLoop.checked_input,
  `CertiLean.EndToEnd.FlipLoop.definitions_length,
  `CertiLean.EndToEnd.FlipLoop.function_name,
  `CertiLean.EndToEnd.FlipLoop.lookup_identifier,
  `CertiLean.EndToEnd.FlipLoop.function_mem,
  `CertiLean.CompCert.V318.Concrete.Runtime.getElem?_of_mem_zipIdx_zip,
  `CertiLean.CompCert.V318.Concrete.Runtime.PapLetSetting,
  `CertiLean.CompCert.V318.Concrete.Runtime.PapLetCallee,
  `CertiLean.CompCert.V318.Concrete.Runtime.PapLetRun,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.exists_papLetRun,
  `CertiLean.EndToEnd.PairWith.pairWithContext,
  `CertiLean.EndToEnd.PairWith.pairInfo,
  `CertiLean.EndToEnd.PairWith.requireFunction_pair,
  `CertiLean.EndToEnd.PairWith.pairResultType,
  `CertiLean.EndToEnd.PairWith.pairArgumentTypes,
  `CertiLean.EndToEnd.PairWith.pairIdentifier,
  `CertiLean.EndToEnd.PairWith.pairFunctionType,
  `CertiLean.EndToEnd.PairWith.pairSource,
  `CertiLean.EndToEnd.PairWith.pairCode,
  `CertiLean.EndToEnd.PairWith.pairCallee,
  `CertiLean.EndToEnd.PairWith.papLetSetting,
  `CertiLean.EndToEnd.PairWith.pairWith_papLetRun,
  -- the located step of a self tail call, through the jump arguments to the parameters of
  -- the current function
  `CertiLean.CompCert.V318.Concrete.Runtime.AllocationJumpDestination.ofFunctionParameter,
  `CertiLean.CompCert.V318.Concrete.Runtime.evalArgs_filter_map_snd,
  `CertiLean.CompCert.V318.Concrete.Runtime.every_filter_map_snd,
  `CertiLean.CompCert.V318.Concrete.Runtime.selfTailNonvoidPairs_evalArgs,
  `CertiLean.CompCert.V318.Concrete.Runtime.selfTailAssignedPairs_fst_mem,
  `CertiLean.CompCert.V318.Concrete.Runtime.mapM_emitArg_cons,
  `CertiLean.CompCert.V318.Concrete.Runtime.filterMapM_emitTailAssignment_eq,
  `CertiLean.CompCert.V318.Concrete.Runtime.every_of_forall_mem,
  `CertiLean.CompCert.V318.Concrete.Runtime.selfTailAssignedPairs_snd_mem,
  `CertiLean.CompCert.V318.Concrete.Runtime.bindParams_exists_of_length_eq,
  -- the placement of flipLoop's body, its self tail call site, and its located body
  -- through the self tail step
  `CertiLean.EndToEnd.FlipLoop.value_eq,
  `CertiLean.EndToEnd.FlipLoop.requireFunction_eq,
  `CertiLean.EndToEnd.FlipLoop.definition_eq,
  `CertiLean.EndToEnd.FlipLoop.declaration_mem,
  `CertiLean.EndToEnd.FlipLoop.lowered_eq,
  `CertiLean.EndToEnd.FlipLoop.placement,
  `CertiLean.EndToEnd.FlipLoop.functionNames,
  `CertiLean.EndToEnd.FlipLoop.programEnvironment,
  `CertiLean.EndToEnd.FlipLoop.selfTailAssignedPairs_eq,
  `CertiLean.EndToEnd.FlipLoop.site,
  `CertiLean.EndToEnd.FlipLoop.compatibility,
  `CertiLean.EndToEnd.FlipLoop.b_localType,
  `CertiLean.EndToEnd.FlipLoop.bodyRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.ScopedCapturedReadBoundary.transportOfAgreesAt,
  `CertiLean.CompCert.V318.Concrete.Runtime.ScopedCapturedReadBoundary.afterPapLetMemoryRun,
  `CertiLean.CompCert.V318.Concrete.Runtime.PapLetRun.capturedRead,
  `CertiLean.CompCert.V318.Concrete.Runtime.PapLetRun.afterCapturedReads,
  `CertiLean.CompCert.V318.Concrete.Runtime.PapLetRun.afterLexicalEntry,
  `CertiLean.CompCert.V318.Concrete.Runtime.PapLetRun.prefixLowering,
  `CertiLean.CompCert.V318.Concrete.Runtime.AllocationEntryInvariant.afterPapLet,
  `CertiLean.CompCert.V318.Concrete.Runtime.AllocationEntryRelation.afterPapLet,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.afterPapLet,
  `CertiLean.EmitC.Simulation.PapSetterRuns.steps_append,
  `CertiLean.CompCert.V318.Concrete.Runtime.PapLetRun.targetSteps,
  `CertiLean.CompCert.V318.Concrete.Runtime.PapLetRun.nonempty_resources,
  `CertiLean.EndToEnd.PairWith.pairWith_papLetLocated,
  -- the restart of a self tail call at _start, and the closed execution of flipLoop
  -- through its self tail call (startRuns by Source.closedCall_induction)
  `CertiLean.EmitC.Simulation.BodyCertificate.bodyExecution,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResultRelation.exists_returning,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedFunctionStateRelation.ofSameHeap,
  `CertiLean.EmitC.RuntimeRefinement.CapturedLocalReadWith.relocateLoweringState,
  `CertiLean.CompCert.V318.Concrete.Runtime.AllocationCapturedLocalRead.sourceBinding_eq,
  `CertiLean.EndToEnd.FlipLoop.execution_closed,
  `CertiLean.EndToEnd.LoopParameters.falseExecution,
  `CertiLean.EndToEnd.FlipLoop.sourceExecution,
  `CertiLean.EndToEnd.FlipLoop.returns,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureLocatedRecursive,
  `CertiLean.Runtime.PartialApplication.of_closurePartialApply,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.papLetRecursive,
  `CertiLean.EndToEnd.PairWith.pairWithGlobals,
  `CertiLean.EndToEnd.PairWith.pairWithGlobals_pair,
  `CertiLean.EndToEnd.PairWith.pairWith_papLetRecursive,
  -- the closed self tail recursion of any single declaration whose self calls jump to
  -- _start (SelfTailFunction), and flipLoop as its instance
  `CertiLean.CompCert.V318.Concrete.Runtime.SelfTailFunction,
  `CertiLean.CompCert.V318.Concrete.Runtime.SelfTailCallee.StartRuns,
  `CertiLean.CompCert.V318.Concrete.Runtime.SelfTailCallee.RecursiveUnder,
  `CertiLean.CompCert.V318.Concrete.Runtime.SelfTailCallee.startRuns,
  `CertiLean.CompCert.V318.Concrete.Runtime.SelfTailFunction.closedRecursive,
  `CertiLean.EndToEnd.FlipLoop.selfTailFunction,
  -- the frame after the assignments of a self tail call agrees on every non-void parameter
  -- with the callee frame of the call (selfTailAssignedPairs_bindParams_read)
  `CertiLean.CompCert.V318.Concrete.Runtime.bindParams_read_of_forall_ne,
  `CertiLean.CompCert.V318.Concrete.Runtime.bindParams_read_of_mem_zip,
  `CertiLean.CompCert.V318.Concrete.Runtime.mem_of_mem_filter_zip_fst,
  `CertiLean.CompCert.V318.Concrete.Runtime.bindParams_filter_read,
  `CertiLean.CompCert.V318.Concrete.Runtime.selfTailAssignedPairs_bindParams_read,
  -- binding parameters keeps the variables outside them, the heap and the allocation
  -- frontier
  `CertiLean.CompCert.V318.Concrete.Runtime.bindParams_read_of_read_eq_some,
  -- the bundled records of the setter statements of a partial-application let
  `CertiLean.CompCert.V318.Concrete.Closure.PapSetterSetting,
  `CertiLean.CompCert.V318.Concrete.Closure.ClosureHeaderRead,
  `CertiLean.CompCert.V318.Concrete.Closure.ClosureHeaderRead.of_load_eq,
  `CertiLean.CompCert.V318.Concrete.Closure.ClosureHeaderRead.of_closureAllocationMemory,
  `CertiLean.CompCert.V318.Concrete.Closure.PapAllocationFresh,
  `CertiLean.CompCert.V318.Concrete.Runtime.PapLetSetting.setterSetting,
  `CertiLean.CompCert.V318.Concrete.Runtime.PapLetState,
  -- the calls of a module whose arguments have the callee's parameter types, the
  -- boundary that derives that typing from a call let, and its Boolean check
  `CertiLean.CompCert.V318.Concrete.Runtime.typedCalls,
  `CertiLean.CompCert.V318.Concrete.Runtime.CallParameterTypes.typedCall,
  `CertiLean.CompCert.V318.Concrete.Runtime.CallParameterTypes.check,
  `CertiLean.CompCert.V318.Concrete.Runtime.CallParameterTypes.of_check,
  `CertiLean.CompCert.V318.Concrete.Runtime.CallParameterTypes.checkModule,
  `CertiLean.CompCert.V318.Concrete.Runtime.CallParameterTypes.of_checkModule,
  -- the certified bodies of a module callee, their framed simulation by induction on the
  -- certificate, the module callee they give, the framed call steps of module and extern calls,
  -- and the certificates of the bodies of leaf, mid, tone and wrap
  `CertiLean.CompCert.V318.Concrete.Runtime.CalleeBodyReady,
  `CertiLean.CompCert.V318.Concrete.Runtime.CalleeBodyReady.emitJoinPoints_eq,
  `CertiLean.CompCert.V318.Concrete.Runtime.CalleeBodyReady.framedLocatedRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.ModuleCallee.ofReady,
  `CertiLean.EndToEnd.CallChain.leafReady,
  `CertiLean.EndToEnd.CallChain.midReady,
  `CertiLean.EndToEnd.ToneOf.toneReady,
  `CertiLean.EndToEnd.WrapOf.wrapReady,
  -- duplicate-free identifier lists decided on natural numbers, the DropExport prelude and
  -- the FirstExport string order; the unprototyped calling convention of declarations without a
  -- prototype and of the call of the runtime initializer
  -- the FirstExport string order
  `CertiLean.CompCert.V318.Clight.Positive.nodup_of_map_toNat,
  `CertiLean.EndToEnd.DropExport.prelude_nodup,
  `CertiLean.EndToEnd.FirstExport.strings,
  `CertiLean.EmitC.Surface.FunctionDeclaration.prototyped,
  `CertiLean.EmitC.ToClight.unprototypedCallingConvention,
  `CertiLean.EmitC.ToClight.declarationCallingConvention,
  `CertiLean.EmitC.InitializationClight.unprototypedCall,
  `CertiLean.EmitC.GeneratedMain.UnprototypedVoidCallLowering.ofLowering,
  -- the site record of a closure-located recursive simulation
  `CertiLean.CompCert.V318.Concrete.Runtime.BodySite,
  -- the exclusive closure application and its runtime layer
  `CertiLean.Runtime.exclusiveApplyClosure,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureApplicationRuntimeLayer.applyOneArity,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureApplicationRuntimeLayer.applyExternal,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureApplicationRuntimeLayer.applyOneExternal,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureApplicationRuntimeLayer.ApplyPayload,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureApplicationRuntimeLayer.arity_cases,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureApplicationRuntimeLayer.calleeFunctionType,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureApplicationRuntimeLayer.Call,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureApplicationRuntimeLayer.extend,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureApplicationRuntimeLayer.call_external,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureApplicationRuntimeLayer.Call.payload,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureApplicationRuntimeLayer.exclusive_external,
  `CertiLean.EmitC.Simulation.closureApplicationClightStatement,
  `CertiLean.EmitC.Simulation.ClosureApplicationLetExecution,
  `CertiLean.EmitC.Simulation.ClosureApplicationLetExecution.steps,
  -- the function of an emitted declaration without the string table, and applyTo's
  `CertiLean.EmitC.Program.Certificate.function_mem,
  `CertiLean.EndToEnd.PairWith.applyToDefinition,
  `CertiLean.EndToEnd.PairWith.applyToDefinition_eq,
  `CertiLean.EndToEnd.PairWith.applyToLowered,
  `CertiLean.EndToEnd.PairWith.applyToLowering_function,
  `CertiLean.EndToEnd.PairWith.applyToIdentifier,
  `CertiLean.EndToEnd.PairWith.applyToFunction_mem,
  -- lean_apply_1 on the closure of pairWith
  `CertiLean.EndToEnd.PairWith.applyDispatcher,
  `CertiLean.EndToEnd.PairWith.closureRuntimeIncludes_applyDispatcher,
  `CertiLean.EndToEnd.PairWith.pairDefinition,
  `CertiLean.EndToEnd.PairWith.pairDefinition_eq,
  `CertiLean.EndToEnd.PairWith.pairLowered,
  `CertiLean.EndToEnd.PairWith.pairLowering_function,
  `CertiLean.EndToEnd.PairWith.pairFunction_mem,
  `CertiLean.EndToEnd.PairWith.pairLowered_functionType,
  `CertiLean.EndToEnd.PairWith.pair_symbol,
  `CertiLean.EndToEnd.PairWith.pair_findFunction,
  `CertiLean.EndToEnd.PairWith.pairCode_pair,
  `CertiLean.EndToEnd.PairWith.closure_applyOne,
  -- the closed run of applyTo
  `CertiLean.CompCert.V318.Concrete.Memory.LocalAllocationInvariant.ofAgreesAt_of_le,
  `CertiLean.CompCert.V318.Concrete.Runtime.closureArgumentLoads_congr,
  `CertiLean.CompCert.V318.Concrete.Runtime.ApplyExclusiveCall.of_agreesAt,
  `CertiLean.EndToEnd.PairWith.applyToClosureParameter,
  `CertiLean.EndToEnd.PairWith.applyToArgumentParameter,
  `CertiLean.EndToEnd.PairWith.applyToResultLocal,
  `CertiLean.EndToEnd.PairWith.applyToTemporary,
  `CertiLean.EndToEnd.PairWith.applyToLabel,
  `CertiLean.EndToEnd.PairWith.applyOneIdentifier,
  `CertiLean.EndToEnd.PairWith.applyToFunction,
  `CertiLean.EndToEnd.PairWith.applyToLowered_function,
  `CertiLean.EndToEnd.PairWith.applyToFunction_namesNodup,
  `CertiLean.EndToEnd.PairWith.applyOneIdentifier_not_mem,
  `CertiLean.EndToEnd.PairWith.applyOneIdentifier_eq,
  `CertiLean.EndToEnd.PairWith.applyTo_steps,
  `CertiLean.EndToEnd.PairWith.closure_applyTo,
  -- the generic restart and entry of a self tail recursive declaration
  -- (SelfTailFunction.recursiveUnder, SelfTailFunction.execution_closed), the parameter origins and
  -- scalar arguments of a generated function from the parameter check
  -- (SelfTailFunction.execution_closed_scalars), and flipLoop through them
  -- (SelfTailFunction.recursiveUnder, SelfTailFunction.execution_closed), and flipLoop through them
  `CertiLean.Scope.addParams_used,
  `CertiLean.Scope.addParams_variables,
  `CertiLean.Scope.of_addParams_variables,
  `CertiLean.CompCert.V318.Concrete.Runtime.exists_mem_zip_of_length_eq,
  `CertiLean.CompCert.V318.Concrete.Runtime.SelfTailRestart,
  `CertiLean.CompCert.V318.Concrete.Runtime.AllocationCapturedLocalRead.relocateToOrigin,
  `CertiLean.EmitC.Simulation.ParameterVariableData.nonempty_of_mem,
  `CertiLean.CompCert.V318.Concrete.Runtime.SelfTailCallee.rootAt,
  `CertiLean.CompCert.V318.Concrete.Runtime.SelfTailCallee.currentParameters_eq,
  `CertiLean.CompCert.V318.Concrete.Runtime.SelfTailCallee.currentFunction_eq,
  `CertiLean.CompCert.V318.Concrete.Runtime.SelfTailCallee.entry_read_eq,
  `CertiLean.CompCert.V318.Concrete.Runtime.SelfTailCallee.entry_typed,
  `CertiLean.CompCert.V318.Concrete.Runtime.SelfTailCallee.addParams_variables_of_mem,
  `CertiLean.CompCert.V318.Concrete.Runtime.SelfTailCallee.restart,
  `CertiLean.CompCert.V318.Concrete.Runtime.SelfTailFunction.recursiveUnder,
  `CertiLean.CompCert.V318.Concrete.Runtime.AllocationStateRelation.ofEmptyHeap,
  `CertiLean.CompCert.V318.Concrete.Runtime.SelfTailFunction.execution_closed,
  `CertiLean.EndToEnd.Closing.nonvoid_of_calleeParametersCheck,
  `CertiLean.EndToEnd.Closing.ready_of_calleeParametersCheck,
  `CertiLean.EndToEnd.Closing.checkedOrigins,
  `CertiLean.EndToEnd.Closing.clightParameters_checkedOrigins,
  `CertiLean.EndToEnd.Closing.localTypes_of_calleeParametersCheck,
  `CertiLean.EndToEnd.argumentsCasted_of_ready,
  `CertiLean.EndToEnd.argumentsCasted_of_parametersReady,
  `CertiLean.EndToEnd.parametersTyped_of_scalars,
  `CertiLean.EndToEnd.argumentsRelation_scalars,
  `CertiLean.CompCert.V318.Concrete.Runtime.SelfTailFunction.execution_closed_scalars,
  `CertiLean.EndToEnd.FlipLoop.parametersChecked,
  `CertiLean.EndToEnd.FlipLoop.identifiersChecked,
  `CertiLean.EndToEnd.FlipLoop.callee,
  -- the object-tag fragment (EndToEnd.Closing.Object): bodies on one Option UInt32 object parameter that branch on its tag with straight-line arms; the kernel check ObjectTagReady.check and Closing.Input.objectCheck, the closing theorems objectRefines and objectReturns, and isSome' certified by certilean
  `CertiLean.EndToEnd.objectEntryState_read,
  `CertiLean.EndToEnd.generatedValueType_objectSource,
  `CertiLean.EndToEnd.objectEntryState_discriminant,
  `CertiLean.EndToEnd.objectArgument_casted,
  `CertiLean.EndToEnd.ObjectRefines.returns,
  `CertiLean.EndToEnd.mem_pair,
  `CertiLean.EndToEnd.ObjectTagReady.of_check,
  `CertiLean.EndToEnd.ObjectTagReady.armsReady,
  `CertiLean.EndToEnd.ObjectTagReady.selfCallsReady,
  `CertiLean.EndToEnd.ObjectTagReady.partialApplicationsReady,
  `CertiLean.EndToEnd.ObjectTagReady.localPartialApplicationsReady,
  `CertiLean.EndToEnd.ObjectTagReady.codeReady,
  `CertiLean.EndToEnd.eq_of_isObjectCType,
  `CertiLean.EndToEnd.ofType_leanObjectPointer,
  `CertiLean.EndToEnd.of_objectParameterReady,
  `CertiLean.EndToEnd.of_objectParametersReady,
  `CertiLean.EndToEnd.objectReads,
  `CertiLean.EndToEnd.CheckedProgram.eq_of_input,
  `CertiLean.EndToEnd.inlineHeader_eq,
  `CertiLean.EndToEnd.objectBodyCertificate,
  `CertiLean.EndToEnd.Closing.Input.of_objectEntryCheck,
  `CertiLean.EndToEnd.Closing.Input.of_objectCheck,
  `CertiLean.EndToEnd.Closing.Input.objectRefines,
  `CertiLean.EndToEnd.Closing.Input.objectReturns,
  `CertiLean.EndToEnd.Closing.Input.objectReturns_uint32,
  `CertiLean.EndToEnd.Config.lp64WithFacts,
  `CertiLean.EndToEnd.Closing.headerCertificates,
  `CertiLean.EndToEnd.IsSome.value_eq,
  `CertiLean.EndToEnd.IsSome.code_eq,
  `CertiLean.EndToEnd.IsSome.parameter_eq,
  `CertiLean.EndToEnd.IsSome.isSome'.certified.refines,
  `CertiLean.EndToEnd.IsSome.isSome'.certified.returns,
  -- the object-field fragment (EndToEnd.Closing.Object): object-tag arms with field projections and UInt32 unboxes before straight-line code (ObjectArmReady), simulated by the recursive arm theorems under ObjectFieldContract; getOr0 certified by certilean, with its returns
  `CertiLean.EndToEnd.ObjectArmReady.of_check,
  `CertiLean.EndToEnd.ObjectArmReady.toProjectedLineReady,
  `CertiLean.EndToEnd.ObjectArmReady.emitJoinPoints_eq,
  `CertiLean.EndToEnd.ObjectArmReady.selfCallsReady,
  `CertiLean.EndToEnd.ObjectArmReady.partialApplicationsReady,
  `CertiLean.EndToEnd.ObjectArmReady.localPartialApplicationsReady,
  `CertiLean.EndToEnd.ObjectArmReady.codeReady_of_lexicalCheck,
  `CertiLean.EndToEnd.ObjectArmReady.armRecursive,
  `CertiLean.EndToEnd.ObjectFragment.arm_of_armCheck,
  `CertiLean.EndToEnd.ObjectFragment.objectArmReady,
  `CertiLean.EndToEnd.ObjectFragment.contract_literalPrimitives,
  `CertiLean.EndToEnd.GetOr0.value_eq,
  `CertiLean.EndToEnd.GetOr0.code_eq,
  `CertiLean.EndToEnd.GetOr0.parameter_eq,
  `CertiLean.EndToEnd.GetOr0.getOr0.certified.refines,
  `CertiLean.EndToEnd.GetOr0.getOr0.certified.returns,
  -- the framed steps of erased and small-natural lets and of the optimized if on a byte
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.framedErasedLetRecursive,
  -- the framed steps of object projections and UInt32 unboxes, and the module of field
  -- and fieldOf closed by the module theorem
  `CertiLean.EndToEnd.FieldOf.fieldReady,
  `CertiLean.EndToEnd.FieldOf.fieldOfReady,
  `CertiLean.EndToEnd.FieldOf.closedPrimitives_callsRefine,
  -- shiftLoop, a self tail call assigning two of its three parameters (one from another
  -- parameter), recorded from Lean's compiler and closed through SelfTailFunction
  `CertiLean.EndToEnd.ShiftLoop.evaluation_eq,
  `CertiLean.EndToEnd.ShiftLoop.valid,
  `CertiLean.EndToEnd.ShiftLoop.sections_eq,
  `CertiLean.EndToEnd.ShiftLoop.checks,
  `CertiLean.EndToEnd.ShiftLoop.programCertificate,
  `CertiLean.EndToEnd.ShiftLoop.checked_input,
  `CertiLean.EndToEnd.ShiftLoop.definitions_length,
  `CertiLean.EndToEnd.ShiftLoop.lookup_identifier,
  `CertiLean.EndToEnd.ShiftLoop.function_mem,
  `CertiLean.EndToEnd.ShiftLoop.value_eq,
  `CertiLean.EndToEnd.ShiftLoop.requireFunction_eq,
  `CertiLean.EndToEnd.ShiftLoop.definition_eq,
  `CertiLean.EndToEnd.ShiftLoop.declaration_mem,
  `CertiLean.EndToEnd.ShiftLoop.lowered_eq,
  `CertiLean.EndToEnd.ShiftLoop.placement,
  `CertiLean.EndToEnd.ShiftLoop.functionNames,
  `CertiLean.EndToEnd.ShiftLoop.programEnvironment,
  `CertiLean.EndToEnd.ShiftLoop.selfTailAssignedPairs_eq,
  `CertiLean.EndToEnd.ShiftLoop.site,
  `CertiLean.EndToEnd.ShiftLoop.compatibility,
  `CertiLean.EndToEnd.ShiftLoop.b_localType,
  `CertiLean.EndToEnd.ShiftLoop.bodyRecursive,
  `CertiLean.EndToEnd.ShiftLoop.parametersChecked,
  `CertiLean.EndToEnd.ShiftLoop.identifiersChecked,
  `CertiLean.EndToEnd.ShiftLoop.callee,
  `CertiLean.EndToEnd.ShiftLoop.selfTailFunction,
  `CertiLean.EndToEnd.ShiftLoop.execution_closed,
  `CertiLean.EndToEnd.ShiftLoop.sourceExecution,
  `CertiLean.EndToEnd.ShiftLoop.returns,
  -- the module initializer's local statements of ExitSeven (the boxed constant's call,
  -- store and `lean_mark_persistent`) and the initializer body built from them
  `CertiLean.EndToEnd.ExitSeven.boxedConstant_lookup,
  `CertiLean.EndToEnd.ExitSeven.boxedConstant_writable_of_programMemoryBaseline,
  `CertiLean.EndToEnd.ExitSeven.boxedInitFunction,
  `CertiLean.EndToEnd.ExitSeven.boxedInit_lookup,
  `CertiLean.EndToEnd.ExitSeven.boxUInt32_lookup,
  `CertiLean.EndToEnd.ExitSeven.markPersistent_lookup,
  `CertiLean.EndToEnd.ExitSeven.boxedConstantAssignment,
  `CertiLean.EndToEnd.ExitSeven.boxedConstantPersist,
  `CertiLean.EndToEnd.ExitSeven.boxedConstantAssignment_lowering,
  `CertiLean.EndToEnd.ExitSeven.boxedConstantPersist_lowering,
  `CertiLean.EndToEnd.ExitSeven.boxedInit_run,
  `CertiLean.EndToEnd.ExitSeven.boxedInitIdentifier_eq,
  `CertiLean.EndToEnd.ExitSeven.markPersistentIdentifier_eq,
  `CertiLean.EndToEnd.ExitSeven.initializerLocalStatements_steps,
  `CertiLean.EndToEnd.ExitSeven.initializerLocalChain_eq,
  `CertiLean.EndToEnd.ExitSeven.initializerLocalSequence_eq,
  `CertiLean.EndToEnd.ExitSeven.initializerBody_nonempty,
  -- the emitter facts of a function entry and of a boxed entry, the entry of a boxed
  -- function, their concrete instances on the real emitter, its LP64 lowering and the concrete
  -- CompCert 3.18 model, and the resolved callee of the Clight call steps
  -- the emitter facts of a function entry and of a boxed entry, their concrete instance
  -- on the real emitter, and the resolved callee of the Clight call steps
  `CertiLean.EmitC.RuntimeRefinement.FunctionEmission,
  `CertiLean.EmitC.RuntimeRefinement.BoxedEntryEmission,
  `CertiLean.EmitC.RuntimeRefinement.BoxedArgumentEntry,
  `CertiLean.CompCert.V318.Concrete.Laws.SeventeenArguments.emitFunctionDefinition_eq,
  `CertiLean.CompCert.V318.Concrete.Laws.SeventeenArguments.boxedEntryEmission,
  `CertiLean.CompCert.V318.Concrete.Laws.SeventeenArguments.lowerFunction_eq,
  `CertiLean.CompCert.V318.Concrete.Laws.SeventeenArguments.lowered_parameters,
  `CertiLean.CompCert.V318.Concrete.Laws.SeventeenArguments.lowered_namesNodup,
  `CertiLean.CompCert.V318.Concrete.Laws.SeventeenArguments.exists_functionEntry1,
  `CertiLean.CompCert.V318.Concrete.Laws.SeventeenArguments.exists_boxedArgumentEntry,
  `CertiLean.CompCert.V318.ClightSemantics.CallResolution,
  -- Clight executions under a runtime with more external calls, the `lean_run_main`
  -- runtime layer, and ExitSeven's runtime over it
  `CertiLean.CompCert.V318.Concrete.Runtime.Interface.withExternalCall,
  `CertiLean.CompCert.V318.Concrete.Steps.ofRuntimeExtension,
  `CertiLean.CompCert.V318.Concrete.Runtime.RunMainRuntimeLayer.Call,
  `CertiLean.CompCert.V318.Concrete.Runtime.RunMainRuntimeLayer.extend,
  `CertiLean.CompCert.V318.Concrete.Runtime.RunMainRuntimeLayer.postCallbackEq,
  `CertiLean.CompCert.V318.Concrete.Runtime.RunMainRuntimeLayer.postCallbackEq_preservesExistingBlocks,
  `CertiLean.CompCert.V318.Concrete.Runtime.RunMainRuntimeLayer.callbackExecution,
  `CertiLean.CompCert.V318.Concrete.Runtime.RunMainRuntimeLayer.externalExecution,
  `CertiLean.EndToEnd.ExitSeven.runMainRuntime,
  -- ExitSeven's generated main up to `lean_run_main`
  `CertiLean.CompCert.V318.Concrete.Memory.LocalAllocationInvariant.ofAgreesAtValid,
  `CertiLean.EndToEnd.ExitSeven.markEndIdentifier,
  `CertiLean.EndToEnd.ExitSeven.markEndIdentifier_eq,
  `CertiLean.EndToEnd.ExitSeven.markEnd_lookup,
  `CertiLean.EndToEnd.ExitSeven.markEndHeaderLaws,
  `CertiLean.EndToEnd.ExitSeven.initializationPrefix_nonempty,
  `CertiLean.EndToEnd.ExitSeven.beforeRunMain_nonempty,
  -- worklist links that store the address of the worklist head and pops that decode
  -- the next block, and a linked run for every cold release from a memory that satisfies LinkReady
  `CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.LinkEncoding,
  `CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.LinkEncoding.headAddress,
  `CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.LinkEncoding.headAddress_injective,
  `CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.LinkEncoding.spaced,
  `CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.LinkStore,
  `CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.LinkLoad,
  `CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.LinkLoad.unique,
  `CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.LinkPop,
  `CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.LinkChain,
  `CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.LinkReady,
  `CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.LinkReady.store,
  `CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.LinkReady.free,
  `CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.LinkAgree.symm,
  `CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.ColdRelease.linked,
  -- the closed run of pair, the callee of applyTo on pairWith's closure
  `CertiLean.EndToEnd.PairWith.pairFirstParameter,
  `CertiLean.EndToEnd.PairWith.pairSecondParameter,
  `CertiLean.EndToEnd.PairWith.pairResultLocal,
  `CertiLean.EndToEnd.PairWith.pairTemporary,
  `CertiLean.EndToEnd.PairWith.pairLabel,
  `CertiLean.EndToEnd.PairWith.allocCtorIdentifier,
  `CertiLean.EndToEnd.PairWith.ctorSetIdentifier,
  `CertiLean.EndToEnd.PairWith.pairSetter,
  `CertiLean.EndToEnd.PairWith.pairFunction,
  `CertiLean.EndToEnd.PairWith.pairLowered_function,
  `CertiLean.EndToEnd.PairWith.pairFunction_namesNodup,
  `CertiLean.EndToEnd.PairWith.allocCtorIdentifier_not_mem,
  `CertiLean.EndToEnd.PairWith.ctorSetIdentifier_not_mem,
  `CertiLean.EndToEnd.PairWith.allocCtorIdentifier_eq,
  `CertiLean.EndToEnd.PairWith.ctorSetIdentifier_eq,
  `CertiLean.EndToEnd.PairWith.pairFirstParameter_ne,
  `CertiLean.EndToEnd.PairWith.pairSecondParameter_ne,
  `CertiLean.EndToEnd.PairWith.pair_steps,
  -- ExitSeven's `run_main` callback over `runtimeInterface`
  `CertiLean.EndToEnd.ExitSeven.leanMainFunction,
  `CertiLean.EndToEnd.ExitSeven.leanMain_lookup,
  `CertiLean.EndToEnd.ExitSeven.runMainFunction,
  `CertiLean.EndToEnd.ExitSeven.runMain_lookup,
  `CertiLean.EndToEnd.ExitSeven.leanMain_run,
  `CertiLean.EndToEnd.ExitSeven.runMain_run,
  `CertiLean.EndToEnd.ExitSeven.runMainOccurrence_identifier,
  `CertiLean.EndToEnd.ExitSeven.runMainOccurrence_function,
  `CertiLean.EndToEnd.ExitSeven.runMain_callback,
  `CertiLean.EndToEnd.ExitSeven.runMainPrefix_nonempty,
  `CertiLean.CompCert.V318.Concrete.Runtime.DecRefRuntimeLayer.OwnedDecrement.exists_execution_outside,
  `CertiLean.EndToEnd.ExitSeven.resultObject,
  `CertiLean.EndToEnd.ExitSeven.resultState,
  `CertiLean.EndToEnd.ExitSeven.resultState_wellFormed,
  `CertiLean.EndToEnd.ExitSeven.resultBlocks,
  -- framed self tail recursion (a self tail recursive declaration as a ModuleCallee) and
  -- flipLoop as a declaration of its one-declaration module
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.selfTailSimulation,
  `CertiLean.CompCert.V318.Concrete.Runtime.SelfTailCallee.FramedBody,
  `CertiLean.CompCert.V318.Concrete.Runtime.SelfTailCallee.moduleCallee,
  `CertiLean.EndToEnd.FlipLoop.functions,
  `CertiLean.EndToEnd.FlipLoop.framedBody,
  `CertiLean.EndToEnd.FlipLoop.moduleCallee,
  `CertiLean.EndToEnd.FlipLoop.closedPrimitives_callsRefine,
  `CertiLean.EndToEnd.FlipLoop.closedCall_run,
  -- the closed run of pairWith
  `CertiLean.EndToEnd.PairWith.pairWithFirstParameter,
  `CertiLean.EndToEnd.PairWith.pairWithSecondParameter,
  `CertiLean.EndToEnd.PairWith.pairWithClosureLocal,
  `CertiLean.EndToEnd.PairWith.pairWithResultLocal,
  `CertiLean.EndToEnd.PairWith.pairWithAllocationTemporary,
  `CertiLean.EndToEnd.PairWith.pairWithCallTemporary,
  `CertiLean.EndToEnd.PairWith.pairWithLabel,
  `CertiLean.EndToEnd.PairWith.allocClosureIdentifier,
  `CertiLean.EndToEnd.PairWith.closureSetIdentifier,
  `CertiLean.EndToEnd.PairWith.pairWithFunction,
  `CertiLean.EndToEnd.PairWith.pairWithLowered_function,
  `CertiLean.EndToEnd.PairWith.pairWithFunction_namesNodup,
  `CertiLean.EndToEnd.PairWith.allocClosureIdentifier_not_mem,
  `CertiLean.EndToEnd.PairWith.closureSetIdentifier_not_mem,
  `CertiLean.EndToEnd.PairWith.pairIdentifier_not_mem,
  `CertiLean.EndToEnd.PairWith.applyToIdentifier_not_mem,
  `CertiLean.EndToEnd.PairWith.allocClosureIdentifier_eq,
  `CertiLean.EndToEnd.PairWith.closureSetIdentifier_eq,
  `CertiLean.EndToEnd.PairWith.pairWithFirstParameter_ne,
  `CertiLean.EndToEnd.PairWith.pairWithSecondParameter_ne,
  `CertiLean.EndToEnd.PairWith.pairWithFunctionType_eq,
  `CertiLean.EndToEnd.PairWith.applyToFunctionType_eq,
  `CertiLean.EndToEnd.PairWith.steps_closed,
  `CertiLean.EndToEnd.ExitSeven.initializedRun_exists,
  -- the value generated `main` returns, and ExitSeven's process termination
  `CertiLean.CompCert.V318.Concrete.Runtime.MainResult.Shape.Returns,
  -- ExitSeven's `MainReturns`, from the inversion of every closed run of `main`
  `CertiLean.EndToEnd.ExitSeven.withCall_read_write_inv,
  `CertiLean.EndToEnd.ExitSeven.boxEvaluation_uint32_inv,
  `CertiLean.EndToEnd.ExitSeven.localDeclarations_nodup,
  `CertiLean.EndToEnd.ExitSeven.boxedConstant_closedCall_inv,
  `CertiLean.EndToEnd.ExitSeven.main_closedCall_ok,
  `CertiLean.EndToEnd.ExitSeven.main_returns,
  -- general call-result typing: the result type of a module call from the callee's
  -- typed return, of an extern call from its specification, and the result predicate of a run
  -- (and the return readiness of FlipLoop's framed body at its result type)
  `CertiLean.CompCert.V318.Concrete.Runtime.CallResultType.checkModule,
  `CertiLean.CompCert.V318.Concrete.Runtime.CallResultType.of_checkModule,
  `CertiLean.CompCert.V318.Concrete.Runtime.CallResultType.externType?,
  `CertiLean.CompCert.V318.Concrete.Runtime.CallResultType.checkExtern,
  `CertiLean.CompCert.V318.Concrete.Runtime.CallResultType.of_prim,
  `CertiLean.CompCert.V318.Concrete.Runtime.CallResultType.of_checkExtern,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClightCallRun.mono,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClightCallRun.resultTyped_of_relation,
  `CertiLean.EmitC.ReturnTypeReadiness.CodeReady.alternative,
  `CertiLean.EndToEnd.FlipLoop.x_returnReady,
  -- the lean_obj_tag condition with the memory frame kept, and the framed steps of
  -- an object cases emitted as an if, with the constructor shape of the discriminant a premise
  `CertiLean.CompCert.V318.Concrete.Runtime.exists_framedObjectTagCondition,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.framedObjectTagTwoConstructorRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.framedObjectTagConstructorDefaultRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.framedObjectTagIfRecursive,
  -- the heap-shape field group of the shared heap invariant `HeapInvariant`, kept by
  -- every run of a checked module, at entry and across the call knot; the object-cases
  -- discriminant premise `discriminantShape` from it
  `CertiLean.Simulation.Concrete.Heap.ObjectShape.Holds.mono,
  `CertiLean.Simulation.Concrete.Heap.ObjectShape.Holds.objectTagDiscriminant,
  `CertiLean.Simulation.Concrete.Heap.ShapesKept.insert_replace,
  `CertiLean.Simulation.Concrete.Heap.ShapeStep.allocate,
  `CertiLean.Simulation.Concrete.Heap.ShapeStep.usizeSet,
  `CertiLean.Simulation.Concrete.Heap.ShapeStep.scalarSet,
  `CertiLean.Simulation.Concrete.Heap.ShapeStep.increment,
  `CertiLean.Simulation.Concrete.Heap.CallsShaped.mono,
  `CertiLean.Simulation.Concrete.Heap.CallsShaped.prim,
  `CertiLean.Simulation.Concrete.Heap.checkModule_sound,
  `CertiLean.Simulation.Concrete.Heap.letStep_shaped,
  `CertiLean.Simulation.Concrete.Heap.HeapInvariant.evalLet,
  `CertiLean.Simulation.Concrete.Heap.HeapInvariant.exec,
  `CertiLean.Simulation.Concrete.Heap.HeapInvariant.bindParams_enter,
  `CertiLean.Simulation.Concrete.Heap.HeapInvariant.objectTagDiscriminant,
  `CertiLean.Simulation.Concrete.Heap.HeapInvariant.discriminantShape,
  `CertiLean.Simulation.Concrete.Heap.closedCall_callsShaped,
  -- the three claim levels, their links, and the source and Clight instances
  `CertiLean.Source.Claim.TotalCorrect.partialCorrect,
  `CertiLean.Source.Claim.PartialCorrect.totalCorrect,
  `CertiLean.Source.Claim.TotalCorrect.unique,
  `CertiLean.Source.Claim.uint32Spec_covers,
  `CertiLean.Source.Claim.uint32Spec_distinguishes,
  `CertiLean.Source.Claim.natSpec_covers,
  `CertiLean.Source.Claim.natSpec_distinguishes,
  `CertiLean.Source.Claim.natBoolSpec_covers,
  `CertiLean.Source.Claim.natBoolSpec_distinguishes,
  `CertiLean.Source.Claim.rootSpec_covers,
  `CertiLean.Source.Claim.rootSpec_distinguishes,
  `CertiLean.Source.Claim.uint32Value_injective,
  `CertiLean.Source.Claim.boolValue_injective,
  -- the readback denotation, its soundness and completeness, the closed adequacy theorem and the source-model summaries
  `CertiLean.Source.Readback.denote_let,
  `CertiLean.Source.Readback.denote_jp,
  `CertiLean.Source.Readback.denote_jmp,
  `CertiLean.Source.Readback.denote_return,
  `CertiLean.Source.Readback.denoteAltList_eq,
  `CertiLean.Source.Readback.denote_cases,
  `CertiLean.Source.Readback.evalArgs?_sound,
  `CertiLean.Source.Readback.evalArgs?_of_evalArgs,
  `CertiLean.Source.Readback.evalArgs?_complete,
  `CertiLean.Source.Readback.evalLet?_sound,
  `CertiLean.Source.Readback.evalLet?_complete,
  `CertiLean.Source.Readback.JoinsRealize.nil,
  `CertiLean.Source.Readback.JoinsRealize.agree,
  `CertiLean.Source.Readback.insert_of_not_mem,
  `CertiLean.Source.Readback.denote_sound,
  `CertiLean.Source.Readback.Joins.nil,
  `CertiLean.Source.Readback.Joins.agree,
  `CertiLean.Source.Readback.denote_complete,
  `CertiLean.Source.Readback.closedSummaries_literal,
  `CertiLean.Source.Readback.closedSummaries_call_succ,
  `CertiLean.Source.Readback.declDenote_code,
  `CertiLean.Source.Readback.closedSummaries_sound,
  `CertiLean.Source.Readback.find?_name_of_mem,
  `CertiLean.Source.Readback.closedSummaries_complete,
  `CertiLean.Source.Readback.closedCall_iff,
  `CertiLean.Source.Model.natOf?_iff,
  `CertiLean.Source.Model.natResult?_iff,
  `CertiLean.Source.Model.literal?_iff,
  `CertiLean.Source.Model.prim?_iff,
  `CertiLean.Source.Program.closedCall_iff_readback,
  -- the body validator `BodyModule.validate` with its soundness theorems, the concrete
  -- profiles and the lemmas of `body_ready`
  `CertiLean.CompCert.V318.Concrete.Runtime.eq_of_clightTypeBEq,
  `CertiLean.CompCert.V318.Concrete.Runtime.eq_of_clightTypeListBEq,
  `CertiLean.CompCert.V318.Concrete.Runtime.eq_of_isConstType,
  `CertiLean.CompCert.V318.Concrete.Runtime.isScalarLiteral_sound,
  `CertiLean.CompCert.V318.Concrete.Runtime.CallArgumentTypes.of_check,
  `CertiLean.CompCert.V318.Concrete.Runtime.CallTarget.ofLookup,
  `CertiLean.CompCert.V318.Concrete.Runtime.definitionNamesNodup_of,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyModule.validate,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyProfile.checkValue_sound,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyModule.checkCall_sound,
  `CertiLean.CompCert.V318.Concrete.Runtime.checkCases_sound,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyModule.check_sound,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyModule.validate_sound,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyModule.check_sound_of_holes,
  `CertiLean.CompCert.V318.Concrete.Runtime.prims_withPartialApply_literalRefinement,
  `CertiLean.CompCert.V318.Concrete.Runtime.prims_withPartialApply_boxingRefinement,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyProfile.withLP64Header,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyProfile.dispatcher,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyProfile.header,
  `CertiLean.Tactic.Body.forall_mem_nil_of,
  `CertiLean.Tactic.Body.forall_mem_cons_of,
  -- the framed simulation on the states of an invariant, the bodies with object `cases`
  -- on the states of the heap-shape invariant (`ShapedBodyReady`), its validator and the concrete
  -- object-tag layer
  `CertiLean.CompCert.V318.Concrete.Runtime.FramedLocatedRecursive.on,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClightCallRun.of_framedLocatedRecursiveOn,
  `CertiLean.CompCert.V318.Concrete.Runtime.ObjectTagLayer.header,
  `CertiLean.CompCert.V318.Concrete.Runtime.ShapedBodyReady.emitJoinPoints_eq,
  `CertiLean.CompCert.V318.Concrete.Runtime.ShapedBodyReady.framedLocatedRecursiveOn,
  `CertiLean.CompCert.V318.Concrete.Runtime.ShapedBodyReady.clightCallRun,
  `CertiLean.CompCert.V318.Concrete.Runtime.claimsConstructor_sound,
  `CertiLean.CompCert.V318.Concrete.Runtime.checkObjectCases_sound,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyModule.validateShaped,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyModule.validateShaped_sound,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyModule.validateShapedArmsWith_sound,
  -- the `let` steps on the states of an invariant that they preserve (`LetPreserves`),
  -- the `let`s before an object `cases` (`ShapedBodyReady`) and their shape check
  `CertiLean.CompCert.V318.Concrete.Runtime.letPreserves_true,
  `CertiLean.CompCert.V318.Concrete.Runtime.FramedLocatedRecursive.of_onTrue,
  `CertiLean.CompCert.V318.Concrete.Runtime.heapInvariant_letPreserves_erased,
  `CertiLean.CompCert.V318.Concrete.Runtime.heapInvariant_letPreserves_literal,
  `CertiLean.CompCert.V318.Concrete.Runtime.heapInvariant_letPreserves_constructor,
  `CertiLean.CompCert.V318.Concrete.Runtime.heapInvariant_letPreserves_projection,
  `CertiLean.CompCert.V318.Concrete.Runtime.heapInvariant_letPreserves_unbox,
  `CertiLean.CompCert.V318.Concrete.Runtime.checkLetShape_sound,
  -- the semantic summary, the readback fixed-point equation and the frame of closed calls
  `CertiLean.Source.Readback.semCall_sound,
  `CertiLean.Source.Readback.semCall_eq_some,
  `CertiLean.Source.Readback.semCall_eq_some_iff,
  `CertiLean.Source.Readback.denote_semCall_iff,
  `CertiLean.Source.Readback.semCall_closedCall,
  `CertiLean.Source.Model.semSummaries_call,
  `CertiLean.Source.Program.semCall_eq,
  `CertiLean.Source.Program.semCall_prim,
  `CertiLean.Source.Program.semCall_decl,
  `CertiLean.Source.Model.natResult?_locals,
  `CertiLean.Source.Model.prim?_locals,
  `CertiLean.Source.Model.closedCall_locals,
  `CertiLean.Source.Model.semCall_locals,
  -- the checks of an evaluation from one kernel test of its global names;
  -- distinctness of names by their numbers, with the numbers of the prelude's names computed
  -- once; the ready test on the evaluation with folded identifiers
  `CertiLean.EndToEnd.Evaluation.checks_of_globalsCheck,
  `CertiLean.EndToEnd.Evaluation.checks_of_globalsCheck_of_eq,
  `CertiLean.EndToEnd.nodup_of_natNodupCheck_map,
  `CertiLean.EndToEnd.not_mem_of_natDisjointCheck_map,
  `CertiLean.EndToEnd.preludeNumbers,
  `CertiLean.EndToEnd.lp64Facts_reservedNumbers,
  `CertiLean.EndToEnd.lp64InlineClosureFacts_reservedNumbers,
  `CertiLean.EndToEnd.Closing.Input.withEvaluation_eq,
  `CertiLean.EndToEnd.Closing.Input.of_check_of_evaluation_eq,
  `CertiLean.EndToEnd.Closing.Input.of_objectCheck_of_evaluation_eq,
  -- `LinkReady` over a set of object blocks closed under the release's field
  -- pointers; the old readable-block form as an instance
  `CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.LinkReady.ofReadable,
  `CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.ColdRelease.count_readable,
  -- `certilean_eq` (the body equation of a call, its frame and primitive equations), the
  -- level 3 claim from the semantic summaries, and the soundness of the validator `validate`
  `CertiLean.Source.Program.semCall_of_find?,
  `CertiLean.Source.Program.semCall_body,
  `CertiLean.Source.Model.semSummaries_literal,
  `CertiLean.Source.Model.read_write,
  `CertiLean.Source.Model.read_write_state,
  `CertiLean.Source.Model.read_write_value,
  `CertiLean.Source.Model.read_write_state_value,
  `CertiLean.Source.Model.read_enter,
  `CertiLean.Source.Model.read_enter_state,
  `CertiLean.Source.Model.leave_write,
  `CertiLean.Source.Model.leave_write_state,
  `CertiLean.Source.Model.leave_write_value,
  `CertiLean.Source.Model.leave_write_state_value,
  `CertiLean.Source.Model.leave_enter,
  `CertiLean.Source.Model.tag_scalar,
  `CertiLean.Source.Model.tag_tagged,
  `CertiLean.Source.Model.heap_write,
  `CertiLean.Source.Model.heap_write_state,
  `CertiLean.Source.Model.heap_write_value,
  `CertiLean.Source.Model.heap_write_state_value,
  `CertiLean.Source.Model.heap_enter,
  `CertiLean.Source.Model.heap_enter_state,
  `CertiLean.Source.Model.tag_heap,
  `CertiLean.Source.Model.prim?_nat_add,
  `CertiLean.Source.Model.prim?_nat_add',
  `CertiLean.Source.Model.prim?_nat_sub,
  `CertiLean.Source.Model.prim?_nat_sub',
  `CertiLean.Source.Model.prim?_nat_mul,
  `CertiLean.Source.Model.prim?_nat_mul',
  `CertiLean.Source.Model.prim?_nat_decEq,
  `CertiLean.Source.Model.prim?_nat_decEq',
  `CertiLean.Source.Model.prim?_nat_decLt,
  `CertiLean.Source.Model.prim?_nat_decLt',
  `CertiLean.Source.Model.prim?_nat_decLe,
  `CertiLean.Source.Model.prim?_nat_decLe',
  `CertiLean.Source.Model.prim?_uint8_decEq,
  `CertiLean.Source.Model.prim?_uint32_add,
  `CertiLean.Source.Model.prim?_uint32_mul,
  `CertiLean.Source.Model.prim?_uint32_decEq,
  `CertiLean.Source.Model.prim?_uint32_decLt,
  `CertiLean.Source.Model.bind_some_value,
  `CertiLean.Source.Model.map_some_value,
  `CertiLean.Source.Model.prod_mk_eq_value,
  `CertiLean.Source.Model.scalar_eq_scalar,
  `CertiLean.Source.Model.validate_sound,
  `CertiLean.Source.Model.validate_sound_all,
  `CertiLean.Source.Model.validate_root,
  -- the specification of an injective result encoding and its level 3 claim
  `CertiLean.Source.Claim.valueSpec_covers,
  `CertiLean.Source.Claim.valueSpec_distinguishes,
  -- framed counted increments by any count up to `LEAN_RC_INC_MAX`
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedFramedLocatedRecursive.of_framed,
  `CertiLean.CompCert.V318.Concrete.Runtime.toNat_toUSize_ofNat,
  `CertiLean.CompCert.V318.Concrete.Runtime.incrementArguments_evaluate,
  `CertiLean.CompCert.V318.Concrete.Runtime.IncrementTarget.preservesReservedBlocks,
  `CertiLean.CompCert.V318.Concrete.Runtime.exists_incrementCount_externalCall,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.exists_incrementStep,
  -- the non-final `lean_dec_ref` and `lean_dec` steps for every result relation, and
  -- their framed forms
  `CertiLean.CompCert.V318.Concrete.Memory.State.PreservesReservedBlocks.store,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.exists_nonfinalDecRefStep,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.exists_nonfinalDecStep,
  -- persistent `inc` and `dec`, which emit nothing, for every count, and their framed
  -- and counted framed forms
  `CertiLean.EmitC.RecursiveSimulation.RecursiveBasicBlockSimulation.persistentIncrement,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.afterPersistent,
  `CertiLean.EmitC.RecursiveSimulation.RecursiveBasicBlockSimulation.persistentDecrement,
  -- monotonicity of the count premise in the headroom
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsReady.mono,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedFramedLocatedRecursive.mono,
  -- the LP64 instance of `IsExclusive.refinesRefCount` (the concrete `Slice`)
  `CertiLean.CompCert.V318.Concrete.Runtime.IsExclusive.lp64_refinesRefCount,
  -- the `sset`, `uset` and reference-constructor steps for every result relation, and
  -- their framed forms with a writable scalar area
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.exists_scalarSetStep,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.exists_usizeSetStep,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.exists_referenceConstructorStep,
  `CertiLean.CompCert.V318.Concrete.Runtime.WritableFramedLocatedRecursive.of_framed,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.referenceConstructorLetWritableFramedRecursive,
  -- the tail of the front chain of scalar setters, computed
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarSetChain.strip,
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarSetChain.strip_chain,
  -- the `sset` and `uset` steps on the Clight1 setter bodies for every result
  -- relation, and their framed forms with a writable scalar area
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.exists_scalarSetInternalStep,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.exists_usizeSetInternalStep,
  -- a constructor `let` and its front setter chain from a framed simulation of the rest
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.referenceConstructorLetStripFramedRecursive,
  -- `CountsReady` on heaps of every object kind, from the frozen relation
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsReady.of_constructors,
  `CertiLean.CompCert.V318.Concrete.Runtime.DecRef.CountAt.of_store_ne,
  -- nonpersistent nonfinal decrements keep the shapes and the count floor
  `CertiLean.Simulation.Concrete.Heap.ShapeStep.decrementNonfinal,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsAbove.decrementNonfinal_of_referenceDecrement,
  -- target permissions from the frozen `freeable` field, and counted allocations
  `CertiLean.CompCert.V318.Concrete.Memory.State.hasPermission_of_freeable,
  `CertiLean.CompCert.V318.Concrete.Memory.State.rangePermission_of_freeable,
  `CertiLean.CompCert.V318.Concrete.Runtime.ConstructorHeaderRelation.validAccess,
  `CertiLean.CompCert.V318.Concrete.Runtime.ConstructorHeaderRelation.scalarSuffixWritable,
  `CertiLean.CompCert.V318.Concrete.Runtime.ConstructorHeaderRelation.countWritable,
  `CertiLean.CompCert.V318.Concrete.Runtime.AllocationStateRelation.scalarAreaWritable,
  `CertiLean.CompCert.V318.Concrete.Runtime.AllocationStateRelation.countWritable,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsReady.allocate,
  `CertiLean.CompCert.V318.Concrete.Runtime.ObjectAllocationMemory.exists_counted,
  -- the heap boundary, its derived premises and its preservation lemmas
  `CertiLean.Simulation.Concrete.Heap.HeapBoundary.exists_incrementMemory,
  `CertiLean.Simulation.Concrete.Heap.HeapBoundary.exists_incrementTarget,
  `CertiLean.Simulation.Concrete.Heap.HeapBoundary.exists_decrementMemory,
  `CertiLean.Simulation.Concrete.Heap.HeapBoundary.incrementTarget_agreesAt,
  `CertiLean.Simulation.Concrete.Heap.HeapBoundary.increment,
  `CertiLean.Simulation.Concrete.Heap.HeapBoundary.decrement,
  `CertiLean.Simulation.Concrete.Heap.HeapBoundary.allocate,
  `CertiLean.Simulation.Concrete.Heap.HeapBoundary.enter,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.framedIncHeapRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.framedDecHeapRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.framedCheckedDecHeapRecursive,
  -- counted framed bodies at the root from the heap boundary
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedFramedLocatedRecursive.of_framedOn,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRoot.body_of_heapBoundary,
  -- the call of a certified body from conditions on its arguments, and the generated
  -- callee of a recorded object-tag declaration
  `CertiLean.CompCert.V318.Concrete.Runtime.ParametersTyped.bindParams_exists,
  `CertiLean.CompCert.V318.Concrete.Runtime.ShapedBodyReady.clightCallRun_of_arguments,
  `CertiLean.EndToEnd.Closing.Input.ObjectReady.parameters_eq,
  `CertiLean.EndToEnd.Closing.Input.ObjectReady.generatedCallee,
  -- box and call lets in the bodies with object `cases`
  `CertiLean.CompCert.V318.Concrete.Runtime.heapInvariant_letPreserves_box,
  `CertiLean.CompCert.V318.Concrete.Runtime.heapInvariant_letPreserves_call,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyModule.checkCall_elim,
  `CertiLean.CompCert.V318.Concrete.Runtime.checkCallShape_sound,
  -- the lowering theorem of a module whose callees are ready
  `CertiLean.CompCert.V318.Concrete.Runtime.lower_refines,
  -- a constructor `let` followed by its scalar setters in the certified bodies
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarSetChain.codeReady_tail,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyProfile.checkSetters_sound,
  -- certified bodies that begin with counted reference-count instructions
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedBodyReady,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedBodyReady.countedFramedLocatedRecursive,
  -- counted call runs of counted bodies over a module whose callees are ready
  `CertiLean.CompCert.V318.Concrete.Runtime.EntryCountedCallRun,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClightCallRun.entryCountedCallRun,
  `CertiLean.CompCert.V318.Concrete.Runtime.EntryCountedCallRun.of_countedFramedLocatedRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.lower_entryCountedCallRun,
  -- the run check of bodies that release their owned parameters, and the call of such a body
  `CertiLean.Runtime.ArgumentsReady,
  `CertiLean.Runtime.OwnedLocalsReady.of_arguments,
  `CertiLean.Runtime.OwnedLocalsReady.of_bindParams,
  `CertiLean.CompCert.V318.Concrete.Runtime.HeapImage.argumentsReady,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocalsRunReady.countedClightCallReturn,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyProfile.checkRun,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyProfile.checkRun_sound,
  `CertiLean.CompCert.V318.Concrete.Runtime.ArgumentsCountedRefines,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyProfile.checkRun_argumentsCountedRefines,
  `CertiLean.CompCert.V318.Concrete.Runtime.ReleaseFacts.of_inlineBuild,
  `CertiLean.EndToEnd.inlineDecrementHeader,
  -- counted call runs from the caller's side (argument shapes and count floors)
  `CertiLean.CompCert.V318.Concrete.Runtime.ParametersAbove,
  `CertiLean.CompCert.V318.Concrete.Runtime.ParametersAbove.zero,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsAbove.write,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsAbove.bindParams,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsAbove.bindParams_enter,
  `CertiLean.CompCert.V318.Concrete.Runtime.lower_entryCountedCallRun_of_arguments,
  -- counted bodies over a ready module with the counts after the return
  `CertiLean.CompCert.V318.Concrete.Runtime.EntryCountedCallRun.counted_of_constructors,
  `CertiLean.CompCert.V318.Concrete.Runtime.lower_countedCallRun,
  -- level 3 is level 2 and termination; the existential form `ReturnsCorrectly`, its links to the levels and its source and Clight instances
  `CertiLean.Source.Claim.TotalCorrect.terminates,
  `CertiLean.Source.Claim.TotalCorrect.returnsCorrectly,
  `CertiLean.Source.Claim.ReturnsCorrectly.partialCorrect,
  `CertiLean.Source.Claim.ReturnsCorrectly.totalCorrect,
  `CertiLean.Source.Claim.ReturnsCorrectly.unique,
  `CertiLean.Source.Claim.returnsCorrectly_of_adequacy,
  `CertiLean.Source.Claim.returnsCorrectly_of_clight,
  `CertiLean.Source.Claim.returnsCorrectly_of_clight_setup,
  `CertiLean.Source.Claim.returnsCorrectly_of_returns,
  `CertiLean.Source.Claim.returnsCorrectly_of_refines,
  `CertiLean.Source.Model.returnsCorrectly_of_semCall,
  `CertiLean.Source.Model.value_returnsCorrectly_of_semCall,
  `CertiLean.Source.Model.uint32_returnsCorrectly_of_semCall,
  -- RC erasure: `eraseRC` drops `inc`/`dec`/`del`; runs on `ghostRC rt` (no-op reference counting) and runs of the erasure correspond (both directions, the converse for `rcScoped` code and `LocalsGrow` models); level 2, termination, the existential form and level 3 move from `sourceRun P.eraseRC` to `sourceRunRC P`
  `CertiLean.Source.eraseRCFunDecl_fvarId,
  `CertiLean.Source.eraseRCFunDecl_params,
  `CertiLean.Source.eraseRCFunDecl_value,
  `CertiLean.Source.eraseRCCases_discr,
  `CertiLean.Source.eraseRCJoins_insert,
  `CertiLean.Source.eraseRCJoins_empty,
  `CertiLean.Source.findCtorBody?_eraseRC,
  `CertiLean.Source.findDefaultBody?_eraseRC,
  `CertiLean.Source.selectAlt?_eraseRC,
  `CertiLean.Source.evalArg_ofGhost,
  `CertiLean.Source.evalArg_toGhost,
  `CertiLean.Source.evalArgs_ofGhost,
  `CertiLean.Source.evalArgs_toGhost,
  `CertiLean.Source.evalLet_ofGhost,
  `CertiLean.Source.evalLet_toGhost,
  `CertiLean.Source.bindParams_ghostRC,
  `CertiLean.Source.exec_eraseRC_of_ghost,
  `CertiLean.Source.closedCall_eraseRC_of_ghost,
  `CertiLean.Source.Program.rcScopedDecls_sound,
  `CertiLean.Source.rcScoped_of_findCtorBody?,
  `CertiLean.Source.rcScoped_of_findDefaultBody?,
  `CertiLean.Source.rcScoped_of_selectAlt?,
  `CertiLean.Source.ReadsKept.refl,
  `CertiLean.Source.ReadsKept.trans,
  `CertiLean.Source.Readable.mono,
  `CertiLean.Source.ScopedJoins.mono,
  `CertiLean.Source.bindParams_readable,
  `CertiLean.Source.evalLet_readsKept,
  `CertiLean.Source.ghost_prefix,
  `CertiLean.Source.exec_ghost_of_eraseRC,
  `CertiLean.Source.Model.literal_locals,
  `CertiLean.Source.Model.localsGrow,
  `CertiLean.Source.Model.closedCall_ghost_of_eraseRC,
  `CertiLean.Source.Claim.sourceRunRC_imp,
  `CertiLean.Source.Claim.sourceRun_eraseRC_imp,
  `CertiLean.Source.Claim.PartialCorrect.ofEraseRC,
  `CertiLean.Source.Claim.ReturnsCorrectly.ofEraseRC,
  -- the existential form at Clight from level 1 and a readback equation of the body
  `CertiLean.Source.Claim.returnsCorrectly_of_refines_denote,
  -- the existential form at Clight for an `Option UInt32` argument, from `ObjectReturns` and from level 1 and a readback equation
  `CertiLean.Source.Claim.returnsCorrectly_of_objectReturns,
  `CertiLean.Source.Claim.returnsCorrectly_of_objectRefines_denote,
  -- the concrete instance of the bundled boxed-declaration entry
  `CertiLean.CompCert.V318.Concrete.Laws.SeventeenArguments.exists_boxedDeclarationEntry,
  -- the header checker `execStmt?` is sound at every model and, at the concrete model, a body it runs to `.returned v` computes `v`; the `uint32_t` functions of `lean.h` compute their Lean definitions
  `CertiLean.Runtime.Header.Inline.evalExpr?_sound,
  `CertiLean.Runtime.Header.Inline.execStmt?_sound,
  `CertiLean.Runtime.Header.Inline.steps_of_execStmt?,
  `CertiLean.Runtime.Header.Inline.computes_of_execStmt?,
  `CertiLean.Tactic.Header.UInt32.computes_add,
  `CertiLean.Tactic.Header.UInt32.computes_sub,
  `CertiLean.Tactic.Header.UInt32.computes_mul,
  `CertiLean.Tactic.Header.UInt32.computes_div,
  `CertiLean.Tactic.Header.UInt32.computes_mod,
  `CertiLean.Tactic.Header.UInt32.computes_land,
  `CertiLean.Tactic.Header.UInt32.computes_lor,
  `CertiLean.Tactic.Header.UInt32.computes_xor,
  `CertiLean.Tactic.Header.UInt32.computes_shiftLeft,
  `CertiLean.Tactic.Header.UInt32.computes_shiftRight,
  `CertiLean.Tactic.Header.UInt32.computes_complement,
  `CertiLean.Tactic.Header.UInt32.computes_neg,
  `CertiLean.Tactic.Header.UInt32.computes_decEq,
  `CertiLean.Tactic.Header.UInt32.computes_decLt,
  `CertiLean.Tactic.Header.UInt32.computes_decLe,
  `CertiLean.Tactic.Header.UInt32.computes_toUInt8,
  `CertiLean.Tactic.Header.UInt32.computes_toUInt16,
  `CertiLean.Tactic.Header.UInt32.computes_toUInt64,
  `CertiLean.Tactic.Header.UInt32.computes_toUSize,
  -- the `double` functions of `lean.h` return the binary64 operations of the concrete model
  `CertiLean.Tactic.Header.Float.computes_add,
  `CertiLean.Tactic.Header.Float.computes_sub,
  `CertiLean.Tactic.Header.Float.computes_mul,
  `CertiLean.Tactic.Header.Float.computes_div,
  `CertiLean.Tactic.Header.Float.computes_negate,
  `CertiLean.Tactic.Header.Float.computes_beq,
  `CertiLean.Tactic.Header.Float.computes_decLe,
  `CertiLean.Tactic.Header.Float.computes_decLt,
  `CertiLean.Tactic.Header.Float.computes_ofUInt8,
  `CertiLean.Tactic.Header.Float.computes_ofUInt16,
  `CertiLean.Tactic.Header.Float.computes_ofUInt32,
  `CertiLean.Tactic.Header.Float.computes_ofUInt64,
  `CertiLean.Tactic.Header.Float.computes_ofUSize,
  `CertiLean.Tactic.Header.Float.computes_toFloat32,
  `CertiLean.Tactic.Header.Float.computes_ofFloat32,
  -- the `uint64_t` functions of `lean.h` compute their Lean definitions
  `CertiLean.Tactic.Header.UInt64.computes_add,
  `CertiLean.Tactic.Header.UInt64.computes_sub,
  `CertiLean.Tactic.Header.UInt64.computes_mul,
  `CertiLean.Tactic.Header.UInt64.computes_div,
  `CertiLean.Tactic.Header.UInt64.computes_mod,
  `CertiLean.Tactic.Header.UInt64.computes_land,
  `CertiLean.Tactic.Header.UInt64.computes_lor,
  `CertiLean.Tactic.Header.UInt64.computes_xor,
  `CertiLean.Tactic.Header.UInt64.computes_shiftLeft,
  `CertiLean.Tactic.Header.UInt64.computes_shiftRight,
  `CertiLean.Tactic.Header.UInt64.computes_complement,
  `CertiLean.Tactic.Header.UInt64.computes_neg,
  `CertiLean.Tactic.Header.UInt64.computes_decEq,
  `CertiLean.Tactic.Header.UInt64.computes_decLt,
  `CertiLean.Tactic.Header.UInt64.computes_decLe,
  `CertiLean.Tactic.Header.UInt64.computes_toUInt8,
  `CertiLean.Tactic.Header.UInt64.computes_toUInt16,
  `CertiLean.Tactic.Header.UInt64.computes_toUInt32,
  `CertiLean.Tactic.Header.UInt64.computes_toUSize,
  -- the validator route of the closing theorem: object and erased parameters, the
  -- generated callee of a ready declaration, and its refinement with its calls closed
  `CertiLean.EndToEnd.Closing.eq_of_sameConstType,
  `CertiLean.EndToEnd.Closing.of_objectParameterEntry,
  `CertiLean.EndToEnd.Closing.of_calleeParametersReady,
  `CertiLean.EndToEnd.Closing.localType_of_calleeParametersReady,
  `CertiLean.EndToEnd.Closing.byValueType_of_calleeParametersReady,
  `CertiLean.EndToEnd.Closing.calleeOrigins,
  `CertiLean.EndToEnd.Closing.Input.of_calleeCheck,
  `CertiLean.EndToEnd.Closing.Input.of_calleeCheck_of_evaluation_eq,
  `CertiLean.EndToEnd.Closing.Input.CalleeReady.callee,
  `CertiLean.EndToEnd.Closing.Input.CalleeReady.bodiesRefine,
  `CertiLean.EndToEnd.Closing.Input.CalleeReady.callRefines,
  -- `CountsReady` through `sset`, `uset` and constructor allocation, the local count
  -- `LocalCount`, and the counted framed setters and constructor lets
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsReady.replaceObject_store,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsReady.of_agreesAt,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsReady.allocate_of_relation,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocalCount.constructorLet,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocalCount.replaceObject,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocalCount.scalarSet,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocalCount.usizeSet,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsAbove.increment_raise,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocalCount.countsAbove_increment,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedFramedScalarSetRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedFramedUSizeSetRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedFramedScalarSetInternalRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedFramedUSizeSetInternalRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedReferenceConstructorLetRecursive,
  -- the counted call `CountedClightCallRun` (`CountsReady` at the call and after the
  -- return), its weakening, its constructor-heap instance and the `HeapBoundary` through a call
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedClightCallRun.mono,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClightCallRun.counted_of_constructors,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedClightCallRun.heapBoundary,
  -- the bodies of the validator route (field projections and UInt32 unboxes before a
  -- casesLine body) and the readiness facts of their generated callee
  `CertiLean.EndToEnd.Closing.ProjectedLineReady.of_check,
  `CertiLean.EndToEnd.Closing.ProjectedLineReady.emitJoinPoints_eq,
  `CertiLean.EndToEnd.Closing.ProjectedLineReady.selfCallsReady,
  `CertiLean.EndToEnd.Closing.ProjectedLineReady.localPartialApplicationsReady,
  `CertiLean.EndToEnd.Closing.ProjectedLineReady.codeReady_of_lexicalCheck,
  `CertiLean.EndToEnd.Closing.ProjectedLineReady.codeReady_of_lexicalCheck_parameters,
  -- and the boxes of scalars of the validator route, bound before they are read
  `CertiLean.EndToEnd.codeReady_let_of_next,
  `CertiLean.EndToEnd.Closing.ProjectedLineReady.boxesBound_next,
  `CertiLean.EndToEnd.Closing.ProjectedLineReady.boxesBound_box,
  `CertiLean.EndToEnd.Closing.ProjectedLineReady.boxesBound_of_straightLine,
  `CertiLean.EndToEnd.ObjectArmReady.boxesBound,
  -- the `uint8_t` and `uint16_t` functions of `lean.h` compute their Lean definitions
  `CertiLean.Tactic.Header.UInt8.computes_add,
  `CertiLean.Tactic.Header.UInt8.computes_sub,
  `CertiLean.Tactic.Header.UInt8.computes_mul,
  `CertiLean.Tactic.Header.UInt8.computes_div,
  `CertiLean.Tactic.Header.UInt8.computes_mod,
  `CertiLean.Tactic.Header.UInt8.computes_land,
  `CertiLean.Tactic.Header.UInt8.computes_lor,
  `CertiLean.Tactic.Header.UInt8.computes_xor,
  `CertiLean.Tactic.Header.UInt8.computes_shiftLeft,
  `CertiLean.Tactic.Header.UInt8.computes_shiftRight,
  `CertiLean.Tactic.Header.UInt8.computes_complement,
  `CertiLean.Tactic.Header.UInt8.computes_neg,
  `CertiLean.Tactic.Header.UInt8.computes_decEq,
  `CertiLean.Tactic.Header.UInt8.computes_decLt,
  `CertiLean.Tactic.Header.UInt8.computes_decLe,
  `CertiLean.Tactic.Header.UInt8.computes_toUInt16,
  `CertiLean.Tactic.Header.UInt8.computes_toUInt32,
  `CertiLean.Tactic.Header.UInt8.computes_toUInt64,
  `CertiLean.Tactic.Header.UInt8.computes_toUSize,
  `CertiLean.Tactic.Header.UInt16.computes_add,
  `CertiLean.Tactic.Header.UInt16.computes_sub,
  `CertiLean.Tactic.Header.UInt16.computes_mul,
  `CertiLean.Tactic.Header.UInt16.computes_div,
  `CertiLean.Tactic.Header.UInt16.computes_mod,
  `CertiLean.Tactic.Header.UInt16.computes_land,
  `CertiLean.Tactic.Header.UInt16.computes_lor,
  `CertiLean.Tactic.Header.UInt16.computes_xor,
  `CertiLean.Tactic.Header.UInt16.computes_shiftLeft,
  `CertiLean.Tactic.Header.UInt16.computes_shiftRight,
  `CertiLean.Tactic.Header.UInt16.computes_complement,
  `CertiLean.Tactic.Header.UInt16.computes_neg,
  `CertiLean.Tactic.Header.UInt16.computes_decEq,
  `CertiLean.Tactic.Header.UInt16.computes_decLt,
  `CertiLean.Tactic.Header.UInt16.computes_decLe,
  `CertiLean.Tactic.Header.UInt16.computes_toUInt8,
  `CertiLean.Tactic.Header.UInt16.computes_toUInt32,
  `CertiLean.Tactic.Header.UInt16.computes_toUInt64,
  `CertiLean.Tactic.Header.UInt16.computes_toUSize,
  -- 16 `size_t` functions of `lean.h` compute their Lean definitions
  `CertiLean.Tactic.Header.USize.computes_add,
  `CertiLean.Tactic.Header.USize.computes_sub,
  `CertiLean.Tactic.Header.USize.computes_div,
  `CertiLean.Tactic.Header.USize.computes_mod,
  `CertiLean.Tactic.Header.USize.computes_land,
  `CertiLean.Tactic.Header.USize.computes_lor,
  `CertiLean.Tactic.Header.USize.computes_xor,
  `CertiLean.Tactic.Header.USize.computes_complement,
  `CertiLean.Tactic.Header.USize.computes_neg,
  `CertiLean.Tactic.Header.USize.computes_decEq,
  `CertiLean.Tactic.Header.USize.computes_decLt,
  `CertiLean.Tactic.Header.USize.computes_decLe,
  `CertiLean.Tactic.Header.USize.computes_toUInt8,
  `CertiLean.Tactic.Header.USize.computes_toUInt16,
  `CertiLean.Tactic.Header.USize.computes_toUInt32,
  `CertiLean.Tactic.Header.USize.computes_toUInt64,
  -- the `Bool` conversions of `lean.h` compute their Lean definitions
  `CertiLean.Tactic.Header.Bool.computes_toUInt16,
  `CertiLean.Tactic.Header.Bool.computes_toUInt32,
  `CertiLean.Tactic.Header.Bool.computes_toUInt64,
  `CertiLean.Tactic.Header.Bool.computes_toUSize,
  -- the lexical check of a whole body (the tags of one constructor per `cases` block)
  -- implies the lexical check with the constructor tags of the body
  `CertiLean.EndToEnd.constructorTags_eq_of_typeKey_eq,
  `CertiLean.EndToEnd.casesCheck_of_casesCheckBody,
  `CertiLean.EndToEnd.lexicalCheck_of_lexicalCheckBody,
  `CertiLean.EndToEnd.lexicalCheckAlternativeList_of_lexicalCheckBodyAlternativeList,
  `CertiLean.EndToEnd.lexicalCheckAlternative_of_lexicalCheckBodyAlternative,
  -- initialized flexible array members: the static `lean_string_object` values of ground
  -- strings lower to the bytes their C initializer denotes under GNU C
  `CertiLean.EmitC.ToClight.groundInitializer?_eq_some,
  `CertiLean.CompCert.V318.Concrete.Global.byteInitializers_aligned,
  `CertiLean.CompCert.V318.Concrete.Global.groundInitializer_eq_byteInitializers,
  `CertiLean.CompCert.V318.Concrete.Global.groundInitializer_ready,
  `CertiLean.CompCert.V318.Concrete.Global.lp64ClightContext_groundStringObject,
  -- `LinkReady` (the premise of `ColdRelease.linked`) over the blocks of the source
  -- objects from the heap relation, and the field count of a release below `UInt32.size`
  `CertiLean.CompCert.V318.Concrete.Runtime.AllocationStateRelation.linkReady,
  `CertiLean.Simulation.Concrete.Heap.HeapBoundary.linkReady,
  `CertiLean.Simulation.Concrete.Heap.HeapBoundary.coldRelease_linked,
  `CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.headerField?_lt,
  -- the shape step of a returned call, and the heap boundary through a returned
  -- counted call
  `CertiLean.Simulation.Concrete.Heap.ShapeStep.leave,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedClightCallRun.heapBoundary_of_returned,
  -- determinism of the Clight steps that call no external function (evaluation, function entry, one step), the states of a call of a function with a call-free body and their deterministic steps; the concrete model satisfies the hypotheses; the call site of a header function
  `CertiLean.CompCert.V318.ClightSemantics.EvalExpr.unique,
  `CertiLean.CompCert.V318.ClightSemantics.EvalLValue.unique,
  `CertiLean.CompCert.V318.ClightSemantics.EvalExprList.unique,
  `CertiLean.CompCert.V318.ClightSemantics.AllocateVariables.unique,
  `CertiLean.CompCert.V318.ClightSemantics.BindParameters.unique,
  `CertiLean.CompCert.V318.ClightSemantics.FunctionEntry1.unique,
  `CertiLean.CompCert.V318.ClightSemantics.Step.unique,
  `CertiLean.CompCert.V318.ClightSemantics.sequenceOfLabeledStatements_callFree,
  `CertiLean.CompCert.V318.ClightSemantics.selectSwitchCase_callFree,
  `CertiLean.CompCert.V318.ClightSemantics.selectSwitchDefault_callFree,
  `CertiLean.CompCert.V318.ClightSemantics.selectSwitch_callFree,
  `CertiLean.CompCert.V318.ClightSemantics.callContinuation_of_callFreeTo,
  `CertiLean.CompCert.V318.ClightSemantics.findLabel_callFree,
  `CertiLean.CompCert.V318.ClightSemantics.findLabelInLabeled_callFree,
  `CertiLean.CompCert.V318.ClightSemantics.Continuation.IsCall.callFreeTo_self,
  `CertiLean.CompCert.V318.ClightSemantics.Continuation.IsCall.eq_of_callFreeTo,
  `CertiLean.CompCert.V318.ClightSemantics.CallFreeState.not_callsExternal,
  `CertiLean.CompCert.V318.ClightSemantics.CallFreeState.ne_returning,
  `CertiLean.CompCert.V318.ClightSemantics.CallFreeState.step,
  `CertiLean.CompCert.V318.ClightSemantics.CallFreeState.step_unique,
  `CertiLean.CompCert.V318.ClightSemantics.Step.not_returning_stop,
  `CertiLean.CompCert.V318.Concrete.Laws.stepFunctional,
  `CertiLean.Runtime.Header.Inline.Computes.callReturn,
  -- level 3 over a transition system; the source at level 2; level 3 at Clight for call-free bodies
  `CertiLean.Source.Claim.StepSystem.Halts.not_diverges,
  `CertiLean.Source.Claim.StepSystem.Halts.reaches,
  `CertiLean.Source.Claim.StepSystem.Halts.final_of_stuck,
  `CertiLean.Source.Claim.StepSystem.Halts.ends,
  `CertiLean.Source.Claim.StepSystem.Ends.halts,
  `CertiLean.Source.Claim.StepSystem.Ends.unique,
  `CertiLean.Source.Claim.StepSystem.Run.unique,
  `CertiLean.Source.Claim.sourceRun_outcomeUnique,
  `CertiLean.Source.Claim.partialCorrect_of_adequacy,
  `CertiLean.Source.Model.Certificate.partialCorrect,
  `CertiLean.Source.Model.Certificate.returnsCorrectly,
  `CertiLean.Source.Claim.clightSystem_ends_of_steps,
  `CertiLean.Source.Claim.clightSystem_deterministic,
  `CertiLean.Source.Claim.totalCorrect_of_callFree,
  `CertiLean.Source.Model.partialCorrect_of_semCall,
  `CertiLean.Source.Model.uint32_partialCorrect_of_semCall,
  `CertiLean.Source.Model.value_partialCorrect_of_semCall,
  -- the header-table externs are steps of the source model (`Source.Model.Prim.row`)
  -- the header-table externs are steps of the source model (`Source.Model.Prim.header`)
  -- and run on Clight (`Header.callsRefine_prim`); the extern check needs a header-table row
  `CertiLean.Source.Model.prims_call,
  `CertiLean.Source.Model.Prim.not_of_not_mem,
  `CertiLean.Source.Model.Prim.eq_none,
  `CertiLean.CompCert.V318.Concrete.Runtime.CallsRefine.of_eq_none,
  `CertiLean.CompCert.V318.Concrete.Runtime.CallTarget.checkExtern_eq_false,
  `CertiLean.CompCert.V318.Concrete.Runtime.Header.ClightCallRun.of_computes,
  `CertiLean.CompCert.V318.Concrete.Runtime.Header.callsRefine_prim,
  -- the exact-header profile is cumulative (boxing certificates and setters of the
  -- exact runtime header)
  `CertiLean.EmitC.GeneratedMain.InlineRuntimeHeaderClight.scalarBoxCertificate_of_build,
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarSetters.ofInlineBuild,
  -- level 3 at Clight for the certified call-free scalar bodies (`f.certified.total`)
  `CertiLean.Source.Claim.totalCorrect_of_refines_denote,
  `CertiLean.Source.Claim.uint8Value_injective,
  `CertiLean.Source.Claim.uint16Value_injective,
  `CertiLean.Source.Claim.usizeValue_injective,
  `CertiLean.Source.Claim.enumValue_injective,
  -- `Char` results as the `int` word of the code point (`LeanScalar.char`)
  `CertiLean.Source.Claim.charValue_injective,
  -- the `lean.h` symbol of a header-table row (checked against the header_row attribute)
  -- level 3 for the header functions by one lemma from `Computes`
  `CertiLean.Tactic.Header.totalCorrect_of_computes,
  `CertiLean.Tactic.Header.longValue_injective,
  -- the binary64 operations at Lean's `Float` (level 3 of the `double` functions); inputs and results represented by relations; the level-3 statement of a header row
  `CertiLean.Tactic.Header.Row.totalCorrect,
  `CertiLean.Source.Claim.clightValueInputs,
  `CertiLean.Source.Claim.clightValueOutputs,
  `CertiLean.Source.Claim.totalCorrect_of_callFree_values,
  `CertiLean.Tactic.Header.totalCorrect_of_computes_values,
  `CertiLean.Tactic.Header.LeanFloat.pack_unpack,
  `CertiLean.Tactic.Header.LeanFloat.model_ofBits_toBits,
  `CertiLean.Tactic.Header.LeanFloat.ofBits_toBits,
  `CertiLean.Tactic.Header.LeanFloat.model_eq_nan_of_isNaN,
  `CertiLean.CompCert.V318.Concrete.Binary64.model_binary,
  `CertiLean.CompCert.V318.Concrete.Binary64.model_add,
  `CertiLean.CompCert.V318.Concrete.Binary64.model_sub,
  `CertiLean.CompCert.V318.Concrete.Binary64.model_mul,
  `CertiLean.CompCert.V318.Concrete.Binary64.model_div,
  `CertiLean.CompCert.V318.Concrete.Binary64.ofBits_add,
  `CertiLean.CompCert.V318.Concrete.Binary64.ofBits_sub,
  `CertiLean.CompCert.V318.Concrete.Binary64.ofBits_mul,
  `CertiLean.CompCert.V318.Concrete.Binary64.ofBits_div,
  `CertiLean.Tactic.Header.LeanFloat.FloatRep,
  `CertiLean.Tactic.Header.LeanFloat.floatRep_distinguishes,
  `CertiLean.Tactic.Header.LeanFloat.FloatPairRep,
  `CertiLean.Tactic.Header.LeanFloat.floatPairRep_covers,
  `CertiLean.Tactic.Header.LeanFloat.totalCorrect_add,
  `CertiLean.Tactic.Header.LeanFloat.totalCorrect_sub,
  `CertiLean.Tactic.Header.LeanFloat.totalCorrect_mul,
  `CertiLean.Tactic.Header.LeanFloat.totalCorrect_div,
  -- the counted call of a generated callee whose body is projections, counted and
  -- persistent inc/dec and checked dec in any order, then a return, on heaps of every object kind
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedClightCallRun.of_countedReturnRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedRunReady.countedReturnRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedRunReady.returnShaped,
  `CertiLean.CompCert.V318.Concrete.Runtime.lower_countedClightCallRun,
  `CertiLean.CompCert.V318.Concrete.Runtime.lower_countedClightCallRun_heapBoundary,
  -- the `double` comparisons, unsigned conversions and negation at Lean's `Float` (level 3 of the comparisons and the negation; header rows of the comparisons and conversions)
  `CertiLean.Tactic.Header.LeanFloat.decide_lt,
  `CertiLean.Tactic.Header.LeanFloat.decide_le,
  `CertiLean.CompCert.V318.Concrete.Binary64.equal_eq_beq,
  `CertiLean.CompCert.V318.Concrete.Binary64.less_eq_lt,
  `CertiLean.CompCert.V318.Concrete.Binary64.lessEqual_eq_le,
  `CertiLean.CompCert.V318.Concrete.Binary64.ofWord32_unsigned,
  `CertiLean.CompCert.V318.Concrete.Binary64.ofWord32_unsigned_uint8,
  `CertiLean.CompCert.V318.Concrete.Binary64.ofWord32_unsigned_uint16,
  `CertiLean.CompCert.V318.Concrete.Binary64.ofWord64_unsigned,
  `CertiLean.CompCert.V318.Concrete.Binary64.ofWord64_unsigned_usize,
  `CertiLean.Tactic.Header.Float.computes_beq_toBits,
  `CertiLean.Tactic.Header.Float.computes_lt_toBits,
  `CertiLean.Tactic.Header.Float.computes_decLt_toBits,
  `CertiLean.Tactic.Header.Float.computes_le_toBits,
  `CertiLean.Tactic.Header.Float.computes_decLe_toBits,
  `CertiLean.Tactic.Header.UInt8.computes_toFloat,
  `CertiLean.Tactic.Header.UInt16.computes_toFloat,
  `CertiLean.Tactic.Header.UInt32.computes_toFloat,
  `CertiLean.Tactic.Header.UInt64.computes_toFloat,
  `CertiLean.Tactic.Header.USize.computes_toFloat,
  `CertiLean.Tactic.Header.LeanFloat.totalCorrect_beq,
  `CertiLean.Tactic.Header.LeanFloat.totalCorrect_lt,
  `CertiLean.Tactic.Header.LeanFloat.totalCorrect_le,
  `CertiLean.Tactic.Header.LeanFloat.unpack_of_neg_sign,
  `CertiLean.Tactic.Header.LeanFloat.valid_of_unpack_ne,
  `CertiLean.CompCert.V318.Concrete.Binary64.mantissa_neg,
  `CertiLean.CompCert.V318.Concrete.Binary64.exponent_neg,
  `CertiLean.CompCert.V318.Concrete.Binary64.sign_neg,
  `CertiLean.CompCert.V318.Concrete.Binary64.unpack_neg,
  `CertiLean.CompCert.V318.Concrete.Binary64.model_neg,
  `CertiLean.CompCert.V318.Concrete.Binary64.ofBits_neg,
  `CertiLean.Tactic.Header.LeanFloat.FloatArgRep,
  `CertiLean.Tactic.Header.LeanFloat.floatArgRep_covers,
  `CertiLean.Tactic.Header.LeanFloat.totalCorrect_neg,
  -- level 3 at Clight across internal calls (a set of internal functions closed under calls: determinism and the bridge from the existential form)
  `CertiLean.CompCert.V318.Clight.Statement.callsWithin,
  `CertiLean.CompCert.V318.Clight.LabeledStatements.callsWithin,
  `CertiLean.CompCert.V318.Clight.Statement.callsWithin_of_callFree,
  `CertiLean.CompCert.V318.ClightSemantics.sequenceOfLabeledStatements_callsWithin,
  `CertiLean.CompCert.V318.ClightSemantics.selectSwitchCase_callsWithin,
  `CertiLean.CompCert.V318.ClightSemantics.selectSwitchDefault_callsWithin,
  `CertiLean.CompCert.V318.ClightSemantics.selectSwitch_callsWithin,
  `CertiLean.CompCert.V318.ClightSemantics.Continuation.CallsWithinTo,
  `CertiLean.CompCert.V318.ClightSemantics.Continuation.CallsWithinTo.callContinuation,
  `CertiLean.CompCert.V318.ClightSemantics.Continuation.isCall_callContinuation,
  `CertiLean.CompCert.V318.ClightSemantics.Continuation.IsCall.callsWithinTo_self,
  `CertiLean.CompCert.V318.ClightSemantics.Continuation.CallsWithinTo.eq_or_call,
  `CertiLean.CompCert.V318.ClightSemantics.findLabel_callsWithin,
  `CertiLean.CompCert.V318.ClightSemantics.findLabelInLabeled_callsWithin,
  `CertiLean.CompCert.V318.ClightSemantics.EntryLocals,
  `CertiLean.CompCert.V318.ClightSemantics.SetFrame,
  `CertiLean.CompCert.V318.ClightSemantics.CallsClosed,
  `CertiLean.CompCert.V318.ClightSemantics.CallsClosed.of_callFree,
  `CertiLean.CompCert.V318.ClightSemantics.CallsState,
  `CertiLean.CompCert.V318.ClightSemantics.CallsState.not_callsExternal,
  -- `CallsState.step`, restated in the tests (the instance with no external function
  -- of `ExternalCallsState.step`, `Semantics/DeterministicExternal.lean`)
  `CertiLeanTest.InternalCalls.CertiLean.CompCert.V318.ClightSemantics.CallsState.step,
  `CertiLean.CompCert.V318.ClightSemantics.CallsState.step_unique,
  `CertiLean.CompCert.V318.ClightSemantics.Continuation.sizeOf_le_rebase,
  `CertiLean.CompCert.V318.ClightSemantics.Continuation.call_rebase_ne,
  -- the four theorems for a set closed under internal calls, restated in the tests
  -- (the instances with no external function of the forms of `Source/ClaimExternal.lean`)
  `CertiLeanTest.InternalCalls.CertiLean.Source.Claim.clightSystem_deterministic_of_callsClosed,
  `CertiLeanTest.InternalCalls.CertiLean.Source.Claim.clightSystem_ends_of_callsSteps,
  `CertiLeanTest.InternalCalls.CertiLean.Source.Claim.totalCorrect_of_callsClosed_values,
  `CertiLeanTest.InternalCalls.CertiLean.Source.Claim.totalCorrect_of_callsClosed,
  `CertiLean.Source.Claim.callsClosed_of_definitions,
  -- bodies that call internal functions (`evalArgs?`, `CallsReturn` and its soundness, `computes_of_callsReturn`); level 3 from `Computes` across calls
  `CertiLean.Runtime.Header.Inline.evalArgs?,
  `CertiLean.Runtime.Header.Inline.evalArgs?_sound,
  `CertiLean.Runtime.Header.Inline.CallTarget,
  `CertiLean.Runtime.Header.Inline.CallsReturn,
  `CertiLean.Runtime.Header.Inline.CallsReturn.steps,
  `CertiLean.Runtime.Header.Inline.computes_of_callsReturn,
  `CertiLean.Tactic.Header.totalCorrect_of_computes_callsClosed,
  -- Runs of a body to a stopping state (`CallsReach`), its `CallsReturn` and its execution
  `CertiLean.Runtime.Header.Inline.CallsReach,
  `CertiLean.Runtime.Header.Inline.CallsReach.callsReturn,
  `CertiLean.Runtime.Header.Inline.CallsReach.steps,
  -- ground statics (m_rc = 0), lean_mark_persistent and closed constants (lean_obj_once)
  -- on the source side
  `CertiLean.Runtime.HeapObject.groundString,
  `CertiLean.Runtime.HeapObject.groundString_references,
  `CertiLean.Runtime.HeapObject.groundString_valid,
  `CertiLean.Runtime.GroundStaticRead,
  `CertiLean.Runtime.GroundStaticRead.deterministic,
  `CertiLean.Runtime.GroundStaticRead.uncounted,
  `CertiLean.Runtime.Primitives.withGroundStatics,
  `CertiLean.Runtime.Primitives.withGroundStatics_call_other,
  `CertiLean.Runtime.Payload.persistentChildren?,
  `CertiLean.Runtime.MarkPersistentStep,
  `CertiLean.Runtime.MarkPersistentRun,
  `CertiLean.Runtime.MarkPersistent,
  `CertiLean.Runtime.MarkPersistentStep.preserves_wellFormed,
  `CertiLean.Runtime.MarkPersistentRun.preserves_wellFormed,
  `CertiLean.Runtime.LiteralEvaluation.markPersistent_string,
  `CertiLean.Runtime.State.Persistent,
  `CertiLean.Runtime.MarkPersistentStep.preserves_persistent,
  `CertiLean.Runtime.MarkPersistentRun.preserves_persistent,
  `CertiLean.Runtime.MarkPersistent.persistent,
  `CertiLean.Runtime.ClosedConstantRead,
  `CertiLean.Runtime.ClosedConstantRead.persistent,
  -- counted source runs of projections and reference-count instructions as ghost runs
  -- and as runs of the erasure (Simulation/Concrete/Heap/Ghost.lean)
  `CertiLean.Runtime.HeapObject.withReferences_eq_self,
  `CertiLean.Runtime.State.CountErasure,
  `CertiLean.Runtime.State.CountErasure.refl,
  `CertiLean.Runtime.State.CountErasure.trans,
  `CertiLean.Runtime.State.CountErasure.read,
  `CertiLean.Runtime.State.CountErasure.write,
  `CertiLean.Runtime.State.CountErasure.replaceReferences,
  `CertiLean.Runtime.State.CountErasure.eraseObject,
  `CertiLean.Runtime.Increment.countErasure,
  `CertiLean.Runtime.SynchronousReleaseStep.countErasure,
  `CertiLean.Runtime.SynchronousRelease.countErasure,
  `CertiLean.Runtime.ConstructorReleaseField.countErasure_away,
  `CertiLean.Runtime.ConstructorReleaseFields.countErasure_away,
  `CertiLean.Runtime.ConstructorReleaseFields.countErasure_eraseObject,
  `CertiLean.Runtime.ReferenceDecrement.countErasure,
  `CertiLean.Runtime.DeleteObject.countErasure,
  `CertiLean.Runtime.ObjectProjection.of_countErasure,
  `CertiLean.Simulation.Concrete.Heap.CountErasable,
  `CertiLean.Simulation.Concrete.Heap.CountErasable.ghost,
  `CertiLean.Simulation.Concrete.Heap.CountErasable.eraseRC,
  -- counted calls at the call sites of a module whose callees are counted runs
  -- (Simulation/Concrete/Heap/ModuleCall.lean)
  `CertiLean.Simulation.Concrete.Heap.CountErasable.of_withCall,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedRunReady.countErasable,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedCallee,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedCallees,
  -- the `long` word of `USize` sums, products and differences below 2^32 (readback
  -- equations of `USize` results, Tactic/Certify/Total.lean)
  `CertiLean.Source.Claim.usize_toUInt64_add_of_lt,
  `CertiLean.Source.Claim.usize_toUInt64_mul_of_lt,
  `CertiLean.Source.Claim.usize_toUInt64_sub_of_le,
  -- generated bodies that call internal functions: variables in memory across
  -- calls and assignments, pending statements (Runtime/Header/Inline/CallSite.lean)
  `CertiLean.Runtime.Header.Inline.setVariable,
  `CertiLean.Runtime.Header.Inline.FrameMemory,
  `CertiLean.Runtime.Header.Inline.FrameMemory.evalVar,
  `CertiLean.Runtime.Header.Inline.FrameMemory.preserved,
  `CertiLean.Runtime.Header.Inline.FrameMemory.assign,
  `CertiLean.Runtime.Header.Inline.pendingContinuation,
  `CertiLean.Runtime.Header.Inline.pendingContinuation_callContinuation,
  -- the call route of certify (`f.certified.total` for bodies that call functions of
  -- the C file): the premises of a call and a return built node by node
  -- (Runtime/Header/Inline/CallSite.lean) and the closure of the calls over the certified
  -- targets (Tactic/Header/ClaimCalls.lean)
  `CertiLean.Runtime.Header.Inline.evalArgs?_cons_of,
  `CertiLean.Runtime.Header.Inline.execStmt?_return_of_cast,
  `CertiLean.Tactic.Header.callTargetsAccept,
  `CertiLean.Tactic.Header.TargetsMember,
  `CertiLean.Tactic.Header.TargetsMember.mem,
  `CertiLean.Tactic.Header.callsClosed_of_targets,
  -- the CompCert 3.18 memory-model port (64-bit chunk alignment, the
  -- `Mem.loadv`/`Mem.storev` `Ptrofs.modulus` bound; CompCert/V318/Concrete/Memory/Basic.lean)
  `CertiLean.CompCert.V318.Concrete.Memory.chunkAlignment_eq_chunkSize,
  `CertiLean.CompCert.V318.Concrete.Memory.State.loadPointer,
  `CertiLean.CompCert.V318.Concrete.Memory.State.storePointer,
  `CertiLean.CompCert.V318.Concrete.Memory.aligned_eq_false_of_modulus_lt,
  `CertiLean.CompCert.V318.Concrete.Memory.State.loadPointer_eq,
  `CertiLean.CompCert.V318.Concrete.Memory.State.storePointer_eq,
  -- join declarations and jumps in the framed recursion at a Clight tail and a lexical root
  -- (Simulation/Concrete/Jump/Framed.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.FramedLocatedRecursiveOn,
  `CertiLean.CompCert.V318.Concrete.Runtime.FramedLocatedRecursiveOn.anchor,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.joinPoint,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.joinPoints,
  `CertiLean.CompCert.V318.Concrete.Runtime.JumpPreserves,
  `CertiLean.CompCert.V318.Concrete.Runtime.jumpPreserves_true,
  `CertiLean.CompCert.V318.Concrete.Runtime.JumpStructuralEnvironment.framedJumpRecursiveOnAt,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRoot.body_of_framedLocatedRecursiveOnAt,
  `CertiLean.CompCert.V318.Concrete.Runtime.mapM_ok_mem,
  `CertiLean.CompCert.V318.Concrete.Runtime.ParameterVariableData.nonempty,
  `CertiLean.CompCert.V318.Concrete.Runtime.DeclaredJoinOnSpine.declareVariables_mem,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmittedFunctionSectionMember.parameterOrigin,
  `CertiLean.CompCert.V318.Concrete.Runtime.JoinHistory.declares_of_lookup,
  `CertiLean.CompCert.V318.Concrete.Runtime.declareVariables_let_inversion,
  `CertiLean.CompCert.V318.Concrete.Runtime.declareVariables_jp_inversion,
  `CertiLean.CompCert.V318.Concrete.Runtime.CodeJoinFree.check_sound,
  `CertiLean.CompCert.V318.Concrete.Runtime.CodeJoinFree.checkCases_sound,
  `CertiLean.CompCert.V318.Concrete.Runtime.CodeJoinFree.checkAlts_sound,
  `CertiLean.CompCert.V318.Concrete.Runtime.CodeJoinFree.checkAltList_sound,
  `CertiLean.CompCert.V318.Concrete.Runtime.CodeJoinFree.checkAlt_sound,
  -- count floors that an increment raises (`CountsAtLeast`); counted runs whose
  -- `inc` raises the floor of its local (Simulation/Concrete/Heap/AtLeast.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsAtLeast,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsAtLeast.raiseFloor,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsAtLeast.lowerFloor,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsAtLeast.mono,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsAtLeast.countsAbove,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsAtLeast.write,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsAtLeast.write_of_eq_zero,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsAtLeast.replaceObject,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsAtLeast.increment_keep,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsAtLeast.increment,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsAtLeast.lowerFloor_le,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsAtLeast.decrementNonfinal,
  `CertiLean.CompCert.V318.Concrete.Runtime.ParametersAtLeast,
  `CertiLean.CompCert.V318.Concrete.Runtime.ParametersAtLeast.zero,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsAtLeast.bindParams,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsAtLeast.bindParams_enter,
  -- the call-site data of counted declarations, counted runs with calls of them
  -- and their transports (Simulation/Concrete/Heap/ModuleCallRec.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedSignature,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedSignature.releases,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedSignature.functions,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedCallRunReady,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedCallRunReady.ofCountedRunReady,
  `CertiLean.CompCert.V318.Concrete.Runtime.decrementRefinement_withCall,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedCallRunReady.withCall,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedModule,
  -- the counted call let, from the callee's counted run, and its instance for
  -- the counted callees of a module (Simulation/Concrete/Heap/CallLet.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.LetCallOutcome.countsReady_of_callMemory,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedCallLetRecursive_of_lowering,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedCallLetRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.ParametersAtLeast.of_evalArgs,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedCallees.countedClightCallRun_of_closedCall,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedCalleeLetRecursive,
  -- the counts after a closed call of a counted callee (the drop bound
  -- `CountsDropWithin`) and the counted call let at count floors
  -- (Simulation/Concrete/Heap/CallFloor.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsDropWithin,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsDropWithin.mono,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsDropWithin.write_of_eq_zero,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsDropWithin.write_of_le,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsDropWithin.bindParams,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsDropWithin.bindParams_enter,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsDropWithin.increment,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsDropWithin.decrementNonfinal,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedCallees.countsAtLeast_of_closedCall,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedSignature.floor_le_releases,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedCallees.countsAtLeast_after_callLet,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedCalleeLetRecursive_countsAtLeast,
  -- counted call runs (`CountedCallRuns`), their instance for the closed calls of
  -- call-free counted callees, and the counted simulation of bodies with counted calls
  -- (Simulation/Concrete/Heap/CallRun.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedCallee.toSignature,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedCallRuns,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedCallRunReady.countedReturnRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.lower_countedCallClightCallRun,
  -- counted runs and closed calls of counted callees as runs and closed calls of
  -- the erasure `Source.eraseRC` (Simulation/Concrete/Heap/CountedErase.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedRunReady.eraseRC,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedCallees.eraseRC_of_closedCall,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedCallees.countedClightCallRun_eraseRC_of_closedCall,
  -- the count drop bound per address (`CountsDropWithin`, `entryBound`), the calls
  -- that drop counts within it (`CallsDropWithin`), the counted runs with such calls that keep it,
  -- and the closed calls of counted callees (Simulation/Concrete/Heap/CallFloor.lean, CallRun.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsDropWithin.call,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsDropWithin.entryBound,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsDropWithin.one_le_entryBound,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsDropWithin.le_entryBound,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsDropWithin.entryBound_cases,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsDropWithin.entryBound_le,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsAtLeast.call,
  `CertiLean.CompCert.V318.Concrete.Runtime.EvalArgs.exists_read,
  `CertiLean.CompCert.V318.Concrete.Runtime.CallsDropWithin,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedCallRunReady.countsDropWithin,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedCallees.countsDropWithin_of_closedCall,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedCallRuns.counts,
  -- the closed calls of a counted module drop counts within their entry bounds and
  -- are counted call runs (Simulation/Concrete/Heap/ModuleRun.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedModule.callsDropWithin,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedModule.countedCallRuns,
  -- calls that keep shapes (`CallsKeepShapes`), the counted runs with such calls that
  -- keep shapes, and the heap boundary through the closed calls of a counted module
  -- (Simulation/Concrete/Heap/ModuleBoundary.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.CallsKeepShapes,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedCallRunReady.returnShaped,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedModule.callsKeepShapes,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedModule.heapBoundary_of_closedCall,
  -- The counted scalar unbox `let` (Simulation/Concrete/Heap/Unbox.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedUnboxLetRecursive,
  -- counted callees as a counted module (Simulation/Concrete/Heap/CalleesModule.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedCallees.countedModule,
  -- the lean.h object structures as Clight composites with their CompCert layouts
  -- (ToClight/LP64.lean) and the projection header's layouts (Runtime/Concrete/Layout.lean); the
  -- initializers of ground static objects and pointers (ToClight/Ground.lean), aligned, with
  -- their addresses resolved by the lowered translation unit (ToClight/Function.lean,
  -- Program/InitMem.lean); a repeated function declaration lowered once (ToClight/Function.lean);
  -- the byte readback of byte globals in the initial memory (Program/InitMem.lean) and of the
  -- ground string objects of a certificate, and the pointer of an address global to its target
  -- (Program/GroundStatic.lean)
  -- Program/InitMem.lean)
  `CertiLean.EmitC.LP64ClightContext.objectCompositeSizes,
  `CertiLean.EmitC.LP64ClightContext.objectMemberOffsets,
  `CertiLean.EmitC.ConcreteTypeLayout.Projection.ctorComposite_eq_objects,
  `CertiLean.EmitC.ConcreteTypeLayout.Projection.lp64ObjectsEnvironment_ctor,
  `CertiLean.EmitC.ToClight.objectInitializer?_eq_some,
  `CertiLean.EmitC.ToClight.lowerTranslationUnit_addressesResolved,
  `CertiLean.CompCert.V318.Concrete.Global.translationUnitGlobalInitializersReady_of_aligned,
  `CertiLean.CompCert.V318.Concrete.Global.lp64ClightContext_initializersAligned,
  `CertiLean.CompCert.V318.Concrete.Global.assemble_findSymbol_of_mem_lowered,
  `CertiLean.EmitC.ToClight.mem_of_redeclares,
  `CertiLean.CompCert.V318.Concrete.Global.allocateGlobal_bytesReadback,
  `CertiLean.CompCert.V318.Concrete.Global.allocateGlobals_bytesReadback,
  `CertiLean.CompCert.V318.Concrete.Global.initialMemory_bytesReadback,
  `CertiLean.EmitC.Program.lp64ClightContext_lowerGlobalDefinition_byteGlobal,
  `CertiLean.EmitC.Program.Certificate.groundStringObject_bytesReadback,
  `CertiLean.CompCert.V318.Concrete.Global.allocateGlobal_load_addressOf,
  `CertiLean.CompCert.V318.Concrete.Global.initialMemory_load_addressOf,
  `CertiLean.EmitC.Program.lp64ClightContext_lowerGlobalDefinition_addressOf,
  `CertiLean.EmitC.Program.Certificate.addressGlobal_load,
  `CertiLean.EmitC.Program.Certificate.groundStringPointer_bytesReadback,
  -- the entry readiness and the body facts of a generated callee, apart
  -- (EndToEnd/Closing/Callee.lean)
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady,
  `CertiLean.EndToEnd.Closing.Input.of_calleeEntryChecks,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.calleeEntry,
  `CertiLean.EndToEnd.Closing.Input.CalleeBody,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.callee,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.bodiesRefine,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.callRefines,
  `CertiLean.EndToEnd.Closing.Input.CalleeReady.calleeBody,
  -- the bodies of the line route and its closing theorem
  -- (EndToEnd/Closing/Line.lean)
  `CertiLean.EndToEnd.Closing.typeReady_of_typeCheck,
  `CertiLean.EndToEnd.Closing.signatureTypesReady_of_signatureCheck,
  `CertiLean.EndToEnd.Closing.contextCoversGlobals_lineGlobals,
  `CertiLean.EndToEnd.argsReady_of_argumentsCheck,
  `CertiLean.EndToEnd.Closing.letReady_of_lineValueCheck,
  `CertiLean.EndToEnd.Closing.localPartialApplicationReady_of_lineValueCheck,
  `CertiLean.EndToEnd.Closing.lineCheckAlternativeList_mem,
  `CertiLean.EndToEnd.Closing.LineReady,
  `CertiLean.EndToEnd.Closing.LineReady.constructorReady_of_lineCheckAlternative,
  `CertiLean.EndToEnd.Closing.LineReady.of_lineCheck,
  `CertiLean.EndToEnd.Closing.LineReady.of_lineCheckAlternativeList,
  `CertiLean.EndToEnd.Closing.LineReady.of_lineCheckAlternative,
  `CertiLean.EndToEnd.Closing.LineReady.emitJoinPoints_eq,
  `CertiLean.EndToEnd.Closing.LineReady.localPartialApplicationsReady,
  `CertiLean.EndToEnd.Closing.LineReady.codeReady,
  `CertiLean.EndToEnd.Closing.LineReady.codeReady_parameters,
  `CertiLean.EndToEnd.Closing.erasedOrVoid_of_erasedOrVoidCheck,
  `CertiLean.EndToEnd.Closing.callArgumentsReady_of_callArgumentsCheck,
  `CertiLean.EndToEnd.Closing.selfCallReady_of_selfCallValueCheck,
  `CertiLean.EndToEnd.Closing.selfCallsReady_of_selfCallsCheck,
  `CertiLean.EndToEnd.Closing.selfCallsReady_of_selfCallsCheckAlternativeList,
  `CertiLean.EndToEnd.Closing.selfCallsReady_of_selfCallsCheckAlternative,
  `CertiLean.EndToEnd.Closing.Input.LineCalleeReady,
  `CertiLean.EndToEnd.Closing.Input.of_lineCalleeCheck,
  `CertiLean.EndToEnd.Closing.Input.of_lineCalleeCheck_of_evaluation_eq,
  `CertiLean.EndToEnd.Closing.Input.LineCalleeReady.calleeBody,
  `CertiLean.EndToEnd.Closing.Input.LineCalleeReady.callee,
  `CertiLean.EndToEnd.Closing.Input.LineCalleeReady.callRefines,
  -- the join-body invariant under every join environment that extends a
  -- syntactic one (Simulation/Concrete/Jump/Bodies.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.JoinEnv.Extends,
  `CertiLean.CompCert.V318.Concrete.Runtime.JoinEnv.Extends.empty,
  `CertiLean.CompCert.V318.Concrete.Runtime.JoinEnv.Extends.trans,
  `CertiLean.CompCert.V318.Concrete.Runtime.JoinEnv.Extends.insert,
  `CertiLean.CompCert.V318.Concrete.Runtime.JoinEnv.Extends.insert_of_fresh,
  `CertiLean.CompCert.V318.Concrete.Runtime.JoinEnv.Extends.lookup,
  `CertiLean.CompCert.V318.Concrete.Runtime.FramedLocatedRecursiveUnder,
  `CertiLean.CompCert.V318.Concrete.Runtime.FramedJoinBodies,
  `CertiLean.CompCert.V318.Concrete.Runtime.FramedLocatedRecursiveUnder.mono,
  `CertiLean.CompCert.V318.Concrete.Runtime.FramedLocatedRecursiveUnder.of_forall,
  `CertiLean.CompCert.V318.Concrete.Runtime.FramedLocatedRecursiveUnder.recursiveOnAt_of_empty,
  `CertiLean.CompCert.V318.Concrete.Runtime.FramedJoinBodies.empty,
  `CertiLean.CompCert.V318.Concrete.Runtime.FramedJoinBodies.of_callContinuation_eq,
  `CertiLean.CompCert.V318.Concrete.Runtime.FramedJoinBodies.insert,
  `CertiLean.CompCert.V318.Concrete.Runtime.FramedLocatedRecursiveUnder.joinPoint,
  `CertiLean.CompCert.V318.Concrete.Runtime.FramedLocatedRecursiveUnder.joinPoint_of_body,
  `CertiLean.CompCert.V318.Concrete.Runtime.FramedLocatedRecursiveUnder.jump,
  `CertiLean.CompCert.V318.Concrete.Runtime.FramedLocatedRecursiveUnder.scalarIf,
  `CertiLean.CompCert.V318.Concrete.Runtime.FramedLocatedRecursiveUnder.scalarLiteralLet,
  -- The join bodies of the counted simulations to a return at the fact `True`, the counted
  -- jump and join declaration under them, and a certified callee body as such a join body
  -- (Simulation/Concrete/Heap/CountedJoinBodies.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedJoinBodies,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedJoinBodies.empty,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedJoinBodies.of_callContinuation_eq,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedJoinBodies.insert,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedJoinBodies.jump,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedJoinBodies.joinPoint,
  `CertiLean.CompCert.V318.Concrete.Runtime.CalleeBodyReadyWith.countedJoinBodyRecursive,
  -- The covered fact at the entry of a join point and the counted jump at the covered fact
  -- (Simulation/Concrete/Heap/CoveredJoinEntry.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.filterMap_read_of_bindParams_fresh,
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredFact.bindParams_jump,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedLocatedRecursiveWith.iff_fits,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedJoinBodies.coveredJump,
  -- Counted bodies with join points at the covered fact
  -- (Simulation/Concrete/Heap/CoveredCalleeJoins.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredCalleeJoinsReady.emitJoinPoints_eq,
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredCalleeJoinsReady.countedReturnRecursive,
  -- The Boolean check of counted bodies with join points at the covered fact
  -- (Simulation/Concrete/Heap/CoveredCalleeJoinsCheck.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredCalleeJoinsReady.checkAt_sound,
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredCalleeJoinsReady.of_check,
  -- The calls of callees with join points at the covered fact
  -- (Simulation/Concrete/Heap/CoveredCalleeJoinsCall.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredCalleeJoinsReady.countedClightCallReturn,
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredModule.calleeJoinsCallReturn,
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredModule.calleeJoinsCallReturn_of_check,
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredModule.calleeJoinsReturning_of_check,
  -- The line route with join points at the covered fact
  -- (EndToEnd/Closing/CoveredCalleeJoins.lean)
  `CertiLean.EndToEnd.Closing.Input.coveredCalleeJoinsModuleRefines,
  `CertiLean.EndToEnd.Closing.Input.coveredCalleeJoinsEntryRefines,
  -- The top-level counted call of callees whose bodies declare join points and jump
  -- (Simulation/Concrete/Heap/CalleeJoins.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.CalleeJoinsReady.countedClightCallReturn,
  -- The closing theorem of bodies with join points and calls on the counted route
  -- (EndToEnd/Closing/CalleeJoins.lean)
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.joinsCountedRefines_linked,
  -- The same closing theorem at the kernel check of bodies with join points
  -- (EndToEnd/Closing/CalleeJoins.lean, Simulation/Concrete/Heap/CalleeJoinsCheck.lean)
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.joinsCountedRefines_check,
  -- The closing theorem at the kernel check of bodies with join points and increments, from the
  -- readiness of the body (EndToEnd/Closing/CalleeJoins.lean)
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.joinsCountedRefines_ready,
  -- The same at the lexical check of the body, in one Boolean check of the body
  -- (EndToEnd/Closing/CalleeJoins.lean)
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.joinsCountedRefines_profile,
  -- the count erasure across call frames, argument evaluation, parameter binding and
  -- the concrete unbox, call-erasable code (`CallErasable`) and the erasure of its runs and closed
  -- calls (Simulation/Concrete/Heap/Ghost.lean); counted runs as call-erasable code and the erasure
  -- of the closed calls of a counted module (Simulation/Concrete/Heap/CountedErase.lean)
  `CertiLean.Runtime.State.CountErasure.enter,
  `CertiLean.Runtime.State.CountErasure.leave,
  `CertiLean.Runtime.State.CountErasure.evalArg,
  `CertiLean.Runtime.State.CountErasure.evalArgs,
  `CertiLean.Runtime.State.CountErasure.bindParams,
  `CertiLean.Runtime.UnboxEvaluation.of_countErasure,
  `CertiLean.Simulation.Concrete.Heap.CallErasable,
  `CertiLean.Simulation.Concrete.Heap.CallErasable.eraseRC,
  `CertiLean.Simulation.Concrete.Heap.CallErasable.eraseRC_of_closedCall,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedRunReady.callErasable,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedCallRunReady.callErasable,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedModule.eraseRC_of_closedCall,
  -- Clight determinism and level 3 across internal calls and functional external
  -- calls (CompCert/V318/Semantics/DeterministicExternal.lean, Source/ClaimExternal.lean), storing
  -- back a loaded integer (CompCert/V318/Concrete/Memory/StoreLoad.lean) and the functional
  -- reference-count increments (Simulation/Concrete/Layers/RefCountFunctional.lean)
  -- reference-count calls, the cold release included
  -- (Simulation/Concrete/Layers/RefCountFunctional.lean)
  `CertiLean.CompCert.V318.ClightSemantics.CallsClosed.externalCallsClosed,
  `CertiLean.CompCert.V318.ClightSemantics.ExternalCallsState.step,
  `CertiLean.CompCert.V318.ClightSemantics.ExternalCallsState.step_unique,
  `CertiLean.Source.Claim.clightSystem_deterministic_of_externalCallsClosed,
  `CertiLean.Source.Claim.clightSystem_ends_of_externalCallsSteps,
  `CertiLean.Source.Claim.totalCorrect_of_externalCallsClosed_values,
  `CertiLean.Source.Claim.totalCorrect_of_externalCallsClosed,
  `CertiLean.Source.Claim.externalCallsClosed_of_definitions,
  `CertiLean.CompCert.V318.Concrete.Memory.State.store_int32_of_load,
  `CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.IncrementMemory.functional,
  `CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.FieldDrop.functional,
  `CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.FieldDrops.functional,
  `CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.ConstructorRelease.functional,
  `CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.Cascade.functional,
  `CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.ColdRelease.functional,
  `CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.Call.functional,
  `CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.externalsFunctional_extend,
  -- (Simulation/Concrete/Heap/ModuleBoundary.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.HeapImage.sourceFrom_heap,
  `CertiLean.CompCert.V318.Concrete.Runtime.ImageArguments,
  `CertiLean.CompCert.V318.Concrete.Runtime.ImageArguments.sources,
  `CertiLean.CompCert.V318.Concrete.Runtime.ImageArguments.targets,
  `CertiLean.Simulation.Concrete.Heap.HeapBoundary.of_heapImage,
  `CertiLean.Simulation.Concrete.Heap.HeapBoundary.of_imageArguments,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedModule.heapBoundary_of_imageArguments,
  -- the counted top-level call `CountedClightCallReturn`
  -- (Simulation/Concrete/Heap/Call.lean, Run.lean, CallRun.lean) and the top-level counted calls
  -- of a counted module (Simulation/Concrete/Heap/ModuleRun.lean, ModuleBoundary.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedClightCallReturn,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedClightCallReturn.callRun,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedClightCallRun.callReturn,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedClightCallReturn.returning,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedClightCallReturn.of_countedReturnRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.lower_countedCallClightCallReturn,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedModule.countedCallReturns,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedClightCallReturn.returning_of_imageArguments,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedModule.returning_of_imageArguments,
  -- counted modules with scalar results as claims
  -- (Simulation/Concrete/Heap/ModuleClaim.lean) and `ExternalCallsClosed` from named definitions
  -- (Source/ClaimExternal.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.BlockAllocation.ValueRelation.eq_scalarValue,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedSignature.PlacedInputs,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedSignature.PlacedInputs.inputs,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedModule.returnsCorrectly_of_imageArguments,
  `CertiLean.Source.Claim.typeBeq,
  `CertiLean.Source.Claim.typesBeq,
  `CertiLean.Source.Claim.eq_of_typeBeq,
  `CertiLean.Source.Claim.namedFundef,
  `CertiLean.Source.Claim.lookup_of_namedFundef,
  `CertiLean.Source.Claim.namedCallee,
  `CertiLean.Source.Claim.NamedFunctions,
  `CertiLean.Source.Claim.namesClosedCheck,
  `CertiLean.Source.Claim.externalCallsClosed_of_names,
  -- the ownership checker of the final impure LCNF (Source/Ownership/Check.lean,
  -- Tactic/Ownership/Search.lean), `State.Covers` and its preservation by the synchronous
  -- release (Runtime/Ownership.lean), and the relation between logical and counted runs
  -- (Source/Ownership/Invariant.lean)
  -- Tactic/Ownership/Search.lean) and `State.Covers` (Runtime/Ownership.lean)
  `CertiLean.Runtime.State.Covers,
  `CertiLean.Runtime.State.OwnershipBalanced.covers,
  `CertiLean.Runtime.SynchronousReleaseStep.final_has_no_other_owners_of_covers,
  `CertiLean.Source.Ownership.checkCodeWithFuel,
  `CertiLean.Source.Ownership.checkCode,
  `CertiLean.Source.Ownership.checkDecl,
  `CertiLean.Source.Ownership.check,
  `CertiLean.Tactic.Ownership.search,
  `CertiLean.Runtime.ownedAddressCount_replicate_heap,
  `CertiLean.Runtime.ownedAddressCount_pos_of_mem,
  `CertiLean.Runtime.State.surplusCount,
  `CertiLean.Runtime.State.surplusCount_of_lookup,
  `CertiLean.Runtime.State.surplusUpTo,
  `CertiLean.Runtime.State.ownedAddressCount_surplusUpTo,
  `CertiLean.Runtime.State.Covers.ownershipBalanced_surplus,
  `CertiLean.Runtime.State.OwnershipBalanced.covers_of_append,
  `CertiLean.Runtime.SynchronousRelease.preserves_covers,
  `CertiLean.Runtime.SynchronousRelease.heap_isSome_of_ownershipBalanced,
  `CertiLean.Runtime.SynchronousRelease.heap_isSome_of_covers,
  `CertiLean.Runtime.ownedAddressCount_replicate,
  `CertiLean.Runtime.Increment.exists_of_heap_isSome,
  `CertiLean.Source.Ownership.Invariant.Rel,
  `CertiLean.Source.Ownership.Invariant.Entry,
  `CertiLean.Source.Ownership.Invariant.Rel.refl,
  `CertiLean.Source.Ownership.Invariant.Entry.refl,
  `CertiLean.Source.Ownership.Invariant.Rel.read,
  `CertiLean.Source.Ownership.Invariant.Rel.evalArgs,
  `CertiLean.Source.Ownership.Invariant.Entry.write,
  `CertiLean.Source.Ownership.Invariant.Entry.bindParams,
  `CertiLean.Source.Ownership.Invariant.Rel.objectProjection,
  `CertiLean.Source.Ownership.Invariant.Rel.caseTag?_eq,
  `CertiLean.Source.Ownership.Invariant.Rel.allocate,
  `CertiLean.Source.Ownership.Invariant.Entry.increment,
  `CertiLean.Source.Ownership.Invariant.Entry.release,
  `CertiLean.Source.Ownership.Invariant.Entry.decrement,
  `CertiLean.Source.Ownership.Invariant.Entry.exec_return,
  `CertiLean.Source.Ownership.Invariant.Entry.exec_objectProjection,
  `CertiLean.Source.Ownership.Invariant.Entry.exec_cases,
  `CertiLean.Source.Ownership.Invariant.Entry.exec_jump,
  `CertiLean.Source.Ownership.Invariant.Entry.exec_increment,
  `CertiLean.Source.Ownership.Invariant.Entry.exec_decrement,
  `CertiLean.Source.Ownership.Invariant.PresentValue,
  `CertiLean.Source.Ownership.Invariant.Present,
  `CertiLean.Source.Ownership.Invariant.Fragment,
  `CertiLean.Source.Ownership.Invariant.PresentValue.increment,
  `CertiLean.Source.Ownership.Invariant.Present.increment,
  `CertiLean.Source.Ownership.Invariant.Present.write,
  `CertiLean.Source.Ownership.Invariant.Present.bindParams,
  `CertiLean.Source.Ownership.Invariant.Present.evalArgs,
  `CertiLean.Source.Ownership.Invariant.Present.objectProjection,
  `CertiLean.Source.Ownership.Invariant.Lifted,
  `CertiLean.Source.Ownership.Invariant.Lifted.append,
  `CertiLean.Source.Ownership.Invariant.Entry.lift,
  `CertiLean.Source.Ownership.Invariant.presentCountUpTo,
  `CertiLean.Source.Ownership.Invariant.presentCountUpTo_insert,
  `CertiLean.Source.Ownership.Invariant.presentCountUpTo_erase_le,
  `CertiLean.Source.Ownership.Invariant.presentCountUpTo_erase_lt,
  `CertiLean.Source.Ownership.Invariant.heapOwnedCount_pos_of_mem,
  `CertiLean.Source.Ownership.Invariant.PresentValue.mono,
  `CertiLean.Source.Ownership.Invariant.PresentValue.eraseObject,
  `CertiLean.Source.Ownership.Invariant.Entry.exists_decrement,
  `CertiLean.Runtime.ownedAddressCount_perm,
  `CertiLean.Source.Ownership.Invariant.Entry.perm,
  `CertiLean.Source.Ownership.Invariant.Final,
  `CertiLean.Source.Ownership.Invariant.Entry.lift_final,
  `CertiLean.Source.Ownership.Invariant.ChildrenPresent,
  `CertiLean.Source.Ownership.Invariant.ChildrenPresent.increment,
  `CertiLean.Source.Ownership.Invariant.ChildrenPresent.write,
  `CertiLean.Source.Ownership.Invariant.ChildrenPresent.bindParams,
  `CertiLean.Source.Ownership.Invariant.Lifted.perm,
  `CertiLean.Source.Ownership.Invariant.filterMap_read_write,
  `CertiLean.Source.Ownership.Invariant.FragmentFinal,
  `CertiLean.Source.Ownership.Invariant.Entry.lift_fragmentFinal,
  `CertiLean.Source.Ownership.Invariant.Entry.lift_fragmentFinal_closeCalls,
  `CertiLean.Runtime.RefCount.eq_uncounted_or_final_or_decrementNonfinal,
  -- one functional generated runtime (Simulation/Concrete/Data/GeneratedRuntime.lean),
  -- `lean_del_object` on constructors (Layers/RefCount.lean) and the dispatcher as its instance
  `CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.ConstructorFree,
  `CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.ConstructorFree.functional,
  `CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.ofNat_inj_of_lt,
  `CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.Call.payload,
  `CertiLean.CompCert.V318.Concrete.Runtime.ConstructorAllocationMemory.functional,
  `CertiLean.CompCert.V318.Concrete.Runtime.ConstructorRuntimeLayer.Call.functional,
  `CertiLean.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer.Call.functional,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedRuntime,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedRuntime.Payload,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedRuntime.ExcludesOn,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedRuntime.externalsFunctional,
  `CertiLean.EndToEnd.dispatcher_eq_generatedRuntime,
  `CertiLean.EndToEnd.excludesOn_empty,
  `CertiLean.EndToEnd.externalsFunctional_dispatcher,
  -- the counted calls without floors and their knot (Heap/CountedCalls.lean) and the counted
  -- switch (Heap/Run.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.CallSignature,
  `CertiLean.CompCert.V318.Concrete.Runtime.HeadroomFits,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedCalls,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedBody,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedBody.of_countedReturnRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedBodies,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedBodies.empty,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedSignatureLetRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedScalarSwitchRecursive,
  -- the counted scalar literal let (Heap/Run.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsReady.assignLocation,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedScalarLiteralLetRecursive,
  -- the counted box let (Heap/CountedSet.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsReady.box,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedBoxLetRecursive,
  -- the final `lean_dec_ref` step at every result relation (Data/Release.lean) and the counted
  -- final release with no floor (Heap/CountedRelease.lean)
  -- the final `lean_dec_ref` and `lean_dec` steps at every result relation (Data/Release.lean)
  -- and their counted final releases with no floor (Heap/CountedRelease.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.exists_finalDecRefStep,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedDecReleaseRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.exists_finalDecStep,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedCheckedDecReleaseRecursive,
  -- the non-final `lean_dec_ref` and `lean_dec` steps with no floor (Heap/Run.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedDecSharedRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedCheckedDecSharedRecursive,
  -- the restated runtime constants equal those generated from lean.h
  -- (Runtime/Header/ConstantsAgree.lean)
  `CertiLean.LeanHeader.runtimeLimits_lean64,
  `CertiLean.LeanHeader.specialTag_encode,
  `CertiLean.LeanHeader.runtime_linearMarkMask,
  `CertiLean.LeanHeader.concrete_closureTag,
  `CertiLean.LeanHeader.closureMaxArgs_eq,
  `CertiLean.LeanHeader.rcModel_thresholds,
  `CertiLean.LeanHeader.smallNatLimitWord_toNat,
  `CertiLean.LeanHeader.layout_offsets,
  `CertiLean.LeanHeader.sizeFieldCarrier_eq,
  `CertiLean.LeanHeader.setHeaderTagOther_eq,
  `CertiLean.LeanHeader.objects_typeNames,
  `CertiLean.LeanHeader.objectCompositeSizes_eq,
  `CertiLean.LeanHeader.objectMemberOffsets_eq,
  -- Clight systems with the final memory (Source/Claim/Memory.lean,
  -- Source/ClaimExternal.lean)
  `CertiLean.Source.Claim.Outputs.comap,
  `CertiLean.Source.Claim.StepSystem.Projection,
  `CertiLean.Source.Claim.StepSystem.Projection.not_final_iff,
  `CertiLean.Source.Claim.StepSystem.Projection.ends,
  `CertiLean.Source.Claim.StepSystem.Projection.ends_inv,
  `CertiLean.Source.Claim.StepSystem.Projection.reaches,
  `CertiLean.Source.Claim.StepSystem.Projection.halts,
  `CertiLean.Source.Claim.StepSystem.Projection.deterministic,
  `CertiLean.Source.Claim.StepSystem.Projection.totalCorrect,
  `CertiLean.Source.Claim.clightMemorySystem,
  `CertiLean.Source.Claim.clightSystem_projection,
  `CertiLean.Source.Claim.clightMemoryRun,
  `CertiLean.Source.Claim.clightMemoryRun_of_clightRun,
  `CertiLean.Source.Claim.ReturnsCorrectly.memory,
  `CertiLean.Source.Claim.memoryOutputs,
  `CertiLean.Source.Claim.clightMemorySystem_deterministic_of_externalCallsClosed,
  `CertiLean.Source.Claim.clightMemorySystem_ends_of_externalCallsSteps,
  `CertiLean.Source.Claim.totalCorrect_of_externalCallsClosed_memory,
  -- Level 3 from a closed call's refinement (Semantics/Unrebase.lean,
  -- Source/Claim/ClosedCall.lean)
  `CertiLean.CompCert.V318.ClightSemantics.Continuation.isCall_of_rebase,
  `CertiLean.CompCert.V318.ClightSemantics.Step.unrebase,
  `CertiLean.CompCert.V318.ClightSemantics.Steps.unrebase,
  `CertiLean.CompCert.V318.ClightSemantics.Steps.returning_of_callReturn,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClightCallRun.returning,
  `CertiLean.Source.Claim.CallSource,
  `CertiLean.Source.Claim.CallSource.Enters,
  `CertiLean.Source.Claim.CallSource.ReadsBack,
  `CertiLean.Source.Claim.ClosedCallClaim,
  `CertiLean.Source.Claim.totalCorrect_of_callRuns,
  `CertiLean.Source.Claim.totalCorrect_of_closedCall,
  `CertiLean.Source.Claim.totalCorrect_of_closedCall_values,
  -- closed calls monotone in the effects of the model (Source/Closed/Effects.lean)
  `CertiLean.Source.Effects,
  `CertiLean.Source.Effects.Le,
  `CertiLean.RuntimeModel.effects,
  `CertiLean.RuntimeModel.withEffects,
  `CertiLean.Source.ExecResult.withEffects,
  `CertiLean.Source.evalArg_withEffects,
  `CertiLean.Source.evalArgs_withEffects,
  `CertiLean.Source.evalLet_mono_effects,
  `CertiLean.Source.bindParams_withEffects,
  `CertiLean.Source.exec_mono_effects,
  `CertiLean.Source.closedCall_mono_effects,
  -- representations of results at the source and in memory (Source/Claim/Represent.lean)
  `CertiLean.Source.Claim.Represent,
  `CertiLean.Source.Claim.MemRep,
  `CertiLean.Source.Claim.MemRep.outputs,
  `CertiLean.Source.Claim.Represent.Transports,
  `CertiLean.Source.Claim.CallSource.readsBack_of_transports,
  `CertiLean.Source.Claim.Represent.scalar,
  `CertiLean.Source.Claim.MemRep.scalar,
  `CertiLean.Source.Claim.scalar_transports,
  `CertiLean.Source.Claim.Represent.enum,
  `CertiLean.Source.Claim.MemRep.enum,
  `CertiLean.Source.Claim.enum_transports,
  `CertiLean.Source.Claim.taggedWord_injective,
  `CertiLean.Source.Claim.Represent.nat,
  `CertiLean.Source.Claim.MemRep.nat,
  `CertiLean.Source.Claim.nat_transports,
  `CertiLean.Source.Claim.FieldRep,
  `CertiLean.Source.Claim.Represent.ctor,
  `CertiLean.Source.Claim.MemRep.ctor,
  `CertiLean.Source.Claim.ctor_transports,
  -- level 3 for calls on scalar arguments (Source/Claim/ScalarCall.lean)
  `CertiLean.Source.Claim.totalCorrect_of_scalarCallRuns,
  `CertiLean.Source.Claim.closeCallsSummaries,
  `CertiLean.Source.Claim.closeCallsSummaries_sound,
  `CertiLean.Source.Claim.totalCorrect_of_closedSummaries,
  `CertiLean.Source.Claim.totalCorrect_of_closedBody,
  -- level 3 through the module route (Tactic/Certify/Total.lean)
  `CertiLean.Source.Claim.bodiesScopedCheck,
  `CertiLean.Source.Claim.joinsScoped_of_bodiesScopedCheck,
  `CertiLean.Source.Claim.argumentsCasted_of_entryCheck,
  -- the module lowering theorem with refining primitive calls, the function map of
  -- a module linked with the header functions, and the call steps for every call `let` that is not
  -- a self tail call (Simulation/Concrete/Body/Callee.lean, Call/Module.lean, Call/Header.lean,
  -- Call/Let.lean, Body/Validate.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.lower_refines_of_callsRefine,
  `CertiLean.CompCert.V318.Concrete.Runtime.CallsRefine.mono,
  `CertiLean.CompCert.V318.Concrete.Runtime.CallsRefine.or,
  `CertiLean.CompCert.V318.Concrete.Runtime.Header.linkFunctions,
  `CertiLean.CompCert.V318.Concrete.Runtime.Header.linkFunctions_of_eq_some,
  `CertiLean.CompCert.V318.Concrete.Runtime.Header.linkFunctions_of_eq_none,
  `CertiLean.CompCert.V318.Concrete.Runtime.Header.callsRefine_linkFunctions,
  `CertiLean.CompCert.V318.Concrete.Runtime.isTailCall_let_fap,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyModule.checkCall_isTailCall_eq_false,
  -- the module route: a module member's refinement with the closed calls of the whole module, from
  -- the ready callees of the members (EndToEnd/Closing/Module.lean)
  `CertiLean.EndToEnd.ModuleCallRefines,
  `CertiLean.EndToEnd.Closing.moduleFunctions,
  `CertiLean.EndToEnd.Closing.moduleFunctions_eq_none,
  `CertiLean.EndToEnd.Closing.moduleFunctions_eq_none_of_mem_primNames,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.readyCallee,
  `CertiLean.EndToEnd.Closing.Input.LineCalleeReady.readyCallee,
  `CertiLean.EndToEnd.Closing.moduleCallRefines,
  -- level 3 with the result read from the final memory: the readback of constructor
  -- allocations and boxings, images of results in memory, and the module route over
  -- clightMemorySystem (Source/Readback.lean, Source/Claim/ScalarCall.lean,
  -- Source/Claim/Image.lean, Source/Claim/ObjectCall.lean)
  `CertiLean.Source.Claim.boxSmall?_sound,
  `CertiLean.Source.Claim.Image.read?,
  `CertiLean.Source.Claim.Image.Holds,
  `CertiLean.Source.Claim.Image.holds_of_read,
  `CertiLean.Source.Claim.Encoding,
  `CertiLean.Source.Claim.MemRep.image,
  `CertiLean.Source.Claim.image_transports,
  `CertiLean.Source.Claim.Encoding.option,
  `CertiLean.Source.Claim.Encoding.prod,
  `CertiLean.Source.Claim.argumentsRelation_immediates,
  `CertiLean.Source.Claim.payloadExternals_of_namedFundefs,
  `CertiLean.Source.Claim.ClosedBody,
  `CertiLean.Source.Claim.ClosedBody.ofModuleCallRefines,
  `CertiLean.Source.Claim.totalCorrect_of_closedBody_memory,
  `CertiLean.Source.Claim.totalCorrect_of_closedBody_image,
  `CertiLean.Source.Claim.totalCorrect_of_moduleCallRefines_image_scalars,
  -- level 3 with the result read from the final memory in every generated runtime,
  -- the statement of the callee and line routes for a one-value, `Option` or product result, and
  -- its body profile (Source/Claim/ObjectCall.lean, Tactic/Body/Profile.lean)
  `CertiLean.Source.Claim.ClosedBody.ofModuleCallRefinesAt,
  `CertiLean.Source.Claim.totalCorrect_of_generatedRuntime_image,
  `CertiLean.Source.Claim.totalCorrect_of_generatedRuntime_image_scalars,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyProfile.generatedRuntime,
  `CertiLean.Source.Claim.Encoding.nat,
  `CertiLean.Source.Claim.Encoding.uint8,
  `CertiLean.Source.Claim.Encoding.uint16,
  `CertiLean.Source.Claim.Encoding.uint32,
  `CertiLean.Source.Claim.Encoding.bool,
  -- the width-generic unsigned header theorems over `UIntType`, one tactic for every
  -- width (Tactic/Header/Unsigned.lean), and the zero-extension facts of `size_t` that it rewrites
  -- with (Tactic/Header/Word.lean)
  `CertiLean.Tactic.Header.UIntType.computes_add,
  `CertiLean.Tactic.Header.UIntType.computes_sub,
  `CertiLean.Tactic.Header.UIntType.computes_mul,
  `CertiLean.Tactic.Header.UIntType.computes_div,
  `CertiLean.Tactic.Header.UIntType.computes_mod,
  `CertiLean.Tactic.Header.UIntType.computes_land,
  `CertiLean.Tactic.Header.UIntType.computes_lor,
  `CertiLean.Tactic.Header.UIntType.computes_xor,
  `CertiLean.Tactic.Header.UIntType.computes_shiftLeft,
  `CertiLean.Tactic.Header.UIntType.computes_shiftRight,
  `CertiLean.Tactic.Header.UIntType.computes_complement,
  `CertiLean.Tactic.Header.UIntType.computes_neg,
  `CertiLean.Tactic.Header.UIntType.computes_decEq,
  `CertiLean.Tactic.Header.UIntType.computes_decLt,
  `CertiLean.Tactic.Header.UIntType.computes_decLe,
  `CertiLean.Tactic.Header.UIntType.computes_conversion,
  `CertiLean.Tactic.Header.USize.setWidth_toBitVec_inj,
  `CertiLean.Tactic.Header.USize.setWidth_toBitVec_eq_zero,
  `CertiLean.Tactic.Header.USize.setWidth_toBitVec_ult,
  `CertiLean.Tactic.Header.USize.setWidth_toBitVec_ule,
  -- and the signed header rows over the bits (Tactic/Header/Signed.lean) and the `Bool`
  -- conversions with a signed or identity body (Tactic/Header/Bool.lean)
  `CertiLean.Tactic.Header.Int8.computes_add,
  `CertiLean.Tactic.Header.Int8.computes_sub,
  `CertiLean.Tactic.Header.Int8.computes_mul,
  `CertiLean.Tactic.Header.Int8.computes_neg,
  `CertiLean.Tactic.Header.Int16.computes_add,
  `CertiLean.Tactic.Header.Int16.computes_sub,
  `CertiLean.Tactic.Header.Int16.computes_mul,
  `CertiLean.Tactic.Header.Int16.computes_neg,
  `CertiLean.Tactic.Header.Int32.computes_add,
  `CertiLean.Tactic.Header.Int32.computes_sub,
  `CertiLean.Tactic.Header.Int32.computes_mul,
  `CertiLean.Tactic.Header.Int32.computes_neg,
  `CertiLean.Tactic.Header.Int64.computes_add,
  `CertiLean.Tactic.Header.Int64.computes_sub,
  `CertiLean.Tactic.Header.Int64.computes_mul,
  `CertiLean.Tactic.Header.Int64.computes_neg,
  `CertiLean.Tactic.Header.Bool.computes_toUInt8,
  `CertiLean.Tactic.Header.Bool.computes_toInt8,
  `CertiLean.Tactic.Header.Bool.computes_toInt16,
  `CertiLean.Tactic.Header.Bool.computes_toInt32,
  `CertiLean.Tactic.Header.Bool.computes_toInt64,
  `CertiLean.Tactic.Header.Bool.toISize_toUSize_toNat,
  `CertiLean.Tactic.Header.Bool.computes_toISize,
  `CertiLean.Tactic.Header.Bool.computes_strictOr,
  `CertiLean.Tactic.Header.Bool.computes_strictAnd,
  -- and the signed conversions to `double` (Tactic/Header/Float.lean, LeanFloat.lean)
  `CertiLean.Tactic.Header.Float.computes_ofInt8,
  `CertiLean.Tactic.Header.Float.computes_ofInt16,
  `CertiLean.Tactic.Header.Float.computes_ofInt32,
  `CertiLean.Tactic.Header.Float.computes_ofInt64,
  `CertiLean.CompCert.V318.Concrete.Binary64.signed_cast_i8,
  `CertiLean.CompCert.V318.Concrete.Binary64.signed_cast_i16,
  `CertiLean.CompCert.V318.Concrete.Binary64.ofWord32_signed_int8,
  `CertiLean.CompCert.V318.Concrete.Binary64.ofWord32_signed_int16,
  `CertiLean.CompCert.V318.Concrete.Binary64.ofWord32_signed_int32,
  `CertiLean.CompCert.V318.Concrete.Binary64.ofWord64_signed_int64,
  `CertiLean.Tactic.Header.Int8.computes_toFloat,
  `CertiLean.Tactic.Header.Int16.computes_toFloat,
  `CertiLean.Tactic.Header.Int32.computes_toFloat,
  `CertiLean.Tactic.Header.Int64.computes_toFloat,
  `CertiLean.Tactic.Header.ISize.computes_toFloat,
  -- and the integer conversions to `float` (Tactic/Header/Generate/Float32.lean, LeanFloat32.lean)
  `CertiLean.CompCert.V318.Concrete.Binary32.ofWord32_unsigned_uint8,
  `CertiLean.CompCert.V318.Concrete.Binary32.ofWord32_unsigned_uint16,
  `CertiLean.CompCert.V318.Concrete.Binary32.ofWord32_unsigned,
  `CertiLean.CompCert.V318.Concrete.Binary32.ofWord64_unsigned,
  `CertiLean.CompCert.V318.Concrete.Binary32.ofWord64_unsigned_usize,
  `CertiLean.CompCert.V318.Concrete.Binary32.ofWord32_signed_int8,
  `CertiLean.CompCert.V318.Concrete.Binary32.ofWord32_signed_int16,
  `CertiLean.CompCert.V318.Concrete.Binary32.ofWord32_signed_int32,
  `CertiLean.CompCert.V318.Concrete.Binary32.ofWord64_signed_int64,
  `CertiLean.Tactic.Header.UInt8.computes_toFloat32,
  `CertiLean.Tactic.Header.UInt16.computes_toFloat32,
  `CertiLean.Tactic.Header.UInt32.computes_toFloat32,
  `CertiLean.Tactic.Header.UInt64.computes_toFloat32,
  `CertiLean.Tactic.Header.USize.computes_toFloat32,
  `CertiLean.Tactic.Header.Int8.computes_toFloat32,
  `CertiLean.Tactic.Header.Int16.computes_toFloat32,
  `CertiLean.Tactic.Header.Int32.computes_toFloat32,
  `CertiLean.Tactic.Header.Int64.computes_toFloat32,
  `CertiLean.Tactic.Header.ISize.computes_toFloat32,
  -- and the conversions between the signed types (Tactic/Header/SignedConversion.lean)
  `CertiLean.Tactic.Header.Int8.computes_toInt16,
  `CertiLean.Tactic.Header.Int8.computes_toInt32,
  `CertiLean.Tactic.Header.Int8.computes_toInt64,
  `CertiLean.Tactic.Header.Int16.computes_toInt8,
  `CertiLean.Tactic.Header.Int16.computes_toInt32,
  `CertiLean.Tactic.Header.Int16.computes_toInt64,
  `CertiLean.Tactic.Header.Int32.computes_toInt8,
  `CertiLean.Tactic.Header.Int32.computes_toInt16,
  `CertiLean.Tactic.Header.Int32.computes_toInt64,
  `CertiLean.Tactic.Header.Int64.computes_toInt8,
  `CertiLean.Tactic.Header.Int64.computes_toInt16,
  `CertiLean.Tactic.Header.Int64.computes_toInt32,
  -- the accepted isShared shape of ExpandResetReuse, the reset and reuse switches
  -- (Source/Ownership/Check.lean), and `State.CoversExcept`, `State.Covers` without the edges of
  -- the exclusive reuse cells (Runtime/ReuseCells.lean)
  `CertiLean.Source.Ownership.resetSwitchOf?,
  `CertiLean.Source.Ownership.resetSwitch,
  `CertiLean.Source.Ownership.reuseSwitchOf?,
  `CertiLean.Source.Ownership.reuseSwitch,
  `CertiLean.Runtime.Heap.ownedCountUpToExcept,
  `CertiLean.Runtime.Heap.ownedCountUpToExcept_nil,
  `CertiLean.Runtime.Heap.ownedCountUpToExcept_le,
  `CertiLean.Runtime.Heap.ownedCountUpToExcept_cons_of_le,
  `CertiLean.Runtime.Heap.ownedCountUpToExcept_cons,
  `CertiLean.Runtime.State.heapOwnedCountExcept,
  `CertiLean.Runtime.State.CoversExcept,
  `CertiLean.Runtime.State.Covers.coversExcept,
  `CertiLean.Runtime.ownedAddressCount_le_of_sublist,
  `CertiLean.Runtime.State.CoversExcept.moveCell,
  `CertiLean.Runtime.State.Covers.coversExcept_ownedField,
  -- the soundness of `certified_decide`: a decidable proposition from the level-(3)
  -- claim of its root and an observed run, or the level-(3) claim for `true`, or an existing run
  -- (the premise of the native mode's axiom) (Source/Decide.lean)
  -- claim of its root and an observed run, or the level-(3) claim for `true` (Source/Decide.lean)
  -- (a premise that nothing assumes)
  -- (Source/Decide.lean)
  `CertiLean.Source.Claim.PartialCorrect.eq_true_of_run,
  `CertiLean.Source.Claim.TotalCorrect.of_run_true,
  `CertiLean.Source.Claim.TotalCorrect.of_totalCorrect_true,
  -- `Holds` between the ownership checker's states and counted states, its
  -- preservation rule by rule, and the checker's acceptance at each construct
  -- (Source/Ownership/Holds.lean)
  `CertiLean.Source.Ownership.Invariant.checkCodeWithFuel_jump,
  `CertiLean.Source.Ownership.Invariant.tokensOf_filter_perm,
  `CertiLean.Source.Ownership.Invariant.Holds.filter,
  `CertiLean.Source.Ownership.Invariant.Holds.check_jump,
  -- the caller's side of a call under `Holds` and `Tracks`: `call` moves the
  -- tokens of the arguments at the owned positions to the frame (Source/Ownership/Holds.lean,
  -- Source/Ownership/Values.lean)
  `CertiLean.Source.Ownership.Invariant.consumeArgs_of_call,
  `CertiLean.Source.Ownership.Invariant.Holds.call,
  `CertiLean.Source.Ownership.Invariant.letValue_of_call,
  `CertiLean.Source.Ownership.Invariant.Holds.check_call,
  `CertiLean.Source.Ownership.Invariant.Tracks.call,
  -- persistent values in the frame keep `Holds`
  -- (Source/Ownership/Values.lean)
  `CertiLean.Runtime.ownedAddressCount_eq_zero_of_persistent,
  `CertiLean.Source.Ownership.Invariant.Holds.append_persistent,
  -- the entry kinds at a jump under `Tracks`: `Holds` for the variables of
  -- the site in the domain with their records in the entry state (Source/Ownership/Values.lean)
  `CertiLean.Source.Ownership.Invariant.tokens_eq_of_agrees,
  `CertiLean.Source.Ownership.Invariant.tokens_of_entryCheck,
  `CertiLean.Source.Ownership.Invariant.tokensOf_withEntry_perm,
  `CertiLean.Source.Ownership.Invariant.Holds.withEntry,
  `CertiLean.Source.Ownership.Invariant.Tracks.check_jump,
  -- binding the parameters of a join point under `Holds`: their tokens come
  -- from the front of the frame (Source/Ownership/Holds.lean)
  `CertiLean.Source.Ownership.Invariant.Holds.pushFrame,
  `CertiLean.Source.Ownership.Invariant.Holds.bindParams,
  -- the tokens of the parameters at a jump: the tokens that `transfer` moves
  -- are the tokens `boundTokens` of the parameters (Source/Ownership/Values.lean)
  `CertiLean.Source.Ownership.Invariant.transferArgs_cons_of_ne_owned,
  `CertiLean.Source.Ownership.Invariant.Values.persistent_of_consumeArgs,
  `CertiLean.Source.Ownership.Invariant.Tracks.persistent_of_transfer,
  `CertiLean.Source.Ownership.Invariant.boundTokens_perm,
  `CertiLean.Source.Ownership.Invariant.Holds.boundTokens,
  `CertiLean.Source.Ownership.Invariant.entryParams_kind,
  `CertiLean.Source.Ownership.Invariant.Tracks.check_jump_params,
  `CertiLean.Source.Ownership.Invariant.Tracks.check_jump_bindParams,
  `CertiLean.Source.Ownership.Invariant.consumeArgs_of_transfer,
  `CertiLean.Source.Ownership.Invariant.Holds.transfer,
  `CertiLean.Source.Ownership.Invariant.get?_of_mem,
  `CertiLean.Source.Ownership.Invariant.tokens_eq_zero_of_alive_eq_false,
  `CertiLean.Source.Ownership.Invariant.tokensOf_map,
  `CertiLean.Source.Ownership.Invariant.keys_map,
  `CertiLean.Source.Ownership.Invariant.tokensOf_normalize,
  `CertiLean.Source.Ownership.Invariant.keys_normalize,
  `CertiLean.Source.Ownership.Invariant.Holds.normalize,
  `CertiLean.Source.Ownership.Invariant.Holds.jumpSite,
  -- the site of a jump under `Tracks`: `transfer` and `normalize` keep
  -- `Values` (Source/Ownership/Values.lean)
  `CertiLean.Source.Ownership.Invariant.Values.map,
  `CertiLean.Source.Ownership.Invariant.VarHolds.owned,
  `CertiLean.Source.Ownership.Invariant.Values.normalize,
  `CertiLean.Source.Ownership.Invariant.Values.transfer,
  `CertiLean.Source.Ownership.Invariant.Tracks.jumpSite,
  -- `jmp` in check mode under `Holds`: the inversion of the checker's
  -- acceptance, and `Holds` for the variables of the site in the domain of the join point
  `CertiLean.Source.Ownership.Invariant.Holds.set,
  -- constructor allocation: `State.CoversExcept` after a new cell with count 1
  -- whose fields are moved owned references, and `Holds` after it (Source/Ownership/Holds.lean)
  `CertiLean.Runtime.State.CoversExcept.allocateConstructor,
  `CertiLean.Source.Ownership.Invariant.Rel.allocateConstructor,
  `CertiLean.Source.Ownership.Invariant.Holds.allocateConstructor,
  `CertiLean.Source.Ownership.Invariant.ChildrenPresent.heapOwnedCountExcept_next,
  -- the no-sharing premise of an initial `Holds` from a heap image (stated
  -- only; Source/Ownership/Holds.lean)
  `CertiLean.Source.Ownership.Invariant.ImageUnshared,
  -- the checker's `let x := ctor` rule: `consumeArgs` moves tokens, then
  -- `Holds` after the allocation for fields bounded by those tokens (`argTokens`)
  `CertiLean.Source.Ownership.Invariant.Holds.consume,
  `CertiLean.Source.Ownership.Invariant.Holds.consumeArgs,
  `CertiLean.Source.Ownership.Invariant.keys_consumeArgs,
  `CertiLean.Source.Ownership.Invariant.letValue_of_constructor,
  `CertiLean.Source.Ownership.Invariant.Holds.replaceFront,
  `CertiLean.Source.Ownership.Invariant.Holds.check_constructor,
  `CertiLean.Source.Ownership.Invariant.takesTokenAt_set,
  `CertiLean.Source.Ownership.Invariant.takesTokenAt_consume,
  `CertiLean.Source.Ownership.Invariant.argTokens_congr,
  `CertiLean.Source.Ownership.Invariant.fresh_consumeArgs,
  `CertiLean.Source.Ownership.Invariant.Holds.check_box,
  `CertiLean.Source.Ownership.Invariant.Holds.dropHead,
  `CertiLean.Runtime.State.CoversExcept.increment,
  `CertiLean.Source.Ownership.Invariant.fvarId_beq_iff,
  `CertiLean.Source.Ownership.Invariant.varTokens,
  `CertiLean.Source.Ownership.Invariant.tokensOf,
  `CertiLean.Source.Ownership.Invariant.Holds,
  `CertiLean.Source.Ownership.Invariant.Holds.entry,
  `CertiLean.Source.Ownership.Invariant.Holds.of_entry,
  `CertiLean.Source.Ownership.Invariant.Holds.mono,
  `CertiLean.Source.Ownership.Invariant.Holds.perm,
  `CertiLean.Source.Ownership.Invariant.Holds.push,
  `CertiLean.Source.Ownership.Invariant.Holds.letScalar,
  `CertiLean.Source.Ownership.Invariant.Holds.objectProjection,
  `CertiLean.Source.Ownership.Invariant.Holds.increment_of_le,
  `CertiLean.Source.Ownership.Invariant.Holds.increment,
  `CertiLean.Source.Ownership.Invariant.Holds.increment_same,
  `CertiLean.Source.Ownership.Invariant.Holds.decrement,
  `CertiLean.Source.Ownership.Invariant.Holds.return,
  `CertiLean.Source.Ownership.Invariant.Holds.cases,
  `CertiLean.Source.Ownership.Invariant.checkCodeWithFuel_let,
  `CertiLean.Source.Ownership.Invariant.checkCodeWithFuel_return,
  `CertiLean.Source.Ownership.Invariant.checkCodeWithFuel_increment,
  `CertiLean.Source.Ownership.Invariant.checkCodeWithFuel_decrement,
  `CertiLean.Source.Ownership.Invariant.checkCodeWithFuel_cases,
  `CertiLean.Source.Ownership.Invariant.Holds.check_objectProjection,
  `CertiLean.Source.Ownership.Invariant.Holds.check_letScalar,
  `CertiLean.Source.Ownership.Invariant.Holds.check_increment,
  `CertiLean.Source.Ownership.Invariant.Holds.check_return,
  `CertiLean.Source.Ownership.Invariant.Holds.check_cases,
  `CertiLean.Source.Ownership.Invariant.Holds.check_decrement,
  -- OWN-8, `Holds` after a change of what the checker knows about one variable
  `CertiLean.Source.Claim.TotalCorrect.of_exists_run_true,
  -- the readback of the integer and address initializers of a global in
  -- CompCert's initial memory (Program/Ground/Load.lean), the constructor statics of Lean 4.35
  -- in the initial memory of an LP64 certificate (Program/Ground/Constructor.lean), and the
  -- representation `GroundRepresents` of the value of a ground constant by its statics
  -- (Program/Ground/Represents.lean)
  `CertiLean.CompCert.V318.Concrete.Global.initDataLoad_spec,
  `CertiLean.CompCert.V318.Concrete.Global.store_getCells_of_read_before,
  `CertiLean.CompCert.V318.Concrete.Global.store_getCells_same,
  `CertiLean.CompCert.V318.Concrete.Global.storeInitData_getCells_of_read_before,
  `CertiLean.CompCert.V318.Concrete.Global.storeInitDataList_getCells_of_read_before,
  `CertiLean.CompCert.V318.Concrete.Global.initDataListSize_append,
  `CertiLean.CompCert.V318.Concrete.Global.storeInitDataList_getCells_mem,
  `CertiLean.CompCert.V318.Concrete.Global.InitializersReadback.ofAgreesAt,
  `CertiLean.CompCert.V318.Concrete.Global.allocateGlobal_initializersReadback,
  `CertiLean.CompCert.V318.Concrete.Global.initialMemory_initializersReadback,
  `CertiLean.CompCert.V318.Concrete.Global.initDataListSize_wordInitializers,
  `CertiLean.CompCert.V318.Concrete.Global.InitializersReadback.constructor,
  `CertiLean.EmitC.Program.lp64ClightContext_lowerGlobalDefinition_groundObject,
  `CertiLean.EmitC.Program.Certificate.groundObject_initializersReadback,
  `CertiLean.EmitC.Program.Certificate.groundConstructorObject_readback,
  `CertiLean.EmitC.Program.Certificate.groundConstructorPointer_readback,
  `CertiLean.EmitC.ToClight.findGlobalDefinition?_eq_some,
  `CertiLean.CompCert.V318.Concrete.Global.mapM_number?_eq_some,
  `CertiLean.CompCert.V318.Concrete.Global.length_of_mapM_eq_some,
  `CertiLean.CompCert.V318.Concrete.Global.fieldsRepresent_of_mapM,
  `CertiLean.EmitC.Program.Certificate.groundValue?_represents,
  `CertiLean.EmitC.Program.Certificate.pointerGroundValue?_represents,
  `CertiLean.EmitC.ToClight.mem_of_mem_filterMap_getElem?,
  -- a function of `lean.h` whose body the lowered file takes from the header table is
  -- a definition of the program, the member of the call target of a header call on the call
  -- route (Tactic/Certify/Calls.lean)
  `CertiLean.EndToEnd.Closing.Input.lowered_function_mem,
  -- a constructor with no runtime field (`CtorInfo.isScalar`) is the boxed
  -- scalar `.tagged cidx` of the source model and keeps the state, as the emitter's `lean_box`;
  -- its computable form, and the boxing simulations of both constructor cases
  `CertiLean.Runtime.ConstructorAllocation.iff_constructorAllocation_eq,
  `CertiLean.Runtime.ConstructorAllocation.scalar_iff,
  `CertiLean.Runtime.ConstructorAllocation.reference_iff,
  `CertiLean.Runtime.ConstructorAllocation.isScalar_eq_false_of_reference,
  `CertiLean.Runtime.ConstructorAllocation.allocate_of_reference,
  `CertiLean.Runtime.ExplicitArgsPlan.scalarConstructorLetSimulation,
  `CertiLean.Runtime.ExplicitArgsPlan.ConstructorReady.scalarConstructorLetSimulation_exists,
  `CertiLean.Simulation.Concrete.Heap.constructorAllocation_shaped,
  -- the callee-body node of a `let` of a constructor with no runtime field and the
  -- index 0 (`CalleeBodyReady.scalarConstructor`): its C code is that of `◾`, `lean_box(0)`, and
  -- its source step keeps the state and yields the boxed scalar 0; the check and its soundness
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.evalLet_constructor_allocation,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyProfile.checkScalarConstructor_sound,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyProfile.checkValueNode_sound,
  -- level 3 of the callee route for a result type with one value, read back from
  -- `lean_box(0)` (Source/Claim/Image.lean)
  `CertiLean.Source.Claim.Encoding.single,
  -- `Values`: the runtime meaning of the checker's scalar, persistent,
  -- projection and constructor records, and its preservation by let of a scalar, a projection
  -- and a constructor, cases, return, inc and dec (Source/Ownership/Values.lean)
  `CertiLean.Runtime.State.Retains,
  `CertiLean.Runtime.State.Retains.refl,
  `CertiLean.Runtime.State.Retains.trans,
  `CertiLean.Runtime.State.retains_replaceObject,
  `CertiLean.Runtime.State.retains_eraseObject,
  `CertiLean.Runtime.Increment.retains,
  `CertiLean.Runtime.SynchronousReleaseStep.retains,
  `CertiLean.Runtime.SynchronousRelease.retains,
  `CertiLean.Runtime.ReferenceDecrement.retains,
  `CertiLean.Runtime.State.allocateConstructor_heap_of_lt,
  `CertiLean.Source.Ownership.Invariant.FieldAt,
  `CertiLean.Source.Ownership.Invariant.CtorAt,
  `CertiLean.Source.Ownership.Invariant.VarHolds,
  `CertiLean.Source.Ownership.Invariant.Values,
  `CertiLean.Source.Ownership.Invariant.AltValue,
  `CertiLean.Source.Ownership.Invariant.mem_of_get?,
  `CertiLean.Source.Ownership.Invariant.VarHolds.congr,
  `CertiLean.Source.Ownership.Invariant.VarHolds.mono,
  `CertiLean.Source.Ownership.Invariant.VarHolds.retains,
  `CertiLean.Source.Ownership.Invariant.Values.nil,
  `CertiLean.Source.Ownership.Invariant.Values.retains,
  `CertiLean.Source.Ownership.Invariant.Values.set,
  `CertiLean.Source.Ownership.Invariant.Values.set_same,
  `CertiLean.Source.Ownership.Invariant.Values.setKind,
  `CertiLean.Source.Ownership.Invariant.Values.push,
  `CertiLean.Source.Ownership.Invariant.Values.letScalar,
  `CertiLean.Source.Ownership.Invariant.letValue_of_objectProjection_ref,
  `CertiLean.Source.Ownership.Invariant.Values.objectProjection,
  `CertiLean.Source.Ownership.Invariant.Values.increment,
  `CertiLean.Source.Ownership.Invariant.Values.decrement,
  `CertiLean.Source.Ownership.Invariant.Values.cases,
  `CertiLean.Source.Ownership.Invariant.consume_eq_ok_kind,
  `CertiLean.Source.Ownership.Invariant.Values.consume,
  `CertiLean.Source.Ownership.Invariant.Values.consumeArgs,
  `CertiLean.Source.Ownership.Invariant.Values.allocateConstructor,
  `CertiLean.Source.Ownership.Invariant.Values.constructor,
  `CertiLean.Source.Ownership.Invariant.Values.box,
  -- the fields premise of `Holds.check_constructor` from `Values`, the
  -- companion invariant `Tracks`, and the initial `Holds`/`Values`/`Tracks` from a heap image
  -- under `ImageUnshared` (Source/Ownership/Values.lean, Holds.lean, Initial.lean)
  `CertiLean.Runtime.State.Persistent.ownedAddressCount_eq_zero,
  `CertiLean.Source.Ownership.Invariant.kind_of_consume,
  `CertiLean.Source.Ownership.Invariant.fields_of_consumeArgs,
  `CertiLean.Source.Ownership.Invariant.Holds.constructor_of_values,
  `CertiLean.Source.Ownership.Invariant.Holds.check_constructor_of_values,
  `CertiLean.Source.Ownership.Invariant.Tracks.check_constructor,
  `CertiLean.Source.Ownership.Invariant.tokensOf_append,
  `CertiLean.Source.Ownership.Invariant.tokensOf_reverse_perm,
  `CertiLean.CompCert.V318.Concrete.Runtime.HeapImage.sourceFrom_next,
  `CertiLean.CompCert.V318.Concrete.Runtime.HeapImage.read_sourceFrom,
  `CertiLean.CompCert.V318.Concrete.Runtime.HeapImage.sourceFrom_heapBelowNext,
  `CertiLean.CompCert.V318.Concrete.Runtime.HeapImage.sourceFrom_isSome,
  `CertiLean.CompCert.V318.Concrete.Runtime.HeapImage.sourceFrom_heapOwnedCountExcept,
  `CertiLean.CompCert.V318.Concrete.Runtime.HeapImage.source_references,
  `CertiLean.Source.Ownership.Invariant.mem_of_mem_paramTokens,
  `CertiLean.Source.Ownership.Invariant.tokensOf_params,
  `CertiLean.Source.Ownership.Invariant.read_of_bindParams,
  `CertiLean.Source.Ownership.Invariant.Holds.initial,
  `CertiLean.Source.Ownership.Invariant.Values.initial,
  `CertiLean.Source.Ownership.Invariant.Tracks.initial,
  -- `dec` of a variable of kind `persistent` under `Tracks`: the counted
  -- decrement of a persistent value keeps the state (Source/Ownership/Values.lean)
  `CertiLean.Runtime.SynchronousRelease.eq_of_uncounted,
  `CertiLean.Runtime.ReferenceDecrement.eq_of_persistent,
  `CertiLean.Source.Ownership.Invariant.checkCodeWithFuel_decrement_persistent,
  `CertiLean.Source.Ownership.Invariant.Tracks.check_decrement_persistent,
  -- the site of a jump under `Holds`: `transfer` moves the tokens of the
  -- arguments of the owned parameters to the frame, and `normalize` keeps `Holds`
  -- the model's function classifier against `Concrete.classifyFunction`
  -- (the classifier the Rocq bridge relates to `classify_fun`): agreement on every type, the
  -- pointers to function types included (Concrete/Laws.lean)
  `CertiLean.CompCert.V318.Concrete.Laws.clightModel_classifyFunction,
  `CertiLean.CompCert.V318.Concrete.Laws.classifyFunction_of_clightModel,
  `CertiLean.CompCert.V318.Concrete.Laws.classifyFunction_of_clightModel_none,
  -- calls of header-table functions on the line and module routes: the functions of
  -- the declaration or the module linked with the functions of `lean.h` of the lowered file
  -- (Call/Header.lean, Closing/Callee.lean, Closing/Line.lean, Closing/Module.lean)
  -- a `let` of a value that lowers to `lean_box(index)` for an index below 2^31
  -- (`BoxedScalarValue index`: `◾` at 0, a constructor with no runtime field at its index):
  -- its lowering, the concrete call and assignment, the located edge, and the framed,
  -- straight-line and scalar-heap steps (Simulation/Let/BoxedScalar.lean,
  -- Simulation/Concrete/Let/BoxedScalar.lean)
  `CertiLean.EmitC.Clight1.BoxedScalarValue.of_erased,
  `CertiLean.EmitC.Clight1.BoxedScalarValue.isTailCall_let,
  `CertiLean.EmitC.Clight1.BoxedScalarValue.emitLet_eq,
  `CertiLean.EmitC.Clight1.BoxedScalarLetLowering.ofEmission,
  `CertiLean.EmitC.Clight1.BoxedScalarLetLowering.prefixLowering,
  `CertiLean.CompCert.V318.Concrete.Runtime.boxLiteralArgumentCast,
  `CertiLean.CompCert.V318.Concrete.Runtime.boxTaggedWord_ofNat,
  `CertiLean.EmitC.Clight1.BoxCallExecution.LiteralCallAssignmentExecution.steps,
  `CertiLean.CompCert.V318.Concrete.Runtime.clight1BoxedScalarLetAssignmentOutcome,
  `CertiLean.CompCert.V318.Concrete.Runtime.Clight1BoxedScalarLetExecution.convertedValue_eq,
  `CertiLean.CompCert.V318.Concrete.Runtime.Clight1BoxedScalarLetExecution.afterLexicalEntry,
  `CertiLean.CompCert.V318.Concrete.Runtime.clight1BoxedScalarLetExecution,
  `CertiLean.CompCert.V318.Concrete.Runtime.Clight1BoxedScalarLetExecution.targetStepsAt,
  `CertiLean.CompCert.V318.Concrete.Runtime.AllocationEntryInvariant.afterBoxedScalarLet,
  `CertiLean.CompCert.V318.Concrete.Runtime.AllocationEntryRelation.afterBoxedScalarLet,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.afterBoxedScalarLet,
  `CertiLean.CompCert.V318.Concrete.Runtime.BoxedScalarLetEdge.ofLocatedEntry,
  `CertiLean.CompCert.V318.Concrete.Runtime.ErasedLetProgramEnvironment.boxedScalarLetEdge,
  `CertiLean.EmitC.Clight1.BoxedScalarValue.evalLet_result,
  `CertiLean.EmitC.Clight1.BoxedScalarValue.letResultTypeReady,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.boxedScalarLetScalarRecursive,
  -- a call-free body with object `cases` refines in the model of its closed calls
  -- (Simulation/Concrete/Body/ShapedClosed.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.ShapedCallRefines,
  `CertiLean.CompCert.V318.Concrete.Runtime.ShapedBodyReady.closedCallRun,
  `CertiLean.CompCert.V318.Concrete.Runtime.ShapedBodyReady.shapedCallRefines,
  -- the closing theorem of a call-free body with object `cases` from the shaped
  -- validator, over the inline-closure header (EndToEnd/Closing/Shaped.lean)
  `CertiLean.EndToEnd.Closing.Input.program_eq_headerProgram,
  `CertiLean.EndToEnd.Closing.Input.shapedCallRefines_of_validateShaped,
  -- the counted route of certify: the counted simulation at floor 0, the
  -- counted run at the entry from `CountsReady`, the LP64 ownership header certificate and
  -- `EntryCountedRefines` of the callee and line routes
  -- (Simulation/Concrete/Body/CountedValidate.lean, EndToEnd/Closing/Counted.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedBodyReady.countedFramedLocatedRecursive_zero,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedBodyReady.entryCountedCallRun_zero,
  `CertiLean.EndToEnd.lp64OwnershipHeader,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.entryCountedRefines,
  `CertiLean.EndToEnd.Closing.Input.CalleeReady.entryCountedRefines,
  `CertiLean.EndToEnd.Closing.Input.LineCalleeReady.entryCountedRefines,
  -- and the drop band of the `m_rc` word (Runtime/RefCount/Sticky.lean)
  -- and the drop band of the `m_rc` word and `CountsTracked`, `CountsReady` without room
  -- (Runtime/RefCount/Sticky.lean, Simulation/Concrete/Heap/Tracked.lean)
  `CertiLean.Runtime.RcModel.isDropStopped_incRefN,
  `CertiLean.Runtime.RefCount.Encodes.incrementFits_zero,
  `CertiLean.Runtime.RefCount.Encodes.isDropStopped_incRefN,
  `CertiLean.Runtime.RefCount.Encodes.incRefN_or_isDropStopped,
  -- calls of header-table functions on the line route: the declaration's function
  -- linked with the functions of `lean.h` of the lowered file (Call/Header.lean,
  -- Closing/Callee.lean, Closing/Line.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.Header.HeaderLink.of_headerFunctions,
  `CertiLean.CompCert.V318.Concrete.Runtime.Header.headerLinks_nil,
  `CertiLean.CompCert.V318.Concrete.Runtime.Header.headerLinks_cons,
  `CertiLean.EndToEnd.Closing.Input.linkedFunctions_nil,
  `CertiLean.EndToEnd.Closing.Input.linkedFunctions_declaration,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.callRefines_linked,
  `CertiLean.EndToEnd.Closing.Input.LineCalleeReady.callRefines_linked,
  `CertiLean.EndToEnd.Closing.moduleLinkedFunctions_nil,
  `CertiLean.EndToEnd.Closing.moduleCallRefines_linked,
  -- `Values` records the whole layout of a constructor cell and the meaning of
  -- `slot?` (`SlotAt`); `uproj`/`sproj` record a slot and `uset`/`sset` forget every slot
  -- (Source/Ownership/Values.lean)
  `CertiLean.Source.Ownership.Invariant.SlotValue,
  `CertiLean.Source.Ownership.Invariant.SlotAt,
  `CertiLean.Source.Ownership.Invariant.SlotAt.usizeProjection,
  `CertiLean.Source.Ownership.Invariant.SlotAt.scalarProjection,
  `CertiLean.Source.Ownership.Invariant.eq_const_of_scalarTypeName?,
  `CertiLean.Source.Ownership.Invariant.get?_of_discard_requireAlive,
  `CertiLean.Source.Ownership.Invariant.letValue_of_usizeProjection,
  `CertiLean.Source.Ownership.Invariant.letValue_of_scalarProjection,
  `CertiLean.Source.Ownership.Invariant.Values.usizeProjection,
  `CertiLean.Source.Ownership.Invariant.Values.scalarProjection,
  `CertiLean.Source.Ownership.Invariant.Values.forgetSlots_replaceObject,
  `CertiLean.Source.Ownership.Invariant.Values.usizeSet,
  `CertiLean.Source.Ownership.Invariant.Values.scalarSet,
  `CertiLean.Source.Ownership.Invariant.checkCodeWithFuel_usizeSet,
  `CertiLean.Source.Ownership.Invariant.checkCodeWithFuel_scalarSet,
  -- the two arms of the `isShared` switch and the reuse switch on counted states, for
  -- object fields (Source/Ownership/Reuse.lean)
  `CertiLean.Runtime.Heap.ownedCountUpToExcept_congr_outside,
  `CertiLean.Runtime.State.CoversExcept.of_count,
  `CertiLean.Runtime.State.CoversExcept.perm,
  `CertiLean.Runtime.State.CoversExcept.dropFront,
  `CertiLean.Runtime.State.CoversExcept.queue,
  `CertiLean.Runtime.State.CoversExcept.replaceCell,
  `CertiLean.Runtime.HeapObject.withObjectField_header,
  `CertiLean.Runtime.CellStores,
  `CertiLean.Runtime.CellStores.coversExcept,
  `CertiLean.Runtime.State.CoversExcept.releaseCell,
  `CertiLean.Runtime.State.CellsOwnedBy,
  `CertiLean.Runtime.State.CellsOwnedBy.of_count,
  `CertiLean.Runtime.State.CellsOwnedBy.congr,
  `CertiLean.Runtime.State.CellsOwnedBy.not_mem_of_queued,
  `CertiLean.Runtime.SynchronousReleaseStep.coversExcept,
  `CertiLean.Runtime.SynchronousRelease.coversExcept,
  `CertiLean.Runtime.State.CoversExcept.referenceDecrement,
  `CertiLean.Runtime.Decrements,
  `CertiLean.Runtime.Decrements.coversExcept,
  `CertiLean.Runtime.State.CellsOwnedBy.increment,
  `CertiLean.Runtime.Increments,
  `CertiLean.Runtime.Increments.coversExcept,
  `CertiLean.Runtime.Increments.cellsOwnedBy,
  `CertiLean.Runtime.State.CoversExcept.exclusiveArm,
  `CertiLean.Runtime.State.CoversExcept.sharedArm,
  `CertiLean.Runtime.State.ReuseOutcome,
  `CertiLean.Runtime.State.CoversExcept.reuseOutcome_fast,
  `CertiLean.Runtime.State.CoversExcept.reuseOutcome_slow,
  `CertiLean.Runtime.State.CoversExcept.isShared_reuse,
  -- the counted runs of the two arms of the reset switch for object fields, the
  -- allocation side conditions from `ChildrenPresent`, and the address renaming that the
  -- two-arm case needs (Source/Ownership/ReuseRun.lean)
  `CertiLean.Runtime.State.CoversExcept.toReuseCell,
  `CertiLean.instLawfulBEqArgImpure,
  `CertiLean.Runtime.SynchronousRelease.withLocals,
  `CertiLean.Runtime.ReferenceDecrement.withLocals,
  `CertiLean.Runtime.Decrements.withLocals,
  `CertiLean.Runtime.Increment.withLocals,
  `CertiLean.Runtime.Increments.withLocals,
  `CertiLean.Source.Ownership.releasedFields_succ_eq_some,
  `CertiLean.Source.Ownership.maskedFields_succ_eq_some,
  `CertiLean.Source.Ownership.resetSwitchOf?_eq_some,
  `CertiLean.Exec.releasedFields_decrements,
  `CertiLean.Exec.exclusiveArm,
  `CertiLean.Exec.maskedFields_increments,
  `CertiLean.Exec.sharedArm,
  `CertiLean.Exec.releasedFields_jump,
  `CertiLean.Exec.resetSwitch_arm,
  `CertiLean.Exec.resetSwitch_jump,
  `CertiLean.Exec.resetSwitch_exclusive,
  `CertiLean.Exec.resetSwitch_shared,
  `CertiLean.Runtime.Increments.countErasure,
  `CertiLean.Runtime.Decrements.countErasure,
  `CertiLean.Runtime.State.cellsOwnedBy_nil,
  `CertiLean.Runtime.State.CellsOwnedBy.of_exclusive,
  `CertiLean.Runtime.State.CellsOwnedBy.next_not_mem,
  `CertiLean.Source.Ownership.Invariant.ownedAddressCount_next_eq_zero,
  `CertiLean.Source.Ownership.Invariant.heapOwnedCountExcept_next_eq_zero,
  `CertiLean.Source.Ownership.Invariant.sharedArm_reuseOutcome,
  `CertiLean.Source.Ownership.Invariant.Rel.reuseCell_ne_next,
  `CertiLean.Source.Ownership.Invariant.Rel.not_write_of_ne,
  `CertiLean.Source.Ownership.Invariant.Rel.not_reuse_allocation,
  `CertiLean.Runtime.Value.rename,
  `CertiLean.Runtime.TaskState.rename,
  `CertiLean.Runtime.Payload.rename,
  `CertiLean.Runtime.HeapObject.rename,
  `CertiLean.Runtime.Value.rename_id,
  `CertiLean.Runtime.TaskState.rename_id,
  `CertiLean.Runtime.Payload.rename_id,
  `CertiLean.Runtime.HeapObject.rename_id,
  `CertiLean.Source.Ownership.Invariant.RelRenamed,
  `CertiLean.Source.Ownership.Invariant.Rel.relRenamed,
  `CertiLean.Source.Ownership.Invariant.RelRenamed.not_shared_reuse,
  -- the name conditions of the `isShared` switch in `resetSwitch` and the forms of
  -- the switch runs that take an accepted check (Source/Ownership/Check.lean, ReuseRun.lean)
  `CertiLean.Source.Ownership.ResetSwitch.namesFresh,
  `CertiLean.Source.Ownership.resetSwitch_namesFresh,
  `CertiLean.Source.Ownership.ResetSwitch.namesFresh_spec,
  `CertiLean.Source.Ownership.ResetSwitch.namesFresh_slow,
  `CertiLean.Source.Ownership.ResetSwitch.released_name_ne,
  `CertiLean.Exec.resetSwitch_jump_of_check,
  `CertiLean.Exec.resetSwitch_exclusive_of_check,
  `CertiLean.Exec.resetSwitch_shared_of_check,
  -- the stuck count `RefCount.stuck`, the saturating increment and its encoding in the
  -- drop band (Runtime/Ownership.lean, Runtime/RefCount/Headroom.lean, Sticky.lean), and the room
  -- of the source count floors (`CountsFit`, Simulation/Concrete/Data/RefCount.lean)
  `CertiLean.Runtime.RefCount.decrementNonfinal_eq_self_of_count?_eq_none,
  `CertiLean.Runtime.RefCount.count?_of_increment,
  `CertiLean.Runtime.RefCount.increment_singleThreaded_of_lt,
  `CertiLean.Runtime.RefCount.increment_multiThreaded_of_lt,
  `CertiLean.Runtime.RefCount.increment_eq_stuck_of_not_incrementFits,
  `CertiLean.Runtime.RefCount.Encodes.incRefN,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsFit,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsFit.mono,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsFit.of_countsReady,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsFit.of_heap_eq,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsFit.write,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsFit.replaceObject,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsFit.increment,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsFit.decrementNonfinal,
  -- the closing theorem of the shaped route for an input of the line route
  -- (EndToEnd/Closing/Shaped.lean)
  -- stated facts no declaration uses: the certificates of the ExitSeven and KeepOpt
  -- examples and the literal boundary of ToneOf (as for PairWith, DropExport and MkPair32), the
  -- finite simulation of dead-code elimination, the join-summary agreement beside `wp_jp`, the
  -- ownership header certificate of `build` and the rendering of a many-argument call
  `CertiLean.EndToEnd.ExitSeven.translationUnit,
  `CertiLean.Runtime.DeadCodeTrace.ClosedCertificate.simulateFinite,
  `CertiLean.EmitC.OwnershipHeaderClight.certificate_of_build,
  `CertiLean.EmitC.ClosureApplication.manyCallWithHeaderPrototype_render_eq_emitted,
  -- the arms of the reset switch in the logical run, where every `isShared` answers
  -- `1`, against the counted arms, and the ownership facts that `Holds` gives at a count of `1`
  -- and at two token holders (Source/Ownership/ReuseArms.lean)
  `CertiLean.Runtime.RefCount.eq_of_isExclusive,
  `CertiLean.Runtime.State.CoversExcept.sole_owner,
  `CertiLean.Runtime.State.CoversExcept.isExclusive_eq_false,
  `CertiLean.Runtime.IsSharedLogical,
  `CertiLean.Source.Ownership.logicalModel,
  `CertiLean.Source.Ownership.resetSwitch_origin_tokens,
  `CertiLean.Source.Ownership.bindParams_of_resetSwitchOf?,
  `CertiLean.Source.Ownership.Invariant.ownedAddressCount_varTokens_le,
  `CertiLean.Source.Ownership.Invariant.ownedAddressCount_varTokens_add_le,
  `CertiLean.Source.Ownership.Invariant.Holds.sole_owner,
  `CertiLean.Source.Ownership.Invariant.Holds.isExclusive_eq_false,
  `CertiLean.Source.Ownership.Invariant.RelOutside,
  `CertiLean.Source.Ownership.Invariant.RelRenamed.not_of_read_scalar_ne,
  `CertiLean.Exec.maskedFields_logical,
  `CertiLean.Exec.resetSwitch_logical,
  `CertiLean.Exec.resetSwitch_lockstep,
  `CertiLean.Exec.resetSwitch_mixed,
  `CertiLean.Exec.resetSwitch_lockstep_of_check,
  `CertiLean.Exec.resetSwitch_mixed_of_check,
  -- the 113 integer and `Bool` rows of the header table (`Source.rowTable`): their
  -- the optimized byte `if`, the `oproj` step and the return leaf, once for every
  -- result relation
  -- closed constants: the guard that `Source.Model.prims` has no step for a
  -- closed-term name, the table of ground statics, `Placed` with its transport along a framed
  -- call and its monotonicity, and the identity allocation that places a table of valid targets
  -- (Simulation/Concrete/Body/Ground.lean)
  `CertiLean.Source.Model.closedTermName,
  `CertiLean.Source.Model.primNames_not_closedTermName,
  `CertiLean.Source.Model.prims_call_not_closedTermName,
  `CertiLean.CompCert.V318.Concrete.Runtime.GroundStatics,
  `CertiLean.CompCert.V318.Concrete.Runtime.GroundStatics.PointerBlock,
  `CertiLean.CompCert.V318.Concrete.Runtime.GroundStatics.Placed,
  `CertiLean.CompCert.V318.Concrete.Runtime.GroundStatics.Placed.mono,
  `CertiLean.CompCert.V318.Concrete.Runtime.BlockAllocation.identity,
  `CertiLean.CompCert.V318.Concrete.Runtime.BlockAllocation.identity_toBlock,
  `CertiLean.CompCert.V318.Concrete.Runtime.GroundStatics.placed_identityAllocation,
  -- the optimized byte `if` and the `oproj` step, once for every result relation
  -- one name for the counts without room, `CountsReady 0`, and the increment step
  -- without room at headroom 0 (Simulation/Concrete/Heap/Tracked.lean, Heap/Counted.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsReady.of_zero,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsReady.increment_zero,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.framedIncRecursive_zero,
  -- the optimized `if` on a byte, once for every result relation
  `CertiLean.CompCert.V318.Concrete.Runtime.OptimizedIfAlternatives.of_route,
  `CertiLean.CompCert.V318.Concrete.Runtime.OptimizedIfAlternatives.lowering,
  `CertiLean.CompCert.V318.Concrete.Runtime.OptimizedIfAlternatives.basicBlockSimulation,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.scalarIfSimulation,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.projectionLetSimulation,
  `CertiLean.CompCert.V318.Concrete.Runtime.AllocationEntryRelation.returnLeafResourcesOf,
  `CertiLean.CompCert.V318.Concrete.Laws.boxedArgumentMemoryLaws,
  -- the reuse switch in the body of a `resetjp`: the stores into the reused cell in
  -- the counted run against the allocation in the logical run, from `RelOutside` to
  -- `RelRenamedOutside` with the renaming of the allocation onto the cell (
  -- Source/Ownership/ReuseBody.lean)
  `CertiLean.Runtime.reuseRename,
  `CertiLean.Runtime.reuseRename_of_lt,
  `CertiLean.Runtime.reuseRename_self,
  `CertiLean.Runtime.reuseRename_add_one,
  `CertiLean.Runtime.Value.Below,
  `CertiLean.Runtime.Value.rename_eq_self,
  `CertiLean.Runtime.Value.rename_reuseRename_of_below,
  `CertiLean.Runtime.Value.map_rename_eq_self,
  `CertiLean.Runtime.Payload.rename_eq_self,
  `CertiLean.Runtime.HeapObject.rename_eq_self,
  `CertiLean.Runtime.CellStores.frame,
  `CertiLean.Source.Ownership.Invariant.RelRenamedOutside,
  `CertiLean.Source.Ownership.Invariant.RelRenamedOutside.write,
  `CertiLean.Source.Ownership.Invariant.Allocation,
  `CertiLean.Source.Ownership.Invariant.Allocation.mono,
  `CertiLean.Source.Ownership.Invariant.Allocation.allocate,
  `CertiLean.Source.Ownership.Invariant.Allocation.write,
  `CertiLean.Source.Ownership.Invariant.Allocation.replaceObject,
  `CertiLean.Source.Ownership.Invariant.BelowNext,
  `CertiLean.Source.Ownership.Invariant.RelOutside.reuse_allocate,
  `CertiLean.Runtime.HeapObject.withUSizeField_header,
  `CertiLean.Runtime.HeapObject.withUSizeField_synchronousChildren?,
  `CertiLean.Runtime.HeapObject.withScalarBytes_header,
  `CertiLean.Runtime.HeapObject.withScalarBytes_synchronousChildren?,
  `CertiLean.Runtime.CellStores.lookup,
  `CertiLean.Runtime.ObjectSet.locals,
  `CertiLean.Runtime.SetTag.locals,
  `CertiLean.Source.Ownership.storedFields_succ_eq_some,
  `CertiLean.Source.Ownership.storedScalars_succ_eq_some,
  `CertiLean.Source.Ownership.reuseSwitchOf?_eq_some,
  `CertiLean.Exec.storedFields_cellStores,
  `CertiLean.Exec.storedScalars_allocation,
  `CertiLean.EvalArg.erased_or_fvar,
  `CertiLean.bindParams_eq_some_singleton,
  `CertiLean.Exec.reuseSwitch_fast,
  `CertiLean.Exec.reuseSwitch_slow,
  `CertiLean.Source.Ownership.Invariant.BelowNext.evalArgs,
  `CertiLean.Exec.reuseSwitch_reuse_allocate,
  -- the covering of the reset token from `Holds` at any count, the reset switch in
  -- lockstep from `Holds`, and scalar stores into a cell in both runs keeping `Tracks`
  -- (Source/Ownership/ReuseArms.lean, Source/Ownership/ReuseBody.lean)
  `CertiLean.Source.Ownership.Invariant.Holds.coversExcept_token,
  `CertiLean.Exec.resetSwitch_lockstep_of_holds,
  `CertiLean.Runtime.HeapObject.withUSizeField_withReferences,
  `CertiLean.Runtime.HeapObject.withScalarBytes_withReferences,
  `CertiLean.Source.Ownership.Invariant.tokensOf_of_locals,
  `CertiLean.Source.Ownership.Invariant.Holds.replaceObject,
  `CertiLean.Source.Ownership.Invariant.Values.replaceObject_of_slots,
  `CertiLean.Source.Ownership.Invariant.Values.slot_lt_next,
  `CertiLean.Source.Ownership.Invariant.SameCellStore,
  `CertiLean.Source.Ownership.Invariant.SameCellStore.usizeSet,
  `CertiLean.Source.Ownership.Invariant.SameCellStore.scalarSet,
  `CertiLean.Source.Ownership.Invariant.Tracks.sameCellStore,
  `CertiLean.Source.Ownership.Invariant.Tracks.usizeSet,
  `CertiLean.Source.Ownership.Invariant.Tracks.scalarSet,
  -- `Values.cases` without the premise `AltValue` where the checker state determines
  -- the scrutinee (Source/Ownership/CasesKnown.lean)
  `CertiLean.Source.Ownership.Invariant.Values.cases_default,
  `CertiLean.Source.Ownership.Invariant.Values.cases_of_scalar,
  `CertiLean.Source.Ownership.Invariant.Values.cases_of_ctor,
  `CertiLean.Source.Ownership.Invariant.CtorAt.caseTag?_eq,
  -- `State.CellsOwnedBy` at every count from a balanced state and from `Holds` with
  -- the surplus references (Source/Ownership/ReuseArms.lean)
  `CertiLean.Runtime.State.OwnershipBalanced.cellsOwnedBy,
  `CertiLean.Runtime.State.Covers.cellsOwnedBy_surplus,
  `CertiLean.Runtime.State.CellsOwnedBy.of_cons_heap,
  `CertiLean.Source.Ownership.Invariant.Holds.cellsOwnedBy_surplus,
  `CertiLean.Source.Ownership.Invariant.Holds.of_cells_nil,
  -- the slow arm of the reset switch in the checker keeps `Holds`
  -- (Source/Ownership/ReuseArms.lean)
  `CertiLean.Source.Ownership.Invariant.get?_set_of_ne,
  `CertiLean.Source.Ownership.Invariant.maskedSlow,
  `CertiLean.Source.Ownership.Invariant.maskedSlow_cons_of_get?,
  `CertiLean.Source.Ownership.Invariant.maskedSlow_cons_of_get?_eq_none,
  `CertiLean.Source.Ownership.Invariant.keys_maskedSlow,
  `CertiLean.Source.Ownership.Invariant.get?_maskedSlow,
  `CertiLean.Source.Ownership.Invariant.Holds.maskedSlow,
  `CertiLean.Source.Ownership.Invariant.Holds.resetSlow,
  `CertiLean.Source.Ownership.Invariant.mapM_eq_some_map,
  `CertiLean.Source.Ownership.Invariant.nodup_map_of_nodup_map,
  `CertiLean.Source.Ownership.Invariant.nodup_of_distinct,
  `CertiLean.Source.Ownership.Invariant.resetSwitch_slow,
  `CertiLean.Source.Ownership.Invariant.name_ne_of_get?_eq_none,
  `CertiLean.Source.Ownership.Invariant.Holds.resetSlow_of_check,
  `CertiLean.Source.Ownership.Invariant.jump_fixed_noTokens,
  `CertiLean.Source.Ownership.Invariant.Holds.jump_fixed,
  `CertiLean.Source.Ownership.Invariant.Holds.resetSlow_site_of_check,
  `CertiLean.Source.Ownership.Invariant.Values.slots_ne_of_next_le,
  `CertiLean.Source.Ownership.Invariant.tokensOf_forgetSlots,
  `CertiLean.Source.Ownership.Invariant.Holds.forgetSlots,
  `CertiLean.Source.Ownership.Invariant.Tracks.sameCellStore_forgetSlots,
  `CertiLean.Source.Ownership.Invariant.Tracks.usizeSet_forgetSlots,
  -- the 113 integer and `Bool` rows of the header table (`Source.rowTable`): their
  -- step in the source model (`Source.Model.Prim.row`), their result types, their runs on Clight
  -- from the table bodies (`Header.rowBodies`) and the callee route linked with them
  -- (Source/Header.lean, Source/Model.lean, Call/Rows.lean, Call/Header.lean, Call/Let.lean,
  -- Closing/Callee.lean)
  `CertiLean.Source.boolOf?_map,
  `CertiLean.Source.rowOf?_mem,
  `CertiLean.Source.Model.rowCall?_mem,
  `CertiLean.Source.Model.rowCall?_eq_some,
  `CertiLean.Source.Model.Prim.of_rowCall?,
  `CertiLean.CompCert.V318.Concrete.Runtime.CallResultType.externType?_of_rowOf?,
  `CertiLean.CompCert.V318.Concrete.Runtime.CallResultType.checkExtern_eq_false_of_rowOf?,
  `CertiLean.CompCert.V318.Concrete.Runtime.Header.value_of_word?,
  `CertiLean.CompCert.V318.Concrete.Runtime.Header.argumentValues_of_words?,
  `CertiLean.CompCert.V318.Concrete.Runtime.Header.scalarValue_related,
  `CertiLean.CompCert.V318.Concrete.Runtime.Header.computes_of_rowCall?,
  `CertiLean.CompCert.V318.Concrete.Runtime.Header.clightCallRun_of_rowCall?,
  `CertiLean.CompCert.V318.Concrete.Runtime.Header.Prim.rowCall?,
  `CertiLean.CompCert.V318.Concrete.Runtime.Header.callsRefine_rows,
  `CertiLean.CompCert.V318.Concrete.Runtime.Header.rowBodies_rows,
  `CertiLean.CompCert.V318.Concrete.Runtime.Header.rowBodyOf?_row,
  `CertiLean.CompCert.V318.Concrete.Runtime.Header.rowOf?_of_rowBodyOf?,
  `CertiLean.EndToEnd.Closing.Input.CalleeReady.callRefines_linked,
  -- the counted knot at a set of headrooms (`CountedCallsOn`, `CountedBodiesOn`),
  -- with the knot at every headroom as its corollary (Heap/CountedCalls.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedBodyOn.of_countedReturnRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedBodiesOn.countedCallReturns,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedBodiesOn.countedCalls,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedSignatureLetRecursiveOn,
  -- counted steps of the certified body constructors (Heap/CountedSteps.lean),
  -- and the counts across an assignment at every offset and bitfield (Heap/Run.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsReady.assign,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedBoxedScalarLetRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedErasedLetRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedNaturalLetRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedUnreachableRecursive,
  -- the counted simulation of every certified body by induction on
  -- `CalleeBodyReady`, with the remaining counted steps (Heap/CountedSteps.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedScalarIfRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarSetChain.countedRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedReferenceConstructorLetStripRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedCallsRefine.of_none,
  `CertiLean.CompCert.V318.Concrete.Runtime.CalleeBodyReady.countedReturnRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.ReadySignaturesAt.countedCallsRefine_of_countedCallsOn,
  `CertiLean.CompCert.V318.Concrete.Runtime.ReadySignaturesAt.countedBodiesOn,
  `CertiLean.CompCert.V318.Concrete.Runtime.ReadySignaturesAt.countedCallsRefine,
  `CertiLean.CompCert.V318.Concrete.Runtime.DeclaredNonvoid.of_outside,
  `CertiLean.CompCert.V318.Concrete.Runtime.DeclaredNonvoid.of_nonvoid,
  `CertiLean.CompCert.V318.Concrete.Runtime.EntriesRun.of_declaredNonvoid,
  `CertiLean.CompCert.V318.Concrete.Runtime.primitiveSignatures_of_outside,
  `CertiLean.CompCert.V318.Concrete.Runtime.ReadySignaturesAt.countedCallsRefineEntries_of_countedCallsOn_of_outside,
  `CertiLean.CompCert.V318.Concrete.Runtime.ReadySignaturesAt.countedBodiesOn_of_outside,
  `CertiLean.CompCert.V318.Concrete.Runtime.ReadySignaturesAt.countedCallsRefine_of_outside,
  `CertiLean.CompCert.V318.Concrete.Runtime.ReadySignaturesAt.countedCallsRefineEntries_of_outside,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedReadModule.refineEntriesAbove_of_outside,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedReadModule.countedEntryCalls_of_outside,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedReadModule.countedCalls_of_outside,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedReadModule.countedCallsRefineAbove_of_outside,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedReadModule.callReturnAbove_of_outside,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureSignaturesAt.callsRefine_of_outside,
  -- the counted certified bodies `CalleeBodyReadyAt true`, with non-persistent
  -- increments (`inc`), the embedding of `CalleeBodyReady` and their counted simulation
  -- (Body/Ready.lean, Heap/CountedSteps.lean), and the increment at headroom 0 at every result
  -- relation (Heap/Run.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.CalleeBodyReadyWith.emitJoinPoints_eq,
  `CertiLean.CompCert.V318.Concrete.Runtime.CalleeBodyReady.counted,
  `CertiLean.CompCert.V318.Concrete.Runtime.CalleeBodyReadyWith.countedReturnRecursive,
  -- the counted certified bodies `CalleeBodyReadyAt true`, with non-persistent
  -- increments (`inc`), the embedding of `CalleeBodyReady` and their counted simulation
  -- (Body/Ready.lean, Heap/CountedSteps.lean), and the increment at headroom 0 at every result
  -- relation (Heap/Run.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.CalleeBodyReadyWith.countedReturnRecursiveAt,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedIncRecursive_zero,
  -- the counted check of the body validator (`BodyModule.checkAt` at
  -- `counted = true`, whose `rc` nodes take a nonpersistent `inc`) and its soundness
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyModule.checkAt,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyModule.checkAt_sound,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyModule.checkArmsAt_sound,
  -- the unsigned widths `UIntWidth` (`Runtime/Header/Inline/Width.lean`): the laws of
  -- `toNat` and `ofNat`, and the lemmas of the widths promoted to `int` and of every width, proved
  -- once over the width (the `header_simp` lemmas of `Tactic/Header/Word.lean` are instances)
  `CertiLean.Runtime.Header.Inline.UIntWidth.toNat_lt,
  `CertiLean.Runtime.Header.Inline.UIntWidth.toNat_ofNat,
  `CertiLean.Runtime.Header.Inline.UIntWidth.toNat_inj,
  `CertiLean.Runtime.Header.Inline.UIntWidth.two_pow_bits_le,
  `CertiLean.Runtime.Header.Inline.UIntWidth.two_pow_bits_dvd,
  `CertiLean.Runtime.Header.Inline.UIntWidth.toNat_toUInt32,
  `CertiLean.Runtime.Header.Inline.UIntWidth.toNat_ofNat_two_pow,
  `CertiLean.Runtime.Header.Inline.UIntWidth.mod_two_pow_32_mod,
  `CertiLean.Runtime.Header.Inline.UIntWidth.toNat_mod_two_pow_32,
  `CertiLean.Runtime.Header.Inline.UIntWidth.two_pow_32_sub_add_mod,
  `CertiLean.Runtime.Header.Inline.UIntWidth.msb_setWidth,
  `CertiLean.Runtime.Header.Inline.UIntWidth.setWidth_inj,
  `CertiLean.Runtime.Header.Inline.UIntWidth.setWidth_eq_zero_iff,
  `CertiLean.Runtime.Header.Inline.UIntWidth.add_toUInt32,
  `CertiLean.Runtime.Header.Inline.UIntWidth.sub_toUInt32,
  `CertiLean.Runtime.Header.Inline.UIntWidth.mul_toUInt32,
  `CertiLean.Runtime.Header.Inline.UIntWidth.land_toUInt32,
  `CertiLean.Runtime.Header.Inline.UIntWidth.lor_toUInt32,
  `CertiLean.Runtime.Header.Inline.UIntWidth.xor_toUInt32,
  `CertiLean.Runtime.Header.Inline.UIntWidth.signedLess_toUInt32,
  `CertiLean.Runtime.Header.Inline.UIntWidth.signedLessEqual_toUInt32,
  `CertiLean.Runtime.Header.Inline.UIntWidth.setWidth_ne_minSigned,
  `CertiLean.Runtime.Header.Inline.UIntWidth.setWidth_ne_zero,
  `CertiLean.Runtime.Header.Inline.UIntWidth.signedDiv?_setWidth,
  `CertiLean.Runtime.Header.Inline.UIntWidth.signedRem?_setWidth,
  `CertiLean.Runtime.Header.Inline.UIntWidth.signedRem?_bits,
  `CertiLean.Runtime.Header.Inline.UIntWidth.div_toUInt32_mod,
  `CertiLean.Runtime.Header.Inline.UIntWidth.mod_toUInt32_mod,
  `CertiLean.Runtime.Header.Inline.UIntWidth.complement_toUInt32,
  `CertiLean.Runtime.Header.Inline.UIntWidth.neg_toUInt32,
  `CertiLean.Runtime.Header.Inline.UIntWidth.toNat_mod_lt,
  `CertiLean.Runtime.Header.Inline.UIntWidth.shiftLeft_toUInt32,
  `CertiLean.Runtime.Header.Inline.UIntWidth.signedShiftRight_toUInt32,
  `CertiLean.Runtime.Header.Inline.UIntWidth.toNat_mod_bits_lt,
  `CertiLean.Runtime.Header.Inline.UIntWidth.toBitVec_eq_zero_iff,
  `CertiLean.Runtime.Header.Inline.UIntWidth.ult_toBitVec,
  `CertiLean.Runtime.Header.Inline.UIntWidth.ule_toBitVec,
  -- and the `rfl` `header_simp` lemmas of `Tactic/Header/Word.lean` that state `T.div` and `T.mod`
  -- as `/` and `%`: `simp` rewrites with them by `dsimp`, so no compiled term records them, and the
  -- `div`, `mod` and shift rows of `Tactic/Header/Unsigned.lean` do not build without them
  `CertiLean.Tactic.Header.UInt8.div_eq,
  `CertiLean.Tactic.Header.UInt8.mod_eq,
  `CertiLean.Tactic.Header.UInt16.div_eq,
  `CertiLean.Tactic.Header.UInt16.mod_eq,
  `CertiLean.Tactic.Header.UInt32.div_eq,
  `CertiLean.Tactic.Header.UInt32.mod_eq,
  `CertiLean.Tactic.Header.UInt64.div_eq,
  `CertiLean.Tactic.Header.UInt64.mod_eq,
  -- declarations used where no compiled term records it, or results with a reason
  -- of their own
  -- coercions, unfolded at elaboration: `locals identifier` (Semantics/Model.lean and its users),
  -- `blocks address` and `embedding address` (Runtime/Concrete/Value.lean)
  `CertiLean.CompCert.V318.ClightSemantics.instCoeFunLocalEnvironmentDataForallIdentOptionProdCType,
  `CertiLean.CompCert.V318.Concrete.Runtime.instCoeFunBlockMapForallSourceAddressBlock,
  `CertiLean.CompCert.V318.Concrete.Runtime.instCoeFunBlockEmbeddingForallSourceAddressBlock,
  -- applied as a function in `exists_assign` (Simulation/Locals/Store.lean) and in
  -- `GeneratedBoxedArgumentDestinationLocals.existsStoreResources` (Simulation/Entry/Args.lean)
  `CertiLean.CompCert.V318.ClightSemantics.instCoeFunByValueLocalStoreAvailableForallForallForallForallForallByValueTypeForallEqOptionProdBlockCTypeLookupSomeMkExistsMemoryAssignZeroOffsetFullBitfield,
  -- `ToExpr` instances synthesized when a term is quoted: `certify --compcert` at run time
  -- (pinned by tests/CertiLeanTest/EndToEnd/RunTimeInstances.lean), `kernel_eval lp64Header`
  -- (EndToEnd/Config.lean) and `kernel_eval evaluation` (the examples' Certificate modules)
  `CertiLean.Tactic.Quote.instToExprHeaderBoundary,
  `CertiLean.EndToEnd.instToExprEvaluation,
  -- the `cpass` installer that Lean's pass manager runs under `certiLean.source.dropRC`
  `CertiLean.Source.DropRC.dropRC,
  -- inputs of `lake exe certify`
  `CertiLean.EndToEnd.Examples.addOne,
  -- emitted by `certilean` with every certificate (`certificateSuffixes`,
  -- Tactic/Certify/Verdict.lean); the object route states `refines` without it
  `CertiLean.EndToEnd.IsSome.isSome'.certified.params,
  `CertiLean.EndToEnd.GetOr0.getOr0.certified.params,
  -- the frontend helpers of the Rocq encoding fixture
  `CertiLean.CompCert.V318.FrontendHelpers.definitions,
  `CertiLean.CompCert.V318.FrontendHelpers.identifiers,
  -- the imported initializers of a recording, which the declarations of CertiLean read
  -- (CertiLean/CertiLean/Declarations.lean)
  `CertiLean.EndToEnd.Recording.importedInitializers?,
  -- the `RefCount` view agrees with the Lean FRO's `m_rc` model (`RcModel.run_spec`) over every
  -- sequence of increments and drops, the stuck band included
  `CertiLean.Runtime.RefCount.Encodes.run,
  -- decided by `decide` in the `example`s of tests/CertiLeanTest/CompCert.lean, which leave
  -- no declaration
  `CertiLean.CompCert.V318.Concrete.Memory.instDecidableEqPermission,
  `CertiLean.CompCert.V318.Concrete.instDecidableEqBitfield,
  -- an instance that `decide` reads, which leaves no declaration
  `CertiLean.EmitC.IntArithClight.instDecidableEqKind,
  -- a `dsimp` step of `ctorComposite_layout`'s `simp` (Runtime/Concrete/Layout.lean), which records
  -- no reference
  `CertiLean.CompCert.V318.Concrete.CompositeEnvironment.empty_apply,
  -- `objectPointerIndex` (Simulation/Concrete/Data/Proj.lean) rewrites with it
  `CertiLean.CompCert.V318.Concrete.sizeOf_pointer,
  -- `dsimp` steps that record no reference: the `simpa`s of
  -- `EntryAdapter.Certificate.lp64_headerCheckedProgram`, `Certificate.ofEntryAdapter` and
  -- `Certificate.lp64_adaptedExecutionResources` (Simulation/Concrete/Main/Program.lean) and of
  -- `assignmentAtDestination` (Simulation/Concrete/Jump/Erased.lean)
  `CertiLean.EmitC.Program.Certificate.lp64_headerCheckedProgram_input,
  `CertiLean.EmitC.EntryAdapter.Certificate.lp64_headerCheckedProgram_input,
  `CertiLean.CompCert.V318.Concrete.Runtime.AllocationJumpDestination.rebaseLoweringState_binding,
  -- the complete-program form of the located-entry scalar-boxing edge: its exact statement is not
  -- a short corollary of `boxLetRecursive` (Simulation/Concrete/Data/Box.lean), so it stays
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarBoxingProgramEnvironment.scalarBoxingEdge,
  -- the call of a generated function of a module runs its body in every runtime and
  -- at every continuation (`ReadyCallee.execution_closed`, entered by
  -- `GeneratedCallee.locatedRootAt`), and the call of `top` in every runtime with the
  -- scalar-boxing and constructor layers as its corollaries
  -- (Closing/Module.lean, Call/Callee.lean, CallChain/Mid.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.ReadyCallee.execution_closed,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedCallee.locatedRootAt,
  `CertiLean.EndToEnd.CallChain.chainJoinsScoped,
  `CertiLean.EndToEnd.CallChain.topValue_eq,
  `CertiLean.EndToEnd.CallChain.topParams_eq,
  `CertiLean.EndToEnd.CallChain.topDeclaration_name,
  `CertiLean.EndToEnd.CallChain.topInputReady,
  `CertiLean.EndToEnd.CallChain.lookup_mid,
  `CertiLean.EndToEnd.CallChain.topReady,
  `CertiLean.EndToEnd.CallChain.topLookup,
  `CertiLean.EndToEnd.CallChain.topExecution_closed,
  `CertiLean.EndToEnd.CallChain.topDenote,
  `CertiLean.EndToEnd.CallChain.exists_topClosedSourceRun,
  `CertiLean.EndToEnd.CallChain.topReturns_some,
  -- a shaped body (object `cases` on a parameter) whose arms call the functions of a
  -- module of ready callees refines under the closed calls of the module, and its closing theorem
  -- from `BodyModule.validateShaped` over the program of the inline-closure header
  -- (Closing/ShapedModule.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.ShapedBodyReady.shapedModuleCallRefines,
  `CertiLean.EndToEnd.Closing.Input.shapedModuleCallRefines_of_validateShaped,
  -- `certilean_certificate` (Tactic/Certify/Certificate.lean), the generator of the
  -- per-example certificate lemmas: its lemma for an `okValue … |>.get` definition, and the
  -- `render_eq` it states on its own in the four examples whose `checks` held it as a field
  `CertiLean.EndToEnd.eq_ok_some_get,
  `CertiLean.EndToEnd.WrapOf.render_eq,
  `CertiLean.EndToEnd.CallChain.render_eq,
  `CertiLean.EndToEnd.FlipLoop.render_eq,
  `CertiLean.EndToEnd.ShiftLoop.render_eq,
  -- the located entry across a generated setter call, for every setter update
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.afterSetter,
  -- the `box` let step for every result relation
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.boxLetSimulation,
  -- The scalar `unbox` let step for every result relation
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.unboxLetSimulation,
  -- every component of a lowered function
  `CertiLean.EmitC.SemanticBridge.lowerFunction_eq,
  -- the small natural literal let step for every result relation
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.naturalLetSimulation,
  -- the arguments of every unsigned width are canonical for its `uintN_t`
  `CertiLean.Runtime.Header.Inline.UIntWidth.castedValue,
  -- the link of the `Nat` comparisons at every runtime that includes the contracts
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatComparison.inline_of_prim,
  -- the concrete ghost reading of MPZ objects ties every source heap
  `CertiLean.CompCert.V318.Concrete.Runtime.MpzGhost.ofHeap_ties,
  -- every runtime extended by the contract layer includes it
  `CertiLean.CompCert.V318.Concrete.Runtime.ContractLayer.includes_extend,
  -- the counted route of certify through `checkAt true`: the validator at `counted`,
  -- the counted run of a `CalleeBodyReadyAt` callee at headroom 0, its entry form, the counted
  -- call premise for unmapped calls, and `CountedBodyReady` without shapes at floor 0 as
  -- `CalleeBodyReadyAt … true`
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyModule.validateAt_sound,
  `CertiLean.CompCert.V318.Concrete.Runtime.CalleeBodyReadyAt.countedClightCallRun_zero,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClightCallRunBetween.readyCallRun,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedCallsRefine.of_eq_none,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedBodyReady.calleeBodyReadyAt,
  -- header-row calls as counted runs that keep the counts of the caller, and the
  -- counted closing theorems over the header links of the callee route
  `CertiLean.CompCert.V318.Concrete.Runtime.Header.countedCallsRefine_links,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.entryCountedRefines_linked,
  `CertiLean.EndToEnd.Closing.Input.LineCalleeReady.entryCountedRefines_linked,
  -- the execution of a `box` let from its located entry, the scalar literal let
  -- step for every result relation, Clight tail and root, and the `lean_box(index)` let step for
  -- every result relation and Clight tail
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.boxLetExecution,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.scalarLiteralLetSimulation,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.boxedScalarLetSimulation,
  -- the closing theorem `certilean` generates for the copy of
  -- `ObjectCasesModule.someByteIfEmpty`, at its generated parameters and shape context, on the
  -- empty list and on a `List.cons` object of the heap: the entry premises and the runs of the C
  -- function (tests/CertiLeanTest/Certify/ObjectCasesModuleRun.lean)
  `CertiLeanTest.Certify.ObjectCasesModuleRun.params_eq,
  `CertiLeanTest.Certify.ObjectCasesModuleRun.shapes_eq,
  `CertiLeanTest.Certify.ObjectCasesModuleRun.functionParameterTypes,
  `CertiLeanTest.Certify.ObjectCasesModuleRun.nilDenote,
  `CertiLeanTest.Certify.ObjectCasesModuleRun.consDenote,
  `CertiLeanTest.Certify.ObjectCasesModuleRun.calleeJoinsScoped,
  `CertiLeanTest.Certify.ObjectCasesModuleRun.exec_of_denote,
  `CertiLeanTest.Certify.ObjectCasesModuleRun.nilEntry,
  `CertiLeanTest.Certify.ObjectCasesModuleRun.consEntry_of_shapes,
  `CertiLeanTest.Certify.ObjectCasesModuleRun.consEntry,
  `CertiLeanTest.Certify.ObjectCasesModuleRun.nilCallRun,
  `CertiLeanTest.Certify.ObjectCasesModuleRun.consCallRun,
  `CertiLeanTest.Certify.ObjectCasesModuleRun.nilReturns_some,
  `CertiLeanTest.Certify.ObjectCasesModuleRun.consReturns_none,
  -- cross-module linking (CertiLean/EndToEnd/Closing/Link.lean): the
  -- certificate of a callee module is the contract of the calls the caller types, over the
  -- typed import of the callee's declarations, with its premises
  `CertiLean.CompCert.V318.Concrete.Runtime.ParametersTyped.of_types_eq,
  `CertiLean.EndToEnd.callsRefine_importModule,
  `CertiLean.EndToEnd.SignaturesAgree.importModule_call,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.moduleCertified,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.callsRefine_importModule,
  -- the link of two Clight programs and its global environment
  -- (CertiLean/CompCert/V318/Concrete/Link.lean)
  `CertiLean.CompCert.V318.Concrete.Global.Environment.Resolves.empty,
  `CertiLean.CompCert.V318.Concrete.Global.Environment.Resolves.add,
  `CertiLean.CompCert.V318.Concrete.Global.Environment.Resolves.foldl,
  `CertiLean.CompCert.V318.Concrete.Global.DefinitionsBelowFrontier.foldl,
  -- the premises of the linking contract and the lookups in the merge of the C files
  -- for the two test modules LinkCallee and LinkCaller (tests/CertiLeanTest/Certify/LinkCaller.lean)
  `CertiLeanTest.Certify.LinkCaller.namesDisjoint,
  `CertiLeanTest.Certify.LinkCaller.signaturesAgree,
  `CertiLeanTest.Certify.LinkCaller.importModule_call,
  `CertiLeanTest.Certify.LinkCaller.callsRefine,
  `CertiLeanTest.Certify.LinkCaller.callerValid,
  `CertiLeanTest.Certify.LinkCaller.callerChecks,
  `CertiLeanTest.Certify.LinkCaller.identifier_eq,
  `CertiLeanTest.Certify.LinkCaller.tagDeclaration_lookup,
  `CertiLeanTest.Certify.LinkCaller.tagDeclaration_mem,
  `CertiLeanTest.Certify.LinkCaller.declaresFunction,
  `CertiLeanTest.Certify.LinkCaller.calleeLookup,
  -- the setup of a branch on the tag of an object discriminant: the call of
  -- lean_obj_tag runs and the lowered tag evaluates to the source case tag
  `CertiLean.CompCert.V318.Concrete.Runtime.exists_framedObjectTagSetup,
  -- An object cases emitted as a switch on lean_obj_tag
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.framedObjectTagSwitchJoinsRecursive,
  -- the source model of the generated claims runs `dec` and `del` by the concrete
  -- reference effects; code without them has the same runs at the empty relations
  `CertiLean.Runtime.ReferenceDecrement.nonfinal,
  `CertiLean.Source.exec_withReferenceEffects,
  `CertiLean.Source.exec_withReferenceEffects_iff,
  `CertiLean.Source.Model.prims_decrementRefinement,
  `CertiLean.Source.Model.exec_dec_persistent,
  `CertiLean.Source.Model.exec_dec_nonfinal,
  `CertiLean.Source.Model.exec_model_iff_of_releaseFree,
  `CertiLean.CompCert.V318.Concrete.Runtime.prims_withPartialApply_decrementRefinement,
  `CertiLean.Source.Claim.releaseFree_of_scopedOk,
  `CertiLean.Source.Claim.exec_literalPrimitives_of_denote,
  -- rules for `lean_dec` and `lean_dec_ref` in the reference-count layer
  `CertiLean.CompCert.V318.Concrete.Runtime.DecRefRuntimeLayer.Release.functional,
  `CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.exists_taggedDec_transition,
  `CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.exists_heapDec_transition,
  -- contract theorems that only the elaboration of
  -- tests/CertiLeanTest/Header/Contract.lean uses (no compiled term refers to them)
  `CertiLean.CompCert.V318.Concrete.Runtime.ContractLayer.extend_eq_of_includes,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatComparison.rule_det,
  `CertiLean.CompCert.V318.Concrete.Runtime.ContractLayer.Includes.lift,
  -- contract theorems that only the elaboration of
  -- tests/CertiLeanTest/Header/Contract.lean uses (no compiled term refers to them)
  `CertiLean.EmitC.Direct.unboxOperationResultType_ne_void,
  `CertiLean.EmitC.Correspondence.SupportedType.boxOperationName_eq,
  `CertiLean.EmitC.Correspondence.SupportedType.unboxOperationName_eq,
  -- CompCert's partial link of two Clight programs (link_prog, link_program), the
  -- merge it returns and the global environment of the merge
  -- (CertiLean/CompCert/V318/Concrete/Link.lean)
  `List.eq_of_isEqv,
  `CertiLean.CompCert.V318.Clight.Fundef.isSome_link?_of_linkCheck,
  `CertiLean.CompCert.V318.Clight.GlobVar.isSome_link?_of_linkCheck,
  `CertiLean.CompCert.V318.Clight.GlobDef.isSome_link?_of_linkCheck,
  `CertiLean.CompCert.V318.Clight.GlobDef.link?_getD_of_keepCheck,
  `CertiLean.CompCert.V318.Clight.Member.eq_of_beq,
  `CertiLean.CompCert.V318.Clight.CompositeDefinition.eq_of_beq,
  `CertiLean.CompCert.V318.Clight.ProgramInput.linkable_of_linkableCheck,
  `CertiLean.CompCert.V318.Clight.ProgramInput.linkInPlace?_eq_some_of_linkableCheck,
  `CertiLean.CompCert.V318.Clight.ProgramInput.linkEntry_eq_of_keepCheck,
  -- the certificates of a module move into a program extension and into its in-place
  -- link (CertiLean/EndToEnd/Closing/Link.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.ConstructorRuntimeLayer.Call.of_composites_eq,
  `CertiLean.CompCert.V318.Concrete.Runtime.ConstructorRuntimeLayer.extend_eq_of_composites_eq,
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarSetRuntimeLayer.Call.of_composites_eq,
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarSetRuntimeLayer.extend_eq_of_composites_eq,
  `CertiLean.CompCert.V318.Concrete.Runtime.ArgumentsCasted.of_withInput,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClightCallRun.ofProgramExtension,
  `CertiLean.EndToEnd.dispatcher_eq_of_composites_eq,
  `CertiLean.EndToEnd.ModuleCertified.ofProgramExtension,
  `CertiLean.EndToEnd.ModuleCertified.ofLinkInPlace,
  -- the certificate of tagByte in the in-place link of the callee's program with the
  -- caller's declaration (tests/CertiLeanTest/Certify/LinkCaller.lean)
  `CertiLeanTest.Certify.LinkCaller.calleeFirst_linkable,
  `CertiLeanTest.Certify.LinkCaller.calleeEntries_unchanged,
  `CertiLeanTest.Certify.LinkCaller.calleeFirst_compositeTypes,
  `CertiLeanTest.Certify.LinkCaller.calleeFirstProgram,
  `CertiLeanTest.Certify.LinkCaller.calleeFirst_link,
  `CertiLeanTest.Certify.LinkCaller.calleeFirst_callsRefine,
  `CertiLean.CompCert.V318.Clight.GlobDef.link?_getD_of_isInternal,
  `CertiLean.CompCert.V318.Clight.GlobDef.link?_of_isExternalDeclaration,
  `CertiLean.CompCert.V318.Clight.GlobDef.DeclaresFunction.isExternalDeclaration,
  `CertiLean.CompCert.V318.Clight.linkEntry_fst,
  `CertiLean.CompCert.V318.Clight.linkEntry_of_link?_getD,
  `CertiLean.CompCert.V318.Clight.linkEntry_of_isExternalDeclaration,
  `CertiLean.CompCert.V318.Concrete.Global.resolves_merge,
  `CertiLean.CompCert.V318.Concrete.Global.ofProgram_merge,
  `CertiLean.CompCert.V318.Concrete.Global.ofProgram_merge_findSymbol,
  `CertiLean.CompCert.V318.Concrete.Global.ofProgram_merge_findDefinition,
  `CertiLean.CompCert.V318.Concrete.Global.ofProgram_merge_findFunction,
  `CertiLean.CompCert.V318.Concrete.Global.ofProgram_merge_member,
  `CertiLean.CompCert.V318.Concrete.Global.ofProgram_merge_resolved,
  -- the caller's and the callee's C files do not link (static _G_initialized); the
  -- caller's declaration alone links with the callee (tests/CertiLeanTest/Certify/LinkCaller.lean)
  `CertiLeanTest.Certify.LinkCaller.merge_resolves_tagIdentifier,
  `CertiLeanTest.Certify.LinkCaller.tagIdentifier_not_internal,
  `CertiLeanTest.Certify.LinkCaller.declarationProgram_linkable,
  -- the cons branch of someByteIfEmpty from every memory, through the heap image of
  -- one List.cons object (tests/CertiLeanTest/Certify/ObjectCasesModuleRun.lean)
  `CertiLeanTest.Certify.ObjectCasesModuleRun.consImage_wellFormed,
  `CertiLeanTest.Certify.ObjectCasesModuleRun.consMemory_related,
  `CertiLeanTest.Certify.ObjectCasesModuleRun.cons_header,
  `CertiLeanTest.Certify.ObjectCasesModuleRun.consMemory_holds,
  `CertiLeanTest.Certify.ObjectCasesModuleRun.consReturns_none_of_consMemory,
  -- the Nat comparisons of the contract registry as uint8 externs
  `CertiLean.CompCert.V318.Concrete.Runtime.CallResultType.externType?_of_contractNames,
  -- the Clight1 bodies of lean_nat_{eq,lt,le} and lean_nat_dec_{eq,lt,le} pinned to
  -- the CompCert 3.18 slice, and their steps (CertiLean/Runtime/Header/NatCompare.lean)
  `CertiLean.EmitC.NatCompareClight.clight1CompareFunction_body,
  `CertiLean.EmitC.NatCompareClight.clight1DecFunction_body,
  `CertiLean.EmitC.NatCompareClight.clight1_compare_scalar_steps,
  `CertiLean.EmitC.NatCompareClight.clight1_compare_heap_steps,
  `CertiLean.EmitC.NatCompareClight.clight1_dec_steps,
  -- the source-stage initialization certificate of the data header, sibling of the
  -- Inline and DataSetter certificates above; no proof uses it since BuildWitness extends SourceStageWitness
  `CertiLean.EmitC.GeneratedMain.DataRuntimeHeaderClight.initializationBoundaryCertificate_of_build,
  -- the nonpersistent `inc`, `dec` and checked `dec` steps at every root frame, fact
  -- and result relation (CertiLean/Simulation/Concrete/Heap/Counted.lean), and the unframed
  -- counted simulations as their case of no reserved block
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedIncRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedDecRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedCheckedDecRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.FactLocatedRecursive.countedLocatedRecursiveWith,
  `CertiLean.CompCert.V318.Concrete.Runtime.FactLocatedRecursive.of_countedLocatedRecursiveWith,
  -- the counted step of a nonpersistent `dec` over the dispatcher rules
  -- `Call.taggedDec` and `Call.heapDec` (CertiLean/Simulation/Concrete/Heap/DecrementCall.lean),
  -- the LP64 decrement header, the validator's rejection of a nonpersistent `dec`, and the source
  -- release of a count that is not final (CertiLean/Runtime/RefCount/KeptFields.lean), and the
  -- encoding of a final count (CertiLean/Runtime/RefCount/Encoding.lean)
  `CertiLean.EmitC.OwnershipDecrement.singleCall_lowering,
  `CertiLean.EmitC.OwnershipDecrementExecution.selectedExternal_eq,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedDecCallRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyModule.checkAt_rc_dec_nonpersistent,
  `CertiLean.Runtime.SynchronousRelease.eq_of_decrementNonfinal_self,
  `CertiLean.Runtime.SynchronousRelease.decrementNonfinal_of_not_final,
  `CertiLean.Runtime.RefCount.Final.encodes_eq,
  -- the Nat comparisons on the concrete model under the contract: the concrete
  -- instances of the step hypotheses, the call run and the call route
  -- (CertiLean/Runtime/Contract/NatCompare.lean, Contract/Call.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatComparison.binary_long,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatComparison.natOf_shape,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatComparison.slice_slicesProgram,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatComparison.arguments_of_entry,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatComparison.environment_of_entry,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatComparison.scalarBranch_of_tagged,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatComparison.heapBranch_of_not_tagged,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatComparison.compare_callReturn,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatComparison.dec_callReturn,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatComparison.source_of_ofSource?,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatComparison.prim_arguments,
  -- the heap step that grows the MPZ objects, and call runs under every invariant that the calls
  -- keep (Contract/Call.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.MpzGrown.allocate,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClightCallRun.when,
  `CertiLean.CompCert.V318.Concrete.Runtime.CallsRefine.when,
  -- CompCert's definition map prog_defmap (last definition wins), linkability over it,
  -- the definition map of the merge, and the in-place link, which is not CompCert's link (
  -- CertiLean/CompCert/V318/Concrete/Link.lean)
  `CertiLean.CompCert.V318.Clight.definitionMap_nil,
  `CertiLean.CompCert.V318.Clight.foldl_setDefinition,
  `CertiLean.CompCert.V318.Clight.definitionMap_cons,
  `CertiLean.CompCert.V318.Clight.definitionMap_append,
  `CertiLean.CompCert.V318.Clight.definitionMap_eq_none_iff,
  `CertiLean.CompCert.V318.Clight.definitionMap_eq_lookup,
  `CertiLean.CompCert.V318.Clight.definitionMap_map,
  `CertiLean.CompCert.V318.Clight.definitionMap_filter,
  `CertiLean.CompCert.V318.Clight.ProgramInput.definitionMap_merge,
  `CertiLean.CompCert.V318.Clight.ProgramInput.linkInPlace?_eq_some_iff,
  `CertiLean.CompCert.V318.Clight.ProgramInput.not_linkable_of_private,
  `CertiLean.CompCert.V318.Concrete.Global.ofProgram_linkInPlace_findSymbol,
  `CertiLean.CompCert.V318.Concrete.Global.ofProgram_linkInPlace_findFunction,
  `CertiLean.CompCert.V318.Concrete.Global.ofProgram_linkInPlace_member,
  `CertiLean.CompCert.V318.Concrete.Global.ofProgram_linkInPlace_resolved,
  -- the LinkCaller lookups over the definition map and the counterexample to a lookup at the source map
  -- (tests/CertiLeanTest/Certify/LinkCaller.lean)
  `CertiLeanTest.Certify.LinkCaller.calleeDefinitionMap,
  `CertiLeanTest.Certify.LinkCaller.not_linkable,
  `CertiLeanTest.Certify.LinkCaller.declarationProgram_linkInPlace_resolves,
  `CertiLeanTest.Certify.LinkCaller.duplicateFirst_linkable,
  `CertiLeanTest.Certify.LinkCaller.duplicateFirst_definitionMap_merge,
  -- Clight executions under a larger global environment and more external calls
  -- (CertiLean/Simulation/Main/RuntimeExtension.lean)
  `CertiLean.CompCert.V318.ClightSemantics.Model.Globals,
  `CertiLean.CompCert.V318.ClightSemantics.Model.withGlobals,
  `CertiLean.CompCert.V318.ClightSemantics.Continuation.withGlobals,
  `CertiLean.CompCert.V318.ClightSemantics.State.withGlobals,
  `CertiLean.CompCert.V318.ClightSemantics.Continuation.restrict,
  `CertiLean.CompCert.V318.ClightSemantics.Continuation.withGlobals_restrict,
  `CertiLean.CompCert.V318.ClightSemantics.EvalExpr.withGlobals,
  `CertiLean.CompCert.V318.ClightSemantics.EvalLValue.withGlobals,
  `CertiLean.CompCert.V318.ClightSemantics.EvalExprList.withGlobals,
  `CertiLean.CompCert.V318.ClightSemantics.AllocateVariables.withGlobals,
  `CertiLean.CompCert.V318.ClightSemantics.BindParameters.withGlobals,
  `CertiLean.CompCert.V318.ClightSemantics.createUndefinedTemps_withGlobals,
  `CertiLean.CompCert.V318.ClightSemantics.FunctionEntry1.withGlobals,
  `CertiLean.CompCert.V318.ClightSemantics.Step.withGlobals,
  `CertiLean.CompCert.V318.ClightSemantics.Steps.withGlobals,
  `CertiLean.CompCert.V318.Concrete.CheckedProgram.withInput,
  `CertiLean.CompCert.V318.Concrete.checkProgram_withInput,
  `CertiLean.CompCert.V318.Concrete.clightGlobals,
  `CertiLean.CompCert.V318.Concrete.Steps.ofProgramExtension,
  -- the in-place link keeps every function of a first program whose definitions it
  -- does not change (CertiLean/CompCert/V318/Concrete/Link.lean)
  `CertiLean.CompCert.V318.Concrete.Global.ofProgram_linkInPlace_findFunction_of_linkEntry_eq,
  -- Boolean linkability and keep tests that the kernel evaluates, and their soundness
  -- one step per construct for every root frame, invariant and result relation
  -- (LocatedRecursiveWith, Simulation/Concrete/Recursive.lean; framed twins)
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.intro,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.elim,
  `CertiLean.CompCert.V318.Concrete.Runtime.WritableLocatedRecursiveWith.intro,
  `CertiLean.CompCert.V318.Concrete.Runtime.WritableLocatedRecursiveWith.elim,
  `CertiLean.CompCert.V318.Concrete.Runtime.RootFrame.Preserves.ofAvoids,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.returnLocal,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.unreachable,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.scalarIf,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.scalarTwoConstructor,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.boxedScalarLet,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.naturalLet,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.scalarLet,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.projectionLet,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.unboxLet,
  `CertiLean.CompCert.V318.Concrete.Runtime.RootFrame.Preserves.existing,
  `CertiLean.CompCert.V318.Concrete.Runtime.RootFrame.Preserves.assignLocation,
  `CertiLean.CompCert.V318.Concrete.Runtime.LetPreservesWith.holds,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedFunctionStateRelation.moduleCallAssignment_after_of_rootFrame,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.callLet_of_lowering,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.callLet,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.externCallLet,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.selfTailLet,
  -- the self tail restart and closed runs at every root frame
  `CertiLean.CompCert.V318.Concrete.Runtime.RootFrame.ReturnTyped,
  `CertiLean.CompCert.V318.Concrete.Runtime.RootFrame.withPremises.intro,
  `CertiLean.CompCert.V318.Concrete.Runtime.RootFrame.withPreserves.intro,
  `CertiLean.CompCert.V318.Concrete.Runtime.SelfTailCallee.BodyAt,
  -- the release premise of the counted `dec` step and its instances; the counted
  -- route on the module route (ready signatures from the members' counted callees); the
  -- persistent `inc` and `dec` steps at every root frame, invariant and result relation
  -- the lowered translation unit defines the Nat comparison bodies, the call step
  -- under a world predicate (`ClightCallRunWhen`)
  `CertiLean.EmitC.ToClight.forall_mem_of_mapM_eq_ok,
  `CertiLean.EmitC.ToClight.exists_of_mem_natCompareDefinitions,
  `CertiLean.EmitC.ToClight.exists_of_mem_headerDefinitions,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClightCallRunWhen.resultTyped_of_relation,
  -- the contract route of a body: the line check over the alternatives, and the
  -- linked closing step at the contract runtime
  `CertiLean.CompCert.V318.Concrete.Runtime.ContractLine.check_of_checkAlternativeList,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.contractCallRefines_linked,
  `CertiLean.EndToEnd.Closing.Input.lowered_mem,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyProfile.contract,
  -- Clight runs under injective identifier renamings (withGlobals: the identity)
  `CertiLean.CompCert.V318.Clight.Expr.rename,
  `CertiLean.CompCert.V318.Clight.Expr.typeOf_rename,
  `CertiLean.CompCert.V318.Clight.Expr.rename_id,
  `CertiLean.CompCert.V318.Clight.Statement.rename,
  `CertiLean.CompCert.V318.Clight.LabeledStatements.rename,
  `CertiLean.CompCert.V318.Clight.Statement.rename_id,
  `CertiLean.CompCert.V318.Clight.LabeledStatements.rename_id,
  `CertiLean.CompCert.V318.Clight.Function.rename,
  `CertiLean.CompCert.V318.Clight.Function.rename_id,
  `CertiLean.CompCert.V318.Clight.Fundef.rename,
  `CertiLean.CompCert.V318.Clight.Fundef.rename_id,
  `CertiLean.CompCert.V318.Clight.InitData.rename,
  `CertiLean.CompCert.V318.Clight.GlobDef.rename,
  `CertiLean.CompCert.V318.Clight.ProgramInput.rename,
  `CertiLean.CompCert.V318.Clight.Function.FixesLocals,
  `CertiLean.CompCert.V318.Clight.Ident.swap,
  `CertiLean.CompCert.V318.Clight.Ident.swap_swap,
  `CertiLean.CompCert.V318.Clight.Ident.swap_injective,
  `CertiLean.CompCert.V318.Clight.Ident.swapAll,
  `CertiLean.CompCert.V318.Clight.Ident.swapAll_injective,
  `CertiLean.CompCert.V318.Clight.ProgramInput.localsFixed,
  `CertiLean.CompCert.V318.Clight.ProgramInput.fixesLocals_of_localsFixed,
  `CertiLean.CompCert.V318.ClightSemantics.fundefType_rename,
  `CertiLean.CompCert.V318.ClightSemantics.sequenceOfLabeledStatements_rename,
  `CertiLean.CompCert.V318.ClightSemantics.selectSwitchDefault_rename,
  `CertiLean.CompCert.V318.ClightSemantics.selectSwitchCase_rename,
  `CertiLean.CompCert.V318.ClightSemantics.selectSwitch_rename,
  `CertiLean.CompCert.V318.ClightSemantics.Continuation.rename,
  `CertiLean.CompCert.V318.ClightSemantics.State.rename,
  `CertiLean.CompCert.V318.ClightSemantics.Continuation.rename_id,
  `CertiLean.CompCert.V318.ClightSemantics.State.rename_id,
  `CertiLean.CompCert.V318.ClightSemantics.Continuation.callContinuation_rename,
  `CertiLean.CompCert.V318.ClightSemantics.Continuation.IsCall.rename,
  `CertiLean.CompCert.V318.ClightSemantics.foundRename,
  `CertiLean.CompCert.V318.ClightSemantics.findLabel_rename,
  `CertiLean.CompCert.V318.ClightSemantics.findLabelInLabeled_rename,
  `CertiLean.CompCert.V318.ClightSemantics.LocalEnvironment.Fixes,
  `CertiLean.CompCert.V318.ClightSemantics.Continuation.Fixes,
  `CertiLean.CompCert.V318.ClightSemantics.Continuation.Fixes.callContinuation,
  `CertiLean.CompCert.V318.ClightSemantics.findLabel_fixes,
  `CertiLean.CompCert.V318.ClightSemantics.findLabelInLabeled_fixes,
  `CertiLean.CompCert.V318.ClightSemantics.EvalExpr.rename,
  `CertiLean.CompCert.V318.ClightSemantics.EvalLValue.rename,
  `CertiLean.CompCert.V318.ClightSemantics.EvalExprList.rename,
  `CertiLean.CompCert.V318.ClightSemantics.Model.Renaming,
  `CertiLean.CompCert.V318.ClightSemantics.State.Fixes,
  `CertiLean.CompCert.V318.ClightSemantics.Step.rename,
  `CertiLean.CompCert.V318.ClightSemantics.Steps.rename,
  `CertiLean.CompCert.V318.ClightSemantics.Continuation.fixes_id,
  `CertiLean.CompCert.V318.ClightSemantics.State.fixes_id,
  `CertiLean.CompCert.V318.ClightSemantics.Model.Renaming.ofExtension,
  `CertiLean.CompCert.V318.Concrete.Global.ofProgram_rename_findSymbol,
  `CertiLean.CompCert.V318.Concrete.Global.ofProgram_rename_findFunction,
  `CertiLean.CompCert.V318.Concrete.Global.foldl_findDefinition_mem,
  `CertiLean.CompCert.V318.Concrete.Global.ofProgram_findFunction_mem,
  `CertiLean.CompCert.V318.Concrete.clightRenaming,
  `CertiLean.CompCert.V318.Concrete.Steps.ofRenaming,
  -- block relocation of the concrete memory and scalar operations (Relocate.lean)
  `CertiLean.CompCert.V318.Concrete.Value.relocate,
  `CertiLean.CompCert.V318.Concrete.Value.relocate_id,
  `CertiLean.CompCert.V318.Concrete.Value.relocate_injective,
  `CertiLean.CompCert.V318.Concrete.Memory.MemValue.relocate,
  `CertiLean.CompCert.V318.Concrete.Memory.MemValue.relocate_id,
  `CertiLean.CompCert.V318.Concrete.Memory.MemValue.relocate_injective,
  `CertiLean.CompCert.V318.Concrete.Memory.MemValue.map_relocate_injective,
  `CertiLean.CompCert.V318.Concrete.Memory.projectBytes_relocate,
  `CertiLean.CompCert.V318.Concrete.Memory.injectBytes_relocate,
  `CertiLean.CompCert.V318.Concrete.Memory.undefinedCells_relocate,
  `CertiLean.CompCert.V318.Concrete.Memory.injectValueRec_relocate,
  `CertiLean.CompCert.V318.Concrete.Memory.injectValue_relocate,
  `CertiLean.CompCert.V318.Concrete.Memory.projectValue_relocate,
  `CertiLean.CompCert.V318.Concrete.Memory.loadResult_relocate,
  `CertiLean.CompCert.V318.Concrete.Memory.encode_relocate,
  `CertiLean.CompCert.V318.Concrete.Memory.decode_relocate,
  `CertiLean.CompCert.V318.Concrete.Memory.getCells_relocate,
  `CertiLean.CompCert.V318.Concrete.Memory.setCells_relocate,
  `CertiLean.CompCert.V318.Concrete.Memory.State.Relocates.refl,
  `CertiLean.CompCert.V318.Concrete.Memory.State.Relocates.contents_eq,
  `CertiLean.CompCert.V318.Concrete.Memory.State.Relocates.hasPermission,
  `CertiLean.CompCert.V318.Concrete.Memory.State.Relocates.rangePermission,
  `CertiLean.CompCert.V318.Concrete.Memory.State.Relocates.validAccess,
  `CertiLean.CompCert.V318.Concrete.Memory.State.Relocates.validPointer,
  `CertiLean.CompCert.V318.Concrete.Memory.State.Relocates.weakValidPointer,
  `CertiLean.CompCert.V318.Concrete.Memory.State.Relocates.load,
  `CertiLean.CompCert.V318.Concrete.Memory.State.Relocates.loadBytes,
  `CertiLean.CompCert.V318.Concrete.Memory.State.Relocates.updateContents,
  `CertiLean.CompCert.V318.Concrete.Memory.State.Relocates.store,
  `CertiLean.CompCert.V318.Concrete.Memory.State.Relocates.storeBytes,
  `CertiLean.CompCert.V318.Concrete.Memory.State.Relocates.allocate,
  `CertiLean.CompCert.V318.Concrete.Memory.State.Relocates.clearRange_relocate,
  `CertiLean.CompCert.V318.Concrete.Memory.State.Relocates.free,
  `CertiLean.CompCert.V318.Concrete.Memory.State.Relocates.freeList,
  `CertiLean.CompCert.V318.Concrete.Memory.State.Relocates.dropPermission,
  `CertiLean.CompCert.V318.Concrete.Scalar.valueOfBool_relocate,
  `CertiLean.CompCert.V318.Concrete.Scalar.weakValidPointer_relocate,
  `CertiLean.CompCert.V318.Concrete.Scalar.cast_relocate,
  `CertiLean.CompCert.V318.Concrete.Scalar.boolValue_relocate,
  `CertiLean.CompCert.V318.Concrete.Scalar.pointerCompare_relocate,
  `CertiLean.CompCert.V318.Concrete.Scalar.evaluateWord_relocate,
  `CertiLean.CompCert.V318.Concrete.Scalar.evaluateFloat_relocate,
  `CertiLean.CompCert.V318.Concrete.Scalar.binaryArithmetic_relocate,
  `CertiLean.CompCert.V318.Concrete.Scalar.add_relocate,
  `CertiLean.CompCert.V318.Concrete.Scalar.subtract_relocate,
  `CertiLean.CompCert.V318.Concrete.Scalar.compare_relocate,
  `CertiLean.CompCert.V318.Concrete.Scalar.unary_relocate,
  `CertiLean.CompCert.V318.Concrete.Scalar.binary_relocate,
  `CertiLean.CompCert.V318.Concrete.Scalar.switchArgument_relocate,
  `CertiLean.CompCert.V318.Concrete.Memory.State.Relocates.eq_of_id,
  `CertiLean.CompCert.V318.Concrete.Global.storeZeroBytes_relocate,
  `CertiLean.CompCert.V318.Concrete.Global.storeZeros_relocate,
  `CertiLean.CompCert.V318.Concrete.Global.storeInitData_relocate,
  `CertiLean.CompCert.V318.Concrete.Global.storeInitDataList_relocate,
  `CertiLean.CompCert.V318.Concrete.Global.allocateGlobal_relocate,
  `CertiLean.CompCert.V318.Concrete.Global.allocateGlobals_relocate,
  -- initial memory of a merge, and the renumbering of the blocks of its second program
  `CertiLean.CompCert.V318.Concrete.Global.allocateGlobals_append,
  `CertiLean.CompCert.V318.Concrete.Global.allocateGlobals_merge_first,
  `CertiLean.CompCert.V318.Concrete.Global.initialMemory_merge,
  `CertiLean.CompCert.V318.Concrete.Global.Environment.SymbolsDistinct.empty,
  `CertiLean.CompCert.V318.Concrete.Global.Environment.SymbolsDistinct.add,
  `CertiLean.CompCert.V318.Concrete.Global.Environment.SymbolsDistinct.foldl,
  `CertiLean.CompCert.V318.Concrete.Global.ofProgram_symbolsDistinct,
  -- completeness of linkableCheck (it accepts exactly the linkable programs)
  -- Clight expression evaluation, dereference and assignment under relocation
  `CertiLean.CompCert.V318.Concrete.Memory.State.Relocates.loadPointer,
  `CertiLean.CompCert.V318.Concrete.Memory.dereferenceLocation_relocate,
  `CertiLean.CompCert.V318.Concrete.Memory.State.Relocates.storePointer,
  `CertiLean.CompCert.V318.Concrete.Memory.assignLocation_relocate,
  `CertiLean.CompCert.V318.Concrete.EvalRelocation.refl,
  `CertiLean.CompCert.V318.Concrete.EvalRelocation.expr,
  `CertiLean.CompCert.V318.Concrete.EvalRelocation.lvalue,
  `CertiLean.CompCert.V318.Concrete.EvalRelocation.exprList,
  -- Clight steps, runs and the function entry of clightModel under relocation
  `CertiLean.CompCert.V318.Concrete.FrameRelocation.refl,
  `CertiLean.CompCert.V318.Concrete.FrameRelocation.elements,
  `CertiLean.CompCert.V318.Concrete.FrameRelocation.blocksOfLocals,
  `CertiLean.CompCert.V318.Concrete.FrameRelocation.set,
  `CertiLean.CompCert.V318.Concrete.FrameRelocation.setOptionalTemp,
  `CertiLean.CompCert.V318.Concrete.ContinuationRelocation.callContinuation,
  `CertiLean.CompCert.V318.Concrete.ContinuationRelocation.isCall,
  `CertiLean.CompCert.V318.Concrete.findLabel_relocate,
  `CertiLean.CompCert.V318.Concrete.findLabelInLabeled_relocate,
  `CertiLean.CompCert.V318.Concrete.LabelRelocation.of_some,
  `CertiLean.CompCert.V318.Concrete.Value.map_relocate_id,
  `CertiLean.CompCert.V318.Concrete.StepRelocation.refl,
  `CertiLean.CompCert.V318.Concrete.StepRelocation.evalRelocation,
  `CertiLean.CompCert.V318.Concrete.StepRelocation.findFunction,
  `CertiLean.CompCert.V318.Concrete.StepRelocation.step,
  `CertiLean.CompCert.V318.Concrete.StepRelocation.steps,
  `CertiLean.CompCert.V318.Concrete.createUndefinedTemps_relocate,
  `CertiLean.CompCert.V318.Concrete.bindParameters_relocate,
  `CertiLean.CompCert.V318.Concrete.allocateVariables_relocate,
  `CertiLean.CompCert.V318.Concrete.functionEntry1_relocate,
  `CertiLean.CompCert.V318.Concrete.StepRelocation.ofFunctionEntry1,
  -- keepCheck is not complete
  `CertiLean.CompCert.V318.Clight.GlobDef.exists_link?_eq_self_keepCheck_eq_false,
  `CertiLean.CompCert.V318.Concrete.Runtime.DecrementKept,
  `CertiLean.CompCert.V318.Concrete.Runtime.DecrementKept.of_countsAbove,
  `CertiLean.CompCert.V318.Concrete.Runtime.DecrementKept.of_pairCell,
  `CertiLean.CompCert.V318.Concrete.Runtime.DecrementKept.decrementReady,
  `CertiLean.CompCert.V318.Concrete.Runtime.DecrementReady,
  `CertiLean.CompCert.V318.Concrete.Runtime.DecrementReady.of_ownedLocalsReady,
  `CertiLean.CompCert.V318.Concrete.Runtime.DecrementReady.of_countsAbove,
  `CertiLean.CompCert.V318.Concrete.Runtime.ReadySignaturesAt.exists_of_callees,
  `CertiLean.EndToEnd.ModuleEntryCountedRefines,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.exists_countedCallee,
  `CertiLean.EndToEnd.Closing.moduleEntryCountedRefines_linked,
  `CertiLean.EndToEnd.Closing.moduleEntryCountedRefines,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.persistentIncRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.persistentDecRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedPersistentIncRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedPersistentDecRecursive,
  -- one-direction inversions in place of two equivalences (4(h))
  `CertiLean.EvalLet.literal_inv,
  `CertiLean.Runtime.State.CoversExcept.covers_of_nil,
  -- the owner count of a constructor-field transfer, shared by the balanced and
  -- covering forms
  `CertiLean.Runtime.State.transferConstructorField_owners,
  -- the counted partial-application let (`CalleeBodyReadyAt.pap`), its memory facts and
  -- the soundness of its check (`BodyProfile.checkPap`)
  `CertiLean.CompCert.V318.Concrete.Runtime.PapLetMemoryRun.agreesAt,
  `CertiLean.CompCert.V318.Concrete.Runtime.PapLetMemoryRun.freshCount,
  `CertiLean.CompCert.V318.Concrete.Runtime.PapLetMemoryRun.preservesReservedBlocks,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsReady.papLet,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedPapLetRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.not_mem_of_localAbsent,
  `CertiLean.CompCert.V318.Concrete.Runtime.PapLetCallee.exists_of_check,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyProfile.checkPap_sound,
  -- the callee route takes partial applications: the callable readiness of a
  -- member of the function section, the partial-application readiness at the certified program,
  -- the arities of the globals, and the callee at a readiness of the program
  `CertiLean.EmitC.PartialApplicationCallableReadiness.DeclarationsReady.declReady_of_mem,
  `CertiLean.EndToEnd.Closing.Input.partialApplicationsReadyAt,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.calleeWith,
  `CertiLean.EndToEnd.Closing.contextCoversGlobals_of_functionArity,
  -- and the compiler-produced partial application of `addTo`, with a captured object and no
  -- increment, on the counted route: the kernel evaluation of `checkPap`, its soundness theorem,
  -- the Clight statement and run, and the arity rejection
  -- (tests/CertiLeanTest/Certify/CountedPap.lean)
  `CertiLean.Tactic.CountedPapTests.addTo.certified.refines,
  `CertiLean.Tactic.CountedPapTests.addTo_checkPap,
  `CertiLean.Tactic.CountedPapTests.addTo_bodyReady,
  `CertiLean.Tactic.CountedPapTests.addTo_refines,
  `CertiLean.Tactic.CountedPapTests.addToGlobals_target,
  `CertiLean.Tactic.CountedPapTests.addTo_sourceRun,
  `CertiLean.Tactic.CountedPapTests.addTo_clightRun,
  `CertiLean.Tactic.CountedPapTests.addTo_checkPap_arity,
  -- and the partial application of `Nat.add._boxed`, a function of another module in the function
  -- table of the C file, at the arity of its entry (tests/CertiLeanTest/Certify/CountedPap.lean)
  `CertiLean.Tactic.CountedPapTests.addBoxed.certified.refines,
  `CertiLean.Tactic.CountedPapTests.addBoxed_arity,
  -- and the box of a scalar parameter before a partial application of a boxed wrapper
  -- (tests/CertiLeanTest/Certify/CountedPapScalar.lean)
  `CertiLean.Tactic.CountedPapScalarTests.ordFlag.certified.refines,
  `CertiLean.Tactic.CountedPapScalarTests.stepsIf.certified.refines,
  `CertiLean.Tactic.CountedPapScalarTests.addWordTo.certified.refines,
  `CertiLean.Tactic.CountedPapScalarTests.charTests.certified.refines,
  `CertiLean.Tactic.CountedPapScalarTests.instBEqMessage.certified.refines,
  `CertiLean.Tactic.CountedPapScalarTests.ordFlag_target,
  `CertiLean.Tactic.CountedPapScalarTests.ordFlag_boxes,
  -- the external declarations that a unit repeats from its header are dropped by
  -- `Program.assemble`
  `CertiLean.EmitC.Program.eq_of_declarationTypeBEq,
  `CertiLean.EmitC.Program.eq_of_declarationTypesBEq,
  `CertiLean.EmitC.Program.ExternalType.eq_of_ctorIdx_eq,
  `CertiLean.EmitC.Program.eq_of_externalTypesBEq,
  `CertiLean.EmitC.Program.eq_of_externalDeclarationBEq,
  `CertiLean.EmitC.Program.mem_of_repeatsDeclaration,
  `CertiLean.EmitC.Program.mem_or_mem_withoutRepeatedDeclarations,
  `CertiLean.EmitC.Program.withoutRepeatedDeclarations_sublist,
  `CertiLean.EmitC.Program.withoutRepeatedDeclarations_idem,
  `CertiLean.EmitC.Program.mem_names_withoutRepeatedDeclarations,
  `CertiLean.EmitC.Program.unresolvedHeaderCallees_withoutRepeatedDeclarations,
  -- closed constants: the statics function of a table of ground statics, the
  -- source read of a closed term under `withGroundStatics`, and the table placed in the initial
  -- memory of a certificate's program (Simulation/Concrete/Body/Ground.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.GroundStatics.staticAddress,
  `CertiLean.CompCert.V318.Concrete.Runtime.GroundStatics.staticAddress_of_mem,
  `CertiLean.CompCert.V318.Concrete.Runtime.GroundStatics.withGroundStatics_read,
  `CertiLean.CompCert.V318.Concrete.Global.GroundRepresents.pointer,
  `CertiLean.CompCert.V318.Concrete.Runtime.GroundStatics.placed_initialMemory,
  -- the ground read `x = (lean_object *)(g);`, its lowering inversion and the step lemma at
  -- `LocatedRecursiveWith` (Simulation/Concrete/Body/GroundRead.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.groundReadLowering,
  `CertiLean.CompCert.V318.Concrete.Runtime.dereference_objectPointer_of_load,
  `CertiLean.CompCert.V318.Concrete.Runtime.evalGroundReadExpression,
  `CertiLean.CompCert.V318.Concrete.Runtime.LetAssignmentExecution.steps,
  `CertiLean.CompCert.V318.Concrete.Runtime.LetAssignmentExecution.capturedRead,
  `CertiLean.CompCert.V318.Concrete.Runtime.LetAssignmentExecution.afterCapturedReads,
  `CertiLean.CompCert.V318.Concrete.Runtime.LetAssignmentExecution.afterLocated,
  `CertiLean.CompCert.V318.Concrete.Runtime.LetAssignmentExecution.groundRead,
  `CertiLean.CompCert.V318.Concrete.Runtime.RootFrame.StaticsPlaced.entry,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.groundReadLet,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.groundReadLet_entryPremise,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.staticReadLet_entryPremise,
  `CertiLean.CompCert.V318.Concrete.Runtime.RootFrame.StaticsPlaced.typed,
  `CertiLean.CompCert.V318.Concrete.Runtime.LetAssignmentExecution.scalarGroundRead,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.scalarGroundReadLet_entryPremise,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.scalarGroundReadLet,
  -- runs of a program under a resolution that defines a function the program declares
  -- external, with `Step.rename` its corollary (CertiLean/Simulation/Main/RuntimeExtension.lean),
  -- and the input of `callTag` that ties the body of the link to its declaration
  -- (tests/CertiLeanTest/Certify/LinkCaller.lean)
  `CertiLean.CompCert.V318.ClightSemantics.Model.Resolution,
  `CertiLean.CompCert.V318.ClightSemantics.Model.Renaming.toResolution,
  `CertiLean.CompCert.V318.ClightSemantics.State.resolve,
  `CertiLean.CompCert.V318.ClightSemantics.Model.Renaming.resolve_eq,
  `CertiLean.CompCert.V318.ClightSemantics.State.Unresolved,
  `CertiLean.CompCert.V318.ClightSemantics.Model.Renaming.unresolved,
  `CertiLean.CompCert.V318.ClightSemantics.State.CallingIsCall,
  `CertiLean.CompCert.V318.ClightSemantics.Step.callingIsCall,
  `CertiLean.CompCert.V318.ClightSemantics.Step.resolve,
  `CertiLean.CompCert.V318.ClightSemantics.Step.resolveSteps,
  `CertiLean.CompCert.V318.ClightSemantics.Steps.resolve,
  `CertiLean.CompCert.V318.Concrete.Laws.Clight1FunctionEntry.rename,
  `CertiLean.CompCert.V318.Concrete.Laws.Clight1FunctionEntry.fixes,
  `CertiLean.CompCert.V318.Clight.Fundef.resolveImport,
  `CertiLean.CompCert.V318.Clight.Fundef.resolveImport_external,
  `CertiLean.CompCert.V318.Concrete.Global.ofProgram_merge_findDefinition_linkEntry,
  `CertiLean.CompCert.V318.Concrete.Global.ofProgram_merge_findFunction_of_linkEntry,
  `CertiLean.CompCert.V318.Concrete.Global.ofProgram_linkInPlace_findFunction_of_linkEntry,
  `CertiLean.CompCert.V318.Concrete.Runtime.linkResolution,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClightCallRun.ofResolution,
  `CertiLeanTest.Certify.LinkCaller.callTagInput,
  `CertiLeanTest.Certify.LinkCaller.callTagInput_name,
  `CertiLeanTest.Certify.LinkCaller.callTagInput_lookup,
  `CertiLeanTest.Certify.LinkCaller.twoBody_callTag,
  -- Int in the source model (the representation, the comparison steps and their
  -- read-back) and the comparison family over the number domain (Nat, Int).
  `CertiLean.Source.Model.IntSmall,
  `CertiLean.Source.Model.intPayload,
  `CertiLean.Source.Model.intOfPayload,
  `CertiLean.Source.Model.intPayload_lt,
  `CertiLean.Source.Model.intOfPayload_intPayload,
  `CertiLean.Source.Model.intPayload_intOfPayload,
  `CertiLean.Source.Model.IntRep,
  `CertiLean.Source.Model.IntRep.unique,
  `CertiLean.Source.Model.intOf?,
  `CertiLean.Source.Model.intOf?_iff,
  `CertiLean.CompCert.V318.Concrete.Runtime.MpzGhost.intOf,
  `CertiLean.CompCert.V318.Concrete.Runtime.MpzGhost.intOf_of_intRep,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.IsTaggedWord.exists_long,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.NumberDomain.Rep,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.NumberDomain.read,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.NumberDomain.read_of_rep,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatComparison.all,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatComparison.domain,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatComparison.wordTest_of_read,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatComparison.read_shape,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatComparison.cast_of_read,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatComparison.readback_of_read,
  -- events of a run under a resolution (`Model.EventsEq`,
  -- CertiLean/Simulation/Main/RuntimeExtension.lean), the import runtime of a caller module and
  -- the resolution of its link with the trace clause proved
  -- (CertiLean/EndToEnd/Closing/Import.lean), and their closed instances
  -- (tests/CertiLeanTest/Certify/LinkImport.lean)
  `CertiLean.CompCert.V318.Clight.exportedImports,
  `CertiLean.CompCert.V318.Clight.exportedImports_eq_some,
  `CertiLean.CompCert.V318.Clight.ProgramInput.importCheck,
  `CertiLean.CompCert.V318.Clight.ProgramInput.linkEntry_eq_resolveImport_of_importCheck,
  `CertiLean.EndToEnd.DispatcherName,
  `CertiLean.EndToEnd.dispatcherName_of_externalCall,
  `CertiLean.EndToEnd.not_externalCall_dispatcher_of_startsWith,
  `CertiLean.EndToEnd.not_externalCall_dispatcher_of_exportedImports,
  `CertiLeanTest.Certify.LinkImport.callerImports,
  `CertiLeanTest.Certify.LinkImport.callerFirst_link,
  `CertiLeanTest.Certify.LinkImport.callerFirst_compositeTypes,
  `CertiLeanTest.Certify.LinkImport.callerFirstProgram,
  `CertiLeanTest.Certify.LinkImport.callerImportRuntime,
  `CertiLeanTest.Certify.LinkImport.callerFirst_imported,
  `CertiLeanTest.Certify.LinkImport.callerImports_excludes,
  `CertiLeanTest.Certify.LinkImport.callerFirstResolution,
  `CertiLeanTest.Certify.LinkImport.callerFirstResolution_resolve,
  `CertiLeanTest.Certify.LinkImport.callTag_linked,
  `CertiLean.CompCert.V318.ClightSemantics.Model.EventsEq,
  `CertiLean.CompCert.V318.ClightSemantics.Model.EventsEq.refl,
  `CertiLean.CompCert.V318.ClightSemantics.Model.EventsEq.append,
  `CertiLean.CompCert.V318.ClightSemantics.Model.EventsEq.of_silent,
  `CertiLean.CompCert.V318.ClightSemantics.Model.EventsEq.concat_eq,
  `CertiLean.CompCert.V318.Clight.namedImports,
  `CertiLean.CompCert.V318.Clight.Fundef.importOf,
  `CertiLean.CompCert.V318.Clight.Fundef.importOf_typed,
  `CertiLean.CompCert.V318.Clight.Fundef.importOf_external,
  `CertiLean.CompCert.V318.Concrete.Runtime.ImportRuntimeLayer.Call,
  `CertiLean.CompCert.V318.Concrete.Runtime.ImportRuntimeLayer.extend,
  `CertiLean.CompCert.V318.Concrete.Runtime.ImportRuntimeLayer.call_of_clightCallRun,
  `CertiLean.CompCert.V318.Concrete.Runtime.ImportRuntimeLayer.linkResolution,
  `CertiLeanTest.Certify.LinkImport.importingProgram,
  `CertiLeanTest.Certify.LinkImport.importing_link,
  `CertiLeanTest.Certify.LinkImport.importing_compositeTypes,
  `CertiLeanTest.Certify.LinkImport.importing_imported,
  `CertiLeanTest.Certify.LinkImport.importResolution,
  `CertiLeanTest.Certify.LinkImport.importResolution_resolve,
  `CertiLeanTest.Certify.LinkImport.tagImportRuntime,
  `CertiLeanTest.Certify.LinkImport.tagByte_importCall,
  -- the call of a function definition, internal or external, and the import calls of a caller
  -- module into a certified callee module (CertiLean/Simulation/Concrete/Call/Module.lean,
  -- CertiLean/Simulation/Concrete/Call/Let.lean, CertiLean/Simulation/Concrete/Call/External.lean,
  -- CertiLean/EndToEnd/Closing/ImportCall.lean, tests/CertiLeanTest/Certify/LinkImportCall.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.ArgumentsCasted.transfer,
  `CertiLean.CompCert.V318.Concrete.Runtime.FundefCallRunAt,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClightCallRunAt.fundefCallRunAt,
  `CertiLean.CompCert.V318.Concrete.Runtime.LetCallOutcome.nonempty_of_fundefRun_of_avoids,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedFunctionStateRelation.fundefCallAssignment_after_of_avoids,
  `CertiLean.CompCert.V318.Concrete.Runtime.ExternalCallRunAt,
  `CertiLean.CompCert.V318.Concrete.Runtime.ExternalCallRunAt.fundefCallRunAt,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedRuntime.externalCall_of_base,
  `CertiLean.CompCert.V318.Concrete.Runtime.ImportRuntimeLayer.interface,
  `CertiLean.CompCert.V318.Concrete.Runtime.ImportRuntimeLayer.Call.assigned,
  `CertiLean.CompCert.V318.Concrete.Runtime.ImportRuntimeLayer.not_externalCall_interface,
  `CertiLean.CompCert.V318.Concrete.Runtime.ImportRuntimeLayer.excludesOn_interface,
  `CertiLean.CompCert.V318.Concrete.Runtime.ImportCallsRefine,
  `CertiLean.CompCert.V318.Concrete.Runtime.importCallsRefine_of_callsRefine,
  `CertiLeanTest.Certify.LinkImportCall.tagExternal,
  `CertiLeanTest.Certify.LinkImportCall.tagSignature,
  `CertiLeanTest.Certify.LinkImportCall.tagExternal_eq,
  `CertiLeanTest.Certify.LinkImportCall.tagExternals,
  `CertiLeanTest.Certify.LinkImportCall.tagImports_excludesOn,
  `CertiLeanTest.Certify.LinkImportCall.tagByte_importCallsRefine,
  `CertiLeanTest.Certify.LinkImportCall.tagByte_fundefCallRunAt,
  `CertiLeanTest.Certify.LinkImportCall.not_importCall_unlisted,
  -- the induction over `allocateVariables` behind the local-block facts
  -- (CertiLean/CompCert/V318/Concrete/Memory/Locals.lean), and the shared proof of the
  -- internal call of a generated callee from its body simulation, with the counts at the entry
  -- (CertiLean/Simulation/Concrete/Call/Callee.lean)
  `CertiLean.CompCert.V318.Concrete.Memory.preserved_of_allocateVariables,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsReady.of_bindParams,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedCallee.returning_of_bodyRecursiveWith,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedCallee.callRun_of_bodyRecursiveWith,
  -- the located entry after an instruction the emitter does not print
  -- (CertiLean/Simulation/Concrete/Data/RefCount.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.afterSilent,
  -- the steps of an ordinary-entry call from a body certificate at every function entry
  -- (CertiLean/Simulation/Entry/Ordinary.lean)
  `CertiLean.EmitC.Simulation.BodyCertificate.exists_steps,
  -- the soundness of the ground read of the body validator, which gives the case
  -- `CalleeBodyReadyAt.groundRead` at the table of ground statics of the call table
  -- (CertiLean/Simulation/Concrete/Body/Validate.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyModule.checkGroundRead_sound,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyModule.checkScalarGroundRead_sound,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyModule.checkStaticRead_sound,
  -- the write cases of explicit boxing from a concrete write simulation
  -- (CertiLean/Passes/Boxing/Simulation.lean)
  `CertiLean.Runtime.ExplicitCastPlan.Simulation.afterWrite_nonempty,
  -- the two kinds of call of a runtime-layer union
  -- (CertiLean/Simulation/Concrete/Layers/Union.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.externalCall_externalUnion_left,
  `CertiLean.CompCert.V318.Concrete.Runtime.externalCall_externalUnion_right,
  -- the wrapper route: a body that returns the call of a shaped body of its module
  -- refines from arguments with the shapes of the callee
  -- (CertiLean/EndToEnd/Closing/Wrapper.lean), and the closed example `Box.ctorIdx`
  -- (tests/CertiLeanTest/Certify/ModuleWrapperRun.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.ShapedCallRefines.callsRefine,
  `CertiLean.CompCert.V318.Concrete.Runtime.exec_shapedClosedCalls_of_wrapper,
  `CertiLean.CompCert.V318.Concrete.Runtime.ShapedCallRefines.wrapper,
  `CertiLean.CompCert.V318.Concrete.Runtime.ShapedCallRefines.wrapper_of_readyCallee,
  `CertiLean.EndToEnd.Closing.Input.wrapperCallRefines,
  `CertiLeanTest.Certify.ModuleWrapperRun.Box.ctorIdx.certified.refines,
  `CertiLeanTest.Certify.ModuleWrapperRun.emptyEntry,
  `CertiLeanTest.Certify.ModuleWrapperRun.fullEntry,
  `CertiLeanTest.Certify.ModuleWrapperRun.emptyCallRun,
  `CertiLeanTest.Certify.ModuleWrapperRun.fullCallRun,
  -- the lowering state after a successful string registration
  -- (CertiLean/ToClight/Expr.lean)
  `CertiLean.EmitC.ToClight.registerString_run_eq,
  -- a successful run of a computation that restores the saved local stack
  -- (CertiLean/ToClight/Expr.lean)
  `CertiLean.EmitC.ToClight.scoped_run_eq,
  -- a variable binding at the lowering of `lean_object *` and its read expression have the
  -- runtime header's object-pointer type (CertiLean/Simulation/Locals/Captured.lean)
  `CertiLean.EmitC.RuntimeRefinement.objectPointerLocal,
  -- the memory denoted by a generated string-literal address
  -- (CertiLean/Simulation/Concrete/Abi.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.literalStringArgumentMemory_of_address,
  -- the partial-application readiness of a line body in every Clight model and its
  -- value case: the line callee at every checked program
  -- (CertiLean/EndToEnd/Closing/Line.lean)
  `CertiLean.EndToEnd.Closing.partialApplicationReady_of_lineValueCheck,
  `CertiLean.EndToEnd.Closing.LineReady.partialApplicationsReady,
  -- the framed simulation of a body certified at a table of ground statics, with
  -- the table placed at the root, whose case `groundRead` is `groundReadLet`
  -- (CertiLean/Simulation/Concrete/Body/Callee.lean), and the world at the frontier of the
  -- initial memory that places the table and avoids its pointer blocks
  -- (CertiLean/Simulation/Concrete/Body/Ground.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.CalleeBodyReadyAt.framedLocatedRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.GroundStatics.placed_avoidingAllocation,
  `CertiLean.CompCert.V318.Concrete.Runtime.GroundStatics.pointerTargets_initialMemory,
  `CertiLean.CompCert.V318.Concrete.Runtime.GroundStatics.placed_avoids_initialMemory,
  -- the Int orders Int.decLt and Int.decLe in the comparison family: the lean_unbox
  -- contract, the steps of lean_scalar_to_int and of the int compare body, its call return, the
  -- signed comparison of the payloads, and the header's lean_unbox in the assembled program
  -- (CertiLean/Runtime/Contract.lean, Runtime/Header/NatCompare.lean,
  -- Runtime/Contract/NatCompare.lean, Runtime/Contract/Closing.lean)
  `CertiLean.EmitC.NatCompareClight.clight1_scalarToInt_steps,
  `CertiLean.EmitC.NatCompareClight.clight1_compare_int_steps,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatComparison.binary_int,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatComparison.IntSlice.of_word,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatComparison.scalarToInt_callReturn,
  `CertiLean.EndToEnd.Closing.Input.header_mem,
  -- the imports of a link at its exported identifiers, the kernel-decided test of the
  -- `imported` premise of `ImportRuntimeLayer.linkResolution`, the runtime names of the dispatcher
  -- and its `excludes` premise (CertiLean/EndToEnd/Closing/Import.lean), and the resolution of
  -- the caller-first link of LinkCaller with every premise closed
  -- the counts of the inline-closure header profile: the increment declarations
  -- of a header that declares them as externals (CertiLean/Tactic/Body/Profile.lean), and the
  -- counted module entry claim at any program, runtime and projection identifiers
  -- (CertiLean/EndToEnd/Closing/Counted.lean)
  `CertiLean.EndToEnd.ownershipHeader_of_externals,
  `CertiLean.EndToEnd.ownershipSpecs_mem_externalSpecs,
  `CertiLean.EndToEnd.inlineOwnershipHeader,
  `CertiLean.EndToEnd.Closing.moduleEntryCountedRefinesAt_linked,
  -- the counted module entry claim with the closures of the partial applications
  -- allocated at an arity map `globals` (`ModuleEntryCountedRefinesWith`), for module bodies that
  -- partially apply functions that are not members, and its closing theorem, of which
  -- `moduleEntryCountedRefinesAt_linked` is the case `GlobalInfo.ofDecls` of the members
  -- (CertiLean/EndToEnd/Closing/Counted.lean)
  `CertiLean.EndToEnd.ModuleEntryCountedRefinesWith,
  `CertiLean.EndToEnd.Closing.moduleEntryCountedRefinesWith_linked,
  -- the call run at one caller world, which generalizes the framed call run at every
  -- caller world (CertiLean/Simulation/Concrete/Call/Callee.lean), and the ground route: the body
  -- readiness at a table of ground statics, the table check of a closing input and the claim of a
  -- callee at the caller worlds that place the table (CertiLean/EndToEnd/Closing/Ground.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedCallee.callRun_at,
  `CertiLean.CompCert.V318.Concrete.Runtime.CalleeBodyReadyWith.withCall,
  `CertiLean.EndToEnd.Closing.Input.of_groundTableCheck,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.groundCallRefines,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.staticCallRefines,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.staticLinkedCallRefines,
  `CertiLean.EndToEnd.Closing.Input.of_staticTableCheck,
  `CertiLean.EndToEnd.Closing.Input.objects_of_groundTableCheck,
  `CertiLean.EndToEnd.StaticCallRefinesAt.staticCallRefines,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.staticCallRefinesAt,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.staticLinkedCallRefinesAt,
  `CertiLean.EndToEnd.groundCallRefines_iff,
  `CertiLean.Runtime.Primitives.withGroundStatics_eq_withWarmCells,
  `CertiLean.CompCert.V318.Concrete.Runtime.GroundStatics.values_stored,
  `CertiLean.CompCert.V318.Concrete.Runtime.GroundStatics.placed_iff,
  `CertiLean.CompCert.V318.Concrete.Runtime.StaticValues.Placed.transport,
  `CertiLean.CompCert.V318.Concrete.Runtime.StaticValues.placed_nil,
  `CertiLean.CompCert.V318.Concrete.Runtime.StaticValues.Placed.placedAt,
  `CertiLean.CompCert.V318.Concrete.Runtime.StaticValues.PlacedAt.transport,
  `CertiLean.CompCert.V318.Concrete.Runtime.StaticValues.stored_of_mem,
  `CertiLean.CompCert.V318.Concrete.Runtime.StaticValues.exists_mem_of_stored,
  -- the initial memory of a certificate with the Clight1 header
  -- (CertiLean/Program/InitMem/Clight1.lean), the valid pointer blocks of the ground statics in
  -- the initial memory and a source state in AllocationStateRelation with a world at the frontier
  -- of a memory (CertiLean/Simulation/Concrete/Body/Ground.lean), and the claim of the
  -- ground route at the initial memory of the program, with the kernel's check of the pointer
  -- globals of the statics (CertiLean/EndToEnd/Closing/Ground.lean); the valid block
  -- of every symbol of the initial memory, and the load of a pointer global that holds the address
  -- of a global (CertiLean/Simulation/Concrete/Body/Ground.lean)
  `CertiLean.EmitC.Clight1.RuntimeHeader.build_initializersReady,
  `CertiLean.EmitC.Program.Certificate.lp64Clight1_initialMemory_exists,
  `CertiLean.CompCert.V318.Concrete.Global.initialMemory_findSymbol_validBlock,
  `CertiLean.EmitC.Program.Certificate.pointerTarget?_load,
  `CertiLean.CompCert.V318.Concrete.Runtime.GroundStatics.initialSource_heap,
  `CertiLean.CompCert.V318.Concrete.Runtime.AllocationStateRelation.ofInitialSource,
  `CertiLean.EndToEnd.Config.lp64WithFacts_initialMemory_exists,
  `CertiLean.EndToEnd.GroundCallRefines.from_placed,
  `CertiLean.EndToEnd.Closing.Input.initialMemory_exists,
  `CertiLean.EndToEnd.Closing.Input.of_groundReadCheck,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.groundInitialRefines,
  -- the partial-application let with erased fixed arguments, which EmitC passes as
  -- `lean_box(0)`: the arguments, setter lowering and setter runs after the box calls, and the
  -- state relation after them (CertiLean/Simulation/Concrete/Closure/Erased.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.AllocationRemainingFVarReads.papSetterArguments_of_erased,
  `CertiLean.CompCert.V318.Concrete.Runtime.papSetterLowering_of_erased,
  `CertiLean.CompCert.V318.Concrete.Runtime.exists_papSetterRuns_of_erased_of_papAllocationExecution,
  `CertiLean.CompCert.V318.Concrete.Runtime.stateRelation_of_papLetMemoryRun_of_preserves,
  -- `Int.ofNat` in the source model: its result relation (the argument kept, or one
  -- fresh MPZ object for a tagged `Nat` above `INT_MAX`), its frame and uniqueness
  -- (CertiLean/Source/Model.lean), and its computable summary (CertiLean/Source/Readback.lean)
  `CertiLean.Source.Model.IntOfNatResult.frame,
  `CertiLean.Source.Model.IntOfNatResult.unique,
  `CertiLean.Source.Model.intOfNatResult?_iff,
  `CertiLean.Source.Model.intOfNatResult?_locals,
  -- the CompCert 3.18 Clight1 body of `lean_nat_to_int` (lean.h:1879-1889), the
  -- restoration of its lifted local, and its executions in any Clight model on the heap and the
  -- scalar paths (CertiLean/Runtime/Header/Inline/NatToIntDefinitions.lean,
  -- CertiLean/Runtime/Header/NatToInt.lean)
  `CertiLean.EmitC.NatToIntClight.clight1NatToIntFunction_body,
  `CertiLean.EmitC.NatToIntClight.sliceIdentifiers_separated,
  `CertiLean.EmitC.NatToIntClight.clight1_natToInt_heap_steps,
  `CertiLean.EmitC.NatToIntClight.clight1_natToInt_scalar_steps,
  -- the ground claim at the initial memory with the values of the string statics
  -- (CertiLean/EndToEnd/Closing/GroundString.lean) and the run of a body that reads a static
  -- and returns it (CertiLean/EndToEnd/Closing/GroundRun.lean)
  `CertiLean.EmitC.ToClight.pointerGroundValue?_eq_bind,
  `CertiLean.EndToEnd.Closing.Input.of_groundStringCheck,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.groundStringInitialRefines,
  `CertiLean.EndToEnd.GroundStringInitialRefines.groundInitialRefines,
  `CertiLean.EndToEnd.readReturn?_run,
  `CertiLean.EndToEnd.GroundCallRefinesFrom.groundReadReturnFrom,
  `CertiLean.EndToEnd.GroundStringInitialRefines.groundStringInitialRuns,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.groundStringInitialRuns,
  -- The string object of a ground string static and the array route at the initial source state
  -- (CertiLean/EndToEnd/Closing/GroundStringTie.lean, ArrayGroundInitial.lean)
  `CertiLean.EmitC.ToClight.StringObject.stringRep_holds,
  `CertiLean.EndToEnd.ArrayGroundCallRefines.arrayGroundStringInitialRuns,
  `CertiLean.EndToEnd.ArrayGroundStringInitialRefines.initialRuns,
  -- The array route at string and constructor statics, at the initial source state
  -- (CertiLean/EndToEnd/Closing/ArrayGroundValues.lean)
  `CertiLean.EndToEnd.ArrayGroundCallRefines.arrayGroundValueInitialRuns,
  `CertiLean.EndToEnd.ArrayGroundStringInitialRuns.groundValueInitialRuns,
  -- The kernel's check of string and constructor statics, and their initial world
  -- (CertiLean/EndToEnd/Closing/GroundValueWorld.lean)
  `CertiLean.EndToEnd.Closing.Input.of_constructorStaticCheck,
  `CertiLean.EndToEnd.Closing.Input.of_groundValueCheck,
  `CertiLean.EndToEnd.Closing.Input.groundValueInitialWorld,
  -- The counts of the initial world with no statics
  -- (CertiLean/EndToEnd/Closing/CountedInitial.lean)
  `CertiLean.EndToEnd.GroundValueInitialWorld.countsReady,
  `CertiLean.EndToEnd.Closing.Input.emptyInitialWorld,
  `CertiLean.EndToEnd.EntryCountedRefines.initialRuns,
  `CertiLean.EndToEnd.GroundValueInitialWorld.heap_eq_none,
  `CertiLean.EndToEnd.GroundValueInitialWorld.allocationStateRelation_ids,
  `CertiLean.EndToEnd.ModuleEntryCountedRefinesWith.initialRuns,
  `CertiLean.EndToEnd.ModuleEntryCountedRefinesAt.initialRuns,
  `CertiLean.EndToEnd.ModuleEntryCountedRefines.initialRuns,
  `CertiLean.EndToEnd.Closing.Input.emptyInitialWorld_header,
  -- An argument of a scalar parameter type is a scalar value, so the empty source heap at the
  -- entry restricts no argument (CertiLean/EndToEnd/Closing/CountedInitial.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedValueType.scalar_of_isScalarType,
  `CertiLean.CompCert.V318.Concrete.Runtime.ParametersTyped.scalar_of_scalarParameters,
  -- The contract route with count steps and drops from the initial memory and the empty source
  -- heap, at scalar parameters (CertiLean/Tactic/Header/DropsInitial.lean)
  `CertiLean.EndToEnd.CountedDropsModuleCallRefinesAtPrims.initialRuns,
  -- The ground route at nested constructor statics: the run of a read-and-return body
  -- (CertiLean/EndToEnd/Closing/GroundValueRuns.lean)
  `CertiLean.EndToEnd.GroundValueConstructorInitialRuns.groundValueReadInitialRuns,
  -- the call knot at an invariant of the world, the source state and the memory
  -- (`ClightCallRunAt`, CertiLean/Runtime/Contract/Route.lean); the knot at a world predicate
  -- (`ClightCallRunWhen`) is its instance
  `CertiLean.CompCert.V318.Concrete.Runtime.ClightCallRunAt.mono,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClightCallRunBetween.mono,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClightCallRunBetween.allArguments,
  `CertiLean.CompCert.V318.Concrete.Runtime.moduleCallRunAt_of_closedCall,
  `CertiLean.CompCert.V318.Concrete.Runtime.callsRefineAt_closeCalls,
  -- the contract route at the inline-closure header (`HeaderContractCallRefines`,
  -- its profile with the generated-main projection facts, CertiLean/Runtime/Contract/Header.lean)
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.headerContractCallRefines_linked,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyProfile.headerContract,
  -- general forms: `sizeof` at
  -- a size value of the concrete model (CertiLean/Simulation/Concrete/Abi.lean), a lifted
  -- `Except` lowering step (CertiLean/ToClight/Expr.lean) and the source typing after a `let`
  -- of a typed value (CertiLean/Simulation/Concrete/Lexical.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.evalSizeOf_of_sizeValue,
  `CertiLean.EmitC.ToClight.lift_run_state,
  `CertiLean.CompCert.V318.Concrete.Runtime.SourceStateTyped.afterTypedLet,
  -- global information with one function is covered by a context whose
  -- function table holds its ready signature (seven end-to-end examples are now instances), and
  -- the list checker that the six declaration-list readiness checkers apply
  -- (CertiLean/EmitC/Ready/Basic.lean)
  `CertiLean.EmitC.Readiness.ContextCoversGlobals.ofSingleFunction,
  `CertiLean.EmitC.Readiness.checkEvery,
  -- a successful permission restriction keeps the contents and the
  -- allocation frontier (CertiLean/CompCert/V318/Concrete/InitMem.lean)
  `CertiLean.CompCert.V318.Concrete.Global.State.contents_nextBlock_dropPermission,
  -- no byte of the initial memory of a Clight program is freeable, so no
  -- block of it satisfies the constructor header relation and no source state related to it
  -- holds a constructor object (CertiLean/Simulation/Concrete/Body/GroundInitialHeap.lean)
  `CertiLean.CompCert.V318.Concrete.Global.hasPermission_freeable_of_initialMemory,
  `CertiLean.CompCert.V318.Concrete.Global.rangePermission_freeable_of_initialMemory,
  `CertiLean.CompCert.V318.Concrete.Runtime.AllocationStateRelation.payload_ne_constructor_of_initialMemory,
  -- the partial-application let with variable fixed arguments at every function entry
  -- from the runs of setters without setup at one entry
  -- (CertiLean/Simulation/Concrete/Closure/VariableLetStep.lean)
  `CertiLean.CompCert.V318.ClightSemantics.Steps.eq_of_skip_stop,
  `CertiLean.EmitC.Simulation.PapSetterRuns.withoutSetup,
  `CertiLean.CompCert.V318.Concrete.Runtime.PapLetRun.targetSteps_of_variables,
  `CertiLean.CompCert.V318.Concrete.Runtime.PapLetRun.nonempty_resources_of_variables,
  -- object cases whose arms call functions of `lean.h`, the shaped route over the
  -- header table (CertiLean/EndToEnd/Closing/ShapedLinked.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.ShapedBodyReady.linkedCallRefines,
  `CertiLean.EndToEnd.Closing.Input.shapedCallRefines_of_validateShaped_linked,
  -- Nat results at every runtime: the header's `lean_unsigned_to_nat` below 2 ^ 32
  -- makes no external call (CertiLean/Simulation/Concrete/UnsignedToNat.lean), the runs of the
  -- runtime without external calls are the only executions at every runtime
  -- (CertiLean/Simulation/Concrete/InternalRun.lean), and level 3 at a tagged `Nat` result
  -- (CertiLean/Source/Claim/TotalNat.lean)
  `CertiLean.CompCert.V318.ClightSemantics.InternalSteps.follows,
  `CertiLean.CompCert.V318.Concrete.InternalSteps.ofSilent,
  `CertiLean.EndToEnd.Refines.returns_tagged,
  `CertiLean.Source.Claim.totalCorrect_of_silentRuns,
  `CertiLean.Source.Claim.totalCorrect_of_refines_denote_nat,
  -- warm once-cells of extracted closed terms (level 1 under `OnceStatics.Warm`):
  -- the source read of a filled cell, the warm-cell premise and its transport along framed
  -- calls, the two stores of `lean_obj_once_cold`, and the Clight of `lean_obj_once` with its
  -- warm-path execution (CertiLean/Simulation/Concrete/Body/OnceRead.lean,
  -- CertiLean/Runtime/Header/Once.lean)
  `CertiLean.Runtime.WarmCellRead.closedConstantRead,
  `CertiLean.Runtime.Primitives.withWarmCells_call_stored,
  `CertiLean.Runtime.Primitives.withWarmCells_call_other,
  `CertiLean.CompCert.V318.Concrete.Runtime.OnceStatics.Warm.transport,
  `CertiLean.CompCert.V318.Concrete.Runtime.OnceStatics.warm_nil,
  `CertiLean.CompCert.V318.Concrete.Runtime.OnceStatics.decode_encode_int64_of_object,
  `CertiLean.CompCert.V318.Concrete.Runtime.OnceStatics.warm_singleton_of_stores,
  `CertiLean.EmitC.OnceHeaderClight.onceFunction_type,
  `CertiLean.EmitC.OnceExecution.WarmBodyExecution.stateEvaluation,
  `CertiLean.EmitC.OnceExecution.WarmBodyExecution.conditionEvaluation,
  `CertiLean.EmitC.OnceExecution.WarmBodyExecution.slotEvaluation,
  `CertiLean.EmitC.OnceExecution.WarmBodyExecution.steps,
  -- the Clight1 `lean_obj_once` that a unit with a once cell defines, its warm
  -- call in the concrete model, and the step lemma of the once read at `LocatedRecursiveWith`
  -- under `RootFrame.OnceFilled` (CertiLean/Runtime/Header/Once.lean, OnceClight1.lean,
  -- CertiLean/ToClight/Function.lean, CertiLean/Simulation/Concrete/Body/OnceReadLet.lean)
  `CertiLean.EmitC.OnceHeaderClight.clight1Function_type,
  `CertiLean.EmitC.ToClight.exists_of_mem_onceDefinitions,
  `CertiLean.CompCert.V318.Concrete.Runtime.clight1OnceWarm_callReturn,
  `CertiLean.CompCert.V318.Concrete.Runtime.RootFrame.OnceFilled.of_warm,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.onceReadLet,
  -- the once read at the slot type of every IR type with a once read: the slot
  -- chunk of a stored value is the access mode of the slot type, the lowering of the read at
  -- that type, and the read of a stored value by the warm primitives
  -- (CertiLean/Simulation/Concrete/Body/OnceReadLet.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedValueType.accessMode_slotChunk,
  `CertiLean.CompCert.V318.Concrete.Runtime.typedOnceReadLowering,
  `CertiLean.Runtime.Primitives.withWarmCells_call_eq,
  -- the slot of an object is read as a 64-bit word
  -- (CertiLean/Simulation/Concrete/Body/OnceRead.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.OnceStatics.slotChunk_of_isObject,
  -- the `int (void)` process entry: its body agrees with the emitted `main` except the
  -- direct call of `run_main`, its lowering has CompCert's entry type, and the program with it at
  -- a fresh identifier as `main` keeps every other definition
  -- (CertiLean/EmitC/ZeroParameterMain.lean)
  `CertiLean.EmitC.EntryPointClight.mainDefinition_body_agree,
  `CertiLean.EmitC.EntryPointClight.lowerFunction_zeroParameterMain,
  `CertiLean.EmitC.EntryPointClight.zeroParameterProgram_main,
  `CertiLean.EmitC.EntryPointClight.zeroParameterProgram_lookup_of_ne,
  -- the constructor header relation in two storage modes, a freeable heap block
  -- or a persistent (uncounted, readable, read-only count word) static, with the lemmas that
  -- carry the mode through agreement, stores and count changes; the writable constructor block
  -- of a freeable block; and every constructor object related at the initial memory is
  -- uncounted (CertiLean/Runtime/Concrete/Ctor.lean, CertiLean/Simulation/Concrete/Heap/
  -- Boundary.lean, CertiLean/Simulation/Concrete/Body/GroundInitialHeap.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.ConstructorStorage.of_rangePermission_eq,
  `CertiLean.CompCert.V318.Concrete.Runtime.ConstructorStorage.ofAgreesAt,
  `CertiLean.CompCert.V318.Concrete.Runtime.ConstructorStorage.store,
  `CertiLean.CompCert.V318.Concrete.Runtime.ConstructorStorage.withReferences,
  `CertiLean.CompCert.V318.Concrete.Runtime.ConstructorStorage.storeCount,
  `CertiLean.CompCert.V318.Concrete.Runtime.ConstructorStorage.freeable_of_ne_uncounted,
  `CertiLean.CompCert.V318.Concrete.Runtime.ConstructorStorage.freeable_of_countWritable,
  `CertiLean.CompCert.V318.Concrete.Runtime.constructorBlock_validAccess,
  `CertiLean.CompCert.V318.Concrete.Runtime.ConstructorHeaderRelation.uncounted_of_initialMemory,
  `CertiLean.CompCert.V318.Concrete.Runtime.AllocationStateRelation.uncounted_of_initialMemory,
  -- the permissions that initial memory gives a global variable (read-only for
  -- a const variable), the packed header word of a fitting header, and the persistent
  -- constructor relation of every const `lean_ctor_object` static of a certificate that
  -- `persistentConstructor?` accepts (CertiLean/Simulation/Concrete/Body/GroundPersistent.lean)
  `CertiLean.CompCert.V318.Concrete.Global.hasPermission_allocateGlobal_variable,
  `CertiLean.CompCert.V318.Concrete.Global.initialMemory_hasPermission_variable,
  `CertiLean.CompCert.V318.Concrete.Global.initialMemory_readonly_variable,
  `CertiLean.CompCert.V318.Concrete.Runtime.packedConstructorHeader_eq_ofNat,
  `CertiLean.CompCert.V318.Concrete.Runtime.constructorBlockBytes_words,
  `CertiLean.EmitC.ToClight.lowerGlobalDefinition_readonly,
  `CertiLean.EmitC.ToClight.ObjectHeader.fits_of_ofInitializer?,
  `CertiLean.EmitC.ToClight.GroundObject.constructor_fits,
  `CertiLean.EmitC.Program.Certificate.groundConstructorObject_headerRelation,
  `CertiLean.EmitC.Program.Certificate.persistentConstructor?_headerRelation,
  -- the Clight arguments of the ground routes: the casts to the C parameter types
  -- of parameters that pass the entry check of the callee route fix related values, and the
  -- read-and-return claim on immediate arguments, from the initial memory to the pointer to the
  -- block of the ground string object (CertiLean/EndToEnd/Closing/GroundArguments.lean)
  `CertiLean.EndToEnd.Closing.CalleeParameterReady.canonicalFor,
  `CertiLean.EndToEnd.argumentsCasted_of_calleeParametersReady,
  `CertiLean.EndToEnd.GroundReadReturnFrom.immediates,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.parametersReady,
  `CertiLean.EndToEnd.GroundStringInitialRuns.immediates,
  -- constructor statics on the ground route: the source state of static objects
  -- and its relation to a memory that represents them (Body/Ground.lean), the flat constructor
  -- statics whose fields are boxed scalars and their blocks in the initial memory
  -- (Body/GroundConstructor.lean), and the claim with their objects
  -- (CertiLean/EndToEnd/Closing/GroundConstructor.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.GroundStatics.initialSourceOf_heap,
  `CertiLean.CompCert.V318.Concrete.Runtime.AllocationStateRelation.ofInitialObjects,
  `CertiLean.EndToEnd.Closing.Input.findSymbol_pointerTarget,
  `CertiLean.CompCert.V318.Concrete.Global.getElem?_of_mapM_eq_some,
  `CertiLean.EmitC.ToClight.persistentConstructor?_eq_some,
  `CertiLean.EmitC.ToClight.flatConstructor?_eq_flatObject,
  `CertiLean.EmitC.ToClight.exists_of_flatConstructorStatics,
  `CertiLean.EmitC.Program.Certificate.flatConstructor?_blockRelation,
  `CertiLean.EmitC.Program.Certificate.persistentConstructor?_blockRelation,
  `CertiLean.EmitC.ToClight.constructorObject?_eq_some,
  `CertiLean.EndToEnd.GroundConstructorInitialRefines.groundInitialRefines,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.groundConstructorInitialRefines,
  -- memory operations keep a block without write permission
  -- (CertiLean/CompCert/V318/Concrete/Memory/Frame.lean)
  `CertiLean.CompCert.V318.Concrete.Memory.State.store_agreesAt_of_not_writable,
  `CertiLean.CompCert.V318.Concrete.Memory.State.storeBytes_agreesAt_of_not_writable,
  `CertiLean.CompCert.V318.Concrete.Memory.State.free_agreesAt_of_not_freeable,
  -- `lean_box_uint32` as a payload of the generated runtime: its calls are
  -- functional (CertiLean/Simulation/Concrete/Data/GeneratedRuntime.lean), the closed external
  -- list with it (CertiLean/Source/Claim/ObjectCall.lean), and boxed `Char` results
  -- (CertiLean/Source/Claim/Image.lean); level 3 for an `Option UInt32` argument over
  -- `IsScalarRuntimeLayer.extend base` (CertiLean/Source/Claim/Object.lean), and the level-3
  -- claim that certify now gives `getOr0` (an `Option UInt32` argument whose field it reads,
  -- `EndToEnd.GetOr0.Source`)
  `CertiLean.EndToEnd.GetOr0.getOr0.certified.total,
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarBoxingRuntimeLayer.Call.functional_uint32,
  `CertiLean.Source.Claim.payloadExternals_cons_boxUInt32,
  `CertiLean.Source.Claim.Encoding.char,
  `CertiLean.Source.Claim.isScalar_externalsFunctional,
  `CertiLean.Source.Claim.isScalarCheck,
  `CertiLean.Source.Claim.isScalarExternals_of_check,
  `CertiLean.Source.Claim.totalCorrect_of_objectReturns,
  `CertiLean.Source.Claim.totalCorrect_of_objectRefines_denote,
  -- the level-3 claim that certify now gives `isSome'` (an `Option UInt32`
  -- argument, `EndToEnd.IsSome.Source`)
  `CertiLean.EndToEnd.IsSome.isSome'.certified.total,
  -- the read-only blocks across a Clight run: memory operations, the runtime
  -- layers and the Clight steps preserve the blocks without writable byte, and the block of a
  -- `const` global has none in the initial memory (CertiLean/CompCert/V318/Concrete/Memory/
  -- Frame.lean, CertiLean/Simulation/Concrete/Body/GroundFrame.lean)
  `CertiLean.CompCert.V318.Concrete.Memory.State.PreservesExistingBlocks.preservesReadOnlyBlocks,
  `CertiLean.CompCert.V318.Concrete.Memory.State.preservesReadOnlyBlocks_assignLocation,
  `CertiLean.CompCert.V318.Concrete.Memory.State.preservesReadOnlyBlocks_freeList,
  `CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.preservesReadOnlyBlocks_extend,
  `CertiLean.CompCert.V318.Concrete.Runtime.preservesReadOnlyBlocks_dataRuntime,
  `CertiLean.CompCert.V318.ClightSemantics.Step.preservesReadOnlyBlocks,
  `CertiLean.CompCert.V318.ClightSemantics.Steps.preservesReadOnlyBlocks,
  `CertiLean.CompCert.V318.Concrete.Global.BytesReadback.of_steps,
  `CertiLean.CompCert.V318.Concrete.Global.initialMemory_hasPermission_writable_readonly,
  `CertiLean.EmitC.Program.Certificate.hasPermission_writable_of_const,
  -- the ground string claims keep the bytes of each static across every run over
  -- a runtime that preserves the read-only blocks (CertiLean/EndToEnd/Closing/GroundString.lean)
  `CertiLean.EndToEnd.dispatcher_preservesReadOnlyBlocks,
  -- the run of a body that cases on a parameter and returns the static of the
  -- selected arm, and the call of its Clight function on immediate arguments under the constructor
  -- claim (CertiLean/EndToEnd/Closing/GroundRun.lean, GroundArguments.lean)
  `CertiLean.EndToEnd.casesReturn?_run,
  `CertiLean.EndToEnd.GroundCallRefinesFrom.groundReturnAt,
  `CertiLean.EndToEnd.GroundCallRefinesFrom.groundReturnAt_cases,
  `CertiLean.EndToEnd.GroundReturnAt.immediates,
  `CertiLean.EndToEnd.GroundConstructorInitialRefines.casesImmediates,
  -- the once read on the callee route: the LP64 identifiers of `lean_obj_once`, the
  -- kernel check of a once read by name lookups, and the refinement of a callee whose body reads
  -- one closed term through `lean_obj_once` under `OnceStatics.Warm`
  -- (CertiLean/EndToEnd/Closing/Once.lean); the warm premise at a populated root frame
  -- for a heap object (tests/CertiLeanTest/Certify/OnceRead.lean)
  `CertiLean.EndToEnd.lp64OnceIds_separated,
  `CertiLean.EndToEnd.lp64OnceIds_stateOffset,
  `CertiLean.EndToEnd.Closing.Input.of_onceReadCheck,
  `CertiLeanTest.Certify.OnceRead.onceHeap_warm,
  `CertiLeanTest.Certify.OnceRead.onceHeap_filled,
  -- the callee refinement in every runtime interface
  -- (CertiLean/EndToEnd/Closing/Callee.lean), the profile of the callee route's validator in
  -- every runtime interface (CertiLean/Tactic/Body/Profile.lean), the total of a closed body
  -- over related arguments (CertiLean/Source/Claim/ScalarCall.lean), and at immediate
  -- arguments, tagged `Nat` values among them (CertiLean/Source/Claim/ImmediateCall.lean)
  `CertiLean.EndToEnd.ModuleCallRefinesAt,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.callRefines_linked_at,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyProfile.everyRuntime,
  `CertiLean.Source.Claim.totalCorrect_of_relatedCallRuns,
  `CertiLean.Source.Claim.totalCorrect_of_closedBody_related,
  -- the constructor literals of the statics and the run of a cases body on
  -- immediate arguments in the claim of the ground route: the core run from a placed world, the
  -- objects of the constructor statics with the global each is read from, the kernel check of
  -- the constructor literals of the recorded declarations, and `GroundConstructorInitialRuns`
  -- (CertiLean/EndToEnd/Closing/GroundArguments.lean, GroundConstructor.lean,
  -- GroundLiteral.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedRuntime.preservesReadOnlyBlocks,
  `CertiLean.EndToEnd.preservesReadOnlyBlocks_empty,
  `CertiLean.EndToEnd.RunsKeepBytes.generatedRuntime,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedConstructorBlockRelation.of_preservesReadOnlyBlocks,
  `CertiLean.EmitC.Program.Certificate.flatConstructor?_notWritable,
  `CertiLean.EndToEnd.runsKeepConstructor_of_flatConstructor?,
  `CertiLean.EndToEnd.RunsKeepConstructor.generatedRuntime,
  `CertiLean.EndToEnd.GroundCallRefinesFrom.casesImmediates,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.groundConstructorObjects,
  `CertiLean.EndToEnd.eq_of_isConstructorLiteralObject,
  `CertiLean.EndToEnd.Closing.Input.of_constructorLiteralCheck,
  `CertiLean.EndToEnd.GroundConstructorInitialRuns.groundConstructorInitialRefines,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.groundConstructorInitialRuns,
  -- Constructor literals as the constructor statics whose fields are boxed scalars, and their
  -- objects (CertiLean/EndToEnd/Closing/GroundLiteral.lean)
  `CertiLean.EndToEnd.constructorLiteral?_eq_some,
  `CertiLean.EndToEnd.constructorStaticObject_scalar,
  -- the read-only blocks at every generated runtime over a base that
  -- preserves them, the bytes of the string statics and the objects of the constructor statics
  -- kept by every run over such a runtime (CertiLean/EndToEnd/Closing/GroundString.lean,
  -- the totals on an input image of an `Option UInt32` and scalar or tagged
  -- arguments, in every runtime interface on the callee route and over the dispatcher on the
  -- module route (CertiLean/Source/Claim/ImageCall.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.ImageValue.generatedValueType_source,
  `CertiLean.CompCert.V318.Concrete.Runtime.HeapImage.cast_target,
  `CertiLean.Source.Claim.argumentsRelation_imageArguments,
  `CertiLean.Source.Claim.totalCorrect_of_imageCallRuns,
  `CertiLean.Source.Claim.totalCorrect_of_closedBody_images,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.totalCorrect_of_images,
  -- level 3 in every runtime interface from the runs of the silent runtime with the
  -- continuation `stop` (CertiLean/Source/Claim/TotalNat.lean), the call run of a closed body
  -- from its readback equation (CertiLean/Source/Claim/ScalarCall.lean), and the total of a
  -- closed body from its refinement in the silent runtime, on immediate arguments with a scalar
  -- or a tagged `Nat` result (CertiLean/Source/Claim/ImmediateCall.lean)
  `CertiLean.Source.Claim.totalCorrect_of_silentStopRuns,
  `CertiLean.Source.Claim.callRun_of_closedBody,
  `CertiLean.Source.Claim.totalCorrect_of_silentClosedBody,
  `CertiLean.Source.Claim.holds_of_valueRelation_tagged,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.totalCorrect_of_silentImmediates,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.totalCorrect_of_silentNatImmediates,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.totalCorrect_of_silentTaggedImmediates,
  -- the cold path of a once cell: the contract of `lean_obj_once_cold`, the
  -- `lean_mark_persistent` memory effect keeps the global blocks, a cold transition leaves the
  -- cell warm with the initializer's value, and a cold call whose initializer refines the source
  -- run of the closed term ends warm with the slot representing the source value, and the cold
  -- branch of the Clight1 `lean_obj_once` calls `lean_obj_once_cold` and returns its result;
  -- stores and the marking keep the local-allocation invariant, and a call of the Clight1
  -- `lean_obj_once` from a cold cell returns the word of the source value in a warm memory
  -- (CertiLean/Simulation/Concrete/Body/OnceCold.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.AllocationStateRelation.storeReserved,
  `CertiLean.CompCert.V318.Concrete.Runtime.OnceCellUnlocked.ofAgreesAt,
  `CertiLean.CompCert.V318.Concrete.Runtime.OnceCellUnlocked.of_store_zero,
  `CertiLean.CompCert.V318.Concrete.Runtime.OnceColdRuntimeLayer.Call.onceCellUnlocked,
  `CertiLean.CompCert.V318.Concrete.Runtime.OnceColdRuntimeLayer.InitSilent.of_trace_eq,
  `CertiLean.CompCert.V318.Concrete.Runtime.MarkPersistentMemory.agreesAt,
  `CertiLean.CompCert.V318.Concrete.Runtime.OnceColdRuntimeLayer.call_extend,
  `CertiLean.CompCert.V318.Concrete.Runtime.OnceStatics.warm_of_cold,
  `CertiLean.CompCert.V318.Concrete.Runtime.OnceColdRuntimeLayer.Call.cold_warm_of_callRun,
  `CertiLean.CompCert.V318.Concrete.Runtime.MarkPersistentMemory.localAllocationInvariant,
  `CertiLean.CompCert.V318.Concrete.Runtime.OnceColdRuntimeLayer.clight1OnceCold_callReturn,
  -- the memory walk of `lean_mark_persistent` follows the source walk, and every
  -- run of it is a sequence of `m_rc = 0` stores outside the global blocks; the once read of a cold
  -- or warm cell with the source read `ClosedConstantRead`
  -- (CertiLean/Simulation/Concrete/Body/OnceMark.lean, Body/OnceCold.lean)
  `CertiLean.Runtime.MarkPersistentRun.memoryRun,
  `CertiLean.CompCert.V318.Concrete.Runtime.MarkPersistentMemoryRun.markPersistentMemory,
  `CertiLean.CompCert.V318.Concrete.Runtime.OnceStatics.Warm.coldOrWarm,
  `CertiLean.CompCert.V318.Concrete.Runtime.OnceColdRuntimeLayer.clight1Once_closedConstantRead,
  -- every once cell is cold in the initial memory, and cold-or-warm passes to a
  -- memory that preserves the reserved blocks (Body/OnceCold.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.OnceStatics.ColdOrWarm.transport,
  `CertiLean.CompCert.V318.Concrete.Runtime.OnceStatics.coldOrWarm_initialMemory,
  -- the kernel's check of the slot and cell definitions of a once table gives the
  -- cold initial memory (Body/OnceCold.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.OnceStatics.eq_initializerData_of_isCellInitializer,
  `CertiLean.CompCert.V318.Concrete.Runtime.OnceStatics.coldOrWarm_initialMemory_of_cellsDefinedCheck,
  -- the warm path of the once read at a slot type (Header/OnceClight1.lean,
  -- Body/OnceReadLet.lean)
  `CertiLean.EmitC.OnceExecution.Clight1TypedWarmExecution.steps,
  `CertiLean.CompCert.V318.Concrete.Runtime.clight1TypedOnceWarm_callReturn,
  `CertiLean.CompCert.V318.Concrete.Runtime.typedOnceReadArguments_evaluation,
  `CertiLean.CompCert.V318.Concrete.Runtime.typedOnceReadStatement_warm,
  `CertiLean.CompCert.V318.Concrete.Runtime.typedOnceResolution,
  -- the lock word of a once cell: a store into a reserved block keeps the relation,
  -- the cell stays unlocked in an agreeing memory and after the release store, every call of the
  -- `lean_obj_once_cold` contract starts and ends unlocked, and every function is a silent
  -- initializer when every trace is the empty one
  -- the entry premises of `LocatedRecursiveWith` are a list parameter; adding entry
  -- premises at the end keeps a simulation (Simulation/Concrete/Recursive.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.withEntryPremises_append,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.append_entryPremises,
  -- the general entry (CertiLean/EndToEnd/Entry.lean): appending a definition under
  -- a fresh name is the identity step relocation, a run to an integer return moves along it to a
  -- final state, and the `int (void)` entry that calls a function with a `Returns` fact on fixed
  -- scalars runs from every initial state of the program with it appended to the final state
  -- with the result, at every checked program and runtime interface
  `CertiLean.CompCert.V318.Concrete.StepRelocation.ofAppend,
  `CertiLean.CompCert.V318.Concrete.StepRelocation.finalState_of_steps,
  `CertiLean.EndToEnd.ofProgram_zeroParameterProgram,
  `CertiLean.EndToEnd.scalarValue_canonical,
  `CertiLean.EndToEnd.evalExprList_scalarConstant,
  `CertiLean.EndToEnd.entryProgram_runs,
  -- the refinement of a module in any runtime interface, from ready callees there
  -- (Closing/Module.lean); `moduleCallRefines_linked` is its instance at `EndToEnd.dispatcher`
  `CertiLean.EndToEnd.Closing.moduleCallRefines_linked_at,
  -- release frees from byte -8 (CompCert's `extcall_free_sem`): `free`
  -- reads the size word at -8 and frees [-8, size) (Memory/Lemmas.lean); after `malloc` it gives
  -- back the memory with the block's permissions removed on [-8, size); constructor and closure
  -- blocks hold the size word and are freeable on [-8, size)
  `CertiLean.CompCert.V318.Concrete.Memory.State.mallocFree_eq_free,
  `CertiLean.CompCert.V318.Concrete.Memory.State.mallocFree_of_load,
  `CertiLean.CompCert.V318.Concrete.Memory.State.mallocFree_eq_clearRange,
  `CertiLean.CompCert.V318.Concrete.Memory.State.mallocFree_malloc,
  `CertiLean.CompCert.V318.Concrete.Memory.State.load_malloc,
  `CertiLean.CompCert.V318.Concrete.Runtime.ConstructorStorage.mallocFree_exists,
  `CertiLean.CompCert.V318.Concrete.Runtime.ConstructorStorage.sizeWord_of_countWritable,
  `CertiLean.CompCert.V318.Concrete.Runtime.closureAllocationMemory_sizeWordRead,
  -- the extern table keyed by C function (Source/Extern.lean): each alias agrees
  -- with its extern, and a primitive step at an alias is the step at its extern and back
  `CertiLean.Source.externTable_agree,
  `CertiLean.Source.canonical_eq_or_mem,
  `CertiLean.Source.Model.Prim.of_canonical,
  `CertiLean.Source.Model.Prim.toCanonical,
  -- the cold paths of the scalar once reads in the contract of the once cold
  -- path, and every call of the contract leaves its cell warm (Body/OnceCold.lean)
  `CertiLean.EmitC.OnceHeaderClight.ScalarOnceKind.mem_scalarColdPaths,
  `CertiLean.CompCert.V318.Concrete.Runtime.OnceColdRuntimeLayer.Call.rewarm,
  -- the Clight-level cold read of the once read at every slot type: the cold body
  -- execution and its steps at a typed slot, the entry of the typed Clight1 once read, and the
  -- call of a scalar once read from a cold, unlocked cell with a silent initializer that refines
  -- the closed term, one theorem for every kind of `ScalarOnceKind` (Body/OnceCold.lean)
  `CertiLean.EmitC.OnceExecution.Clight1CellStateExecution.conditionEvaluation,
  `CertiLean.EmitC.OnceExecution.Clight1TypedColdExecution.steps,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedValueType.slotChunk_eq_chunk,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedValueType.mem_scalarColdPaths,
  `CertiLean.CompCert.V318.Concrete.Runtime.OnceStatics.Warm.restrict_singleton,
  `CertiLean.CompCert.V318.Concrete.Runtime.OnceColdRuntimeLayer.clight1TypedOnce_entry,
  `CertiLean.CompCert.V318.Concrete.Runtime.OnceColdRuntimeLayer.clight1TypedOnceCold_steps,
  `CertiLean.CompCert.V318.Concrete.Runtime.OnceColdRuntimeLayer.Call.scalarCold_warm_of_callRun,
  `CertiLean.CompCert.V318.Concrete.Runtime.OnceColdRuntimeLayer.clight1ScalarOnceCold_callReturn,
  -- a block with a permission for a chunk has it for every smaller aligned chunk inside it, and
  -- the slot chunk of every stored value takes at most 8 bytes, for the cold cells of
  -- `OnceStatics.ColdOrWarm` at every slot type (Body/OnceCold.lean)
  `CertiLean.CompCert.V318.Concrete.Memory.State.validAccess_of_subrange,
  `CertiLean.CompCert.V318.Concrete.Runtime.OnceStatics.chunkSize_slotChunk_le,
  -- `Returns` at one runtime interface (`ReturnsAt`), the quantifier step from
  -- `Inline.Computes` (Refinement.lean), the entry run at one runtime (Entry.lean), and the
  -- result of a call that returns as the Lean definition applied, from level 2/3 (Claim.lean)
  `CertiLean.EndToEnd.returns_iff_forall_returnsAt,
  `CertiLean.EndToEnd.ReturnsAt.of_computes,
  `CertiLean.EndToEnd.Returns.of_computes,
  `CertiLean.Source.Claim.clightSystem_ends_of_returning_stop,
  `CertiLean.EndToEnd.ReturnsAt.rep_of_partialCorrect,
  `CertiLean.EndToEnd.ReturnsAt.of_totalCorrect,
  `CertiLean.EndToEnd.Returns.of_totalCorrect,
  -- the return from every call continuation (`ReturnsAtCalls`) of a total, and the
  -- entry run from it
  `CertiLean.EndToEnd.ReturnsAt.atCalls,
  `CertiLean.EndToEnd.ReturnsAtCalls.of_totalCorrect,
  `CertiLean.Source.Claim.clightSystem_steps_of_ends,
  `CertiLean.EndToEnd.entryProgram_runs_atCalls,
  -- the generated runtime over a runtime that has the closure
  -- and data rules as calls is that runtime (Runtime/Includes.lean), so the generated runtime meets
  -- the helper contracts at every external function (`IncludesOn.generatedRuntime`,
  -- Runtime/IncludesOn.lean), and the transport of `ReturnsAtCalls` to every runtime that meets
  -- them (Refinement.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureRuntimeLayer.includes_generatedRuntime,
  -- the entry run at the cast of the result to `int` (the low 32 bits of
  -- a 64-bit result)
  `CertiLean.EndToEnd.entryProgram_runs_atCalls_of_cast,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedRuntime.eq_of_includes,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedRuntime.IncludesOn.generatedRuntime,
  `CertiLean.EndToEnd.ReturnsAtCalls.of_generatedRuntime,
  -- the return from every continuation from the return from every call
  -- continuation (Runtime/ReturnsAt.lean: `Steps.rebase_returning`, rebasing a run onto any
  -- continuation), so a scalar total at every runtime interface gives `Returns`; the entry run as
  -- one def (`RunsToFinal`, Entry.lean)
  `CertiLean.CompCert.V318.ClightSemantics.Steps.rebase_returning,
  `CertiLean.EndToEnd.ReturnsAt.of_atCalls,
  `CertiLean.EndToEnd.Returns.of_forall_returnsAtCalls,
  `CertiLean.EndToEnd.RunsToFinal,
  -- the conclusion of the three entry theorems as one def (`EntryRuns`, Entry.lean)
  `CertiLean.EndToEnd.EntryRuns,
  -- the shared premise of the refinement theorems of the callee and line routes
  -- (Closing/Callee.lean)
  `CertiLean.EndToEnd.Closing.Input.BodyReady,
  -- the comparisons `decEq`, `decLt` and `decLe` of the signed integer types against
  -- their `lean.h` bodies, and the injectivity of the sign extension (Tactic/Header/SignedCompare.lean)
  `BitVec.signExtend_inj,
  `CertiLean.Tactic.Header.Int8.computes_decEq,
  `CertiLean.Tactic.Header.Int8.computes_decLt,
  `CertiLean.Tactic.Header.Int8.computes_decLe,
  `CertiLean.Tactic.Header.Int16.computes_decEq,
  `CertiLean.Tactic.Header.Int16.computes_decLt,
  `CertiLean.Tactic.Header.Int16.computes_decLe,
  `CertiLean.Tactic.Header.Int32.computes_decEq,
  `CertiLean.Tactic.Header.Int32.computes_decLt,
  `CertiLean.Tactic.Header.Int32.computes_decLe,
  `CertiLean.Tactic.Header.Int64.computes_decEq,
  `CertiLean.Tactic.Header.Int64.computes_decLt,
  `CertiLean.Tactic.Header.Int64.computes_decLe,
  -- the claim of a body that reads a scalar once cell from a cold or warm caller
  -- world, under the premise `OnceInitRefines` of the initializer (Closing/OnceCold.lean), its
  -- `let` step (Body/OnceColdReadLet.lean) and the callee run at a smaller kept frame
  `CertiLean.CompCert.V318.Concrete.Runtime.typedOnceReadStatement_of_call,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.onceColdReadLet,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.onceReadLet_of_call,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.onceObjectReadLet,
  `CertiLean.CompCert.V318.Concrete.Memory.State.PreservesReservedBlocks.keptCells,
  -- the object once read of a body (Closing/OnceObjectCold.lean)
  `CertiLean.EndToEnd.Closing.Input.objectOnceColdMember,
  `CertiLean.EndToEnd.Closing.Input.ObjectColdRead.located,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.onceObjectCallRefines,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.onceObjectInitCallRefines,
  `CertiLean.EndToEnd.OnceCellsCallRefines.initial,
  -- the claim of a body that reads a scalar once cell from a cold or warm caller
  -- world, under the premise `OnceInitRefines` of the initializer (Closing/OnceCold.lean), its
  -- `let` step (Body/OnceColdReadLet.lean) and the callee run at a smaller kept frame
  `CertiLean.Runtime.Primitives.withOnceCells_call_stored,
  `CertiLean.Runtime.Primitives.withOnceCells_call_cold,
  `CertiLean.Runtime.Primitives.withOnceCells_call_other,
  `CertiLean.Runtime.Primitives.withOnceCells_none,
  `CertiLean.Runtime.MarkPersistentRun.locals_eq,
  `CertiLean.Runtime.MarkPersistent.locals_eq,
  `CertiLean.Runtime.Primitives.withOnceCells_reads,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedCallee.callRun_kept,
  `CertiLean.EndToEnd.Closing.Input.scalarOnceColdMember,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.onceColdCallRefines,
  -- The cold claim at the initial memory of a certify input: its entry state and the claim
  -- `OnceInitialRefines` from `OnceColdCallRefines`, also at the chunks of the scalar reads of
  -- certify's claim `refines_initial` (Closing/OnceInitial.lean)
  `CertiLean.EndToEnd.Closing.Input.onceInitialWorld,
  `CertiLean.EndToEnd.OnceInitialWith.of_cellsDefinedCheck,
  `CertiLean.EndToEnd.OnceColdCallRefines.initial,
  `CertiLean.EndToEnd.Closing.Input.ScalarColdRead.slotChunk_eq_of_mem,
  `CertiLean.EndToEnd.OnceColdCallRefines.initial_of_reads,
  -- the profile under which the once route of certify validates the body after a
  -- scalar once read for the cold claim (Closing/OnceCold.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyProfile.onceCold,
  -- the helper contracts of the generated runtime at the external functions of a
  -- set `E` only (`GeneratedRuntime.IncludesOn`, Runtime/IncludesOn.lean), the transport of a run
  -- that calls only external functions of `E` to such a runtime, and `ReturnsAtCalls` moved by it
  -- (Refinement.lean); `wrapOf` at every runtime with the contracts at the three external
  -- functions it calls (WrapOf/IncludesFor.lean); the generated runtime cut down to `E` meets them
  -- at `E` (`GeneratedRuntime.restrict`), and `wrapOf` runs at the one cut down to its three
  `CertiLean.CompCert.V318.ClightSemantics.ExternalCallsState.steps_externalIn,
  `CertiLean.CompCert.V318.ClightSemantics.Steps.withGlobalsOn,
  `CertiLean.CompCert.V318.Concrete.Steps.ofRuntimeExtensionOn,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedRuntime.Steps.of_includesOn,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedRuntime.Steps.of_includesOn_returning,
  `CertiLean.EndToEnd.ReturnsAtCalls.of_includesOn,
  -- the external functions that a set of functions calls, computed from their
  -- Clight bodies (Runtime/CalledExternals.lean), and the three of `wrapOf` as that set; no
  -- global variable of `wrapOf`'s program is volatile (the premise of the `lean_ctor_set` contract)
  `CertiLean.Source.Claim.externalCallsClosed_of_callsClosedCheck,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedRuntime.Steps.of_callsClosedCheck,
  `CertiLean.EndToEnd.WrapOf.checked_variables_not_volatile,
  `CertiLean.EndToEnd.WrapOf.wrapOfReturns_some_of_includesFor,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedRuntime.externalCall_withCalls,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedRuntime.includesOn_restrict,
  `CertiLean.EndToEnd.WrapOf.wrapOfReturns_some_restrict,
  -- the certified bodies with a table of the once cells they read
  -- (`CalleeBodyReadyWith`, Body/Ready.lean), their framed simulation (Body/Callee.lean) and the
  -- warm claim of a body over every once cell it reads, anywhere in it (Closing/Once.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.CalleeBodyReadyWith.framedLocatedRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.CalleeBodyReadyWith.withWarmCells,
  `CertiLean.CompCert.V318.Concrete.Runtime.OnceStatics.stored_of_mem,
  `CertiLean.CompCert.V318.Concrete.Runtime.OnceStatics.exists_mem_of_stored,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.onceCellsCallRefines,
  -- the validator's node `once i` and certify's once route at the table of the once
  -- reads of a body (Body/Validate.lean, Closing/OnceCold.lean), at two first targets
  -- (tests/CertiLeanTest/Certify/OnceCells.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyModule.checkOnceRead_sound,
  `CertiLean.EndToEnd.Closing.Input.of_onceCellsCheck,
  `CertiLean.EndToEnd.Closing.Input.onceTarget,
  `CertiLeanTest.Certify.OnceCells.boolToInt_refines,
  `CertiLeanTest.Certify.OnceCells.signal_refines,
  -- the body `return a1*a2;` of `lean_usize_mul` at `size_t` computes `USize.mul`
  -- under `System.Platform.numBits = 64` (Tactic/Header/Unsigned.lean, its row in
  -- Tactic/Header/USize.lean, the word lemma in Tactic/Header/Word.lean), and the row bodies of
  -- `USize` from the `size_t` words (Simulation/Concrete/Call/Rows.lean); a family of rows for
  -- 64-bit targets only
  `CertiLean.Tactic.Header.UIntType.computes_sizeMul,
  `CertiLean.Tactic.Header.USize.computes_mul,
  `CertiLean.Tactic.Header.USize.toUInt64_mul,
  `CertiLean.CompCert.V318.Concrete.Runtime.Header.computes_of_toUSize,
  `CertiLean.CompCert.V318.Concrete.Runtime.Header.computes_of_toUSize₂,
  -- the comparisons of `ISize`, the bodies of `lean_int64_dec_*` on the `size_t`
  -- words, under `System.Platform.numBits = 64`, from those of `Int64` at `ISize.toInt64`
  -- (Tactic/Header/SignedCompare.lean); a family of rows for 64-bit targets only
  `ISize.toInt64_inj,
  `CertiLean.Tactic.Header.ISize.toUSize_toUInt64,
  `CertiLean.Tactic.Header.ISize.computes_of_toInt64,
  `CertiLean.Tactic.Header.ISize.computes_decEq,
  `CertiLean.Tactic.Header.ISize.computes_decLt,
  `CertiLean.Tactic.Header.ISize.computes_decLe,
  -- the `int (void)` entry that calls a function and returns an
  -- expression runs to its result from every initial state, the one that returns a tagged scalar
  -- field of the object the call returns (Runtime/FieldEntry.lean), and the field entry of
  -- `wrapOf` at every runtime with the contracts at its three external functions
  -- (WrapOf/IncludesFor.lean)
  `CertiLean.CompCert.V318.Concrete.Memory.dereference_full_of_accessMode,
  `CertiLean.EndToEnd.entryProgram_runs_with,
  `CertiLean.EndToEnd.entryProgram_runs_field,
  `CertiLean.EndToEnd.WrapOf.wrapOfEntry_runs,
  -- the `int (void)` entry that calls a function on argument expressions and returns
  -- an expression runs to its result from every initial state (EndToEnd/Entry.lean);
  -- `entryProgram_runs_atCalls_of_cast` and `entryProgram_runs_with` are its instances
  `CertiLean.EndToEnd.entryProgram_runs_on,
  -- the explicit-boxing simulation packages: the full-call, partial-application, object-result
  -- closure-application and reuse packages from the one direct-result construction
  -- `ExplicitDirectLetSimulation.of_step`, the two closure branches from the shared step
  -- `closureApplyStep_exists` (Passes/Boxing/Calls.lean), and the retained erased,
  -- object-projection and reset declarations (Passes/Boxing/Lets.lean)
  `CertiLean.Runtime.ExplicitDirectLetSimulation.of_step,
  `CertiLean.Runtime.ExplicitArgsPlan.CallReady.fullApplyDirectSimulation_exists,
  `CertiLean.Runtime.ExplicitArgsPlan.ConstructorReady.partialApplySimulation_exists,
  `CertiLean.Runtime.ExplicitArgsPlan.ConstructorReady.closureApplyStep_exists,
  `CertiLean.Runtime.ExplicitArgsPlan.ConstructorReady.closureApplyDirectSimulation_exists,
  `CertiLean.Runtime.ExplicitArgsPlan.ConstructorReady.reuseSimulation_exists,
  `CertiLean.Runtime.erasedSimulation,
  `CertiLean.Runtime.objectProjectionSimulation_exists,
  `CertiLean.Runtime.resetSimulation_exists,
  -- the results whose conclusion is an existential, an
  -- equivalence, a structure or a simulation fact that no other theorem states, with
  -- their statements and helpers, the derivable ones as corollaries
  `CertiLean.CompCert.V318.Clight.CompositeDefinition.beq_self,
  `CertiLean.CompCert.V318.Clight.Fundef.linkCheck_of_isSome_link?,
  `CertiLean.CompCert.V318.Clight.GlobDef.linkCheck_of_isSome_link?,
  `CertiLean.CompCert.V318.Clight.GlobVar.linkCheck_of_isSome_link?,
  `CertiLean.CompCert.V318.Clight.Member.beq_self,
  `CertiLean.CompCert.V318.Clight.ProgramInput.linkInPlace?_eq_none_iff,
  `CertiLean.CompCert.V318.Clight.ProgramInput.linkableCheck_eq_true_iff,
  `CertiLean.CompCert.V318.Clight.ProgramInput.linkableCheck_of_linkable,
  `CertiLean.CompCert.V318.Clight.typeBeq_self,
  `CertiLean.CompCert.V318.Concrete.Global.foldl_findSymbol_of_lt,
  `CertiLean.CompCert.V318.Concrete.Global.foldl_nextBlock_toNat,
  `CertiLean.CompCert.V318.Concrete.Global.mem_merge_names_of_second,
  `CertiLean.CompCert.V318.Concrete.Global.mergeSecondBlocks,
  `CertiLean.CompCert.V318.Concrete.Global.mergeSecondBlocks_injective,
  `CertiLean.CompCert.V318.Concrete.Global.mergeSecondBlocks_nextBlock,
  `CertiLean.CompCert.V318.Concrete.Global.mergeSecondBlocks_of_le,
  `CertiLean.CompCert.V318.Concrete.Global.nextBlock_le_merge,
  `CertiLean.CompCert.V318.Concrete.Global.ofProgram_findSymbol_of_lt,
  `CertiLean.CompCert.V318.Concrete.Global.ofProgram_merge_findSymbol_second,
  `CertiLean.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer.call_cases,
  `CertiLean.EmitC.ConcreteTypeLayout.Projection.lp64ObjectsEnvironment_object,
  `CertiLean.EmitC.ConcreteTypeLayout.Projection.objectComposite_eq_objects,
  `CertiLean.EmitC.DeleteExecution.argumentsExecute,
  `CertiLean.EmitC.EntryAdapter.Certificate.lp64_initialExecutionMemory_exists,
  `CertiLean.EmitC.GeneratedMain.DataRuntimeHeaderClight.exclusiveBoundaryCertificate_of_build,
  `CertiLean.EmitC.GeneratedMain.DataSetterRuntimeHeaderClight.exclusiveBoundaryCertificate_of_build,
  `CertiLean.EmitC.GeneratedMain.DataSetterRuntimeHeaderClight.ownershipCertificate_of_build,
  `CertiLean.EmitC.GeneratedMain.DataSetterRuntimeHeaderClight.releaseBoundaryCertificate_of_build,
  `CertiLean.EmitC.InitializationSimulation.InitializationAllocationResources.localAllocationInvariant,
  `CertiLean.EmitC.Pipeline.FileEnvelopeCertificate.output_contains_text,
  `CertiLean.EmitC.Pipeline.GeneratedCTranslationUnitCertificate.output_contains_text,
  `CertiLean.EmitC.RuntimeRefinement.emittedExecutionResourcesConstructedWithCompCertMemoryLaws,
  `CertiLean.EmitC.RuntimeRefinement.emittedInternalFunctionExecutionConstructedWithCompCertMemoryLaws,
  `CertiLean.EmitC.SemanticBridge.BasicBlockSimulation.persistentDecrement,
  `CertiLean.EmitC.SemanticBridge.BasicBlockSimulation.persistentIncrement,
  `CertiLean.EmitC.SemanticBridge.GeneratedFunctionJoinPlacement.boxedDestinationMembersInFunction,
  `CertiLean.EmitC.SetTagExecution.argumentsExecute,
  `CertiLean.EmitC.Simulation.JumpCapturedReadBoundary.afterParameterAssignment,
  `CertiLean.EmitC.Simulation.RuntimeRefinement.EntryRelation.persistentDecrement,
  `CertiLean.EmitC.Simulation.RuntimeRefinement.EntryRelation.persistentIncrement,
  `CertiLean.EndToEnd.FirstExport.exists_tailRecursive,
  `CertiLean.Runtime.ConstructorReleaseFields.preserves_ownershipBalanced_withRoots,
  `CertiLean.Runtime.DeleteObject.preserves_wellFormed,
  `CertiLean.Runtime.ExplicitArgsPlan.Evaluation.outputArgs,
  `CertiLean.Runtime.ObjectSet.preserves_wellFormed,
  `CertiLean.Runtime.ResetEvaluation.preserves_wellFormed,
  `CertiLean.Runtime.ScalarRepresentation.cast_exists,
  `CertiLean.Runtime.ScalarRepresentation.fragment_exists,
  `CertiLean.Runtime.SetTag.preserves_wellFormed,
  `CertiLean.Runtime.State.ownershipBalanced_iff_covers,
  `CertiLean.Runtime.SynchronousRelease.preserves_wellFormed,
  `CertiLean.Simulation.Concrete.Heap.HeapBoundary.preserveTarget,
  `List.isEqv_self_of_reflexive,
  -- `lean_usize_to_nat` of every `size_t` word below `2 ^ 63` (`LEAN_MAX_SMALL_NAT`)
  -- returns `lean_box` of it, its tagged word, with no external call at every runtime; the tagged
  -- branch for every such word, `lean_box` of every word, and the internal return shared with
  -- `lean_unsigned_to_nat`; both compute their tagged words (`Computes`), and a call that computes
  -- a tagged word is a `ClightCallRun` for every scalar kind of argument
  -- (CertiLean/Simulation/Concrete/UnsignedToNat.lean)
  `CertiLean.Source.Model.Prim.uintToNat_inv,
  `CertiLean.CompCert.V318.Concrete.Runtime.Clight1Literal.toNat_internalSteps_of_shape,
  `CertiLean.CompCert.V318.Concrete.Runtime.Clight1Literal.literalUnsignedToNat_internalSteps,
  `CertiLean.CompCert.V318.Concrete.Runtime.Clight1Literal.literalUnsignedToNat_computes,
  `CertiLean.CompCert.V318.Concrete.Runtime.Clight1Literal.sourceIdentifier_usizeToNat,
  `CertiLean.CompCert.V318.Concrete.Runtime.Clight1Literal.uintToNat_computes_word,
  `CertiLean.CompCert.V318.Concrete.Runtime.Clight1Literal.callsRefine_uintToNat,
  `CertiLean.CompCert.V318.Concrete.Runtime.Clight1Literal.usizeSmallExecution_of_lt,
  `CertiLean.CompCert.V318.Concrete.Runtime.Clight1Literal.boxTaggedWord_eq_taggedWord,
  `CertiLean.CompCert.V318.Concrete.Runtime.Clight1Literal.ReturnsInternally.of_callReturn,
  `CertiLean.CompCert.V318.Concrete.Runtime.Clight1Literal.ReturnsInternally.computes,
  `CertiLean.CompCert.V318.Concrete.Runtime.Clight1Literal.clightCallRun_tagged,
  `CertiLean.CompCert.V318.Concrete.Runtime.Clight1Literal.usizeToNat_computes,
  -- the cold claim of a body that starts with scalar once reads of distinct cells
  -- (a chain of `onceColdReadLet` steps, each frame without the slot and the cell of its read),
  -- its blocks kept, and the premise `OnceInitRefines` of an initializer that computes
  -- (CertiLean/EndToEnd/Closing/OnceCold.lean)
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.onceColdReadsCallRefines,
  `CertiLean.EndToEnd.Closing.Input.ScalarColdRead.located,
  `CertiLean.EndToEnd.Closing.Input.ScalarColdRead.keptBlocks_of_outsideCells,
  `CertiLean.EndToEnd.OnceInitRefines.of_computes,
  -- The runtime whose cold paths run initializers that read once cells, by depth, and the premise
  -- of such an initializer at depth 0 (CertiLean/EndToEnd/Closing/OnceInitReads.lean)
  `CertiLean.EndToEnd.onceColdDispatcherAt_one,
  `CertiLean.EndToEnd.OnceInitReadsRefines.of_initRefines,
  -- the transport of cold or warm cells across a memory that agrees at their blocks, the run of a
  -- nested initializer after the lock store of a cell apart from its inner cells, and the cold
  -- path of a scalar cell whose initializer reads once cells
  `CertiLean.CompCert.V318.Concrete.Runtime.OnceStatics.ColdOrWarm.transport_of_agrees,
  `CertiLean.EndToEnd.OnceInitReadsRefines.initRun,
  `CertiLean.EndToEnd.OnceInitReadsRefines.scalarCold_warm,
  -- the scalar cold call from one run of the initializer inside the read and the read step from
  -- its cold call (CertiLean/Simulation/Concrete/Body/OnceCold.lean and OnceColdReadLet.lean),
  -- and the cold call and the read step of a cell whose initializer reads once cells
  -- (CertiLean/EndToEnd/Closing/OnceInitReadLet.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.ClightCallRun.lockedRun,
  `CertiLean.CompCert.V318.Concrete.Runtime.OnceStatics.ColdOrWarm.mono,
  `CertiLean.CompCert.V318.Concrete.Runtime.OnceColdRuntimeLayer.clight1ScalarOnceCold_callReturn_of_run,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.onceColdReadLet_of_cold,
  `CertiLean.CompCert.V318.Concrete.Runtime.OnceStatics.ColdOrWarm.nil,
  `CertiLean.CompCert.V318.Concrete.Runtime.OnceStatics.ColdOrWarm.apart,
  `CertiLean.CompCert.V318.Concrete.Runtime.OnceStatics.ColdOrWarm.restrict,
  `CertiLean.CompCert.V318.Concrete.Runtime.OnceStatics.ColdOrWarm.append,
  `CertiLean.CompCert.V318.Concrete.Runtime.OnceStatics.ColdOrWarm.cons_warm,
  `CertiLean.CompCert.V318.Concrete.Runtime.OnceStatics.OutsideCells.of_cons,
  `CertiLean.EndToEnd.OnceInitReadsRefines.callReturn,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.onceInitReadLet,
  `CertiLean.EndToEnd.onceColdDispatcherAt_trace,
  `CertiLean.EndToEnd.Closing.Input.ScalarColdRead.EntriesApart.symm,
  `CertiLean.EndToEnd.Closing.Input.ScalarColdRead.EntriesApart.blocks,
  `CertiLean.EndToEnd.Closing.Input.ScalarColdRead.keptBlocksWith_of_outsideCells,
  `CertiLean.EndToEnd.Closing.Input.ScalarColdRead.locatedWith,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.onceReadsCallRun,
  `CertiLean.EndToEnd.onceColdCallRefinesAt_one,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.onceInitReadsCallRefines,
  `CertiLean.EndToEnd.OnceInitReadsRefines.runsWith,
  `CertiLean.EndToEnd.OnceInitRunsWith.of_callRefinesAt,
  `CertiLean.EndToEnd.OnceInitRunsWith.initRun,
  `CertiLean.EndToEnd.OnceInitRunsWith.callReturn,
  `CertiLean.EndToEnd.OnceInitRunsWith.mono,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.onceInitRunsReadLet,
  `CertiLean.EndToEnd.Closing.Input.ScalarColdRead.locatedRunsWith,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.onceInitRunsCallRefines,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.onceInitRuns,
  `CertiLean.EndToEnd.onceInitialRefinesAt_one,
  `CertiLean.EndToEnd.OnceColdCallRefinesAt.initial,
  `CertiLean.EndToEnd.OnceInitRunsWith.of_initRefines,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.onceInitialRefinesAt,
  `CertiLean.EndToEnd.dataRuntimeIncludes_onceColdDispatcherAt,
  `CertiLean.EndToEnd.closureRuntimeIncludes_onceColdDispatcherAt,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyProfile.onceColdAt,
  -- the source step of `USize.toNat` on a word below `2 ^ 63` (and of `USize.toBitVec`,
  -- the other constant of `lean_usize_to_nat`), its `lean_object*` result type, and the
  -- refinement of its calls over the header's `lean_usize_to_nat` at every runtime interface
  -- (CertiLean/Source/Model.lean, CertiLean/Simulation/Concrete/Call/Let.lean,
  -- CertiLean/Simulation/Concrete/UnsignedToNat.lean); `lean_uintN_to_nat` over the parameter
  -- size (`lean_uint8/16/32_to_nat` and `lean_unsigned_to_nat`) returns `lean_box(a)` with no
  -- external call at every runtime interface (CertiLean/Simulation/Concrete/UnsignedToNat.lean)
  `CertiLean.Source.Model.Prim.usizeToNat_inv,
  `CertiLean.CompCert.V318.Concrete.Runtime.CallResultType.externType?_of_natObjectNames,
  `CertiLean.CompCert.V318.Concrete.Runtime.Clight1Literal.callsRefine_usizeToNat,
  `CertiLean.CompCert.V318.Concrete.Runtime.Clight1Literal.uintToNat_internalSteps,
  `CertiLean.CompCert.V318.Concrete.Runtime.Clight1Literal.uintToNat_computes,
  -- the claims of the once and ground routes at a body that calls functions of
  -- `lean.h` through header links: its calls refine at the function map of the links
  -- (`Header.callsRefine_rows`), and the declaration is not a row of the header table
  -- (CertiLean/EndToEnd/Closing/Callee.lean, Once.lean, Ground.lean)
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.undeclared,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.callsRefine_links,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.onceCellsLinkedCallRefines,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.groundLinkedCallRefines,
  -- the calls of a declaration that reads warm cells refine over header
  -- links (CertiLean/EndToEnd/Closing/Once.lean)
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.callsRefine_warmLinks,
  -- the same calls are counted runs (CertiLean/EndToEnd/Closing/OnceCounted.lean)
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.countedCallsRefine_warmLinks,
  -- The claim of the once route at a body that reads ground statics beside its once cells,
  -- with or without header links (CertiLean/EndToEnd/Closing/StaticOnce.lean)
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.staticOnceCellsLinkedCallRefines,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.staticOnceCellsCallRefines,
  -- the level-3 claim from `EndToEnd.Returns` for a call-free body
  `CertiLean.Source.Claim.totalCorrect_of_returns,
  -- the source step of `UInt8.toNat`, `UInt16.toNat` and `UInt32.toNat` (and of their
  -- aliases `toBitVec`) on every word (CertiLean/Source/Model.lean); every function of one
  -- unsigned parameter whose body returns `lean_usize_to_nat` of it returns `lean_box(a)` with no
  -- external call at every runtime interface, at the header's `lean_unsigned_to_nat` and at the
  -- table bodies of `lean_uint8/16/32_to_nat`, whose calls compute the tagged `Nat` of every
  -- word and refine at every runtime interface
  -- the run of a function's Clight program at every argument from its level-3 total
  -- at every runtime interface, the statement of `f.certified.returnsValue` (
  -- CertiLean/EndToEnd/Runtime/ReturnsAt.lean)
  `CertiLean.EndToEnd.Returns.of_forall_totalCorrect,
  -- the same from a total whose outcomes pin the result scalar, as the tagged word of a `Nat` result
  -- (`MemRep.nat_value`): the statement of `f.certified.returnsValue` at a `Nat` result
  `CertiLean.EndToEnd.ReturnsAtCalls.of_totalValue,
  `CertiLean.EndToEnd.Returns.of_forall_totalValue,
  `CertiLean.Source.Claim.MemRep.nat_value,
  -- the links of a body to the table bodies of the header or to the functions of the
  -- narrow conversions `lean_uint8/16/32_to_nat` (`Header.ExternLink`): their calls refine at the
  -- function map of the links at every runtime interface, by `Header.callsRefine_rows` or by
  -- `Clight1Literal.callsRefine_uintToNat`, for a declaration that is no modeled extern
  -- (CertiLean/Simulation/Concrete/Call/ExternLink.lean,
  -- CertiLean/EndToEnd/Closing/Callee.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.Header.externLinks_of_headerLinks,
  `CertiLean.CompCert.V318.Concrete.Runtime.Header.externLinks_cons,
  `CertiLean.CompCert.V318.Concrete.Runtime.Header.mem_externNames_of_canonical_mem,
  `CertiLean.CompCert.V318.Concrete.Runtime.Header.ExternLink.mem_primNames,
  `CertiLean.CompCert.V318.Concrete.Runtime.Header.callsRefine_externLinks,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.callsRefine_externLinks,
  -- the header-row and conversion links (`Header.ExternLink`) under the contract
  -- invariant, so the contract route takes a body that calls a narrow conversion (
  -- CertiLean/Runtime/Contract/Call.lean)
  -- the counted route takes the header-row and conversion links (`Header.ExternLink`):
  -- a call whose function computes its result keeps the counts, and the links of a body refine at
  -- the function map of the links for a declaration that is no modeled extern
  -- (CertiLean/Simulation/Concrete/Heap/HeaderCalls.lean); `lean_box` on every `size_t` word
  -- returns its tagged word (CertiLean/Tactic/Header/Bool.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.Header.CountedClightCallRun.of_computes,
  `CertiLean.CompCert.V318.Concrete.Runtime.Header.countedCallsRefine_externLinks,
  `CertiLean.Tactic.Header.Bool.computes_box,
  -- `USize.toNat` is linked by `Header.ExternLink` to the header's `lean_usize_to_nat`
  -- over the LP64 identifiers, for its small branch (`n.toNat < smallNatBound lean64`, a premise
  -- of the source step) (CertiLean/Simulation/Concrete/UnsignedToNat.lean,
  -- CertiLean/Simulation/Concrete/Call/ExternLink.lean); the program of every input defines it
  -- (CertiLean/Tactic/Certify/Calls.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.Clight1Literal.usizeToNatFunction_eq,
  `CertiLean.CompCert.V318.Concrete.Runtime.Clight1Literal.canonical_of_usizeToNatFunctions,
  `CertiLean.CompCert.V318.Concrete.Runtime.Clight1Literal.usizeToNatFunctions_eq,
  `CertiLean.CompCert.V318.Concrete.Runtime.Header.mem_externNames_of_narrowToNat,
  `CertiLean.CompCert.V318.Concrete.Runtime.Header.mem_externNames_of_usizeToNat,
  `CertiLean.EndToEnd.Closing.Input.usizeToNat_mem,
  -- `lean_unbox` on every word `w` returns `w >>> 1`, at every inline-header identifiers
  -- and runtime interface (CertiLean/Tactic/Header/Unbox.lean)
  `CertiLean.Tactic.Header.Unbox.computes_unbox,
  -- `lean_nat_to_int` on the tagged word of `n < 2 ^ 31` returns that word, at every
  -- runtime that includes the adapted `lean_is_scalar`, in every program whose `lean_unbox` is the
  -- inline header's body, with no contract of `lean_unbox` or `lean_big_size_t_to_int` (
  -- CertiLean/Tactic/Header/NatToInt.lean)
  `CertiLean.Tactic.Header.NatToInt.computes_natToInt_small,
  -- `lean_int_dec_eq`, `lean_int_dec_lt` and `lean_int_dec_le` on the tagged words of two
  -- `Int`s between `-2 ^ 31` and `2 ^ 31`, and `lean_nat_dec_eq`, `lean_nat_dec_lt` and `lean_nat_dec_le`
  -- on those of two `Nat`s below `2 ^ 63`, return the `uint8_t` of the comparison, at every runtime
  -- that includes the adapted `lean_is_scalar`, with no contract (
  -- CertiLean/Tactic/Header/NatCompare.lean)
  `CertiLean.Tactic.Header.NatCompare.computes_intDec_small,
  `CertiLean.Tactic.Header.NatCompare.computes_natDec_small,
  -- the release calls `lean_dec` and `lean_dec_ref` of the dispatcher are functional
  -- beside the payload (every call of the other five layers is at a `NonReleaseName`), and level 3
  -- at the dispatcher from the Boolean checks `callsClosedCheck` and `calledExternalsCheck` with
  -- payload and release externals (EndToEnd/Runtime/ReleaseFunctional.lean,
  -- Tactic/Header/ClaimDispatcher.lean, EndToEnd/Runtime/CalledExternals.lean,
  -- CompCert/V318/Semantics/DeterministicExternal.lean, EndToEnd/Dispatcher.lean)
  `CertiLean.CompCert.V318.ClightSemantics.ExternalsFunctional.mono,
  `CertiLean.Source.Claim.calledExternalsCheck,
  `CertiLean.Source.Claim.mem_of_calledExternalsCheck,
  `CertiLean.EndToEnd.closure_nonReleaseName,
  `CertiLean.EndToEnd.constructor_nonReleaseName,
  `CertiLean.EndToEnd.scalarBoxing_nonReleaseName,
  `CertiLean.EndToEnd.isScalar_nonReleaseName,
  `CertiLean.EndToEnd.scalarSet_nonReleaseName,
  `CertiLean.EndToEnd.ReleaseExternal.named,
  `CertiLean.EndToEnd.refCountCall_of_dispatcher_release,
  `CertiLean.EndToEnd.externalsFunctional_dispatcher_release,
  `CertiLean.EndToEnd.externalsFunctional_dispatcher_payloadRelease,
  `CertiLean.Tactic.Header.totalCorrect_of_computes_calledExternalsCheck,
  -- the closure calls of the generated runtime (`lean_alloc_closure`,
  -- `lean_closure_set`) are functional, so the level-3 premise `ExternalsFunctional` holds for
  -- them beside `GeneratedRuntime.Payload` at every base that answers neither, the empty base of
  -- the dispatcher included (CertiLean/Simulation/Concrete/Data/GeneratedClosures.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureRuntimeLayer.Call.functional,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedRuntime.externalsFunctional_closures,
  `CertiLean.EndToEnd.excludesClosuresOn_empty,
  `CertiLean.EndToEnd.externalsFunctional_dispatcher_closures,
  -- the small branch of a 64-bit `to_nat` conversion whose large branch calls any
  -- function `big` returns `lean_box(n)` on every word below `2 ^ 63`, at every runtime interface:
  -- `lean_usize_to_nat` (the body of `lean_uint64_to_nat` has its own temporaries and
  -- its own theorems, below) (CertiLean/Simulation/Concrete/UnsignedToNat.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.Clight1Literal.wideToNat_internalSteps,
  `CertiLean.CompCert.V318.Concrete.Runtime.Clight1Literal.wideToNat_computes,
  -- the calls of `UInt64.toNat` and `UInt64.toBitVec` refine over the body of
  -- `lean_uint64_to_nat` at every runtime interface, the last case of `Header.ExternLink`
  -- (CertiLean/Source/Model.lean, CertiLean/Simulation/Concrete/UnsignedToNat.lean,
  -- CertiLean/Simulation/Concrete/Call/ExternLink.lean)
  `CertiLean.Source.Model.Prim.uint64ToNat_inv,
  `CertiLean.CompCert.V318.Concrete.Runtime.Clight1Literal.usizeToNatFunction_withBig_eq,
  `CertiLean.CompCert.V318.Concrete.Runtime.Clight1Literal.canonical_of_uint64ToNatFunctions,
  `CertiLean.CompCert.V318.Concrete.Runtime.Clight1Literal.uint64ToNatFunctions_eq,
  `CertiLean.CompCert.V318.Concrete.Runtime.Clight1Literal.callsRefine_uint64ToNat,
  `CertiLean.CompCert.V318.Concrete.Runtime.Header.mem_externNames_of_uint64ToNat,
  -- two runs that return to `stop` from a state of `ExternalCallsState` agree; the
  -- exclusive and shared calls of `lean_apply_1` are functional when their callees are closed
  -- under calls (the increments of a shared closure's fixed arguments are a function), so the
  -- level-3 premise `ExternalsFunctional` holds for `lean_apply_1` beside the payload and
  -- closure calls over the generated runtime and over the dispatcher
  -- (CertiLean/Simulation/Concrete/Data/GeneratedClosures.lean)
  `CertiLean.CompCert.V318.ClightSemantics.ExternalCallsState.steps_returning_unique,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureApplicationRuntimeLayer.FixedIncrements.functional,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureApplicationRuntimeLayer.Call.functional,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureApplicationRuntimeLayer.externalsFunctional_extend,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedRuntime.apply_not_call,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedRuntime.externalsFunctional_application,
  `CertiLean.EndToEnd.externalsFunctional_applyDispatcher,
  -- the body of `lean_uint64_to_nat` that the lowered file defines (the table entry
  -- `UIntHeaderClight.uint64ToNatDefinition`, lean.h:1644) returns `lean_box(n)` on every word
  -- below `2 ^ 63`, at every runtime interface: the tagged branch of `lean_usize_to_nat` over its
  -- own temporaries and `lean_big_uint64_to_nat` (CertiLean/Simulation/Concrete/Inline.lean,
  -- CertiLean/Simulation/Concrete/UnsignedToNat.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.Clight1Literal.usizeSmallExecution_of_lt_temporaries,
  `CertiLean.CompCert.V318.Concrete.Runtime.Clight1Literal.uint64ToNatIds_parameter_ne,
  `CertiLean.CompCert.V318.Concrete.Runtime.Clight1Literal.uint64ToNat_internalSteps,
  `CertiLean.CompCert.V318.Concrete.Runtime.Clight1Literal.uint64ToNat_computes,
  -- the calls of `UInt8.ofNat`, `UInt16.ofNat`, `UInt32.ofNat`, `UInt64.ofNat` and
  -- `USize.ofNat` on a tagged `n < 2 ^ 63` step in the source model (`Prim.uintOfNat`) and
  -- refine under `MpzTied` over the bodies of `lean_uint8_of_nat`, ...,
  -- `lean_usize_of_nat` that the lowered file defines (lean.h:2154, 2192, 2229, 2267, 2313),
  -- the big branch `lean_uintN_of_big_nat` not modeled (CertiLean/Source/Model.lean,
  -- CertiLean/Runtime/Header/OfNat.lean, CertiLean/Runtime/Contract/OfNat.lean)
  `CertiLean.Source.ScalarKind.ofNatName_mem,
  `CertiLean.Source.ScalarKind.ofNatName_inj,
  `CertiLean.Source.Model.ofNatNames_facts,
  `CertiLean.Source.Model.Prim.uintOfNat_inv,
  `CertiLean.CompCert.V318.Concrete.Runtime.CallResultType.externType?_of_ofNatName,
  `CertiLean.EmitC.ToClight.exists_of_mem_ofNatDefinitions,
  `CertiLean.EmitC.OfNatClight.clight1OfNatFunction_body,
  `CertiLean.EmitC.OfNatClight.scalarValue_eval,
  `CertiLean.EmitC.OfNatClight.clight1_ofNat_scalar_steps,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.OfNat.resultValue_related,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.OfNat.taggedWord_shiftRight,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.OfNat.cast_i16_unsigned_signed,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.OfNat.ofNat_casts,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.OfNat.slice_slicesProgram,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.OfNat.ofNat_callReturn,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.OfNat.ofNatName_of_ofSource?,
  -- the table definitions, and the derived `DecidableEq` of their kinds
  `CertiLean.EmitC.OfNatClight.definitions,
  `CertiLean.EmitC.OfNatClight.instDecidableEqKind,
  -- the calls of `Int8.ofNat`, `Int16.ofNat`, `Int32.ofNat`, `Int64.ofNat` and
  -- `ISize.ofNat` on a tagged `n < 2 ^ 63` step in the source model (`Prim.uintOfNat` at
  -- `signed = true`) and refine under `MpzTied` over the bodies of
  -- `lean_int8_of_nat`, ..., `lean_isize_of_nat` that the lowered file defines (lean.h:2382,
  -- 2523, 2663, 2803, 2945): the signed cast through the local `res` and back, the big branch
  -- `lean_intN_of_big_int` not modeled (CertiLean/Runtime/Header/OfNat.lean,
  -- CertiLean/Runtime/Contract/OfNat.lean), and the table definitions
  `CertiLean.EmitC.OfNatClight.clight1IntOfNatFunction_body,
  `CertiLean.EmitC.OfNatClight.clight1_intOfNat_scalar_steps,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.OfNat.cast_i8_unsigned_signed,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.OfNat.intOfNat_casts,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.OfNat.intOfNat_callReturn,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.OfNat.ofNatName_true_of_intOfSource?,
  `CertiLean.EmitC.OfNatClight.intDefinitions,
  -- the contract of `lean_big_size_t_to_int`, its satisfiability
  -- at `MpzGhost.ofWord`/`withWord`, and the contract route at a ghost that ties the entry heap
  `CertiLean.CompCert.V318.Concrete.Runtime.MpzGhost.ofWord_preserved,
  `CertiLean.CompCert.V318.Concrete.Runtime.MpzGhost.withWord_ties,
  `CertiLean.CompCert.V318.Concrete.Runtime.MpzGhost.withWord_preserved,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.bigSizeToInt_exists,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.withWord_admits,
  -- the frame law of a ghost and its instance at `withWord`, the
  -- tie across a step that grows the MPZ objects, the entry premise `MpzTied` and its instance
  -- at the entry, and the registry of the routes without `lean_big_size_t_to_int`, the
  -- contract layer with it
  `CertiLean.CompCert.V318.Concrete.Runtime.MpzGhost.withWord_framed,
  `CertiLean.CompCert.V318.Concrete.Runtime.MpzGhost.withWord_mpzTied,
  `CertiLean.CompCert.V318.Concrete.Runtime.MpzGhost.Ties.of_mpzGrown,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.mem_layerRegistry_of_mem_registry,
  `CertiLean.CompCert.V318.Concrete.Runtime.ContractLayer.IncludesOf.mono,
  `CertiLean.CompCert.V318.Concrete.Runtime.ContractLayer.includesOf_extend,
  -- the call `let` under a run predicate that reads the memory, at
  -- an entry premise of the recursive simulation, and the entry premise's introduction,
  -- elimination and discharge
  `CertiLean.CompCert.V318.Concrete.Runtime.ClightCallRunAt.resultTyped_of_relation,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.intro_entryPremise,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.elim_entryPremise,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.drop_entryPremise,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.callLetAt_of_lowering,
  -- the calls of `Int8.ofInt`, `Int16.ofInt`, `Int32.ofInt`, `Int64.ofInt` and
  -- `ISize.ofInt` on a small `Int` (`IntSmall`) step in the source model (`Prim.intOfInt`, the
  -- word of `i mod 2 ^ 64`) and refine under `MpzTied` over the bodies of
  -- `lean_int8_of_int`, ..., `lean_isize_of_int` (lean.h:2370, 2511, 2651, 2791, 2933), whose
  -- scalar branch calls the body of `lean_scalar_to_int64` (lean.h:1863), the big branch
  -- `lean_intN_of_big_int` not modeled (CertiLean/Source/Model.lean,
  -- CertiLean/Runtime/Header/OfNat.lean, CertiLean/Runtime/Contract/NatCompare.lean,
  -- CertiLean/Runtime/Contract/OfNat.lean), and the table definitions
  `CertiLean.Source.ScalarKind.ofIntName_mem,
  `CertiLean.Source.ScalarKind.ofIntName_inj,
  `CertiLean.Source.Model.ofIntNames_facts,
  `CertiLean.Source.Model.Prim.intOfInt_inv,
  `CertiLean.Source.Model.Prim.intOfInt_tagged,
  `CertiLean.EmitC.OfNatClight.clight1_intOfNat_inner_steps,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatComparison.scalarToInt_callReturn_at,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatComparison.scalarToInt64_callReturn,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.OfNat.scalarToInt64_taggedWord,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.OfNat.ofIntInner_storeType,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.OfNat.ofInt_casts,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.OfNat.ofIntSlice_ofIntSlicesProgram,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.OfNat.ofInt_callReturn,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.OfNat.ofIntName_of_ofIntSource?,
  `CertiLean.EmitC.OfNatClight.ofIntDefinitions,
  `CertiLean.EmitC.OfNatClight.scalarToInt64Definition,
  -- the slices of a selection of the comparisons and the `ofNat` and `ofInt`
  -- conversions of the contract route (`Closing.ContractSelection.Slices`) have instances
  -- (CertiLean/Runtime/Contract/Closing.lean)
  `CertiLean.EndToEnd.Closing.ContractSelection.slices_slicesPrograms,
  -- the calls of `UInt8.ofBitVec`, `UInt16.ofBitVec`, `UInt32.ofBitVec`,
  -- `UInt64.ofBitVec` and `USize.ofBitVec` on a tagged `n < 2 ^ 63` step in the source model
  -- (`Prim.uintOfBitVec`, the word of `n`) and refine under `MpzTied` over the
  -- bodies of `lean_uint8_of_nat_mk`, ..., `lean_usize_of_nat_mk` (lean.h:2156, 2194, 2231,
  -- 2269, 2315), which call the body of `lean_uintN_of_nat` and the scalar path of the Clight1
  -- `lean_dec`, the big branches `lean_uintN_of_big_nat` and `lean_dec_ref` not modeled
  -- (CertiLean/Source/Model.lean, CertiLean/Simulation/Concrete/Call/Let.lean,
  -- CertiLean/Runtime/Header/Inline/OfNatDefinitions.lean,
  -- CertiLean/Runtime/Contract/OfBitVec.lean), and the selection slices of the contract route
  -- gain `lean_uintN_of_nat_mk` (CertiLean/Runtime/Contract/Closing.lean)
  `CertiLean.Source.ScalarKind.ofBitVecName_mem,
  `CertiLean.Source.ScalarKind.ofBitVecName_inj,
  `CertiLean.Source.Model.ofBitVecNames_facts,
  `CertiLean.Source.Model.Prim.uintOfBitVec_inv,
  `CertiLean.CompCert.V318.Concrete.Runtime.CallResultType.externType?_of_ofBitVecName,
  `CertiLean.EmitC.OfNatClight.ofBitVecDefinitions,
  `CertiLean.EmitC.OfNatClight.clight1OfNatMkFunction_body,
  `CertiLean.EmitC.OfNatClight.clight1_ofNatMk_steps,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.OfBitVec.decScalar_callSteps,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.OfBitVec.decFunction_type,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.OfBitVec.mem_kinds,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.OfBitVec.ofBitVecSlice_ofBitVecSlicesProgram,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.OfBitVec.ofBitVec_callReturn,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.OfBitVec.ofBitVecName_of_ofBitVecSource?,
  -- the contract calls of the `ofNat`/`ofInt` conversions and of the
  -- slow comparisons under every invariant of the world, the source state and the memory that
  -- the call keeps (`ClightCallRunAt`)
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.OfNat.callRunAt_of_tagged,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatComparison.clightCallRunAt,
  -- the contract call of `Int.ofNat` (`lean_nat_to_int`, lean.h:1879-1889) under
  -- every invariant that the call keeps and that the fresh MPZ object of
  -- `lean_big_size_t_to_int` keeps, its instance at `MpzTied` (non-vacuity) and the slice facts
  -- at a program
  -- (CertiLean/Runtime/Contract/IntOfNat.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.IntOfNat.clightCallRunAt,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.IntOfNat.clightCallRunAt_mpzTied,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.IntOfNat.slice_slicesProgram,
  -- the framed simulation of a body of the contract route under the
  -- memory-reading entry premise `MpzTied ghost entry` (CertiLean/Runtime/Contract/Route.lean)
  -- and the `Int.ofNat` calls under `CallsRefineAt` at that invariant, an instance of its call
  -- premise (CertiLean/Runtime/Contract/IntOfNat.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.CalleeBodyReady.framedLocatedRecursive_mpzTied,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.IntOfNat.callsRefineAt_prim,
  -- the call premise of that route for the six comparisons: the calls
  -- refine under every invariant at which the `dec` wrappers run the source steps, and at `MpzTied`
  -- of every ghost with the frame law (CertiLean/Runtime/Contract/NatCompare.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatComparison.callsRefineAt_of_runs,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatComparison.callsRefineAt_prim,
  -- the same for the `ofNat` externs of both signednesses: the call
  -- runs and the calls refine under every invariant that a call keeping the state and every
  -- existing block keeps (MpzTied of a ghost with the frame law)
  -- (CertiLean/Runtime/Contract/OfNat.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.OfNat.callRunAt_of_callReturn,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.OfNat.clightCallRunAt,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.OfNat.callsRefineAt_prim,
  -- the same for the `ofInt` externs (`lean_intN_of_int`)
  -- (CertiLean/Runtime/Contract/OfNat.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.OfNat.ofIntCallRunAt,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.OfNat.callsRefineAt_ofInt,
  -- the same for the `ofBitVec` externs (`lean_uintN_of_nat_mk`)
  -- (CertiLean/Runtime/Contract/OfBitVec.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.OfBitVec.ofBitVecCallRunAt,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.OfBitVec.callsRefineAt_ofBitVec,
  -- the join of two function maps under every invariant
  -- (CertiLean/Simulation/Concrete/Call/Module.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.CallsRefineAt.or,
  -- a header without the external declarations that a lowered
  -- internal function defines at the same Clight type (parameter types, return type, calling
  -- convention), every other header definition kept (CertiLean/Program/Assemble.lean)
  `CertiLean.EmitC.Program.exists_of_definesDeclaration,
  `CertiLean.EmitC.Program.HeaderBoundary.mem_withoutDefined,
  -- the tied call run of a contract body: the release of the local
  -- blocks at the `return` keeps the MPZ tie, the `return` and `unreachable` leaves under the
  -- result relation that keeps an entry premise, the call run of a body under that premise
  -- (CertiLean/Runtime/Contract/Route.lean) and `BodiesRefineAt` at `MpzTied` for the
  -- callee of a closing input (CertiLean/Runtime/Contract/Closing.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.MpzTied.freeList,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.returnLocal_at,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.unreachable_at,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClightCallRunAt.of_locatedRecursive,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.bodiesRefineAt_mpzTied,
  -- the header externs under every invariant that a block-preserving
  -- call keeps: a linked extern call computes, and the header-row and conversion externs refine
  -- under such an invariant (CertiLean/Runtime/Contract/Call.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.Clight1Literal.computes_tagged,
  `CertiLean.CompCert.V318.Concrete.Runtime.Header.ExternLink.computes,
  `CertiLean.CompCert.V318.Concrete.Runtime.Header.callsRefineAt_externLinks,
  -- the closing route under the memory-reading invariant: the
  -- calls of a closing input closed by `callsRefineAt_closeCalls` and `CallsRefineAt.or`, with
  -- `Int.ofNat` (CertiLean/Runtime/Contract/Closing.lean)
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.canonical_ne,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.contractCallRefinesTied_linked,
  -- the lowered definitions of the `UIntN.ofBitVec` calls
  -- with an internal `lean_dec` (CertiLean/Runtime/Header/Inline/OfBitVecUnit.lean), which
  -- define exactly the LP64 header's external `lean_dec`, and the program certificate against
  -- the header without the declarations a unit defines (CertiLean/EndToEnd/DefinedHeader.lean)
  `CertiLean.EmitC.OfNatClight.ofBitVecUnit,
  `CertiLean.EmitC.Program.definesDeclaration_eq_false,
  `CertiLean.EmitC.Program.Certificate.mem_or_defined,
  `CertiLean.EndToEnd.Evaluation.Checks.defined,
  `CertiLean.EndToEnd.Evaluation.Valid.definedCertificate,
  `CertiLean.EndToEnd.Evaluation.Valid.definedProgram,
  `CertiLean.EndToEnd.Evaluation.Valid.mem_definedProgram,
  `CertiLean.EndToEnd.lp64OfBitVecUnit_defined,
  -- the object path of the Clight1 `lean_dec` through the
  -- external `lean_dec_ref` under its contract `DecRefRuntimeLayer.OwnedDecrement`, next to the
  -- scalar path `decScalar_callSteps` (CertiLean/Runtime/Contract/OfBitVecDec.lean)
  `CertiLean.EmitC.GeneratedMain.Clight1Execution.RefCount.decRefExternalFundef,
  `CertiLean.EmitC.GeneratedMain.Clight1Execution.RefCount.DecHeapExternalExecution,
  `CertiLean.EmitC.GeneratedMain.Clight1Execution.RefCount.DecHeapExternalExecution.steps,
  `CertiLean.CompCert.V318.Concrete.Runtime.DecRef.exists_decHeapExternalExecution,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.OfBitVec.decObject_callSteps,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.OfBitVec.ofBitVecDecRefProgram,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.OfBitVec.decObject_callSteps_ofBitVecDecRefProgram,
  -- the lowering's `lean_nat_to_int` (`ToClight.natToIntDefinitions`) at
  -- the LP64 identifiers and the `Slice` of every program that defines its callees there
  -- (CertiLean/Runtime/Contract/IntOfNat.lean), the premise of the tied claim of certify
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.IntOfNat.identifiersIn_lp64,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.IntOfNat.natToIntDefinitions_lp64,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.IntOfNat.lp64Identifiers_separated,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.IntOfNat.Slice.lp64,
  -- the header certificates of a body profile transported to the
  -- header without the declarations a unit defines, the kernel check `definesOnly`, a body
  -- profile moved to that header (`BodyProfile.withoutDefined`) and its instance, the dispatcher
  -- profile at the LP64 ofBitVec unit (CertiLean/EndToEnd/DefinedHeader/Transport.lean), and the
  -- filtered header of a unit whose checks hold is the header (CertiLean/EndToEnd/DefinedHeader.lean)
  `CertiLean.EmitC.Program.HeaderBoundary.Keeps,
  `CertiLean.EmitC.Program.HeaderBoundary.mem_withoutDefined_internal,
  `CertiLean.EmitC.Program.HeaderBoundary.mem_withoutDefined_of_keeps,
  `CertiLean.EmitC.Program.HeaderBoundary.definesOnly,
  `CertiLean.EmitC.Program.HeaderBoundary.definesOnly_sound,
  `CertiLean.EmitC.Program.HeaderBoundary.keeps_of_definesOnly,
  `CertiLean.EmitC.RuntimeHeaderClight.ExternalBoundaryCertificate.withoutDefined,
  `CertiLean.EmitC.Clight1.RuntimeHeader.InitializationBoundaryCertificate.withoutDefined,
  `CertiLean.EmitC.Clight1.BoxHeader.HeaderBoundaryCertificate.withoutDefined,
  `CertiLean.EmitC.Clight1.ObjectSet.HeaderBoundaryCertificate.withoutDefined,
  `CertiLean.EmitC.Clight1.LiteralRuntimeHeader.InlineBoundaryCertificate.withoutDefined,
  `CertiLean.EmitC.LiteralHeaderClight.ExternalBoundaryCertificate.withoutDefined,
  `CertiLean.EmitC.Clight1.LiteralRuntimeHeader.BoundaryCertificate.withoutDefined,
  `CertiLean.EmitC.Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate.withoutDefined,
  `CertiLean.EmitC.OwnershipHeaderClight.HeaderBoundaryCertificate.withoutDefined,
  `CertiLean.EmitC.PartialApplicationHeaderClight.HeaderBoundaryCertificate.withoutDefined,
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarSetters.externalWithoutDefined,
  `CertiLean.EndToEnd.lp64OfBitVecLowered,
  `CertiLean.EndToEnd.lp64OfBitVecLowered_eq,
  `CertiLean.EndToEnd.lp64OfBitVecLowered_definesOnly,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyProfile.headerNames,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyProfile.withoutDefined,
  `CertiLean.EndToEnd.dispatcher_withoutDefined,
  `CertiLean.EmitC.Program.HeaderBoundary.withoutDefined_eq_self,
  `CertiLean.EndToEnd.Evaluation.Checks.withoutDefined_eq,
  -- `Closing.Input` over `Evaluation.DefinedChecks`: the flag
  -- `filtered`, the header `Closing.Input.header` of the program and its membership facts, the
  -- body boundaries at that header (CertiLean/EndToEnd/Closing.lean), the inline-closure build
  -- equation at it (CertiLean/EndToEnd/Closing/Object.lean), and the checks of a unit whose
  -- `Evaluation.Checks` hold (CertiLean/EndToEnd/DefinedHeader.lean, Transport.lean)
  `CertiLean.EndToEnd.Evaluation.Checks.definesDeclaration_eq_false,
  `CertiLean.EndToEnd.Evaluation.Checks.definesOnly,
  `CertiLean.EndToEnd.Closing.definableHeaderNames,
  `CertiLean.EndToEnd.Closing.Input.ofChecks,
  `CertiLean.EndToEnd.Closing.Input.header,
  `CertiLean.EndToEnd.Closing.Input.header_eq,
  `CertiLean.EndToEnd.Closing.Input.header_of_unfiltered,
  `CertiLean.EndToEnd.Closing.Input.unfiltered_of_inline,
  `CertiLean.EndToEnd.Closing.Input.mem_header,
  `CertiLean.EndToEnd.Closing.Input.mem_of_mem_header,
  `CertiLean.EndToEnd.Closing.Input.mem_program,
  `CertiLean.EndToEnd.Closing.Input.headerCertificates,
  `CertiLean.EndToEnd.Closing.Input.inlineHeader_build_eq,
  -- the base contract statement, with its definitions
  -- written out, as an instance of the tied route: the run under `MpzTied ghost entry` at every
  -- framed ghost and its instance at the ghost of the entry heap
  -- (CertiLean/Runtime/Contract/Closing.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.MpzGhost.ofHeap_framed,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClightCallRunAt.of_good,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.contractCallRunAt_linked,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.contractCallRefinesAt_linked,
  -- the ofBitVec unit's definitions lowered by `ToClight.headerDefinitions`
  -- (CertiLean/ToClight/Function.lean)
  `CertiLean.EmitC.ToClight.exists_of_mem_ofBitVecUnitDefinitions,
  -- the contract route at persistent increments, constructor allocations and once
  -- reads of closed terms: the strip of a body that passes `ContractLine.check`, the tie across a
  -- constructor allocation, the steps of the persistent `inc`, the once read at an entry premise
  -- that its call and store keep (CertiLean/Simulation/Concrete/Body/OnceReadLet.lean), the
  -- constructor `let` under `MpzTied`, the framed run at once cells and the warm call run
  -- (CertiLean/Runtime/Contract/Route.lean), and the claim `ContractOnceCallRefines` from a
  -- caller world whose once cells read are warm (CertiLean/Runtime/Contract/Closing.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.ContractLine.strip_of_check,
  `CertiLean.CompCert.V318.Concrete.Runtime.MpzTied.allocateConstructor,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.persistentInc_entryPremise,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.onceReadLet_entryPremise,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.referenceConstructorLet_at,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.referenceConstructorLet_mpzTied,
  `CertiLean.CompCert.V318.Concrete.Runtime.CalleeBodyReadyWith.framedLocatedRecursive_mpzTied,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClightCallRunAt.of_locatedRecursive_warm,
  `CertiLean.CompCert.V318.Concrete.Runtime.CallsRefineAt.closedCall_withWarmCells,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.contractPrimitivesRefineAt,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.contractOnceCallRefinesOver_linked,
  -- the filtered input of a unit that defines `lean_dec` and the membership
  -- of the external `lean_unbox` in its program (CertiLean/EndToEnd/FilteredInput.lean)
  `CertiLean.EndToEnd.Evaluation.definedChecks_of_definedGlobalsTest,
  `CertiLean.EndToEnd.Evaluation.definedChecks_of_definedGlobalsTest_of_eq,
  `CertiLean.EndToEnd.Closing.Input.ofDefinedChecks,
  `CertiLean.EndToEnd.Closing.Input.ofDefinedChecks_filtered,
  `CertiLean.EndToEnd.Closing.Input.header_mem_of_kept,
  -- the contract route for a module with members, at the two runtimes
  -- (CertiLean/Runtime/Contract/Route.lean and CertiLean/Runtime/Contract/Module.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.ReadyCallee.bodiesRefineAt_mpzTied,
  `CertiLean.CompCert.V318.Concrete.Runtime.ReadyCallee.closedCallRunAt_mpzTied,
  `CertiLean.CompCert.V318.Concrete.Runtime.CallsRefineAt.of_unnamed,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.contractModulePrimitivesRefineAt,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.contractModuleCallRefinesTied_linked,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.contractModuleCallRefines_linked,
  `CertiLean.EndToEnd.Closing.Input.contractModuleLines,
  -- at a second program, the field entry of `top` (CallChain) at every runtime with
  -- the helper contracts at `lean_alloc_ctor` and `lean_ctor_set`, and the general move of a field
  -- return from the generated runtime (CertiLean/EndToEnd/Runtime/FieldEntryOn.lean and
  -- CertiLean/EndToEnd/CallChain/IncludesFor.lean)
  `CertiLean.EndToEnd.ReturnsFieldAtCalls.of_includesOn,
  `CertiLean.EndToEnd.CallChain.lookup_topIdentifier,
  `CertiLean.EndToEnd.CallChain.topLowered_parameterTypes,
  `CertiLean.EndToEnd.CallChain.includesFor_restrict,
  `CertiLean.EndToEnd.CallChain.topReturnsField,
  `CertiLean.EndToEnd.CallChain.topEntry_runs,
  -- the Boolean check of the entry run of a function of the closed fragments, its
  -- soundness at every certificate, and its instances at `answer`, `identity` and `classify`
  -- (CertiLean/EndToEnd/EntryCheck.lean, tests/CertiLeanTest/EndToEnd/EntryCheck.lean)
  `CertiLean.EndToEnd.EntryCheck.check,
  `CertiLean.EndToEnd.EntryCheck.check_sound,
  -- the set of external functions that a program's functions call, from a kernel
  -- evaluation of their list, the general step of `CallChain.calledExternals_eq` and
  -- `WrapOf.calledExternals_eq` (CertiLean/EndToEnd/IncludesFor.lean), and the kernel checks
  -- of `callsClosedCheck` at both programs, the base statements of `CallChain.callsClosed` and
  -- `WrapOf.callsClosed` (tests/CertiLeanTest/EndToEnd/IncludesFor.lean)
  `CertiLean.Source.Claim.mem_calledExternalList,
  `CertiLean.Source.Claim.calledExternals_eq_of_check,
  `CertiLeanTest.EndToEnd.IncludesFor.callChain_callsClosed,
  `CertiLeanTest.EndToEnd.IncludesFor.wrapOf_callsClosed,
  -- the check of the entry run with a data certificate (`valid` rechecked in `check`),
  -- the general rendering of the typed initialization sections (`render_eq` of every valid evaluation, with no
  -- `initializersCheck`), long and pointer results in `wordCheck`, and its
  -- instances at `mask` (UInt64) and `second` (USize)
  -- (CertiLean/EndToEnd/EntryCheck.lean, CertiLean/EndToEnd/EntryCheck/Render.lean,
  -- tests/CertiLeanTest/EndToEnd/EntryCheck.lean)
  `CertiLean.EndToEnd.EntryCheck.Render.sections_render,
  `CertiLean.EndToEnd.EntryCheck.Render.render_eq_of_valid,
  `CertiLean.EndToEnd.EntryCheck.inputOf,
  `CertiLean.EndToEnd.EntryCheck.inputCheck_sound,
  `CertiLean.EndToEnd.EntryCheck.cast_toInt_eq,
  `CertiLean.EndToEnd.EntryCheck.of_wordCheck,
  -- the ofBitVec family on the call route (`CallsRefine`, the form `CallsRefine.or`
  -- composes), one theorem for every width of the `kinds` table; its join with the extern links
  -- of the header; the non-vacuity at `ofBitVecSlicesProgram`; and the `roundTrip` fixture's
  -- filtered input (CertiLean/Runtime/Contract/OfBitVecRoute.lean,
  -- tests/CertiLeanTest/Header/OfBitVecRoundTrip.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.OfBitVec.callsRefine_ofBitVec,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.OfBitVec.canonical_ne_ofBitVecName,
  `CertiLean.CompCert.V318.Concrete.Runtime.Header.callsRefine_externLinks_ofBitVec,
  `CertiLeanTest.Header.OfBitVecRoundTrip.callsRefine_ofBitVec_slicesProgram,
  `CertiLeanTest.Header.OfBitVecRoundTrip.roundTripChecks,
  `CertiLeanTest.Header.OfBitVecRoundTrip.roundTrip_small,
  -- the distinctness checks of `Closing.Input.check` over the names themselves, no number
  -- computed from a name (Rocq's `vm_compute` of the imported check runs over unary naturals), and
  -- the closing check with them, equal to `Closing.Input.check` (CertiLean/EndToEnd/NameIndex.lean)
  `CertiLean.EndToEnd.NameIndex.natNodupCheck_map_eq_decide,
  `CertiLean.EndToEnd.NameIndex.stringNat_injective,
  `CertiLean.EndToEnd.NameIndex.namesCheck_eq,
  `CertiLean.EndToEnd.NameIndex.localNamesCheck_eq,
  `CertiLean.EndToEnd.Closing.Input.checkWithoutNumbers,
  `CertiLean.EndToEnd.Closing.Input.checkWithoutNumbers_eq,
  -- the check of the entry run at the certificate's own program input,
  -- identifier and function (`inputCheckAt`, `checkAt`: the Boolean decides no equality of a
  -- program input, an identifier or a function given from outside), `check` as `checkAt` and the
  -- decision of the target (`check_eq`, every input), and the instances at `answer`, `identity`
  -- and `classify` (CertiLean/EndToEnd/EntryCheck.lean,
  -- tests/CertiLeanTest/EndToEnd/EntryCheck.lean)
  `CertiLean.EndToEnd.EntryCheck.inputCheckAt_sound,
  `CertiLean.EndToEnd.EntryCheck.checkAt,
  `CertiLean.EndToEnd.EntryCheck.check_eq,
  `CertiLean.EndToEnd.EntryCheck.checkAt_sound,
  -- the global-name checks of `inputOf` on the `Clight.Positive` identifiers
  -- (no number computed from a name), equal to the tests by numbers at every evaluation, and the
  -- instances at `answer`, `identity` and `classify` (CertiLean/EndToEnd/EntryCheck.lean,
  -- tests/CertiLeanTest/EndToEnd/EntryCheck.lean)
  `CertiLean.EndToEnd.any_beq_map_eq_decide,
  `CertiLean.EndToEnd.natDisjointCheck_map_eq_decide,
  `CertiLean.EndToEnd.Evaluation.globalsCheckWithoutNumbers_eq,
  `CertiLean.EndToEnd.Evaluation.definedGlobalsTestWithoutNumbers_eq,
  -- the String/WF closure of `lp64Header_eq`: the byte decision of
  -- string equality and its equation with `instDecidableEqString`, the structural UTF-8 decoder and
  -- prefix test with their equations, `sourceIdentifier` by the decoder, the structural bitwise or,
  -- `externalFunction` by the bytes of its name and its equation with the string comparisons
  -- (CertiLean/EmitC/Utf8.lean, CertiLean/ToClight/Basic.lean, CertiLean/ToClight/LP64.lean,
  -- CertiLean/ToClight/Ground.lean)
  `CertiLean.EmitC.Utf8.bytes_inj,
  `CertiLean.EmitC.Utf8.decEq_eq,
  `CertiLean.EmitC.Utf8.codes.go_utf8EncodeChar,
  `CertiLean.EmitC.Utf8.codes.go_flatMap,
  `CertiLean.EmitC.Utf8.bytes_eq_flatMap,
  `CertiLean.EmitC.Utf8.codes_bytes,
  `CertiLean.EmitC.Utf8.startsWith_eq,
  `CertiLean.EmitC.LP64ClightContext.sourceIdentifier_eq_foldl,
  `CertiLean.EmitC.ToClight.orBitsFuel_eq,
  `CertiLean.EmitC.ToClight.orBits_eq,
  `CertiLean.EmitC.ToClight.externalFunction_eq,
  -- the default-instance forms of the definitions that compare strings by bytes, which
  -- the proofs about them rewrite with (CertiLean/EmitC/Utf8.lean, CertiLean/ToClight/LP64.lean,
  -- CertiLean/Runtime/Header/Basic.lean, CertiLean/Runtime/Header/Main.lean)
  `CertiLean.EmitC.Utf8.beq_eq,
  `CertiLean.EmitC.LP64ClightContext.globalInitializer_eq,
  `CertiLean.EmitC.RuntimeHeaderClight.withInitializers_eq,
  `CertiLean.EmitC.GeneratedMain.InlineRuntimeHeaderClight.isTransparentName_eq,
  -- the bitwise operations `land`, `lor`, `xor` and `complement` of the
  -- signed integer types against their `lean.h` bodies, generated by one command per type; those
  -- of `ISize` from `Int64` under `System.Platform.numBits = 64` (Tactic/Header/SignedBitwise.lean)
  `CertiLean.Tactic.Header.ISize.toInt64_not,
  `CertiLean.Tactic.Header.ISize.computes_word_of_toInt64,
  `CertiLean.Tactic.Header.Int8.computes_land,
  `CertiLean.Tactic.Header.Int8.computes_lor,
  `CertiLean.Tactic.Header.Int8.computes_xor,
  `CertiLean.Tactic.Header.Int8.computes_complement,
  `CertiLean.Tactic.Header.Int16.computes_land,
  `CertiLean.Tactic.Header.Int16.computes_lor,
  `CertiLean.Tactic.Header.Int16.computes_xor,
  `CertiLean.Tactic.Header.Int16.computes_complement,
  `CertiLean.Tactic.Header.Int32.computes_land,
  `CertiLean.Tactic.Header.Int32.computes_lor,
  `CertiLean.Tactic.Header.Int32.computes_xor,
  `CertiLean.Tactic.Header.Int32.computes_complement,
  `CertiLean.Tactic.Header.Int64.computes_land,
  `CertiLean.Tactic.Header.Int64.computes_lor,
  `CertiLean.Tactic.Header.Int64.computes_xor,
  `CertiLean.Tactic.Header.Int64.computes_complement,
  `CertiLean.Tactic.Header.ISize.computes_land,
  `CertiLean.Tactic.Header.ISize.computes_lor,
  `CertiLean.Tactic.Header.ISize.computes_xor,
  `CertiLean.Tactic.Header.ISize.computes_complement,
  -- `kernel_eval`'s partwise equations, the lemma that joins the parts of an
  -- `Except` result, and the partwise equations of tests/CertiLeanTest/Tactic/Kernel.lean
  -- (an `Except`, an `Option`, a plain and a nested structure result)
  `CertiLean.EndToEnd.eq_ok_of_okValue_eq,
  `CertiLean.Tactic.KernelTests.okPair_eq,
  `CertiLean.Tactic.KernelTests.somePair_eq,
  `CertiLean.Tactic.KernelTests.plainPair_eq,
  `CertiLean.Tactic.KernelTests.nested_eq,
  -- the entry checks compare names by the UTF-8 bytes of their components
  -- (CertiLean/EmitC/NameBytes.lean, `EntryCheck.typeCheck`, the lexical checks of Fragment.lean)
  `CertiLean.EmitC.Utf8.Name.bytesEq_eq,
  `CertiLean.EmitC.Utf8.Name.bytesEq_iff,
  `CertiLean.EmitC.Utf8.FVarId.bytesBEq_eq,
  `CertiLean.EmitC.Utf8.FVarId.contains_bytesBEq,
  `CertiLean.EndToEnd.argumentsCheck_eq,
  `CertiLean.EndToEnd.valueBound_eq,
  -- `ISize` as the 64-bit word (Tactic/Header/SignedWord.lean): the round trip of
  -- `Int64.toISize` and the 12 header rows of `Generate.wordRows`
  `CertiLean.Tactic.Header.ISize.toInt64_toISize,
  `CertiLean.Tactic.Header.ISize.computes_add,
  `CertiLean.Tactic.Header.ISize.computes_sub,
  `CertiLean.Tactic.Header.ISize.computes_mul,
  `CertiLean.Tactic.Header.ISize.computes_neg,
  `CertiLean.Tactic.Header.Int8.computes_toISize,
  `CertiLean.Tactic.Header.Int16.computes_toISize,
  `CertiLean.Tactic.Header.Int32.computes_toISize,
  `CertiLean.Tactic.Header.Int64.computes_toISize,
  `CertiLean.Tactic.Header.ISize.computes_toInt8,
  `CertiLean.Tactic.Header.ISize.computes_toInt16,
  `CertiLean.Tactic.Header.ISize.computes_toInt32,
  `CertiLean.Tactic.Header.ISize.computes_toInt64,
  -- the shifts of `Int8` … `Int64` (Tactic/Header/SignedShift.lean): the shift
  -- amount and the shifts at the promoted width, and the 8 header rows of
  -- `Generate.signedShiftRows`
  `CertiLean.Tactic.Header.Shift.srem_add_srem_eq,
  `CertiLean.Tactic.Header.Shift.toNat_smod,
  `CertiLean.Tactic.Header.Shift.setWidth_sshiftRight_signExtend,
  `CertiLean.Tactic.Header.Int8.computes_shiftLeft,
  `CertiLean.Tactic.Header.Int8.computes_shiftRight,
  `CertiLean.Tactic.Header.Int16.computes_shiftLeft,
  `CertiLean.Tactic.Header.Int16.computes_shiftRight,
  `CertiLean.Tactic.Header.Int32.computes_shiftLeft,
  `CertiLean.Tactic.Header.Int32.computes_shiftRight,
  `CertiLean.Tactic.Header.Int64.computes_shiftLeft,
  `CertiLean.Tactic.Header.Int64.computes_shiftRight,
  -- `abs`, `div` and `mod` of `Int8` … `ISize` (Tactic/Header/SignedArithmetic.lean):
  -- the division lemmas, the `toInt64` lemmas of `ISize` and the 15 header theorems.
  `CertiLean.Tactic.Header.Division.signExtend_setWidth_signExtend,
  `CertiLean.Tactic.Header.Division.setWidth_sdiv_signExtend,
  `CertiLean.Tactic.Header.Division.setWidth_srem_signExtend,
  `CertiLean.Tactic.Header.Division.signExtend_eq_zero_iff,
  `CertiLean.Tactic.Header.Division.signExtend_ne_minSigned,
  `CertiLean.Tactic.Header.Division.signedDiv?_signExtend,
  `CertiLean.Tactic.Header.Division.signedRem?_signExtend,
  `CertiLean.Tactic.Header.Division.longMinimum_value,
  `CertiLean.Tactic.Header.Division.longMinusOne_value,
  `CertiLean.Tactic.Header.Division.minSigned_value,
  `CertiLean.Tactic.Header.Division.minusOne_value,
  `CertiLean.Tactic.Header.ISize.toInt64_abs,
  `CertiLean.Tactic.Header.ISize.toInt64_div,
  `CertiLean.Tactic.Header.Int8.computes_abs,
  `CertiLean.Tactic.Header.Int8.computes_div,
  `CertiLean.Tactic.Header.Int8.computes_mod,
  `CertiLean.Tactic.Header.Int16.computes_abs,
  `CertiLean.Tactic.Header.Int16.computes_div,
  `CertiLean.Tactic.Header.Int16.computes_mod,
  `CertiLean.Tactic.Header.Int32.computes_abs,
  `CertiLean.Tactic.Header.Int32.computes_div,
  `CertiLean.Tactic.Header.Int32.computes_mod,
  `CertiLean.Tactic.Header.Int64.computes_abs,
  `CertiLean.Tactic.Header.Int64.computes_div,
  `CertiLean.Tactic.Header.Int64.computes_mod,
  `CertiLean.Tactic.Header.ISize.computes_abs,
  `CertiLean.Tactic.Header.ISize.computes_div,
  `CertiLean.Tactic.Header.ISize.computes_mod,
  -- the entry check of a body that calls the lowered file's internal
  -- functions (Certify4_addOne, route calls): a fuel-bounded run of the C body and of the bodies it
  -- calls, sound for `CallsReturn` and the entry program's run; its instance at `addOne`, and the
  -- row it refused, `nextTwice`, whose callee `next` is a `switch`
  -- (CertiLean/EndToEnd/EntryCheck/Calls.lean, tests/CertiLeanTest/EndToEnd/EntryCheck/Calls.lean)
  `CertiLean.CompCert.V318.Concrete.Scalar.cast_of_noValidPointer,
  `CertiLean.CompCert.V318.Concrete.Scalar.boolValue_of_noValidPointer,
  `CertiLean.CompCert.V318.Concrete.Scalar.unary_of_noValidPointer,
  `CertiLean.CompCert.V318.Concrete.Scalar.binary_of_noValidPointer,
  `CertiLean.EndToEnd.EntryCheck.Calls.overlay_of_lookup,
  `CertiLean.EndToEnd.EntryCheck.Calls.evalAt_sound,
  `CertiLean.EndToEnd.EntryCheck.Calls.evalArgsAt_sound,
  `CertiLean.EndToEnd.EntryCheck.Calls.casted_of_castedCheck,
  `CertiLean.EndToEnd.EntryCheck.Calls.computes_of_entered,
  `CertiLean.EndToEnd.EntryCheck.Calls.runStmt_sound,
  `CertiLean.EndToEnd.EntryCheck.Calls.callRun_sound,
  `CertiLean.EndToEnd.EntryCheck.Calls.lookup_of_loweredFunction,
  `CertiLean.EndToEnd.EntryCheck.Calls.inputCheckAt_sound,
  `CertiLean.EndToEnd.EntryCheck.Calls.check,
  `CertiLean.EndToEnd.EntryCheck.Calls.check_sound,
  `CertiLeanTest.EndToEnd.EntryCheck.Calls.addOne_check,
  `CertiLeanTest.EndToEnd.EntryCheck.Calls.addOne_wrong,
  `CertiLeanTest.EndToEnd.EntryCheck.Calls.addOne_runs,
  `CertiLeanTest.EndToEnd.EntryCheck.Calls.nextTwice_input,
  -- the switch rule of `CallsReturn` and `EntryCheck.Calls.runStmt` (a `switch`
  -- whose selected case returns), so the calls-form check holds at nextTwice, classify and tone,
  -- and refuses a `break` or the end of a switch; the base `CallsReturn`, the base check and its
  -- `nextTwice` tests, kept word for word, and the embedding of the base `CallsReturn`
  -- (CertiLean/Runtime/Header/Inline/CallSite.lean, CertiLean/EndToEnd/EntryCheck/Calls.lean,
  -- tests/CertiLeanTest/EndToEnd/EntryCheck/Calls.lean)
  `CertiLean.Runtime.Header.Inline.CallsReturn.switch,
  `CertiLeanTest.EndToEnd.EntryCheck.Calls.nextTwice_check,
  `CertiLeanTest.EndToEnd.EntryCheck.Calls.nextTwice_wrong,
  `CertiLeanTest.EndToEnd.EntryCheck.Calls.nextTwice_runs,
  `CertiLeanTest.EndToEnd.EntryCheck.Calls.classify_check,
  `CertiLeanTest.EndToEnd.EntryCheck.Calls.classify_wrong,
  `CertiLeanTest.EndToEnd.EntryCheck.Calls.classify_runs,
  `CertiLeanTest.EndToEnd.EntryCheck.Calls.tone_input,
  `CertiLeanTest.EndToEnd.EntryCheck.Calls.toneOf_input,
  `CertiLeanTest.EndToEnd.EntryCheck.Calls.tone_check,
  `CertiLeanTest.EndToEnd.EntryCheck.Calls.tone_wrong,
  `CertiLeanTest.EndToEnd.EntryCheck.Calls.tone_runs,
  `CertiLeanTest.EndToEnd.EntryCheck.Calls.toneOf_check,
  `CertiLeanTest.EndToEnd.EntryCheck.Calls.breakSwitch_break,
  `CertiLeanTest.EndToEnd.EntryCheck.Calls.breakSwitch_end,
  `CertiLeanTest.EndToEnd.EntryCheck.Calls.breakSwitch_return,
  `CertiLeanTest.EndToEnd.EntryCheck.Calls.callsReturn_of_base,
  `CertiLeanTest.CallsBase.CertiLean.Runtime.Header.Inline.CallsReturn,
  `CertiLeanTest.CallsBase.CertiLean.EndToEnd.EntryCheck.Calls.check,
  `CertiLeanTest.CallsBase.CertiLeanTest.EndToEnd.EntryCheck.Calls.nextTwice_stops,
  `CertiLeanTest.CallsBase.CertiLeanTest.EndToEnd.EntryCheck.Calls.nextTwice_refused,
  -- more fuel gives the same run of `EntryCheck.Calls.runStmt` and
  -- `callRun`; under `CallsClosed` a value a call `Computes` is the value of every result it
  -- `ReturnsAt`; `EntryCheck.Certificate.toCalls`, and `EntryCheck.check` with a run of `callRun`
  -- gives `Calls.check`; at a call-free body every value of `callRun` is that of the result, so
  -- any value gives `Calls.check`; their instances at `breakSwitch` and `classify`
  -- (CertiLean/EndToEnd/EntryCheck/Calls.lean, tests/CertiLeanTest/EndToEnd/EntryCheck/CallsFragment.lean)
  `CertiLean.EndToEnd.EntryCheck.Calls.runStmt_mono,
  `CertiLean.EndToEnd.EntryCheck.Calls.callRun_mono,
  `CertiLean.EndToEnd.EntryCheck.Calls.eq_of_computes_of_returnsAt,
  `CertiLean.EndToEnd.EntryCheck.Calls.toCalls_input?,
  `CertiLeanTest.FragmentBase.CertiLean.EndToEnd.EntryCheck.Calls.inputCheckAt_of_entryInputCheckAt,
  `CertiLean.EndToEnd.EntryCheck.Calls.check_of_entryCheck,
  `CertiLeanTest.FragmentBase.CertiLean.EndToEnd.EntryCheck.Calls.eq_of_callRun_of_entryInputCheckAt,
  `CertiLean.EndToEnd.EntryCheck.Calls.eq_of_callRun_of_entryCheck,
  `CertiLean.EndToEnd.EntryCheck.Calls.check_of_entryCheck_of_callFree,
  `CertiLeanTest.EndToEnd.EntryCheck.Calls.breakSwitch_return_two,
  `CertiLeanTest.EndToEnd.EntryCheck.Calls.breakSwitch_return_more,
  `CertiLeanTest.EndToEnd.EntryCheck.Calls.classifyEntryCertificate_toCalls,
  `CertiLeanTest.EndToEnd.EntryCheck.Calls.classifyEntry_input,
  `CertiLeanTest.EndToEnd.EntryCheck.Calls.classify_entryCheck,
  `CertiLeanTest.EndToEnd.EntryCheck.Calls.classifyEntry_callRun,
  `CertiLeanTest.EndToEnd.EntryCheck.Calls.classify_check_of_entryCheck,
  `CertiLeanTest.EndToEnd.EntryCheck.Calls.classifyEntry_callFree,
  `CertiLeanTest.EndToEnd.EntryCheck.Calls.classifyEntry_callRun_eq,
  `CertiLeanTest.EndToEnd.EntryCheck.Calls.classify_check_of_callFree,
  -- progress of `EntryCheck.Calls.runStmt` at a call-free body: a Clight run that
  -- returns, from a statement that `flowCheck` accepts, is a run of `runStmt`, so `callRun` gives
  -- a value; at the fuel `statementSize` of the body (`runStmt_of_runSize_le`) the `callRun`
  -- premise of `check_of_entryCheck` is `callRun_of_fragment` from `progressCheck` (`check_of_check`),
  -- and `check_sound_of_entryCheck` is the fragment soundness through the calls form
  -- (CertiLean/EndToEnd/EntryCheck/Calls.lean, tests/CertiLeanTest/EndToEnd/EntryCheck/CallsFragment.lean)
  `CertiLean.CompCert.V318.Concrete.Scalar.cast_eq_noValidPointer,
  `CertiLean.CompCert.V318.Concrete.Scalar.boolValue_eq_noValidPointer,
  `CertiLean.CompCert.V318.Concrete.Scalar.unary_eq_noValidPointer,
  `CertiLean.CompCert.V318.Concrete.Scalar.binary_eq_noValidPointer,
  `CertiLean.CompCert.V318.Concrete.Scalar.nonPointer_of_cast,
  `CertiLean.CompCert.V318.Concrete.Scalar.nonPointer_of_binary,
  `CertiLean.CompCert.V318.Concrete.Scalar.nonPointer_pointer,
  `CertiLean.CompCert.V318.Concrete.Scalar.nonPointer_undefined,
  `CertiLean.CompCert.V318.Concrete.Scalar.nonPointer_int,
  `CertiLean.CompCert.V318.Concrete.Scalar.nonPointer_long,
  `CertiLean.CompCert.V318.Concrete.Scalar.nonPointer_float,
  `CertiLean.CompCert.V318.Concrete.Scalar.nonPointer_single,
  `CertiLean.EndToEnd.EntryCheck.Calls.runStmt_of_runSize_le,
  `CertiLean.EndToEnd.EntryCheck.Calls.evalAt_of_evalExpr,
  `CertiLean.EndToEnd.EntryCheck.Calls.runStmt_of_steps,
  `CertiLean.EndToEnd.EntryCheck.Calls.parameterValue?_isSome,
  `CertiLean.EndToEnd.EntryCheck.Calls.callRun_of_returnsAt,
  `CertiLeanTest.FragmentBase.CertiLean.EndToEnd.EntryCheck.Calls.callRun_of_entryInputCheckAt,
  `CertiLean.EndToEnd.EntryCheck.Calls.callRun_of_fragment,
  `CertiLean.EndToEnd.EntryCheck.Calls.check_of_check,
  `CertiLean.EndToEnd.EntryCheck.Calls.check_sound_of_entryCheck,
  `CertiLeanTest.EndToEnd.EntryCheck.Calls.classifyEntry_progressCheck,
  `CertiLeanTest.EndToEnd.EntryCheck.Calls.classifyEntry_callRun_body,
  `CertiLeanTest.EndToEnd.EntryCheck.Calls.classifyEntryCertificate_progressCheck,
  `CertiLeanTest.EndToEnd.EntryCheck.Calls.classify_check_of_check,
  `CertiLeanTest.EndToEnd.EntryCheck.Calls.classify_runs_of_entryCheck,
  `CertiLeanTest.EndToEnd.EntryCheck.Calls.breakSwitch_flowCheck,
  -- one value at a body with calls: `closedCheck` computes the internal functions
  -- that a call reaches (`callClosure`) and checks them closed under calls with no external
  -- function, so a value of `callRun` is the returned one (`eq_of_callRun_of_closedCheck`);
  -- instances at `addOne` (a call of `lean_uint32_add`), `nextTwice`, `toneOf` and `classify`
  -- (CertiLean/EndToEnd/EntryCheck/Calls.lean, tests/CertiLeanTest/EndToEnd/EntryCheck/Calls.lean)
  `CertiLean.EndToEnd.EntryCheck.Calls.externalCallsClosed_of_closedCheck,
  `CertiLean.EndToEnd.EntryCheck.Calls.not_calledExternals_of_closedCheck,
  `CertiLean.EndToEnd.EntryCheck.Calls.eq_of_computes_of_closedCheck,
  `CertiLean.EndToEnd.EntryCheck.Calls.eq_of_callRun_of_closedCheck,
  `CertiLean.EndToEnd.EntryCheck.Calls.check_of_entryCheck_of_closedCheck,
  `CertiLeanTest.EndToEnd.EntryCheck.Calls.addOne_input,
  `CertiLeanTest.EndToEnd.EntryCheck.Calls.addOne_callFree,
  `CertiLeanTest.EndToEnd.EntryCheck.Calls.addOne_callClosure,
  `CertiLeanTest.EndToEnd.EntryCheck.Calls.addOne_closedCheck,
  `CertiLeanTest.EndToEnd.EntryCheck.Calls.nextTwice_closedCheck,
  `CertiLeanTest.EndToEnd.EntryCheck.Calls.toneOf_closedCheck,
  `CertiLeanTest.EndToEnd.EntryCheck.Calls.classifyEntry_closedCheck,
  `CertiLeanTest.EndToEnd.EntryCheck.Calls.classify_check_of_closedCheck,
  -- progress at bodies with calls, the call segments: a run from a call that
  -- returns to `stop` splits at the call into the callee's run and a shorter run of the caller
  -- (`Steps.unrebase`), the function called at a call target is its internal callee, the frame of
  -- an `entered` function, progress at a call-free callee from a run that returns, and the value
  -- and memory of a returning call of the closure, the values of the call step and the callee
  -- `entered` on them, and the values of `runStmt` no pointer
  -- (CertiLean/EndToEnd/EntryCheck/CallSteps.lean)
  `CertiLean.EndToEnd.EntryCheck.Calls.steps_call_split,
  `CertiLean.EndToEnd.EntryCheck.Calls.steps_internal_split,
  `CertiLean.EndToEnd.EntryCheck.Calls.calledFunction_eq_of_callTarget,
  `CertiLean.EndToEnd.EntryCheck.Calls.steps_callTarget_split,
  `CertiLean.EndToEnd.EntryCheck.Calls.entryFrame_of_entered,
  `CertiLean.EndToEnd.EntryCheck.Calls.callRun_of_steps,
  `CertiLean.EndToEnd.EntryCheck.Calls.eq_of_steps_of_closedCheck,
  `CertiLean.EndToEnd.EntryCheck.Calls.evalArgsAt_of_evalExprList,
  `CertiLean.EndToEnd.EntryCheck.Calls.castedCheck_of_evalArgsAt,
  `CertiLean.EndToEnd.EntryCheck.Calls.entered_of_evalArgsAt,
  `CertiLean.EndToEnd.EntryCheck.Calls.nonPointer_of_evalAt,
  `CertiLean.EndToEnd.EntryCheck.Calls.nonPointer_of_evalArgsAt,
  `CertiLean.EndToEnd.EntryCheck.Calls.nonPointer_of_runStmt,
  -- the external declarations of the inline generated-main header as the list literal that
  -- `entries_except%` generates from the runtime table: its equation with the filter by `isTransparentName`
  -- and its membership lemma (CertiLean/Runtime/Header/Main.lean)
  `CertiLean.EmitC.GeneratedMain.InlineRuntimeHeaderClight.externalSpecs_eq_filter,
  `CertiLean.EmitC.GeneratedMain.InlineRuntimeHeaderClight.mem_externalSpecs,
  -- the fixed-arity
  -- closure applications as the list literal that `entries%` generates from the map over the
  -- arities, its equation with the map (CertiLean/Runtime/Header/Basic.lean)
  `CertiLean.EmitC.RuntimeHeaderClight.closureApplySmallSpecs_eq_map,
  -- the shifts of `USize` and `ISize`
  -- (Tactic/Header/SizeShift.lean): `sizeof(long)`, the `UInt64` and `Int64` of the shifts on
  -- 64-bit targets, the bodies of `Runtime.Header.Inline.SizeShift` and the 4 header rows
  `CertiLean.Tactic.Header.SizeShift.sizeOf_long,
  `CertiLean.Tactic.Header.USize.toUInt64_shiftLeft_of_numBits,
  `CertiLean.Tactic.Header.USize.toUInt64_shiftRight_of_numBits,
  `CertiLean.Tactic.Header.ISize.toInt64_shiftLeft,
  `CertiLean.Tactic.Header.ISize.toInt64_shiftRight,
  `CertiLean.Tactic.Header.UIntType.computes_sizeShiftLeft,
  `CertiLean.Tactic.Header.UIntType.computes_sizeShiftRight,
  `CertiLean.Tactic.Header.ISize.computes_sizeShiftLeft,
  `CertiLean.Tactic.Header.ISize.computes_sizeShiftRight,
  `CertiLean.Tactic.Header.ISize.computes_shiftLeft,
  `CertiLean.Tactic.Header.ISize.computes_shiftRight,
  `CertiLean.Tactic.Header.USize.computes_shiftLeft,
  `CertiLean.Tactic.Header.USize.computes_shiftRight,
  -- the frozen `nextTwice` tests at the current header tables
  -- (tests/CertiLeanTest/EndToEnd/EntryCheck/Calls.lean): the header and `Nat` comparison
  -- bodies at the unit of `nextTwice` are empty over every table; `decide` at Clight functions
  -- does not read the instance
  `CertiLeanTest.EndToEnd.EntryCheck.Calls.nextTwice_declared_defined,
  `CertiLeanTest.EndToEnd.EntryCheck.Calls.filter_declared_eq_nil,
  `CertiLeanTest.EndToEnd.EntryCheck.Calls.nextTwice_headerBodies,
  `CertiLeanTest.EndToEnd.EntryCheck.Calls.nextTwice_headerBodies_any,
  `CertiLeanTest.EndToEnd.EntryCheck.Calls.nextTwice_natCompareBodies,
  `CertiLeanTest.EndToEnd.EntryCheck.Calls.decide_function_eq,
  -- progress at bodies with internal calls: one step of a Clight run from a
  -- statement that `flowCheckCalls` accepts (`runStmt_of_step`), a run that returns from a body
  -- whose closure passes `bodiesCheck` is a run of `runStmt` (`runStmt_of_steps_calls`, by
  -- strong induction on the length of the run), so `callRun` gives a value at some fuel and the
  -- check and its soundness follow from `progressCheckCalls`; instances at `addOne`, `nextTwice`
  -- (two internal calls of `next`, from its level-3 `returnsAtCalls`) and `classify`
  -- (CertiLean/EndToEnd/EntryCheck/Calls.lean, CertiLean/EndToEnd/EntryCheck/CallSteps.lean,
  -- tests/CertiLeanTest/EndToEnd/EntryCheck/Calls.lean, CallsFragment.lean)
  `CertiLean.EndToEnd.EntryCheck.Calls.flowCheckCalls_nil,
  `CertiLean.EndToEnd.EntryCheck.Calls.runStmt_of_step,
  `CertiLean.EndToEnd.EntryCheck.Calls.calleeChecks_of_bodiesCheck,
  `CertiLean.EndToEnd.EntryCheck.Calls.runStmt_of_steps_calls,
  `CertiLean.EndToEnd.EntryCheck.Calls.callRun_of_steps_calls,
  `CertiLean.EndToEnd.EntryCheck.Calls.callRun_of_returnsAt_calls,
  `CertiLeanTest.FragmentBase.CertiLean.EndToEnd.EntryCheck.Calls.returns_of_inputCheckAt,
  `CertiLean.EndToEnd.EntryCheck.Calls.check_of_entryCheck_of_progressCheckCalls,
  `CertiLean.EndToEnd.EntryCheck.Calls.check_sound_of_progressCheckCalls,
  `CertiLeanTest.EndToEnd.EntryCheck.Calls.addOne_progressCheckCalls,
  `CertiLeanTest.EndToEnd.EntryCheck.Calls.nextTwice_progressCheckCalls,
  `CertiLeanTest.EndToEnd.EntryCheck.Calls.nextTwice_programInput,
  `CertiLeanTest.EndToEnd.EntryCheck.Calls.nextTwice_function,
  `CertiLeanTest.EndToEnd.EntryCheck.Calls.nextTwice_callRun,
  `CertiLeanTest.EndToEnd.EntryCheck.Calls.classifyEntry_progressCheckCalls,
  `CertiLeanTest.EndToEnd.EntryCheck.Calls.classify_check_of_progressCheckCalls,
  `CertiLeanTest.EndToEnd.EntryCheck.Calls.classify_runs_of_progressCheckCalls,
  -- the external declarations of the data and setter runtime headers as the list literals that
  -- `entries_except%` generates (their equations with the filters by `isInternalName` and `isSetterName`), the one
  -- duplicate removal of the imported initialization functions by bytes (its default-equality form)
  `CertiLean.EmitC.RuntimeHeaderClight.importedInitializationSpecs_eq,
  `CertiLean.EmitC.GeneratedMain.DataRuntimeHeaderClight.externalSpecs_eq_filter,
  `CertiLean.EmitC.GeneratedMain.DataSetterRuntimeHeaderClight.externalSpecs_eq_filter,
  -- the module route of a body with internal calls (outside the closure of
  -- `check_sound`): `Returns` and the entry run from the `ReadyCallee`s of the module's members at
  -- every runtime interface, the closure and entry checks and the readback equation; instance at
  -- `nextTwice` (two calls of `next`), whose bodies `body_ready` certifies under
  -- `BodyProfile.everyRuntime` (CertiLean/EndToEnd/EntryCheck/ModuleReturns.lean;
  -- tests/CertiLeanTest/EndToEnd/EntryCheck/ModuleReturns.lean)
  `CertiLean.EndToEnd.EntryCheck.Calls.returns_of_moduleReadback,
  `CertiLean.EndToEnd.EntryCheck.Calls.runs_of_moduleReadback,
  `CertiLeanTest.EndToEnd.EntryCheck.ModuleReturns.nextTwice_moduleBodyReady,
  `CertiLeanTest.EndToEnd.EntryCheck.ModuleReturns.next_moduleBodyReady,
  `CertiLeanTest.EndToEnd.EntryCheck.ModuleReturns.nextTwice_moduleCallees,
  `CertiLeanTest.EndToEnd.EntryCheck.ModuleReturns.nextTwice_moduleReadback,
  `CertiLeanTest.EndToEnd.EntryCheck.ModuleReturns.nextTwice_moduleReturns,
  `CertiLeanTest.EndToEnd.EntryCheck.ModuleReturns.nextTwice_moduleRuns,
  -- the entry check's C name distinctness on byte lists (`decide_nodup_map`)
  `CertiLean.EndToEnd.NameIndex.decide_nodup_map,
  -- `log2` as a header row at each width (Tactic/Header/Generate.lean, the
  -- shape `loop`): the theorem over the width (Tactic/Header/Log2.lean) and the five generated
  -- header rows `computes_log2` of `lean_uint8_log2`, …, `lean_usize_log2`
  `CertiLean.Tactic.Header.UIntType.computes_log2,
  `CertiLean.Tactic.Header.UInt8.computes_log2,
  `CertiLean.Tactic.Header.UInt16.computes_log2,
  `CertiLean.Tactic.Header.UInt32.computes_log2,
  `CertiLean.Tactic.Header.UInt64.computes_log2,
  `CertiLean.Tactic.Header.USize.computes_log2,
  -- the seven ofNat/ofBitVec selections of the lowering by UTF-8 bytes against
  -- pre-encoded keys (`utf8_bytes_of%`, `utf8_bytes%`) with the links of the key lists and the base bodies as
  -- equations (CertiLean/ToClight/Function.lean)
  `CertiLean.EmitC.ToClight.ofBitVecSymbolBytes_eq,
  `CertiLean.EmitC.ToClight.ofNatSymbolBytes_eq,
  `CertiLean.EmitC.ToClight.intOfNatSymbolBytes_eq,
  `CertiLean.EmitC.ToClight.ofIntSymbolBytes_eq,
  `CertiLean.EmitC.ToClight.decNameBytes_eq,
  `CertiLean.EmitC.ToClight.natToIntSymbolBytes_eq,
  `CertiLean.EmitC.ToClight.scalarToInt64NameBytes_eq,
  `CertiLean.EmitC.ToClight.ofBitVecBodies_eq,
  `CertiLean.EmitC.ToClight.decBody_eq,
  `CertiLean.EmitC.ToClight.ofNatBodies_eq,
  `CertiLean.EmitC.ToClight.intOfNatBodies_eq,
  `CertiLean.EmitC.ToClight.natToIntBody_eq,
  `CertiLean.EmitC.ToClight.ofIntBodies_eq,
  `CertiLean.EmitC.ToClight.scalarToInt64Bodies_eq,
  -- the impure-type helper selections of the emitter by the UTF-8 bytes of the type's
  -- name (`Correspondence.SupportedType.ofExpr?`, CertiLean/EmitC/Direct/SupportedType.lean) with their base
  -- pattern matches as equations (CertiLean/EmitC/Direct/Basic.lean, CertiLean/EmitC/Init.lean)
  `CertiLean.EmitC.Correspondence.SupportedType.expr_eq,
  `CertiLean.EmitC.Correspondence.SupportedType.nameBytes_eq,
  `CertiLean.EmitC.Correspondence.SupportedType.bytes_name_of_ofNameBytes?,
  `CertiLean.EmitC.Correspondence.SupportedType.ofExpr?_eq_some_iff,
  `CertiLean.EmitC.Direct.boxOperationName_eq,
  `CertiLean.EmitC.Direct.scalarProjectionName?_eq,
  `CertiLean.EmitC.Direct.closedTermReadName_eq,
  `CertiLean.EmitC.Initialization.unboxOpName_eq,
  -- the Boolean check of the callees of a module at every runtime
  -- interface: the body validator reads only the presence of its profile's facts
  -- (Tactic/Body/Uniform.lean), `calleesCheck` and its soundness (EndToEnd/EntryCheck/Callees.lean),
  -- the module returns from `calleesCheck` (EndToEnd/EntryCheck/ModuleReturns.lean) and the
  -- `nextTwice` instance (tests/CertiLeanTest/EndToEnd/EntryCheck/ModuleReturns.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyModule.checkAt_congr,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyModule.validate_congr,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyProfile.agree_everyRuntime,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyModule.validate_everyRuntime,
  `CertiLean.EndToEnd.Closing.Input.mem_membersAt,
  `CertiLean.EndToEnd.Closing.Input.self_mem_membersAt,
  `CertiLean.EndToEnd.Closing.moduleFunctions_of_mem,
  `CertiLean.EndToEnd.EntryCheck.Calls.readyCallee_of_readyCheck,
  `CertiLean.EndToEnd.EntryCheck.Calls.nodup_of_calleesCheck,
  `CertiLean.EndToEnd.EntryCheck.Calls.callees_of_calleesCheck,
  `CertiLean.EndToEnd.EntryCheck.Calls.returns_of_calleesCheck,
  `CertiLean.EndToEnd.EntryCheck.Calls.runs_of_calleesCheck,
  `CertiLeanTest.EndToEnd.EntryCheck.ModuleReturns.nextTwice_membersAt,
  `CertiLeanTest.EndToEnd.EntryCheck.ModuleReturns.nextTwice_calleesCheck,
  `CertiLeanTest.EndToEnd.EntryCheck.ModuleReturns.nextTwice_calleesReturns,
  `CertiLeanTest.EndToEnd.EntryCheck.ModuleReturns.nextTwice_calleesRuns,
  -- the closure step: the module route of `EntryCheck.check` (the certificate's
  -- route `Route`, a fragment or a `ModuleCertificate`; `moduleCheck` with `calleesCheck`, which
  -- discharges `ReadyCallee` at every runtime interface), the return and entry run from either route
  -- and the readback check (CertiLean/EndToEnd/EntryCheck.lean, EntryCheck/Calls.lean), the
  -- instance `EntryCheck.check` at `nextTwice` by `decide +kernel` with `check_sound` and its refusals
  -- (tests/CertiLeanTest/EndToEnd/EntryCheck/Module.lean), and the base forms of `Calls` over
  -- `EntryCheck.inputCheckAt` at a fragment, frozen (tests/CertiLeanTest/EndToEnd/EntryCheck/CallsFragment.lean)
  `CertiLean.EndToEnd.EntryCheck.runs_of_returns,
  `CertiLean.EndToEnd.EntryCheck.of_inputCheckAt,
  `CertiLean.EndToEnd.EntryCheck.Calls.of_readbackCheck,
  `CertiLean.EndToEnd.EntryCheck.returns_of_moduleCheck,
  `CertiLean.EndToEnd.EntryCheck.of_routeCheckAt,
  `CertiLean.EndToEnd.EntryCheck.of_check,
  `CertiLean.EndToEnd.EntryCheck.Calls.eq_of_callRun_of_returns,
  `CertiLean.EndToEnd.EntryCheck.Calls.callRun_of_returns,
  `CertiLeanTest.EndToEnd.EntryCheck.Module.nextTwice_check,
  `CertiLeanTest.EndToEnd.EntryCheck.Module.nextTwice_runs,
  `CertiLeanTest.EndToEnd.EntryCheck.Module.nextTwice_check_wrongResult,
  `CertiLeanTest.EndToEnd.EntryCheck.Module.nextTwice_check_fragment,
  `CertiLeanTest.FragmentBase.CertiLean.EndToEnd.EntryCheck.Calls.eq_of_callRun_of_closedCheck,
  -- the unboxing and scalar-update selections of the emitter by the UTF-8 bytes of the type's name
  -- (`Correspondence.SupportedType.ofExpr?`) with their base pattern matches as equations
  -- (CertiLean/EmitC/Direct/Basic.lean); the callable-occurrence search that builds
  -- the occurrence of the whole item list (CertiLean/EmitC/Ready/Callable.lean)
  `CertiLean.EmitC.Direct.unboxOperationName_eq,
  `CertiLean.EmitC.Direct.boxOperationParameterTypes_eq,
  `CertiLean.EmitC.Direct.unboxOperationResultType_eq,
  `CertiLean.EmitC.Direct.scalarUpdateName?_eq,
  `CertiLean.EmitC.Direct.scalarUpdateParameterTypes_eq,
  -- the boolean and decidable equalities of names by the UTF-8 bytes of their components, equal to the
  -- default ones, and the lawfulness of the boolean one (CertiLean/EmitC/NameBytes.lean); the emitter's name
  -- comparisons under them (Direct.requireFunction, Direct.isTailCall, Resolve.cName, Resolve.FunctionTable.lookup,
  -- Initialization.optionalMainText, Clight.build)
  `CertiLean.EmitC.Utf8.Name.bytesBEq_eq,
  `CertiLean.EmitC.Utf8.Name.bytesLawfulBEq,
  `CertiLean.EmitC.Utf8.Name.bytesDecEq_eq,
  -- the scalar and object type tests of the initialization emitter by the UTF-8 bytes of the type's name
  -- (`Correspondence.SupportedType.ofExpr?`) with Lean's `Lean.Expr.isScalar` and `Lean.Expr.isObj` as equations
  -- (CertiLean/EmitC/Init.lean), the boxed-name test by the UTF-8 bytes of the last component with Lean's
  -- `Lean.Compiler.LCNF.isBoxedName` as an equation (CertiLean/EmitC/Resolve.lean)
  `CertiLean.EmitC.Initialization.isScalarType_eq,
  `CertiLean.EmitC.Initialization.isObjType_eq,
  `CertiLean.EmitC.Resolve.boxedSuffixBytes_eq,
  `CertiLean.EmitC.Resolve.endsInBoxed_eq,
  -- Lean's `toString` on names and imports with the comparisons that decide the escape flag
  -- (`Lean.Name.isInaccessibleUserName`, `Lean.Name.hasMacroScopes`, the test for `_`) by UTF-8 bytes, with Lean's
  -- functions and instances as equations (CertiLean/EmitC/NameBytes.lean)
  `CertiLean.EmitC.Utf8.Name.bytesIsInaccessibleUserName_eq,
  `CertiLean.EmitC.Utf8.Name.bytesHasMacroScopes_eq,
  `CertiLean.EmitC.Utf8.Name.bytesText_eq,
  `CertiLean.EmitC.Utf8.Name.bytesToString_eq,
  `CertiLean.EmitC.Utf8.Name.toString_bytesToString,
  `CertiLean.EmitC.Utf8.Import.bytesToString_eq,
  `CertiLean.EmitC.Utf8.Import.toString_bytesToString,
  -- level 3 at every runtime interface from `Computes` at the runtime interface with no
  -- external call, the proof of the call route and of `certified_decide` on it
  -- (CertiLean/Tactic/Header/ClaimCalls.lean)
  `CertiLean.Tactic.Header.totalCorrect_of_computes_silent,
  -- the lean.h links of the module route: the call table of a module names the
  -- header-row externs of `UIntHeaderClight.definitions` besides its members, at the function map
  -- `Closing.moduleLinkedFunctions members (Calls.moduleLinks links)`; the lookup of a member at it
  -- and every link an `ExternLink` (EndToEnd/EntryCheck/Callees.lean), the module route with the
  -- certificate's `links` (EndToEnd/EntryCheck.lean); the instance `EntryCheck.check` at `addOne`
  -- (one call of `UInt32.add` of lean.h) by `decide +kernel` with `check_sound` and its refusals
  -- (tests/CertiLeanTest/EndToEnd/EntryCheck/Module.lean)
  `CertiLean.EndToEnd.Closing.moduleLinkedFunctions_of_mem,
  `CertiLean.EndToEnd.EntryCheck.Calls.moduleLinks_linked,
  `CertiLeanTest.EndToEnd.EntryCheck.Module.addOne_moduleCheck,
  `CertiLeanTest.EndToEnd.EntryCheck.Module.addOne_moduleRuns,
  `CertiLeanTest.EndToEnd.EntryCheck.Module.addOne_moduleCheck_wrongResult,
  `CertiLeanTest.EndToEnd.EntryCheck.Module.addOne_moduleCheck_noLink,
  -- the links' map with the byte comparison is the map at the default comparison, the form of
  -- the links' refinements (`Header.callsRefine_externLinks`; CertiLean/EndToEnd/Closing/Module.lean)
  `CertiLean.EndToEnd.Closing.moduleLinkedFunctions_eq_or,
  -- the local write of the runtime state with the names of free variables compared by the UTF-8 bytes
  -- of their components (CertiLean/Runtime/Object.lean): the read-after-write equation under the default name
  -- equality
  `CertiLean.Runtime.State.read_write,
  -- the free variable lookups, the extern entry lookup, the runtime initializer choice and the exit-code
  -- test of the C emitter with the names compared by the UTF-8 bytes of the components (CertiLean/EmitC/Resolve.lean,
  -- Init.lean, Main.lean): the byte versions of the core definitions (CertiLean/EmitC/NameBytes.lean, Resolve.lean)
  `CertiLean.EmitC.Utf8.Expr.bytesIsConstOf_eq,
  `CertiLean.EmitC.Utf8.Name.bytesIsPrefixOf_eq,
  `CertiLean.EmitC.Resolve.externEntryFor?_eq,
  -- the void and erased tests of the C emitter and the extern check of the body validator with the
  -- name of the head constant compared by the UTF-8 bytes of the components (CertiLean/EmitC/NameBytes.lean,
  -- Direct/Body.lean, Direct.lean, Direct/Basic.lean, CertiLean/Simulation/Concrete/Body/Validate.lean): the byte
  -- versions of the core tests
  `CertiLean.EmitC.Utf8.Expr.bytesIsAppOf_eq,
  `CertiLean.EmitC.Utf8.Expr.bytesIsVoid_eq,
  `CertiLean.EmitC.Utf8.Expr.bytesIsErased_eq,
  -- the externals of the dispatcher with the big-number functions of lean.h, the release of a
  -- tagged scalar by lean_dec at the dispatcher (CertiLean/EndToEnd/Runtime/DispatcherExternals.lean) and the
  -- definitions of the inline-closure header in the program of an input (Tactic/Certify/DispatcherNodes.lean)
  `CertiLean.EndToEnd.bignumName_eq_false_of_externalCall,
  `CertiLean.EndToEnd.bignumExternal_of_eq_true,
  `CertiLean.EndToEnd.not_externalCall_dispatcher_of_bignum,
  `CertiLean.EndToEnd.externalsFunctional_dispatcher_bignum,
  `CertiLean.EndToEnd.externalsFunctional_dispatcher_payloadReleaseBignum,
  `CertiLean.EndToEnd.payloadRelease_of_mem_dispatcherExternals,
  `CertiLean.EndToEnd.functional_of_mem_dispatcherAllowed,
  `CertiLean.EndToEnd.dispatcher_taggedDec,
  `CertiLean.EndToEnd.Closing.Input.inlineHeader_mem,
  -- assignments to the pointer-typed locals of a call-site body (Runtime/Header/Inline/CallSite.lean)
  `CertiLean.Runtime.Header.Inline.setDeclaredVariable,
  `CertiLean.Runtime.Header.Inline.FrameMemory.assignBy,
  `CertiLean.Runtime.Header.Inline.CallsReturn.assignDeclared,
  -- the Int arithmetic of lean.h (lean_int_neg/add/sub/mul at small arguments, with lean_scalar_to_int64
  -- and lean_int64_to_int) as header rows (CertiLean/Tactic/Header/IntArith.lean) and its definitions in the
  -- lowering (CertiLean/ToClight/Function.lean)
  `CertiLean.Tactic.Header.IntArith.toBitVec_ofNat_emod,
  `CertiLean.Tactic.Header.IntArith.neg_ofNat_emod,
  `CertiLean.Tactic.Header.IntArith.word_ofNat_emod,
  `CertiLean.Tactic.Header.IntArith.toInt_ofNat_emod,
  `CertiLean.Tactic.Header.IntArith.minimum_signedLessEqual,
  `CertiLean.Tactic.Header.IntArith.signedLessEqual_maximum,
  `CertiLean.Tactic.Header.IntArith.toNat_boxArgument,
  `CertiLean.Tactic.Header.IntArith.computes_scalarToInt64,
  `CertiLean.Tactic.Header.IntArith.computes_int64ToInt_small,
  `CertiLean.Tactic.Header.IntArith.computes_intNeg_small,
  `CertiLean.Tactic.Header.IntArith.computes_intBinary_small,
  `CertiLean.EmitC.ToClight.exists_of_mem_intArithDefinitions,
  -- lean_scalar_to_int at every return type (one theorem;
  -- CertiLean/Tactic/Header/NatCompare.lean)
  `CertiLean.Tactic.Header.NatCompare.computes_scalarToIntAt,
  -- lean_int8_to_int to lean_int32_to_int, and lean_int8_of_nat to lean_isize_of_nat
  -- on a small Nat (the modelled result; the dispatcher nodes are lean_int8_of_nat to
  -- lean_int64_of_nat only, intOfNatKinds) (CertiLean/Tactic/Header/IntArith.lean)
  `CertiLean.Tactic.Header.IntArith.toInt_small,
  `CertiLean.Tactic.Header.IntArith.cast_long,
  `CertiLean.Tactic.Header.IntArith.computes_intToInt,
  `CertiLean.Tactic.Header.IntArith.computes_intOfNat_small,
  -- the frame of a function entry (CertiLean/Runtime/Header/Inline/CallSite.lean),
  -- the call-site judgment over a predicate of the states it runs from
  -- (CertiLean/Runtime/Header/Inline/CallSiteFrom.lean), the call of lean_alloc_closure from
  -- those states (CallSiteClosure.lean), level 3 at the runtime with lean_apply_1 over the
  -- dispatcher (CertiLean/Tactic/Header/ClaimApplication.lean), and their instances
  -- (tests/CertiLeanTest/Header/ApplicationTotal.lean)
  `CertiLean.Runtime.Header.Inline.FrameMemory.ofFunctionEntry,
  `CertiLean.Runtime.Header.Inline.Computes.callReturnsFrom,
  `CertiLean.Runtime.Header.Inline.CallsReturnFrom.steps,
  `CertiLean.Runtime.Header.Inline.CallsReturnFrom.ofFalse,
  `CertiLean.Runtime.Header.Inline.CallsReturn.callsReturnFrom,
  `CertiLean.Runtime.Header.Inline.computes_of_callsReturnFrom,
  `CertiLean.Runtime.Header.Inline.CallsReturnFrom.allocation,
  `CertiLean.Tactic.Header.definedFunctions_of_applyCalleesCheck,
  `CertiLean.Tactic.Header.totalCorrect_of_computes_applyCalleesCheck,
  `CertiLeanTest.Header.ApplicationTotal.testFunction_computes_application,
  `CertiLeanTest.Header.ApplicationTotal.testFunction_totalCorrect_application,
  `CertiLeanTest.Header.ApplicationTotal.allocateFunction_computes,
  -- no Int body at the units of the inputs of `answer`, `identity`, `classify` and `nextTwice`
  -- (tests/CertiLeanTest/EndToEnd/EntryCheck/NoIntBodies.lean)
  `CertiLeanTest.EndToEnd.EntryCheck.NoIntBodies.answer_inputNoIntBodies,
  `CertiLeanTest.EndToEnd.EntryCheck.NoIntBodies.identity_inputNoIntBodies,
  `CertiLeanTest.EndToEnd.EntryCheck.NoIntBodies.classify_inputNoIntBodies,
  `CertiLeanTest.EndToEnd.EntryCheck.NoIntBodies.nextTwice_inputNoIntBodies,
  -- the owned-block call contract: preservation of the blocks outside a set
  -- (`PreservesBlocksOutside`) and the frame memory that owns a set of blocks
  -- (CertiLean/Runtime/Header/Inline/FrameOwned.lean), the judgment `CallsReturnOwned` whose
  -- calls preserve the blocks outside the owned set, its soundness and the embedding of
  -- `CallsReturnFrom` (CallSiteFrom.lean), the call premise of lean_alloc_closure
  -- (CallSiteClosure.lean), the callee contract and the root `Computes`, the calls of
  -- lean_closure_set and the exclusive lean_apply_1 (CallSiteOwned.lean), and their instance
  -- allocation -> setter -> application -> result
  -- (tests/CertiLeanTest/Header/OwnedApplication.lean)
  `CertiLean.CompCert.V318.Concrete.Memory.State.PreservesExistingBlocks.outside,
  `CertiLean.CompCert.V318.Concrete.Memory.State.PreservesBlocksOutside.refl,
  `CertiLean.CompCert.V318.Concrete.Memory.State.PreservesBlocksOutside.validBlock,
  `CertiLean.CompCert.V318.Concrete.Memory.State.PreservesBlocksOutside.trans,
  `CertiLean.CompCert.V318.Concrete.Memory.State.PreservesBlocksOutside.mono,
  `CertiLean.CompCert.V318.Concrete.Memory.State.PreservesBlocksOutside.preservesExistingBlocks,
  `CertiLean.CompCert.V318.Concrete.Memory.State.PreservesBlocksOutside.ofAgreesAtOther,
  `CertiLean.CompCert.V318.Concrete.Memory.State.PreservesBlocksOutside.store,
  `CertiLean.CompCert.V318.Concrete.Memory.State.PreservesBlocksOutside.assignLocation,
  `CertiLean.CompCert.V318.Concrete.Memory.State.PreservesBlocksOutside.mallocFree,
  `CertiLean.CompCert.V318.Concrete.Memory.State.PreservesBlocksOutside.freeList,
  `CertiLean.CompCert.V318.Concrete.Memory.LocalAllocationInvariant.ofPreservesBlocksOutside,
  `CertiLean.Runtime.Header.Inline.FrameMemory.toOwned,
  `CertiLean.Runtime.Header.Inline.reads_assignBy,
  `CertiLean.Runtime.Header.Inline.OwnedFrameMemory.evalVar,
  `CertiLean.Runtime.Header.Inline.OwnedFrameMemory.preserved,
  `CertiLean.Runtime.Header.Inline.OwnedFrameMemory.assignBy,
  `CertiLean.Runtime.Header.Inline.CallsReturnOwned.externalPreserving,
  `CertiLean.Runtime.Header.Inline.CallsReturnOwned.steps,
  `CertiLean.Runtime.Header.Inline.CallsReturnFrom.callsReturnOwned,
  `CertiLean.Runtime.Header.Inline.callReturnsFrom_of_callsReturnOwned,
  `CertiLean.Runtime.Header.Inline.computes_of_callsReturnOwned,
  `CertiLean.Runtime.Header.Inline.allocation_externalCall,
  `CertiLean.Runtime.Header.Inline.CallsReturnOwned.setter,
  `CertiLean.Runtime.Header.Inline.CallsReturnOwned.applyOneExclusive,
  `CertiLeanTest.Header.OwnedApplication.firstFunction_computes,
  `CertiLeanTest.Header.OwnedApplication.runFunction_computes,
  `CertiLeanTest.Header.OwnedApplication.exists_firstBlock,
  `CertiLeanTest.Header.OwnedApplication.runFunction_computes_some,
  -- a result relation for a fresh heap object of a stated layout, that freed storage
  -- is never such a result, its outputs for the level-3 routes, the string layout of
  -- lean_mk_string_unchecked and its instance on every generated literal, and the release of a
  -- string by mallocFree, the string model layer and its call-site lemma (a call of
  -- lean_mk_string_unchecked returns a fresh string) (CertiLean/Source/Claim/Fresh.lean, with
  -- its uses in tests/CertiLeanTest/Source/Fresh.lean)
  `CertiLean.Source.Claim.MemRep.Fresh,
  `CertiLean.Source.Claim.MemRep.Fresh.readable,
  `CertiLean.Source.Claim.MemRep.Fresh.not_free,
  `CertiLean.Source.Claim.MemRep.Fresh.not_mallocFree,
  `CertiLean.Source.Claim.MemRep.freshOutputs,
  `CertiLean.Source.Claim.stringRep,
  `CertiLean.Source.Claim.stringAllocationMemory_fresh,
  `CertiLean.Source.Claim.stringAllocationMemory_sizeWord,
  `CertiLean.Source.Claim.stringAllocationMemory_mallocFree,
  `CertiLean.Source.Claim.exists_literalStringArgumentMemory,
  `CertiLean.Source.Claim.exists_stringFresh,
  `CertiLean.CompCert.V318.Concrete.Runtime.StringModelRuntimeLayer.Call,
  `CertiLean.CompCert.V318.Concrete.Runtime.StringModelRuntimeLayer.Call.string,
  `CertiLean.CompCert.V318.Concrete.Runtime.StringModelRuntimeLayer.extend,
  `CertiLean.CompCert.V318.Concrete.Runtime.StringModelRuntimeLayer.Call.stringLayer,
  `CertiLean.CompCert.V318.Concrete.Runtime.StringModelRuntimeLayer.fresh_of_externalCall,
  -- the calls of lean_inc and of the shared lean_apply_1 on owned blocks and their
  -- preservation leaves (CertiLean/Runtime/Header/Inline/CallSiteOwned.lean), and their
  -- instance allocation -> setter -> lean_inc -> shared application -> exclusive application
  -- (tests/CertiLeanTest/Header/SharedApplication.lean)
  `CertiLean.CompCert.V318.Concrete.Memory.State.PreservesBlocksOutside.incrementMemory,
  `CertiLean.CompCert.V318.Concrete.Memory.State.PreservesBlocksOutside.fixedIncrements,
  `CertiLean.CompCert.V318.Concrete.Memory.State.PreservesBlocksOutside.release_of_lt,
  `CertiLean.Runtime.Header.Inline.CallsReturnOwned.incRef,
  `CertiLean.Runtime.Header.Inline.CallsReturnOwned.applyOneShared,
  `CertiLeanTest.Header.SharedApplication.firstFunction_computes,
  `CertiLeanTest.Header.SharedApplication.ClosureAt.of_allocation,
  `CertiLeanTest.Header.SharedApplication.ClosureAt.storeCount,
  `CertiLeanTest.Header.SharedApplication.ClosureAt.preserved,
  `CertiLeanTest.Header.SharedApplication.ClosureAt.countAt,
  `CertiLeanTest.Header.SharedApplication.incRefN_one_one,
  `CertiLeanTest.Header.SharedApplication.sharedFunction_computes,
  `CertiLeanTest.Header.SharedApplication.exists_firstBlock,
  `CertiLeanTest.Header.SharedApplication.sharedFunction_computes_some,
  -- the memory effect of a call of the string runtime layer, the call of
  -- lean_mk_string_unchecked over the string model layer as an owned-call step whose next state
  -- holds the allocation equation and a fresh string, for every generated literal
  -- (CertiLean/Runtime/Header/Inline/CallSiteString.lean), and its instance on "hi"
  -- (tests/CertiLeanTest/Header/StringLiteralCall.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.StringRuntimeLayer.Call.objectAllocationMemory,
  `CertiLean.Runtime.Header.Inline.CallsReturnOwned.stringLiteral,
  `CertiLeanTest.Header.StringLiteralCall.literalFunction_callsReturnOwned,
  `CertiLeanTest.Header.StringLiteralCall.literalFunction_callsReturnOwned_some,
  -- the list layout as an object image (List.nil as lean_box(0), List.cons as a
  -- constructor with tag 1 and two object fields), the heap image of every list of boxed elements
  -- with its source read-back and the memory that holds it, from every initial memory
  -- (CertiLean/Source/Claim/ImageList.lean), and its instance on every string's list
  -- (tests/CertiLeanTest/Source/ImageList.lean)
  `CertiLean.Source.Claim.Encoding.listImage,
  `CertiLean.Source.Claim.Encoding.list,
  `CertiLean.CompCert.V318.Concrete.Runtime.HeapImage.sourceFrom_heap_below,
  `CertiLean.CompCert.V318.Concrete.Runtime.HeapImage.sourceFrom_heap_add,
  `CertiLean.CompCert.V318.Concrete.Runtime.HeapImage.listTail,
  `CertiLean.CompCert.V318.Concrete.Runtime.HeapImage.listCells,
  `CertiLean.CompCert.V318.Concrete.Runtime.HeapImage.ofList,
  `CertiLean.CompCert.V318.Concrete.Runtime.HeapImage.length_listCells,
  `CertiLean.CompCert.V318.Concrete.Runtime.HeapImage.getElem_listCells,
  `CertiLean.CompCert.V318.Concrete.Runtime.HeapImage.wellFormedFrom_listCells,
  `CertiLean.CompCert.V318.Concrete.Runtime.HeapImage.ofList_wellFormed,
  `CertiLean.Source.Claim.Image.read_ofList,
  `CertiLean.Source.Claim.Encoding.list_holds_ofList,
  `CertiLeanTest.Source.ImageList.char_lt_bound,
  `CertiLeanTest.Source.ImageList.stringList_holds,
  `CertiLeanTest.Source.ImageList.hi_not_h,
  -- the frame of every image under a memory that preserves every block, the memory of
  -- every heap image preserves the initial memory and every object of a heap image is fresh with
  -- the reference count 1, so every nonempty list in the memory of its heap image is a fresh result
  -- (CertiLean/Source/Claim/ImageList.lean), and its instance on every nonempty string's list
  -- (tests/CertiLeanTest/Source/ImageList.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.HeapImage.load_count_storeObjectFields,
  `CertiLean.CompCert.V318.Concrete.Runtime.HeapImage.preservesExistingBlocks_targetFrom,
  `CertiLean.CompCert.V318.Concrete.Runtime.HeapImage.preservesExistingBlocks_target,
  `CertiLean.CompCert.V318.Concrete.Runtime.HeapImage.fresh_targetFrom,
  `CertiLean.CompCert.V318.Concrete.Runtime.HeapImage.fresh_target,
  `CertiLean.Source.Claim.Image.Holds.preservesExistingBlocks,
  `CertiLean.Source.Claim.MemRep.image_holds_of_preserves,
  `CertiLean.Source.Claim.Encoding.list_fresh_ofList,
  `CertiLeanTest.Source.ImageList.stringList_fresh,
  `CertiLeanTest.Source.ImageList.stringList_kept,
  -- the frame of every image whose constructors have fewer than 256 object fields
  -- under every store at a count word and every run of the walk of lean_mark_persistent, the
  -- value of every nonempty list as a pointer of its heap image
  -- (CertiLean/Source/Claim/ImageCount.lean, CertiLean/Source/Claim/ImageList.lean), and its
  -- instances on every string's list (tests/CertiLeanTest/Source/ImageList.lean)
  `CertiLean.Source.Claim.Image.FieldsFit,
  `CertiLean.Source.Claim.Image.Holds.store_count,
  `CertiLean.Source.Claim.Image.Holds.markPersistentMemoryRun,
  `CertiLean.Source.Claim.MemRep.image_holds_store_count,
  `CertiLean.Source.Claim.MemRep.image_holds_markPersistentMemoryRun,
  `CertiLean.Source.Claim.Encoding.listImage_fieldsFit,
  `CertiLean.CompCert.V318.Concrete.Runtime.HeapImage.listTail_target_mem,
  `CertiLeanTest.Source.ImageList.stringList_fieldsFit,
  `CertiLeanTest.Source.ImageList.stringList_count_zero,
  `CertiLeanTest.Source.ImageList.stringList_marked,
  -- the model layer of lean_string_data (String.toList): the release of the string,
  -- then the heap image of its character list; the call-site lemmas (every call on a string object
  -- returns the list, held in every release, fresh on a persistent string, kept by every walk of
  -- lean_mark_persistent); the frame of every string object under the count stores and the walk
  -- (CertiLean/Source/Claim/StringData.lean), and its instances on a persistent literal string
  -- (tests/CertiLeanTest/Source/StringData.lean)
  `CertiLean.CompCert.V318.Concrete.Memory.State.loadBytes_store_of_ge,
  `CertiLean.Source.Claim.stringRep_holds_store_count,
  `CertiLean.Source.Claim.stringRep_holds_markPersistentMemoryRun,
  `CertiLean.Source.Claim.stringAllocationMemory_countWritable,
  `CertiLean.CompCert.V318.Concrete.Runtime.StringDataRuntimeLayer.stringDataName,
  `CertiLean.CompCert.V318.Concrete.Runtime.StringDataRuntimeLayer.stringDataExternal,
  `CertiLean.CompCert.V318.Concrete.Runtime.StringDataRuntimeLayer.stringDataMemory,
  `CertiLean.CompCert.V318.Concrete.Runtime.StringDataRuntimeLayer.stringDataValue,
  `CertiLean.CompCert.V318.Concrete.Runtime.StringDataRuntimeLayer.Call,
  `CertiLean.CompCert.V318.Concrete.Runtime.StringDataRuntimeLayer.Call.data,
  `CertiLean.CompCert.V318.Concrete.Runtime.StringDataRuntimeLayer.extend,
  `CertiLean.CompCert.V318.Concrete.Runtime.StringDataRuntimeLayer.eq_of_externalCall,
  `CertiLean.CompCert.V318.Concrete.Runtime.StringDataRuntimeLayer.eq_of_externalCall_persistent,
  `CertiLean.CompCert.V318.Concrete.Runtime.StringDataRuntimeLayer.holds_of_externalCall,
  `CertiLean.CompCert.V318.Concrete.Runtime.StringDataRuntimeLayer.holds_of_externalCall_markPersistentMemoryRun,
  `CertiLean.CompCert.V318.Concrete.Runtime.StringDataRuntimeLayer.fresh_of_externalCall_persistent,
  `CertiLean.CompCert.V318.Concrete.Runtime.StringDataRuntimeLayer.stringDataChars,
  `CertiLean.CompCert.V318.Concrete.Runtime.StringDataRuntimeLayer.stringDataChars_of_lt,
  `CertiLean.CompCert.V318.Concrete.Runtime.StringDataRuntimeLayer.toNat_lt_smallNatBound,
  `CertiLean.CompCert.V318.Concrete.Runtime.StringDataRuntimeLayer.holds_of_externalCall_of_lt,
  `CertiLean.CompCert.V318.Concrete.Runtime.StringDataRuntimeLayer.fresh_of_externalCall_persistent_of_lt,
  `CertiLeanTest.Source.StringData.persistentString,
  `CertiLeanTest.Source.StringData.persistentString_marked,
  `CertiLeanTest.Source.StringData.layer_empty,
  `CertiLeanTest.Source.StringData.persistentString_call,
  `CertiLeanTest.Source.StringData.hi_fresh,
  `CertiLeanTest.Source.StringData.hi_holds,
  `CertiLeanTest.Source.StringData.persistentString_result_marked,
  `CertiLeanTest.Source.StringData.stringDataChars_of_length_eq,
  `CertiLeanTest.Source.StringData.stringDataChars_of_length_eq_succ,
  `CertiLeanTest.Source.StringData.wide,
  `CertiLeanTest.Source.StringData.wide_length,
  `CertiLeanTest.Source.StringData.wide_stringDataChars,
  `CertiLeanTest.Source.StringData.wide_succ_stringDataChars,
  `CertiLeanTest.Source.StringData.hi_stringDataChars,
  -- the call of lean_string_data over its model layer as an owned-call step on every
  -- string whose count the drop keeps, whose next state holds the release and the fresh list of
  -- the string (CertiLean/Runtime/Header/Inline/CallSiteString.lean), and its instance on a
  -- shared "hi" (tests/CertiLeanTest/Header/StringDataCall.lean)
  `CertiLean.Runtime.Header.Inline.CallsReturnOwned.stringData,
  `CertiLeanTest.Header.StringDataCall.toListFunction_callsReturnOwned,
  `CertiLeanTest.Header.StringDataCall.sharedString,
  `CertiLeanTest.Header.StringDataCall.toListFunction_callsReturnOwned_some,
  -- the emitted partial application for every arity, fixed count and stored values:
  -- the closure under construction (lean_alloc_closure, then lean_closure_set into the next slot),
  -- its reads, the closure object at every count (lean_inc/lean_dec_ref stores, preservation, the
  -- exclusive lean_apply_1 at count 1), and the calls of lean_alloc_closure and lean_closure_set
  -- as owned-call steps (CertiLean/Runtime/Header/Inline/CallSitePap.lean), and its instances on
  -- a closure of arity 3 with two fixed arguments, applied once exclusively and twice (shared,
  -- then exclusive) (tests/CertiLeanTest/Header/PapInitialization.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.closureSetMemory_append_singleton,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureInitialization,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureInitialization.allocation,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureInitialization.exists_of_length_le,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureInitialization.store,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureInitialization.validBlock,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureInitialization.referenceCountRead,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureInitialization.headerRead,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureInitialization.functionRead,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureInitialization.arityRead,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureInitialization.fixedCountRead,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureInitialization.sizeWordRead,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureInitialization.freeable,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureInitialization.argumentWritable,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureInitialization.argumentLoads,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureInitialization.countWritable,
  `CertiLean.CompCert.V318.Concrete.Runtime.closureArgumentLoads_eq_of_slots,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureObject,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureObject.storeCount,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureObject.preserved,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureObject.applyOneExclusiveCall,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureInitialization.closureObject,
  `CertiLean.Runtime.Header.Inline.CallsReturnOwned.allocation,
  `CertiLean.Runtime.Header.Inline.CallsReturnOwned.closureSet,
  `CertiLeanTest.Header.PapInitialization.secondFunction_computes,
  `CertiLeanTest.Header.PapInitialization.long_decoded,
  `CertiLeanTest.Header.PapInitialization.runFunction_computes,
  `CertiLeanTest.Header.PapInitialization.shareFunction_computes,
  `CertiLeanTest.Header.PapInitialization.exists_secondBlock,
  `CertiLeanTest.Header.PapInitialization.runFunction_computes_some,
  `CertiLeanTest.Header.PapInitialization.shareFunction_computes_some,
  `CertiLeanTest.Header.PapInitialization.initialization_exists,
  `CertiLeanTest.CountAtAlias.CertiLean.CompCert.V318.Concrete.Runtime.ClosureObject.countAt,
  -- the callee contract of the owned-call steps from the caller's memory (the callee
  -- body may use the blocks that the caller passes) and the call of an internal function that
  -- receives owned objects of its caller, such as a closure, as an owned-call step
  -- (CertiLean/Runtime/Header/Inline/CallSiteOwned.lean), and its instance on a closure of arity
  -- 3 built by the caller and applied once exclusively by the callee
  -- (tests/CertiLeanTest/Header/PapInitialization.lean)
  `CertiLean.Runtime.Header.Inline.callReturnsFrom_of_callsReturnOwned_at,
  `CertiLean.Runtime.Header.Inline.CallsReturnOwned.callPassing,
  `CertiLeanTest.Header.PapInitialization.passFunction_computes,
  `CertiLeanTest.Header.PapInitialization.passFunction_computes_some,
  -- an owned frame also reads, at a name that no local shadows, the global of that
  -- name, such as the code pointer of a function (CertiLean/Runtime/Header/Inline/FrameOwned.lean);
  -- the reads of an entry frame with code pointers
  -- (CertiLean/Runtime/Header/Inline/CodePointer.lean);
  -- a root that allocates a closure on the code pointer of a global function and passes it to a
  -- callee that applies it once exclusively (tests/CertiLeanTest/Header/GlobalCodeClosure.lean)
  `CertiLean.Runtime.Header.Inline.OwnedFrameMemory.withGlobals,
  `CertiLean.Runtime.Header.Inline.GlobalRead.function,
  `CertiLean.Runtime.Header.Inline.reads_withCodePointers,
  `CertiLeanTest.Header.GlobalCodeClosure.codeFunction_computes,
  `CertiLeanTest.Header.GlobalCodeClosure.exists_codeBlock,
  `CertiLeanTest.Header.GlobalCodeClosure.rootFunction_computes,
  -- the owned-call steps of a closure route (allocation, the code pointer, a pass of
  -- the closure to a callee, its count, shared and exclusive applications, calls, temporaries and
  -- branches at invariant states; CertiLean/Runtime/Header/Inline/CallSiteSteps.lean) and the
  -- allowed externals of a closure root's level-(3) claim
  -- (CertiLean/Tactic/Header/ClaimApplication.lean)
  `CertiLean.Runtime.Header.Inline.CallsReturnOwned.weaken,
  `CertiLean.Runtime.Header.Inline.CallsReturnOwned.setTempAt,
  `CertiLean.Runtime.Header.Inline.CallsReturnOwned.callAt,
  `CertiLean.Runtime.Header.Inline.CallsReturnOwned.tailAt,
  `CertiLean.Runtime.Header.Inline.exists_codeBlock_of_member,
  `CertiLean.Runtime.Header.Inline.CallsReturnOwned.ifThenElseAt,
  `CertiLean.Runtime.Header.Inline.CallsReturnOwned.incRefAt,
  `CertiLean.Runtime.Header.Inline.CallsReturnOwned.applySharedAt,
  `CertiLean.Runtime.Header.Inline.CallsReturnOwned.applyExclusiveAt,
  `CertiLean.Runtime.Header.Inline.CallsReturnOwned.allocationAt,
  `CertiLean.Runtime.Header.Inline.CallsReturnOwned.passClosureAt,
  `CertiLean.Runtime.Header.Inline.codesGlobal_singleton,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureObject.increment,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureObject.release,
  `CertiLean.Tactic.Header.functional_of_mem_closureAllowed,
  -- copies of call results into locals, the closure
  -- object across them, and its locals at entry (CallSitePap.lean, CallSiteSteps.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureObject.ofAgreesAt,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureObject.assignOther,
  `CertiLean.Runtime.Header.Inline.local_ne_nextBlock_of_functionEntry,
  `CertiLean.Runtime.Header.Inline.InvariantStates.assign,
  `CertiLean.Runtime.Header.Inline.closureObject_keepAssign,
  -- the quiet runtime of a callee's derivation (its
  -- external calls with the empty trace), its steps at the runtime, and the calls of
  -- `lean_is_scalar` and `lean_dec` on tagged words at it (CallSiteSteps.lean)
  `CertiLean.CompCert.V318.ClightSemantics.Step.trace_eq_emptyTrace_of_quiet,
  `CertiLean.CompCert.V318.ClightSemantics.Steps.traces_empty_of_quiet,
  `CertiLean.CompCert.V318.Concrete.Steps.ofQuiet,
  `CertiLean.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer.Includes.quietTagged,
  `CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.Includes.quietTaggedDec,
  -- the calls of `lean_is_scalar` and
  -- `lean_dec` on tagged words at every runtime that includes them (CallSiteSteps.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer.Includes.tagged,
  `CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.Includes.taggedDec,
  -- the Clight1 `lean_nat_sub` on two small `Nat`s
  -- (Tactic/Header/NatSub.lean), the row behind the extern `Nat.sub` before its wiring
  `CertiLean.Tactic.Header.NatSub.computes_natSub_small,
  -- the Clight1 `lean_usize_to_nat` on a small word at a call
  -- target and the Clight1 `lean_nat_add` on two small `Nat`s (Tactic/Header/NatAdd.lean), the row
  -- behind the extern `Nat.add` before its wiring
  `CertiLean.Tactic.Header.NatAdd.computes_usizeToNat_small,
  `CertiLean.Tactic.Header.NatAdd.computes_natAdd_small,
  -- the Clight1 `lean_nat_add` and `lean_nat_sub` bodies on the fast path of the arithmetic
  -- contract (Tactic/Header/NatArithFast.lean)
  `CertiLean.Tactic.Header.NatArithFast.computes_natAdd_inline_fast,
  `CertiLean.Tactic.Header.NatArithFast.computes_natSub_inline_fast,
  -- the Clight1 `lean_nat_add` and `lean_nat_sub` bodies on a heap argument, under the
  -- contracts of `lean_nat_big_add` and `lean_nat_big_sub` (Tactic/Header/NatArithBig.lean)
  `CertiLean.Tactic.Header.NatArithBig.HeapPair.not_tagged,
  `CertiLean.Tactic.Header.NatArithBig.castedValue_of_natOf,
  `CertiLean.Tactic.Header.NatArithBig.big_callReturn,
  `CertiLean.Tactic.Header.NatArithBig.natAdd_big_callReturn,
  `CertiLean.Tactic.Header.NatArithBig.natSub_big_callReturn,
  `CertiLean.Tactic.Header.NatArithBig.natSub_callReturn,
  `CertiLean.Tactic.Header.NatArithBig.usizeToNat_big_callReturn,
  `CertiLean.Tactic.Header.NatArithBig.natAdd_overflow_callReturn,
  `CertiLean.Tactic.Header.NatArithBig.natAdd_callReturn,
  `CertiLean.Tactic.Header.NatArithBig.heap_callRun,
  -- `lean_nat_mod` on a big number by the tagged zero (Tactic/Header/NatRemainder.lean)
  `CertiLean.Tactic.Header.NatRemainder.natRemainder_callRetains,
  `CertiLean.Tactic.Header.NatRemainder.retained_relation,
  `CertiLean.Tactic.Header.NatRemainder.natRemainder_retainsApply,
  `CertiLean.Tactic.Header.NatRemainder.retained_callRunAt,
  `CertiLean.Tactic.Header.NatRemainder.remainder_built,
  `CertiLean.Tactic.Header.NatRemainder.prim_natMod_inv,
  `CertiLean.Tactic.Header.NatRemainder.natMod_clightCallRunAt,
  `CertiLean.Tactic.Header.NatArithRun.clightCallRunAt_ofEvaluation,
  `CertiLean.Tactic.Header.NatRemainder.countReady_of_preserved,
  `CertiLean.Tactic.Header.NatRemainder.MpzCounted.of_preservesExistingBlocks,
  `CertiLean.Tactic.Header.NatRemainder.MpzCounted.retainedReads,
  `CertiLean.Tactic.Header.NatRemainder.countReady_of_agreesAt,
  `CertiLean.Tactic.Header.NatRemainder.countReady_of_incrementMemory,
  `CertiLean.Tactic.Header.NatRemainder.increment_heap,
  `CertiLean.Tactic.Header.NatRemainder.MpzCounted.retainedKeeps,
  `CertiLean.Tactic.Header.NatRemainder.MpzCounted.grows,
  `CertiLean.Tactic.Header.NatRemainder.natMod_countedCallRunAt,
  `CertiLean.Tactic.Header.NatRemainder.MpzCounted.of_countsReady,
  `CertiLean.Tactic.Header.NatArithRun.mpzOf_of_natOf,
  `CertiLean.Tactic.Header.NatArithRun.clightCallRunAt,
  `CertiLean.Tactic.Header.NatArithRun.clightCallRunAt_mpzTied,
  `CertiLean.Tactic.Header.NatArithRun.arguments_of_prim,
  `CertiLean.Tactic.Header.NatArithRun.callsRefineAt_prim,
  `CertiLean.Tactic.Header.NatArithRun.kindDefinitions_lp64,
  -- the generic `lean_unbox` call of the arithmetic bodies, internal or external
  -- (Tactic/Header/UnboxCall.lean), the slice of a lowered program at one arithmetic kind and its
  -- return premise (Tactic/Header/NatArithRun.lean), the lowering of the arithmetic definitions
  -- (ToClight/Function.lean), and the primitive route over a selection of kinds
  -- (Tactic/Header/NatArithRoute.lean)
  `CertiLean.Tactic.Header.Unbox.UnboxCall.absent,
  `CertiLean.Tactic.Header.Unbox.UnboxCall.callsReturn,
  `CertiLean.Tactic.Header.Unbox.UnboxCall.steps,
  `CertiLean.Tactic.Header.NatArithRun.Slice.returnsApply,
  `CertiLean.EmitC.ToClight.exists_of_mem_natArithDefinitions,
  `CertiLean.Tactic.Header.NatArithRun.includesOf_extend,
  `CertiLean.Tactic.Header.NatArithRun.kindOp_stepped,
  `CertiLean.Tactic.Header.NatArithRun.callsRefineAt_selected,
  -- the contract claim at the Nat arithmetic contracts: the run joined with a further function
  -- map (Runtime/Contract/Closing.lean), the claim at `NatArithRun.extend` and the slice of the
  -- assembled program of a closing input (Tactic/Header/NatArithClosing.lean)
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.contractCallRunAt_with,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.natArithCallRefines_linked,
  `CertiLean.Tactic.Header.NatArithRun.lookup_sliceHeaderDefinitions,
  `CertiLean.Tactic.Header.NatArithRun.mem_of_sliceHeaderDefinitions,
  `CertiLean.Tactic.Header.NatArithRun.Slice.ofInput,
  -- the claim at every base runtime, the `lean_is_scalar` layer of its base at the inline-closure
  -- header, and the call of `lean_unbox` of a slice at either header
  -- (Tactic/Header/NatArithClosing.lean, NatArithRun.lean)
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.natArithCallRefinesOver_linked,
  `CertiLean.EndToEnd.headerNatArith_isScalar,
  `CertiLean.Tactic.Header.NatArithRun.unboxCall_of_member,
  `CertiLean.Tactic.Header.NatArithRun.Slice.unboxCall,
  -- the Clight1 `lean_int64_to_int_sint` on an `Int64` with a small
  -- `Int` (Tactic/Header/Int64Sint.lean), the row behind `Int64.toInt` before its wiring
  `CertiLean.Tactic.Header.IntArith.ofNat_toInt_emod,
  `CertiLean.Tactic.Header.IntArith.computes_int64ToIntSint_small,
  -- the Clight1 `lean_uintN_of_nat` on a small `Nat` at call targets
  -- (Tactic/Header/UIntOfNat.lean), the call-route row behind `Char.ofNatAux` and `UIntN.ofNat`
  `CertiLean.Tactic.Header.UIntOfNat.computes_uintOfNat_small,
  -- closures with fixed arguments (their construction,
  -- `lean_closure_set`, and `lean_apply_1` past them), calls that return a value into the frame,
  -- and the claim at a tower of application layers (CallSiteFixed.lean, ApplicationTower.lean,
  -- ClaimApplication.lean)
  `CertiLean.Runtime.Header.Inline.CallsReturnOwned.applySharedFixedAt,
  `CertiLean.Runtime.Header.Inline.CallsReturnOwned.applyExclusiveFixedAt,
  `CertiLean.Runtime.Header.Inline.CallsReturnOwned.callFromAt,
  `CertiLean.Runtime.Header.Inline.CallsReturnOwned.allocationFromAt,
  `CertiLean.Runtime.Header.Inline.CallsReturnOwned.closureSetAt,
  `CertiLean.Runtime.Header.Inline.CallsReturnOwned.ofClosureConstruction,
  `CertiLean.Runtime.Header.Inline.applies_extend,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureConstruction.closureObject,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureApplicationRuntimeLayer.applyCall_tower,
  `CertiLean.Tactic.Header.totalCorrect_of_computes_applyCalleesCheck_tower,
  -- the closed checks of the level-(3) claims with the identifiers compared as
  -- numbers (CertiLean/EndToEnd/Runtime/CalledExternalsKey.lean), which `Calls.closedChecks`
  -- (Tactic/Certify/CallGraph.lean) gives the level-(3) theorems
  `CertiLean.Source.Claim.callsClosedCheck_of_key,
  `CertiLean.Source.Claim.calledExternalsCheck_of_key,
  `CertiLean.Source.Claim.lookup_of_lookupKey,
  -- the row of the `Nat` comparisons at the dispatcher, whose result is the `Bool`
  -- of `Nat.decEq`, `Nat.decLt` or `Nat.decLe` (CertiLean/Tactic/Header/NatCompare.lean), that
  -- `Calls.natDecDispatcherNodes` (Tactic/Certify/DispatcherNodes.lean) gives the call route
  `CertiLean.Tactic.Header.NatCompare.natTest_eq_test,
  `CertiLean.Tactic.Header.NatCompare.computes_natTest_small,
  -- the self tail calls that `EmitC` lowers as `goto _start`,
  -- by well-founded induction on the arguments, for every function, label, relation and reader
  -- (CertiLean/Runtime/Header/Inline/CallSiteLoop.lean), that `Calls.computesLoopTheoremAt`
  -- (Tactic/Certify/Recursion.lean) gives the call route
  `CertiLean.Runtime.Header.Inline.CallsReturn.mono,
  `CertiLean.Runtime.Header.Inline.CallsReturn.loop,
  `CertiLean.Runtime.Header.Inline.computes_of_callsReturn_loop,
  -- the remainder and the correction of the fast
  -- path of `lean_int_emod` on two small `Int`s at the words of the model
  -- (Tactic/Header/IntEmod.lean), before its Clight1 body, row, dispatcher node and lowering
  `CertiLean.Tactic.Header.IntArith.emod_eq_tmod_correction,
  `CertiLean.Tactic.Header.IntArith.emod_small,
  `CertiLean.Tactic.Header.IntArith.rem?_ofNat_emod,
  `CertiLean.Tactic.Header.IntArith.emodCorrection_word,
  `CertiLean.Tactic.Header.IntArith.emodFastPath_word,
  -- the test `d == 0`, the `0` at `long`, and the header row of
  -- `lean_int_emod` on two small `Int`s (Tactic/Header/IntEmod.lean)
  `CertiLean.Tactic.Header.IntArith.equal_zero_ofNat_emod,
  `CertiLean.Tactic.Header.IntArith.toLong_zero,
  -- `lean_int_mod`: the bounds of `Int.tmod` (Tactic/Header/IntEmod.lean),
  -- the remainder of `lean_int_mod` and its header row on two small `Int`s
  -- (Tactic/Header/IntMod.lean), before its dispatcher node and lowering
  `CertiLean.Tactic.Header.IntArith.tmod_bounds,
  `CertiLean.Tactic.Header.IntArith.tmod_small,
  `CertiLean.Tactic.Header.IntArith.rem?_ofNat_tmod,
  -- the release cascade of `lean_del_core` on a heap whose counts cover the references, its
  -- source release in any order, the `lean_dec_ref` call that runs it, and the two-object heap
  -- whose child reaches count zero
  `CertiLean.Runtime.ReleaseReady.final,
  `CertiLean.Runtime.ReleaseReady.nonfinal,
  `CertiLean.Runtime.ReleaseReady.count_le_one,
  `CertiLean.Runtime.State.parentChild_releaseReady,
  `CertiLean.Runtime.State.parentChild_release,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedFunctionStateRelation.exists_cascadeDrops,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedFunctionStateRelation.exists_cascade,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedFunctionStateRelation.exists_coldRelease,
  `CertiLean.CompCert.V318.Concrete.Runtime.DecRef.exists_decRefCascadeExecution,
  -- the counted `lean_dec_ref` step on a heap whose counts cover the references, and the heap
  -- invariant of the locals that a body releases
  `CertiLean.Runtime.LocalsReady.releaseReady,
  `CertiLean.Runtime.State.parentChild_localsReady,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedDecCascadeRecursive,
  -- the `Nat` arithmetic of `lean.h`: its fast paths against the Lean definitions, its runtime
  -- functions as contracts, their satisfiability at `MpzGhost.ofExtent`, and the meaning of the
  -- inline functions under the contracts
  `CertiLean.CompCert.V318.Concrete.Runtime.MpzGhost.ofExtent_framed,
  `CertiLean.CompCert.V318.Concrete.Runtime.MpzGhost.ofExtent_preserved,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatArith.fastPath_tagged,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatArith.fastPath_some,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatArith.natOf_of_returns,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatArith.domain_exists,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatArith.Slow.Domain.retained,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatArith.returns_exists,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatArith.slowCall_effect,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatArith.inline_returns,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatArith.prim_inv,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatArith.inline_of_prim,
  -- the `Int` arithmetic of `lean.h` likewise, and the allocation the runtime functions share
  `CertiLean.CompCert.V318.Concrete.Runtime.MpzGhost.taggedWord_shiftRight_toNat,
  `CertiLean.CompCert.V318.Concrete.Runtime.MpzGhost.ofExtent_allocate,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.allocates_exists,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.Family.entry_mem_entries,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.Family.rule_result_eq,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.Family.ofExtent_admits,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.Family.includes_ofExtent,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.Family.call_returns,
  `CertiLean.CompCert.V318.Concrete.Runtime.MpzGhost.ofExtent_store,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.Effect.remainder_retained,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.retains_exists,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.Retains.natOf_eq,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.Retains.intOf_eq,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.withWord_allocates,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.ofExtent_satisfiable,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.withWord_satisfiable,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.Family.admits_of_satisfiable,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.Family.withWord_admits,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.IntArith.fastPath_tagged,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.IntArith.ediv_value,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.IntArith.emod_value,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.IntArith.intOf_of_returns,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.IntArith.domain_exists,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.IntArith.Slow.Domain.retained,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.IntArith.returns_exists,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.IntArith.apply_bounds,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.IntArith.inline_returns,
  `CertiLean.CompCert.V318.Concrete.Runtime.FundefLetTarget,
  `CertiLean.CompCert.V318.Concrete.Runtime.CallLetTarget.toFundef,
  `CertiLean.CompCert.V318.Concrete.Runtime.FundefCallLet,
  `CertiLean.CompCert.V318.Concrete.Runtime.CallLet.toFundef,
  `CertiLean.CompCert.V318.Concrete.Runtime.FundefCallLet.lowering_setup,
  `CertiLean.CompCert.V318.Concrete.Runtime.OrdinaryCallLet.lowering_setup,
  `CertiLean.CompCert.V318.Concrete.Runtime.CallsRefineAt.fundefCalls,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.fundefCallLetAt_of_lowering,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.fundefCallLet_of_lowering,
  `CertiLean.CompCert.V318.Concrete.Runtime.ImportCallLet,
  `CertiLean.CompCert.V318.Concrete.Runtime.ImportCallsRefine.fundefCalls,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.importCallLet,
  `CertiLean.CompCert.V318.Concrete.Runtime.ImportTarget,
  `CertiLean.CompCert.V318.Concrete.Runtime.ImportTarget.check,
  `CertiLean.CompCert.V318.Concrete.Runtime.ImportTarget.elim_check,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.importCallLet_of_check,
  `CertiLean.EndToEnd.ResultTypesAgree,
  `CertiLean.EndToEnd.NamesDisjoint.resultTypesAgree,
  `CertiLean.EndToEnd.resultTypesAgree_self,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureBlockRelation.withReferences,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureBlockRelation.storeCount,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureBlockRelation.countWritable,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedClosureHeapRelation.increment,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedClosureHeapRelation.decrement,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedClosureHeapRelation.release,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedClosureHeapRelation.countsReady,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedClosureHeapRelation.keepsIncrementZero,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedClosureHeapRelation.keepsDecrement,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedClosureHeapRelation.keepsRelease,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedClosureHeapRelation.keepsPreserveTarget,
  `CertiLean.CompCert.V318.Concrete.Runtime.ApplyOneExclusiveRelease.release,
  `CertiLean.CompCert.V318.Concrete.Runtime.exists_fixedIncrements,
  `CertiLean.CompCert.V318.Concrete.Runtime.decode_sharedApplyClosure,
  `CertiLean.Source.Model.IntResult.frame,
  `CertiLean.Source.Model.IntResult.unique,
  `CertiLean.Source.Model.IntResult.exists,
  `CertiLean.Source.Model.IntReps.unique,
  `CertiLean.Source.Model.IntOp.mem_all,
  `CertiLean.Source.Model.IntOp.name_inj,
  `CertiLean.Source.Model.intOpNames_facts,
  `CertiLean.Source.Model.IntOp.facts,
  `CertiLean.Source.Model.Prim.intArith_inv,
  `CertiLean.Source.Model.intArith_contract,
  `CertiLean.Source.Model.intResult?_iff,
  `CertiLean.Source.Model.intsOf?_iff,
  `CertiLean.Source.Model.intOp?_name,
  `CertiLean.Source.Model.intOp?_eq_none,
  `CertiLean.Source.Model.intOp?_of_name,
  `CertiLean.Source.Model.prim_of_primExtern?,
  `CertiLean.Source.Model.primExtern?_of_prim,
  `CertiLean.Source.Model.intResult?_locals,
  `CertiLean.Source.Model.Prim.wideToNat_inv,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.IntArith.intOp_agrees,
  `CertiLean.CompCert.V318.Concrete.Runtime.exists_nonfinalRelease,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedStoppedCallRun.of_computes,
  `CertiLean.CompCert.V318.Concrete.Runtime.exists_sharedCall,
  `CertiLean.CompCert.V318.Concrete.Runtime.exists_exclusiveCall,
  `CertiLean.CompCert.V318.Concrete.Runtime.countedApplicationsRefine,
  `CertiLean.EmitC.ToClight.addVariable,
  `CertiLean.EmitC.ToClight.mem_addVariable,
  `CertiLean.EmitC.ToClight.addVariable_of_not_mem,
  `CertiLean.EmitC.SemanticBridge.BoxedArgumentEntryStoreLowering.variables_eq,
  `CertiLean.Source.Model.IntOp.retained?_some,
  `CertiLean.Source.Model.IntOp.rep_of_retained?,
  `CertiLean.Source.Model.IntOp.Result.frame,
  `CertiLean.Source.Model.IntOp.Result.unique,
  `CertiLean.Source.Model.IntOp.Result.exists,
  `CertiLean.Source.Model.intStep?_iff,
  `CertiLean.Source.Model.intStep?_locals,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.IntArith.retained?_iff_effect,
  -- the `float` operations and comparisons at `Float32` (Tactic/Header/LeanFloat32.lean) and the
  -- facts about Lean's unpacked model for every format (Tactic/Header/LeanFloat.lean)
  `CertiLean.Tactic.Header.LeanFloat32.model_ofBits_toBits,
  `CertiLean.Tactic.Header.LeanFloat32.ofBits_toBits,
  `CertiLean.Tactic.Header.LeanFloat32.model_eq_nan_of_isNaN,
  `CertiLean.Tactic.Header.LeanFloat32.decide_lt,
  `CertiLean.Tactic.Header.LeanFloat32.decide_le,
  `CertiLean.Tactic.Header.LeanFloat32.Float32Rep,
  `CertiLean.Tactic.Header.LeanFloat32.float32Rep_distinguishes,
  `CertiLean.Tactic.Header.LeanFloat32.Float32PairRep,
  `CertiLean.Tactic.Header.LeanFloat32.float32PairRep_covers,
  `CertiLean.Tactic.Header.LeanFloat32.Float32ArgRep,
  `CertiLean.Tactic.Header.LeanFloat32.float32ArgRep_covers,
  `CertiLean.Tactic.Header.LeanFloat32.totalCorrect_add,
  `CertiLean.Tactic.Header.LeanFloat32.totalCorrect_sub,
  `CertiLean.Tactic.Header.LeanFloat32.totalCorrect_mul,
  `CertiLean.Tactic.Header.LeanFloat32.totalCorrect_div,
  `CertiLean.Tactic.Header.LeanFloat32.totalCorrect_neg,
  `CertiLean.Tactic.Header.LeanFloat32.totalCorrect_beq,
  `CertiLean.Tactic.Header.LeanFloat32.totalCorrect_lt,
  `CertiLean.Tactic.Header.LeanFloat32.totalCorrect_le,
  `CertiLean.Tactic.Header.Float32.computes_add,
  `CertiLean.Tactic.Header.Float32.computes_sub,
  `CertiLean.Tactic.Header.Float32.computes_mul,
  `CertiLean.Tactic.Header.Float32.computes_div,
  `CertiLean.Tactic.Header.Float32.computes_negate,
  `CertiLean.Tactic.Header.Float32.computes_beq,
  `CertiLean.Tactic.Header.Float32.computes_decLe,
  `CertiLean.Tactic.Header.Float32.computes_decLt,
  `CertiLean.Tactic.Header.Float32.computes_beq_toBits,
  `CertiLean.Tactic.Header.Float32.computes_lt_toBits,
  `CertiLean.Tactic.Header.Float32.computes_decLt_toBits,
  `CertiLean.Tactic.Header.Float32.computes_le_toBits,
  `CertiLean.Tactic.Header.Float32.computes_decLe_toBits,
  `CertiLean.CompCert.V318.Concrete.Binary32.model_add,
  `CertiLean.CompCert.V318.Concrete.Binary32.model_sub,
  `CertiLean.CompCert.V318.Concrete.Binary32.model_mul,
  `CertiLean.CompCert.V318.Concrete.Binary32.model_div,
  `CertiLean.CompCert.V318.Concrete.Binary32.model_neg,
  `CertiLean.CompCert.V318.Concrete.Binary32.ofBits_add,
  `CertiLean.CompCert.V318.Concrete.Binary32.ofBits_sub,
  `CertiLean.CompCert.V318.Concrete.Binary32.ofBits_mul,
  `CertiLean.CompCert.V318.Concrete.Binary32.ofBits_div,
  `CertiLean.CompCert.V318.Concrete.Binary32.ofBits_neg,
  `CertiLean.CompCert.V318.Concrete.Binary32.equal_eq_beq,
  `CertiLean.CompCert.V318.Concrete.Binary32.less_eq_lt,
  `CertiLean.CompCert.V318.Concrete.Binary32.lessEqual_eq_le,
  `CertiLean.Tactic.Header.LeanFloat.unpack_eq_notANumber,
  `CertiLean.Tactic.Header.LeanFloat.packComponents_unpack,
  -- The binary `Int` arithmetic of lean.h (`lean_int_add`, `lean_int_sub`, `lean_int_mul`) on every
  -- pair of `Int`s under the contracts of `Contract.IntArith.family`, its call runs for the source
  -- steps of `Int.add`, `Int.sub` and `Int.mul`, and the Clight run of the slow path and the route
  -- premises that it shares with the Nat arithmetic.
  `CertiLean.Tactic.Header.NatArithBig.heap_callReturn,
  `CertiLean.Tactic.Header.IntArithBig.intBinary_heap_callReturn,
  `CertiLean.Tactic.Header.IntArithBig.intBinary_small_callReturn,
  `CertiLean.Tactic.Header.IntArithBig.int64ToInt_big_callReturn,
  `CertiLean.Tactic.Header.IntArithBig.intBinary_overflow_callReturn,
  `CertiLean.Tactic.Header.IntArithBig.intBinary_callReturn,
  `CertiLean.Tactic.Header.NatArithRun.mpzTied_reads,
  `CertiLean.Tactic.Header.NatArithRun.mpzTied_grows,
  `CertiLean.Tactic.Header.IntArithRun.mpzOf_of_intOf,
  `CertiLean.Tactic.Header.IntArithRun.intObject_valid,
  `CertiLean.Tactic.Header.IntArithRun.clightCallRunAt,
  `CertiLean.Tactic.Header.IntArithRun.clightCallRunAt_mpzTied,
  `CertiLean.Tactic.Header.IntArithRun.callsRefineAt_prim,
  -- `lean_scalar_to_int64` and the fast path of the binary `Int` arithmetic at either header's
  -- `lean_unbox` (Tactic/Header/NatCompare.lean, IntArith.lean), the LP64 lowering and the slice
  -- of an operation and the primitive route over a selection of operations
  -- (Tactic/Header/IntArithRoute.lean), and the contract claim at the `Int` arithmetic contracts
  -- with the slice of the assembled program of a closing input (Tactic/Header/IntArithClosing.lean)
  `CertiLean.Tactic.Header.NatCompare.computes_scalarToIntAt_of_unboxCall,
  `CertiLean.Tactic.Header.IntArith.computes_scalarToInt64_of_unboxCall,
  `CertiLean.Tactic.Header.IntArith.computes_intBinary_small_of_unboxCall,
  `CertiLean.Tactic.Header.IntArithRun.identifiersIn_lp64,
  `CertiLean.Tactic.Header.IntArithRun.kindDefinitions_lp64,
  `CertiLean.Tactic.Header.IntArithRun.scalarToInt64Definitions_lp64,
  `CertiLean.Tactic.Header.IntArithRun.SliceCore.unboxCall,
  `CertiLean.Tactic.Header.IntArithRun.Slice.returnsEval,
  `CertiLean.Tactic.Header.IntArithRun.includesOf_extend,
  `CertiLean.Tactic.Header.IntArithRun.callsRefineAt_selected,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.intArithCallRefinesOver_linked,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.intArithCallRefines_linked,
  `CertiLean.Tactic.Header.IntArithRun.lp64Identifiers_box,
  `CertiLean.Tactic.Header.IntArithRun.Slice.ofInput,
  `CertiLean.Tactic.Header.FloatOrder.compare_scaled,
  `CertiLean.Tactic.Header.FloatOrder.canonical_of_unpack,
  `CertiLean.Tactic.Header.FloatOrder.lt_iff,
  `CertiLean.Tactic.Header.FloatOrder.toInt_of_le_false,
  `CertiLean.Tactic.Header.FloatOrder.le_toInt,
  `CertiLean.Tactic.Header.FloatOrder.floatToIntInRange_eq,
  `CertiLean.Tactic.Header.FloatCast.computes_cast,
  `CertiLean.Tactic.Header.Float.computes_toUInt8,
  `CertiLean.Tactic.Header.Float.computes_toUInt16,
  `CertiLean.Tactic.Header.Float.computes_toUInt32,
  `CertiLean.Tactic.Header.Float.computes_toUInt64,
  `CertiLean.Tactic.Header.FloatOrder.roundToInt_negative,
  `CertiLean.Tactic.Header.FloatOrder.beq_self_iff,
  `CertiLean.Tactic.Header.FloatOrder.lt_neg_iff,
  `CertiLean.Tactic.Header.FloatOrder.pos_of_scaled,
  `CertiLean.Tactic.Header.FloatOrder.toInt_le,
  `CertiLean.Tactic.Header.FloatOrder.le_toInt_signed,
  `CertiLean.Tactic.Header.FloatOrder.floatToIntInRange_signed,
  `CertiLean.Tactic.Header.FloatCast.notEqual_self,
  `CertiLean.Tactic.Header.FloatCast.lessEqual_zero_of_notEqual,
  `CertiLean.Tactic.Header.FloatCast.cast_i8_signed_mod,
  `CertiLean.Tactic.Header.FloatCast.cast_i16_signed_mod,
  `CertiLean.Tactic.Header.Float.computes_toInt8,
  `CertiLean.Tactic.Header.Float.computes_toInt16,
  `CertiLean.Tactic.Header.Float.computes_toInt32,
  `CertiLean.Tactic.Header.Float.computes_toInt64,
  -- `lean_int_neg` at either header's `lean_unbox` (Tactic/Header/IntArith.lean), on every `Int`
  -- under the contract of `lean_int_big_neg` (Tactic/Header/IntArithBig.lean), and the source
  -- steps of every kind of the fast path of the `Int` arithmetic (Tactic/Header/IntArithRun.lean)
  `CertiLean.Tactic.Header.IntArith.computes_intNeg_small_of_unboxCall,
  `CertiLean.Tactic.Header.IntArithBig.intNeg_heap_callReturn,
  `CertiLean.Tactic.Header.IntArithBig.intNeg_small_callReturn,
  `CertiLean.Tactic.Header.IntArithBig.intNeg_overflow_callReturn,
  `CertiLean.Tactic.Header.IntArithBig.intNeg_callReturn,
  `CertiLean.Tactic.Header.IntArithRun.retained?_intOp,
  `CertiLean.Tactic.Header.IntArithRun.returnsEval_of,
  `CertiLean.Tactic.Header.IntArithRun.intOf_of_intReps,
  -- the calls of a selection of kinds refine over its function map, under every invariant
  -- (Tactic/Header/NatArithRun.lean)
  `CertiLean.Tactic.Header.NatArithRun.callsRefineAt_selectedMap,
  -- The counted closure-application let: the closure entry premise, the lowering of
  -- `x = lean_apply_n(f, y₁, …, yₙ);`, the step for both branches of `lean_apply_n`, the
  -- closure call run, the claim over closure applications and the instances at `natAddCall` and
  -- at the closure application of `applyTo` (Closure/ApplicationLet.lean,
  -- EndToEnd/Closing/ClosureCounted.lean, tests/CertiLeanTest/Header/ApplyLet.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedLocatedRecursiveWith.closureCountedRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.CallArgumentTypes.ofTypes_emitted,
  `CertiLean.CompCert.V318.Concrete.Runtime.closureApplicationLowering,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedClosureApplicationLetRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.MatchedApplyClosure.isObject,
  `CertiLean.CompCert.V318.Concrete.Runtime.EntryCountedCallRun.closureCountedCallRun,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureCountedCallRun.of_closureCountedRecursive,
  `CertiLean.EndToEnd.EntryCountedRefinesWith.entryClosureCountedRefines,
  `CertiLeanTest.Header.ApplyLet.natAddCall_isObject,
  `CertiLeanTest.Header.ApplyLet.natAdd_applications,
  `CertiLeanTest.Header.ApplyLet.natAdd_resultsObjects,
  `CertiLeanTest.Header.ApplyLet.closures_empty,
  `CertiLeanTest.Header.ApplyLet.applyTo_bounded,
  `CertiLeanTest.Header.ApplyLet.applyTo_argumentTypes,
  `CertiLeanTest.Header.ApplyLet.applyTo_argumentsSetup,
  -- Counted calls over added external calls and at the closure-application runtime
  -- (Heap/CountedExternalUnion.lean, tests/CertiLeanTest/Heap/ClosureApplicationCallRun.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedCallsRefine.externalUnion,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedCallsRefine.closureApplication,
  `CertiLeanTest.Heap.ClosureApplicationCallRun.firstExport_closureApplicationCallRun,
  -- The base line check rejects every closure application and every full application of the current function
  -- (tests/CertiLeanTest/EndToEnd/NameBytesBefore71.lean)
  -- The type key of the lexical checks is the prefix at every name whose last component is not `_impl`, and the
  -- base tag check rejects the two constructors of `Lean.Name._impl` (tests/CertiLeanTest/EndToEnd/NameBytesBefore71.lean)
  -- The string runtime calls `lean_string_size`, `lean_string_eq` and `lean_string_utf8_get` and the
  -- binary32 widening and comparisons (Tactic/Header/StringSize.lean, Tactic/Header/StringEq.lean,
  -- Runtime/Contract/StringEq.lean, Runtime/Contract/StringGet.lean, Tactic/Header/FloatSingle.lean)
  `CertiLean.Tactic.Header.StringSize.computes_toString,
  `CertiLean.Tactic.Header.StringSize.callReturnsFrom_size,
  `CertiLean.Tactic.Header.StringSize.callReturnsFrom_byteSize,
  `CertiLean.Tactic.Header.StringSize.callReturnsFrom_byteSize_small,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.StringEqCold.det,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.StringEqCold.result_eq,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.StringEqCold.result_bool,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.stringEqCold_model,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.externalCall_stringEqCold,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.includesOf_stringEqCold,
  `CertiLean.Tactic.Header.StringEq.binary_sameObject,
  `CertiLean.Tactic.Header.StringEq.validPointer_preserved,
  `CertiLean.Tactic.Header.StringEq.callReturnsFrom_eq,
  `CertiLean.Tactic.Header.StringEq.callReturnsFrom_decEq,
  `CertiLean.Tactic.Header.FloatSingle.unpack_pack_normal,
  `CertiLean.Tactic.Header.FloatSingle.exponent_lt_of_unpack,
  `CertiLean.Tactic.Header.FloatSingle.round_of_le,
  `CertiLean.Tactic.Header.FloatSingle.round_binary64,
  `CertiLean.Tactic.Header.FloatSingle.model_ofSingle,
  `CertiLean.Tactic.Header.FloatSingle.model_ofSingle_zero,
  `CertiLean.Tactic.Header.FloatSingle.model_ofSingle_infinity,
  `CertiLean.Tactic.Header.FloatSingle.roundToInt_shift,
  `CertiLean.Tactic.Header.FloatSingle.less_ofSingle_iff,
  `CertiLean.Tactic.Header.FloatSingle.neg_less_ofSingle_iff,
  `CertiLean.Tactic.Header.FloatSingle.lessEqual_zero_ofSingle,
  `CertiLean.Tactic.Header.FloatSingle.model_nan64,
  `CertiLean.Tactic.Header.FloatSingle.model_ofSingle_nan,
  `CertiLean.Tactic.Header.FloatSingle.model_nan32,
  `CertiLean.Tactic.Header.FloatSingle.scaled_binary64,
  `CertiLean.Tactic.Header.FloatSingle.compare_ofSingle,
  `CertiLean.Tactic.Header.FloatSingle.less_ofSingle,
  `CertiLean.Tactic.Header.FloatSingle.less_bound_ofSingle,
  -- The casts of `float` to the fixed-width integers, through the exact conversion to `double`
  -- (Tactic/Header/FloatSingle.lean, Tactic/Header/FloatCast.lean)
  `CertiLean.Tactic.Header.FloatSingle.map_ofSingle,
  `CertiLean.Tactic.Header.FloatSingle.toInt_ofSingle,
  `CertiLean.Tactic.Header.FloatSingle.floatToIntInRange_ofSingle,
  `CertiLean.Tactic.Header.FloatSingle.notEqual_ofSingle,
  `CertiLean.Tactic.Header.FloatCast.computes_cast_of,
  `CertiLean.Tactic.Header.FloatCast.model_toBits32,
  `CertiLean.Tactic.Header.FloatCast.computes_cast_single,
  `CertiLean.Tactic.Header.Float32.computes_toUInt8,
  `CertiLean.Tactic.Header.Float32.computes_toUInt16,
  `CertiLean.Tactic.Header.Float32.computes_toUInt32,
  `CertiLean.Tactic.Header.Float32.computes_toUInt64,
  `CertiLean.Tactic.Header.Float32.computes_toInt8,
  `CertiLean.Tactic.Header.Float32.computes_toInt16,
  `CertiLean.Tactic.Header.Float32.computes_toInt32,
  `CertiLean.Tactic.Header.Float32.computes_toInt64,
  -- The certified bodies that apply closures: the name separation of `lean_apply_n`, the counted
  -- closure recursion and the closure call run of a body certified by `ClosureBodyReady`, and the
  -- instances of their premises (Closure/BodyReady.lean,
  -- tests/CertiLeanTest/Header/ApplyBody.lean)
  `CertiLean.EmitC.ClosureApplicationFunctionNames.fixedGeneratedNameSeparation,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureBodyReady.closureCountedRecursive,
  -- the same to every result relation of the tails, and to the closure blocks after the return
  -- (Closure/BodyReadyTo.lean, tests/CertiLeanTest/Closure/BodyReadyTo.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureBodyReady.closureCountedRecursiveOn,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureBodyReady.closureCountedRecursiveTo,
  -- and the call runs of such a body back to the callers that hold the closure blocks
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedClightCallRunAboveTo.of_closureCountedRecursiveAt,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureBodyReady.closureCountedCallRunAt,
  -- and the closed calls of a module whose callees apply closures, at every final premise and
  -- at the closure blocks
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureSignaturesAt.closureCallsRefineTo,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureSignaturesAt.closureCallsRefineAt,
  -- and the counted calls of a module at the closure blocks
  `CertiLean.CompCert.V318.Concrete.Runtime.CalleeBodyReadyWith.closureReturnAt,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedClightCallRunAbove.clightCallRunAt,
  `CertiLean.CompCert.V318.Concrete.Runtime.ReadySignaturesAt.countedCallsAt,
  `CertiLean.CompCert.V318.Concrete.Runtime.ReadySignaturesAt.countedCallsRefineAt,
  `CertiLean.CompCert.V318.Concrete.Runtime.ReadySignaturesAt.callsRefineWith_of_signatures,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureSignaturesAt.callsRefineAt,
  -- and the module claim at the closure blocks
  `CertiLean.EndToEnd.ModuleEntryClosureCountedRefinesAt.toWith,
  `CertiLean.EndToEnd.Closing.callsRefineAt_closureLinks,
  `CertiLean.EndToEnd.Closing.moduleEntryClosureCountedRefinesAt_closures,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.entryClosureRefinesAt,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.entryClosureCalleesRefinesAt,
  `CertiLean.EndToEnd.Closing.moduleEntryClosureOwnedRefinesAt_closed,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.headerEntryClosureOwnedCallsRefinesAt,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.headerEntryClosureSpinesCallsRefinesTo,
  `CertiLean.EndToEnd.Closing.moduleEntryClosureSpinesRefinesTo_closedWith,
  `CertiLean.EndToEnd.ModuleEntryClosureSpinesRefinesTo.owned,
  `CertiLean.EndToEnd.ClosureHeapPlaced.of_world,
  `CertiLean.EndToEnd.ClosureCallerReady.of_world,
  `CertiLean.EndToEnd.ClosureCallerReady.place,
  `CertiLean.EndToEnd.ClosureCallerReady.call,
  `CertiLean.EndToEnd.ClosureCallerReady.allocateConstructor,
  `CertiLean.EndToEnd.ClosureCallerReady.closureBlock,
  `CertiLean.EndToEnd.ClosureCallerReady.mono,
  `CertiLean.EndToEnd.ClosureCallerReady.of_staticWorld,
  `CertiLean.EndToEnd.ClosureEntryReached.ready,
  `CertiLean.EndToEnd.ClosureStaticReached.ready,
  `CertiLean.EndToEnd.ClosureStaticReached.of_entry,
  `CertiLean.EndToEnd.WarmCountedRefinesAt.staticReached,
  `CertiLean.EndToEnd.WarmCountedRefines.staticReached,
  `CertiLean.EndToEnd.Closing.WarmModuleCountedRefinesAt.staticReached,
  `CertiLean.EndToEnd.ModuleEntryClosureOwnedRefinesAt.reached,
  `CertiLean.EndToEnd.ClosureReachedRun.of_callRun,
  `CertiLean.EndToEnd.ModuleEntryClosureOwnedInitialRefines.reachedRefines,
  `CertiLean.EndToEnd.ModuleEntryClosureCountedInitialRefines.reachedRefines,
  `CertiLean.EndToEnd.ModuleEntryClosureSpinesInitialRefines.reachedRefines,
  `CertiLean.EndToEnd.ClosureEntryReached.of_found,
  `CertiLean.EndToEnd.ClosureEntryReached.heap_singleThreaded_one,
  `CertiLean.EndToEnd.ClosureEntryReached.countsFit,
  `CertiLean.EndToEnd.ClosureEntryReached.room_fits,
  `CertiLean.EndToEnd.ClosureEntryReached.singleThreaded_below,
  `CertiLean.EndToEnd.ClosureEntryReached.next_eq,
  `CertiLean.EndToEnd.ClosureEntryReached.fieldsBelowNext,
  `CertiLean.EndToEnd.ClosureEntryReached.argumentsReady_of_scalars,
  `CertiLean.EndToEnd.ClosureReachedRun.of_scalars,
  `CertiLean.EndToEnd.keptArguments_scalars_of_none,
  `CertiLean.EndToEnd.ModuleEntryClosureOwnedReachedRefines.unkept,
  `CertiLean.EndToEnd.ModuleEntryClosureSpinesReachedRefines.unkept,
  `CertiLean.EndToEnd.ClosureEntryReached.exists_construct,
  `CertiLean.EndToEnd.ClosureEntryReached.exists_place,
  `CertiLean.Runtime.ReleaseReady.allocateClosure,
  `CertiLean.EndToEnd.ClosureRootsReached.entry,
  `CertiLean.EndToEnd.ClosureRootsReached.releaseReady,
  `CertiLean.EndToEnd.ClosureRootsReached.argumentsReady,
  `CertiLean.EndToEnd.ClosureRootsReached.exists_construct,
  `CertiLean.EndToEnd.ClosureRootsReached.exists_place,
  `CertiLean.EndToEnd.ClosureRootsRun.of_ready,
  `CertiLean.EndToEnd.ModuleEntryClosureOwnedReachedRefines.rootsRefines,
  `CertiLean.EndToEnd.ModuleEntryClosureSpinesReachedRefines.rootsRefines,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.headerEntryClosureSpinesPapRefinesTo,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedClightCallRunAboveTo.mono_after,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureOwnedBodyReady.mono_after,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureCasesReadyOn.mono_after,
  `CertiLean.CompCert.V318.Concrete.Runtime.PointedClosureRelation.eq_of_pointers,
  `CertiLean.CompCert.V318.Concrete.Runtime.codePointers_of_baseContext,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureOwnedCallsRefineAt.ownedCallRun,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureOwnedBodyReady.ofCheckCallAt,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureOwnedBodyReady.closureCountedRecursivePointed,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureOwnedCallsRefineAt.mono_after,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureOwnedBodiesReturn.pointed,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureOwnedCallsRefineAt.of_closedCallWith,
  `CertiLean.EndToEnd.Closing.moduleEntryClosureOwnedRefinesAt_closedWith,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureBodyReady.closureCountedCallRunTo,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureBodyReadyOn.ofCheckPap,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureBodyReadyOn.papMember_of_value,
  `CertiLeanTest.Header.ApplyBody.applyTo_applyPremises,
  -- The module claim of a body that applies closures (EndToEnd/Closing/ClosureModule.lean)
  `CertiLean.EndToEnd.Closing.moduleEntryClosureCountedRefinesWith_linked,
  -- The claim of one body that applies a closure parameter at the applications whose code runs as
  -- counted callees, and the validator profile of its runtime and primitives
  -- (EndToEnd/Closing/ClosureModule.lean, Tactic/Body/ClosureProfile.lean)
  `CertiLean.EndToEnd.Closing.entryClosureCountedRefines,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyProfile.closureApplication,
  -- The claim that the counted route states for a body of the line route that applies closure
  -- parameters, and the header of `lean_apply_n` at every fixed arity
  -- (EndToEnd/Closing/ClosureModule.lean)
  `CertiLean.EndToEnd.Closing.Input.LineCalleeReady.entryClosureCountedRefines,
  `CertiLean.EndToEnd.lp64ApplicationHeader,
  -- The array representation over every element representation, the `Array` source steps, the
  -- Clight body of `lean_array_get_size` and the contracts of `lean_mk_empty_array_with_capacity`
  -- and `lean_array_push`, with their instances (Source/Claim/ArrayRep.lean,
  -- Source/Claim/ArrayCall.lean, Runtime/Contract/ArrayEmpty.lean, Runtime/Contract/ArrayPush.lean,
  -- Tactic/Header/ArraySize.lean, Tactic/Certify/ArrayTie.lean, Tactic/Certify/ArrayCall.lean)
  `CertiLean.Source.Model.arrayRep_same_iff,
  `CertiLean.Source.Model.ArrayRep.unique,
  `CertiLean.Source.Model.ArrayOp.names_facts,
  `CertiLean.Source.Model.ArrayOp.name_inj,
  `CertiLean.Source.Model.ArrayOp.name_not_mem,
  `CertiLean.Source.Model.call_withArrayCalls_prims,
  `CertiLean.Source.Model.not_call_withArrayCalls_prims,
  `CertiLean.Source.Model.ArrayOp.arrayObject_valid,
  `CertiLean.Source.Model.ArrayOp.Step.frame,
  `CertiLean.Source.Model.ArrayOp.Step.wellFormed,
  `CertiLean.Source.Model.ArrayOp.Step.unique,
  `CertiLean.Source.Model.ArrayOp.empty_rep,
  `CertiLean.Source.Model.ArrayOp.push_rep,
  `CertiLean.Source.Model.ArrayOp.size_rep,
  `CertiLean.Source.Model.ArrayOp.size_exists,
  `CertiLean.Source.Model.pushes_exists,
  `CertiLean.Source.Model.literal_exists,
  `CertiLean.Source.Claim.ArrayFields.size_eq,
  `CertiLean.Source.Claim.ArrayFields.capacity_eq,
  `CertiLean.Source.Claim.ArraySlots.unique,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.ArrayPushInPlace.det,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.ArrayPushInPlace.result_eq,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.ArrayPushInPlace.result_rep,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.arrayPush_model,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.externalCall_arrayPush,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.includesOf_arrayPush,
  `CertiLean.Source.Claim.arrayRep_nil,
  `CertiLean.Source.Claim.arrayAllocationMemory_exists,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.ArrayPushInPlace.after,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.arrayPushes_exists,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.arrayLiteral_exists,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.ArrayPushes.nextBlock_eq,
  `CertiLean.Tactic.Header.StringSize.callReturnsFrom_sizeWord,
  `CertiLean.Tactic.Header.ArraySize.callReturnsFrom_getSize,
  `CertiLean.Tactic.Header.ArraySize.callReturnsFrom_getSize_small,
  `CertiLean.Tactic.Certify.ArrayCall.ArrayBlock.ofAgreesAt,
  `CertiLean.Tactic.Certify.ArrayCall.ArrayBlock.rep,
  `CertiLean.Tactic.Certify.ArrayCall.ArrayBlock.of_rep,
  `CertiLean.Tactic.Certify.ArrayCall.ArrayTieAt.preserveTarget,
  `CertiLean.Tactic.Certify.ArrayCall.size_callRunAt,
  `CertiLean.Tactic.Certify.ArrayCall.push_callRunAt,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.arrayAllocationMemory_preservesExistingBlocks,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.ArrayEmptyAllocates.det,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.arrayEmpty_model,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.includesOf_arrayEmpty,
  `CertiLean.Tactic.Certify.ArrayCall.empty_callRunAt,
  `CertiLean.Tactic.Certify.ArrayCall.RouteTie.write_of_assign,
  `CertiLean.Tactic.Certify.ArrayCall.callee_callRunAt,
  `CertiLean.Tactic.Certify.ArrayCall.keptCallee_callRunAt,
  `CertiLean.CompCert.V318.Concrete.Runtime.ContractLayer.IncludesOf.one,
  `CertiLean.Tactic.Certify.ArrayCall.callee_calls,
  `CertiLean.Source.Model.ArrayOp.Step.reads,
  `CertiLean.Tactic.Certify.ArrayCall.callee_typed,
  `CertiLean.CompCert.V318.Concrete.Runtime.TableCallsRefineAt.of_runs,
  `CertiLean.CompCert.V318.Concrete.Runtime.TableCallsRefineAt.of_kept,
  -- the contract route at the reads of the `Array` table (Tactic/Certify/ContractArray.lean)
  `CertiLean.EndToEnd.Closing.Input.contractSources_arrayOp,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.contractArrayCallRunAt,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.contractArrayCallRefines,
  -- The four division functions `lean_int_div`, `lean_int_mod`, `lean_int_ediv` and
  -- `lean_int_emod`: the quotient of `lean_int_div`, the correction of `lean_int_ediv`, the small
  -- remainders, the one overflow, the run of the four Clight1 bodies on two small `Int`s to their
  -- last statement and the header row (Tactic/Header/IntDivision.lean), before their dispatcher
  -- nodes and lowering
  `CertiLean.Tactic.Header.IntArith.div?_ofNat_tdiv,
  `CertiLean.Tactic.Header.IntArith.edivCorrection_word,
  `CertiLean.Tactic.Header.IntArith.apply_small_of_remainder,
  `CertiLean.Tactic.Header.IntArith.apply_small_or_overflow,
  `CertiLean.Tactic.Header.IntArith.divisionStop,
  `CertiLean.Tactic.Header.IntArith.reach_intDivision,
  `CertiLean.Tactic.Header.IntArith.computes_intDivision_small,
  -- The four division functions under the contracts of `Contract.IntArith`: the slow path of a
  -- body of the shape of `lean_nat_add` at an `Int` operation (Tactic/Header/IntArithBig.lean),
  -- the heap, small and overflow calls of the four bodies, the structure of their targets and
  -- their union over it, and their union with no target for `lean_big_int64_to_int`
  -- (Tactic/Header/IntDivisionBig.lean)
  `CertiLean.Tactic.Header.IntArithBig.heap_callReturnInt,
  `CertiLean.Tactic.Header.IntArithBig.division_heap_callReturn,
  `CertiLean.Tactic.Header.IntArithBig.division_small_callReturn,
  `CertiLean.Tactic.Header.IntArithBig.division_overflow_callReturn,
  `CertiLean.Tactic.Header.IntArithBig.division_callReturn,
  `CertiLean.Tactic.Header.IntArithBig.DivisionTargets,
  `CertiLean.Tactic.Header.IntArithBig.DivisionTargets.callReturn,
  -- Two values that the ghost of `Contract.IntArith` reads as `Int`s are two scalar objects or a
  -- heap pair (Tactic/Header/IntArithBig.lean)
  `CertiLean.Tactic.Header.IntArithBig.tagged_or_heapPair,
  -- `lean_nat_div` and `lean_nat_mod`: the C quotient and remainder of two `size_t`, the small
  -- path of both Clight1 bodies, their slow path under the contracts of `Contract.NatArith` and
  -- the union (Tactic/Header/NatDivision.lean)
  `CertiLean.Tactic.Header.NatDivision.divRem?_ofNat,
  `CertiLean.Tactic.Header.NatDivision.computes_natDivision_small,
  `CertiLean.Tactic.Header.NatDivision.natDivision_big_callReturn,
  `CertiLean.Tactic.Header.NatDivision.natDivision_callReturn,
  -- Two values that the ghost reads as `Nat`s are two scalar objects or a heap pair
  -- (Tactic/Header/NatArithBig.lean)
  `CertiLean.Tactic.Header.NatArithBig.tagged_or_heapPair,
  -- The ownership checker on a partial application: what it accepts, the allocation of the
  -- closure in `Holds` and one accepted step that keeps `Tracks`
  -- (Source/Ownership/Closure.lean)
  `CertiLean.Source.Ownership.Invariant.letValue_of_partialApplication,
  `CertiLean.Source.Ownership.Invariant.Holds.allocate,
  `CertiLean.Source.Ownership.Invariant.Tracks.check_partialApplication,
  `CertiLean.Source.Ownership.Invariant.Tracks.check_partialApplication_of_evalLet,
  -- Typed loads from the scalar area of a constructor block, for every chunk, the loads of
  -- `sproj` and `uproj` (Simulation/Concrete/Data/ScalarLoad.lean)
  `CertiLean.CompCert.V318.Concrete.Memory.State.cell_of_load_int8Unsigned,
  `CertiLean.CompCert.V318.Concrete.Memory.getCells_of_bytes,
  `CertiLean.CompCert.V318.Concrete.Memory.State.load_of_byteLoads,
  `CertiLean.CompCert.V318.Concrete.Runtime.ConstructorScalarRelation.load,
  `CertiLean.CompCert.V318.Concrete.Runtime.ConstructorScalarRelation.load_encoded,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedConstructorScalarHeapRelation.scalarProjectionLoad,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedConstructorScalarHeapRelation.usizeProjectionLoad,
  `CertiLean.CompCert.V318.Concrete.Runtime.ConstructorScalarRelation.load_ofConstructorAllocation,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedConstructorScalarHeapRelation.scalarProjectionLoad_satisfiable,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedConstructorScalarHeapRelation.usizeProjectionLoad_satisfiable,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedConstructorScalarHeapRelation.scalarProjectionDereference,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedConstructorScalarHeapRelation.usizeProjectionDereference,
  -- Bodies with join points and jumps: the certificate `JoinBodyReady` and its framed simulation
  -- (Simulation/Concrete/Jump/Ready.lean), its Boolean check and the soundness of the check
  -- (Simulation/Concrete/Jump/Check.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.JoinBodyReady,
  `CertiLean.CompCert.V318.Concrete.Runtime.JoinBodyReady.framedUnder,
  `CertiLean.CompCert.V318.Concrete.Runtime.JoinEnv.ofList,
  `CertiLean.CompCert.V318.Concrete.Runtime.JoinBodyReady.returnCheck_sound,
  `CertiLean.CompCert.V318.Concrete.Runtime.JoinBodyReady.byteCheck_sound,
  `CertiLean.CompCert.V318.Concrete.Runtime.JoinBodyReady.joinFreeArm_sound,
  `CertiLean.CompCert.V318.Concrete.Runtime.JoinBodyReady.scalarLiteralValue_sound,
  `CertiLean.CompCert.V318.Concrete.Runtime.JoinBodyReady.check_sound,
  `CertiLean.CompCert.V318.Concrete.Runtime.JoinBodyReady.checkAltsWith_sound,
  `CertiLean.CompCert.V318.Concrete.Runtime.JoinBodyReady.framedOn_of_check,
  -- A callee whose body may declare join points, entered with lexical entries anchored at its
  -- parameters and body (Simulation/Concrete/Call/Callee.lean), and its call from a framed
  -- simulation of its body (Simulation/Concrete/Jump/Returning.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.JoinedCallee,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedCallee.toJoinedCallee,
  `CertiLean.CompCert.V318.Concrete.Runtime.JoinedCallee.locatedRootAt,
  `CertiLean.CompCert.V318.Concrete.Runtime.JoinedCallee.returning_of_framedOn,
  -- The structural jump environment of a callee whose joins are on the emission spine and the
  -- call of a callee whose checked body declares join points (Simulation/Concrete/Jump/Spine.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.JoinedCallee.jumpStructural,
  `CertiLean.CompCert.V318.Concrete.Runtime.JoinedCallee.returning_of_check,
  `CertiLean.EndToEnd.ContractModuleCallRefinesTied.callsRefineAt,
  -- The Clight1 scalar getters at every result type and `lean_ctor_get_usize`: bodies, reads
  -- and calls (Runtime/Header/Getter.lean), and their reads on CompCert 3.18 from the scalar
  -- heap relation (Simulation/Concrete/Data/ScalarGet.lean)
  `CertiLean.EmitC.GeneratedMain.Clight1Execution.Getter.scalarGetFunction_body,
  `CertiLean.EmitC.GeneratedMain.Clight1Execution.Getter.usizeGetFunction_body,
  `CertiLean.EmitC.GeneratedMain.Clight1Execution.Getter.ScalarReadExecution.evaluation,
  `CertiLean.EmitC.GeneratedMain.Clight1Execution.Getter.USizeReadExecution.evaluation,
  `CertiLean.EmitC.GeneratedMain.Clight1Execution.Getter.ScalarGetExecution.callee,
  `CertiLean.EmitC.GeneratedMain.Clight1Execution.Getter.USizeGetExecution.callee,
  `CertiLean.CompCert.V318.Concrete.Runtime.ConstructorSetter.scalarGetFunction_body_identifiers,
  `CertiLean.CompCert.V318.Concrete.Runtime.ConstructorSetter.usizeGetFunction_body_identifiers,
  `CertiLean.CompCert.V318.Concrete.Runtime.scalarGetRead,
  `CertiLean.CompCert.V318.Concrete.Runtime.usizeGetRead,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedConstructorScalarHeapRelation.scalarGetRead,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedConstructorScalarHeapRelation.usizeGetRead,
  `CertiLean.CompCert.V318.Concrete.Runtime.uint32LocalBlock_exists,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedConstructorScalarHeapRelation.scalarGetRead_satisfiable,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedConstructorScalarHeapRelation.usizeGetRead_satisfiable,
  -- The `let` of a call at its present arguments, for every callee (Simulation/Concrete/Call/Let.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.presentCallLetAt_of_lowering,
  -- The `let` of a standard extern call with erased arguments, at the `Array` table
  -- (Simulation/Concrete/Call/ErasedExtern.lean, Tactic/Certify/ArrayCallLet.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.arrayCallLet,
  -- object `cases` on fields of the parameters: the claims of the projected fields, the
  -- simulation and the validator (Simulation/Concrete/Body/FieldShaped.lean)
  `CertiLean.Simulation.Concrete.Heap.PathShaped.field,
  `CertiLean.Simulation.Concrete.Heap.ParametersClaimed.empty,
  `CertiLean.Simulation.Concrete.Heap.FieldInvariant.bindParams_enter,
  `CertiLean.Simulation.Concrete.Heap.fieldInvariant_letPreserves_projection,
  `CertiLean.CompCert.V318.Concrete.Runtime.FieldShapedBodyReady.framedLocatedRecursiveOn,
  `CertiLean.CompCert.V318.Concrete.Runtime.FieldShapedBodyReady.fieldShapedCallRefines,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyModule.validateFieldShaped_sound,
  `CertiLean.EndToEnd.Closing.Input.fieldShapedCallRefines_of_validateFieldShaped,
  `CertiLean.CompCert.V318.Concrete.Runtime.FieldShapedBodyReady.emitJoinPoints_eq,
  `CertiLean.CompCert.V318.Concrete.Runtime.checkCases_uint8,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyModule.validateFieldShapedArms_sound,
  -- Callees that compute run as counted calls at every call of their call relation
  -- (Simulation/Concrete/Closure/Application.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.CalleesRun.of_computes,
  -- The step of a natural literal before closure applications, with the closure blocks carried
  -- across the call and the assignment (Simulation/Concrete/Closure/BodyReady.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.closureNaturalLetRecursive,
  -- The counted step of a natural literal with one further entry premise carried across its
  -- target step (Simulation/Concrete/Heap/CountedSteps.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedNaturalLetRecursiveWith,
  -- The present entries are those at the kept places of the mask of the dropped parameters, the
  -- tail of the entries when only the first parameter is dropped
  -- (Simulation/Concrete/Call/Present.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.presentEntries_eq_presentBy,
  `CertiLean.CompCert.V318.Concrete.Runtime.presentBy_prefix,
  -- A nonpersistent decrement of an entry leaves a releasable state, and an owned local is
  -- ready for its decrement in a heap of cascades (Simulation/Concrete/Heap/CoveredLocals.lean)
  `CertiLean.Source.Ownership.Invariant.Entry.releasable_of_decrement,
  `CertiLean.CompCert.V318.Concrete.Runtime.DecrementReady.of_cascadeHeap,
  -- The step of a box before closure applications, with the closure blocks carried across the call
  -- and the assignment, and the counted box step with one further entry premise
  -- (Simulation/Concrete/Closure/BodyReady.lean, Simulation/Concrete/Heap/CountedSet.lean)
  `CertiLean.Runtime.BoxEvaluation.closure_lookup,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.closureBoxLetRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedBoxLetRecursiveWith,
  -- The counted Clight call of a covered callee body, from every caller frame back to the caller
  -- with the result in the temporary, and the source half of the covered call contract: a covered
  -- body returns at the entry relation for its result, in the heap scope, with room for its final
  -- headroom, and the closed calls of a covered module keep the covered call contract
  -- (Simulation/Concrete/Heap/CoveredRun.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.lower_coveredCallClightCallRun,
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredRunReady.returns,
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredModule.coveredCallRuns,
  -- Covered calls on the arguments of a heap image whose owned arguments share no object, and
  -- list images share no object at their owned arguments
  -- (Simulation/Concrete/Heap/CoveredImage.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredModule.returning_of_imageArguments,
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredModule.returnsCorrectly_of_imageArguments,
  `CertiLean.CompCert.V318.Concrete.Runtime.HeapImage.ofList_unshared,
  -- The owned locals left after a covered node consumes some of them are a permutation of the
  -- rest
  `CertiLean.Runtime.consumeOwned_perm,
  -- A covered body stays covered at a larger headroom, and the check of a covered body is sound
  -- (Simulation/Concrete/Body/CoveredCheck.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredRunReady.mono,
  `CertiLean.CompCert.V318.Concrete.Runtime.checkCoveredBody_sound,
  -- The step of a constructor before closure applications, with the closure blocks carried across
  -- the constructor step, and the counted constructor step with one further entry premise
  -- (Simulation/Concrete/Closure/BodyReady.lean, Simulation/Concrete/Heap/CountedSet.lean)
  `CertiLean.Runtime.State.allocateConstructor_closure_lookup,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureBlockRelation.transportAt,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.closureConstructorLetRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedReferenceConstructorLetRecursiveWith,
  -- The located route of a ready callee body at any entry premise kept by every step, its instances
  -- at the mpz ghost and at the Array table tie, and the closed-call run at that premise
  -- (CertiLean/Runtime/Contract/Route.lean, CertiLean/Tactic/Certify/ArrayTie.lean,
  -- CertiLean/Tactic/Certify/ArrayCallLet.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.MpzGhost.Framed.keeps,
  `CertiLean.CompCert.V318.Concrete.Runtime.TieKeeps.and,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.boxedScalarLet_at,
  `CertiLean.CompCert.V318.Concrete.Runtime.CalleeBodyReadyWith.framedLocatedRecursive_at,
  `CertiLean.CompCert.V318.Concrete.Runtime.ReadyCallee.bodiesRefineAt_at,
  `CertiLean.CompCert.V318.Concrete.Runtime.ReadyCallee.closedCallRunAt_at,
  `CertiLean.Tactic.Certify.ArrayCall.ArrayTieAt.write,
  `CertiLean.Tactic.Certify.ArrayCall.ArrayTieAt.heap,
  `CertiLean.Tactic.Certify.ArrayCall.ArrayTieAt.keeps,
  -- The calls of the Array table in a ready callee body: the closed calls with the Array calls,
  -- the stuck-call simulation, the result type of a checked extern, the refinement premise and
  -- its instance at the array tie (CertiLean/Source/Claim/ArrayCall.lean,
  -- CertiLean/Simulation/Concrete/Body/Ready.lean, CertiLean/Runtime/Contract/Route.lean,
  -- CertiLean/Tactic/Certify/ArrayCallLet.lean)
  `CertiLean.Source.prim_of_closedCall_outside,
  `CertiLean.Source.Model.closedCall_withArrayCalls,
  `CertiLean.Source.Model.CallTable.step_of_closedCall,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.of_stuckCall,
  `CertiLean.CompCert.V318.Concrete.Runtime.CallResultType.externType?_arrayOp,
  `CertiLean.CompCert.V318.Concrete.Runtime.CallResultType.of_checkExtern_withArrayCalls,
  `CertiLean.CompCert.V318.Concrete.Runtime.TableCallsRefineAt.of_closedCall,
  `CertiLean.Tactic.Certify.ArrayCall.RouteTie.arrayCallsRefineAt,
  -- The check of a call of the Array table, its soundness and its node in the body validator
  -- (CertiLean/Simulation/Concrete/Body/ArrayCheck.lean, Body/Validate.lean,
  -- CertiLean/Tactic/Body/Uniform.lean)
  `CertiLean.Source.Model.ArrayOp.generatedValueType,
  `CertiLean.Source.Model.ArrayOp.name_of_ofName?,
  `CertiLean.CompCert.V318.Concrete.Runtime.ArrayCallees.checkCall_sound,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyProfile.checkArrayCall_sound,
  `CertiLean.CompCert.V318.Concrete.Runtime.ArrayCallees.checkCall_congr,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyProfile.checkArrayCall_congr,
  -- the Int orders Int.decLt and Int.decLe in the comparison family: the lean_unbox
  -- contract, the steps of lean_scalar_to_int and of the int compare body, its call return, the
  -- signed comparison of the payloads, and the header's lean_unbox in the assembled program
  -- (CertiLean/Runtime/Contract.lean, Runtime/Header/NatCompare.lean,
  -- Runtime/Contract/NatCompare.lean, Runtime/Contract/Closing.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatComparison.mem_all,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatComparison.rule_exists,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.unbox_rule,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatComparison.entry_mem_registry,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.unboxEntry_mem_registry,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.bigSizeToIntEntry_mem_layerRegistry,
  -- Object `cases` over counted arms: the recursive step, the claim of the function, the
  -- validator and the closing theorem (Simulation/Concrete/Body/CountedShaped.lean,
  -- EndToEnd/Closing/CountedShaped.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsReady.keepsPreserveTarget,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedShapedReady.countedRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedShapedReady.countedShapedCallRefines,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyModule.validateCountedShaped_sound,
  `CertiLean.EndToEnd.Closing.Input.countedShapedCallRefines_of_validateCountedShaped,
  -- The steps of scalar stores and increments before closure applications, with the closure
  -- blocks carried across them, and the counted setter and increment steps with one further entry
  -- premise (Simulation/Concrete/Closure/Counts.lean, Simulation/Concrete/Heap/Run.lean,
  -- Simulation/Concrete/Heap/CountedSet.lean, Simulation/Concrete/Heap/CountedSteps.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedClosureHeapRelation.keepsReplaceStore,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedOfTrueStep,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedFramedScalarSetRecursiveWith,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedFramedUSizeSetRecursiveWith,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedFramedScalarSetInternalRecursiveWith,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedFramedUSizeSetInternalRecursiveWith,
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarSetters.countedScalarSetRecursiveWith,
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarSetters.countedUSizeSetRecursiveWith,
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarSetChain.countedRecursiveWith,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedIncRecursiveWith_zero,
  -- Self tail recursion under the refinement of its own calls: the body form, the runs from
  -- _start at every caller frame as Clight calls, the closed calls of the module from _start, and
  -- the framed step of a self tail call of a generated callee
  -- (Simulation/Concrete/SelfTail/Framed.lean, Simulation/Concrete/SelfTail/Callee.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.SelfTailCallee.callsOf,
  `CertiLean.CompCert.V318.Concrete.Runtime.SelfTailCallee.BodyWith,
  `CertiLean.CompCert.V318.Concrete.Runtime.SelfTailCallee.BodyAt.bodyWith,
  `CertiLean.CompCert.V318.Concrete.Runtime.SelfTailCallee.FramedBodyWith,
  `CertiLean.CompCert.V318.Concrete.Runtime.SelfTailCallee.function_body,
  `CertiLean.CompCert.V318.Concrete.Runtime.SelfTailCallee.clightCallRun_of_startRuns,
  `CertiLean.CompCert.V318.Concrete.Runtime.SelfTailCallee.startRunsWith,
  `CertiLean.CompCert.V318.Concrete.Runtime.SelfTailCallee.startRunsOn,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedCallee.selfTailFramed,
  -- the split of a call refinement at one name, and the module callee from the body under the
  -- refinement of every call (Simulation/Concrete/SelfTail/Framed.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.SelfTailCallee.callsExcept,
  `CertiLean.CompCert.V318.Concrete.Runtime.CallsRefine.ofSplit,
  `CertiLean.CompCert.V318.Concrete.Runtime.SelfTailCallee.moduleCalleeOfLocated,
  -- The bodies of a module at the primitives with the Array calls
  -- (CertiLean/Runtime/Contract/Route.lean, CertiLean/Tactic/Certify/ArrayCallLet.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.ReadyCallee.bodiesRefineAt_of_calls,
  `CertiLean.CompCert.V318.Concrete.Runtime.ReadyCallee.bodiesRefineAt_withArrayCalls,
  -- The self tail calls under the holes of a body witness
  -- (Simulation/Concrete/Body/SelfTailCheck.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.selfTailArgumentsCheck,
  `CertiLean.CompCert.V318.Concrete.Runtime.selfTailCheck,
  `CertiLean.CompCert.V318.Concrete.Runtime.SelfTailSite.ofCheck,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyProfile.checkSelfTails,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyModule.checkAt_sound_selfTails,
  -- A self tail callee without its body, and the module callee of a body certified with its self tail calls
  -- (Simulation/Concrete/SelfTail/Closed.lean, Simulation/Concrete/SelfTail/Module.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.SelfTailCallee,
  `CertiLean.CompCert.V318.Concrete.Runtime.ModuleCallee.ofSelfTail,
  -- the wrapper route over a counted shaped body (EndToEnd/Closing/CountedWrapper.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedShapedCallRefines.countedCallsRefine,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedShapedCallRefines.wrapper_of_readyCallee,
  -- the wrapper route with literals before the call over a counted shaped body, checked by the
  -- shape checker (EndToEnd/Closing/CountedWrapperChecked.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedShapedCallRefines.countedShapedCallsRefine,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedShapedCallRefines.checkedWrapper_of_readyCallee,
  `CertiLean.EndToEnd.Closing.moduleFunctions_eq_none_of_prims_call,
  -- The claim of a body with Array calls, and the contracts of a runtime extended by the calls of
  -- a list of contracts (CertiLean/Tactic/Certify/ArrayClosing.lean,
  -- CertiLean/Tactic/Certify/ArrayCall.lean)
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.arrayCallRunAt,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.arrayCallRefines,
  `CertiLean.CompCert.V318.Concrete.Runtime.ContractLayer.includesOf_union,
  -- The call target and `SizeReady` from lookups that the kernel evaluates
  -- (CertiLean/Tactic/Certify/ArraySizeReady.lean)
  `CertiLean.Tactic.Certify.ArrayCall.CallTarget.ofFunctionAt,
  `CertiLean.Tactic.Certify.ArrayCall.SizeReady.ofFunctionAt,
  -- The non-vacuity of the contract of `lean_array_get_size`
  -- (CertiLean/Runtime/Contract/ArraySize.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.arraySize_model,
  -- The non-vacuity of the contracts of `lean_byte_array_size` and `lean_byte_array_fget`
  -- (CertiLean/Runtime/Contract/ByteArray.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.byteArrayRead_model,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.byteArraySizeRead_of_lt,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.byteArrayByteRead_of_lt,
  -- The non-vacuity of the contracts of `lean_string_utf8_byte_size` and `lean_string_length`
  -- (CertiLean/Runtime/Contract/StringByteSize.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.stringWord_model,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.stringSizeWord,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.stringLengthWord,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.externalCall_stringWord,
  -- The external call step of a string measure under its contract, and the steps of
  -- `String.utf8ByteSize` and `String.length` as measure steps
  -- (CertiLean/Tactic/Certify/StringCall.lean)
  `CertiLean.Tactic.Certify.StringCall.measureExternal_callRunAt,
  `CertiLean.Tactic.Certify.StringCall.byteSize_measureStep,
  `CertiLean.Tactic.Certify.StringCall.length_measureStep,
  -- The reading of `lean_string_utf8_next_fast` at a valid raw position before the end, the
  -- step of `String.Pos.Raw.next'` (CertiLean/Runtime/Contract/StringByte.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.rawGet_offset,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.stringNextFastRead_of_next',
  -- The reading of `lean_string_utf8_get_fast` at a valid raw position before the end, the
  -- step of `String.Pos.Raw.get'` (CertiLean/Runtime/Contract/StringByte.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.decode_offset,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.raw_ne_endPos,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.stringCharRead_of_get',
  -- The contract of `lean_array_pop`: its non-vacuity, the array after a call and its meaning
  -- (CertiLean/Runtime/Contract/ArrayPop.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.arrayPop_model,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.ArrayPopInPlace.after,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.ArrayPopInPlace.result_rep,
  -- The external call step of `Array.pop` (CertiLean/Tactic/Certify/ArrayCall.lean)
  `CertiLean.Tactic.Certify.ArrayCall.popExternal_callRunAt,
  -- The contract of `lean_array_fswap`: its non-vacuity, the array after a call and its meaning
  -- (CertiLean/Runtime/Contract/ArraySwap.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.arraySwap_model,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.ArraySwapInPlace.after,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.ArraySwapInPlace.result_rep,
  -- The external call step of `Array.swap` and the non-vacuity of its source step
  -- (CertiLean/Tactic/Certify/ArrayCall.lean, CertiLean/Source/Claim/ArrayCall.lean)
  `CertiLean.Tactic.Certify.ArrayCall.swapExternal_callRunAt,
  `CertiLean.Source.Model.ArrayOp.swap_exists,
  -- The contract of `lean_array_swap`: its non-vacuity, its two branches and its meaning
  -- (CertiLean/Runtime/Contract/ArraySwapIfInBounds.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.arraySwapIfInBounds_model,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.ArraySwapIfInBounds.cases,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.ArraySwapIfInBounds.result_rep,
  -- The external call steps of `Array.swap` under every contract that admits the in-place swap and of
  -- `Array.swapIfInBounds`, and the non-vacuity of the source step of `Array.swapIfInBounds`
  -- (CertiLean/Tactic/Certify/ArrayCall.lean, CertiLean/Source/Claim/ArrayCall.lean)
  `CertiLean.Tactic.Certify.ArrayCall.swapInPlaceExternal_callRunAt,
  `CertiLean.Tactic.Certify.ArrayCall.swapIfInBoundsExternal_callRunAt,
  `CertiLean.Source.Model.ArrayOp.swapIfInBounds_exists,
  -- The contract of `lean_thunk_get_own` on a forced thunk: its non-vacuity
  -- (CertiLean/Runtime/Contract/ThunkGet.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.thunkGet_model,
  -- The tie of the array route, the array tie beside the string tie, keeps the laws of `TieKeeps`
  -- (CertiLean/Tactic/Certify/ArrayCallLet.lean)
  `CertiLean.Tactic.Certify.ArrayCall.RouteTie.keeps,
  -- The tie of the array route with the thunk tie under its own premise (`thunks`), its laws of
  -- `TieKeeps`, the claims of the calls and bodies at every `thunks` and the base ties as its
  -- instance at `thunks := True` (CertiLean/Tactic/Certify/ArrayTie.lean, ArrayCallLet.lean)
  `CertiLean.Tactic.Certify.ArrayCall.ThunksDefined.strings,
  `CertiLean.Tactic.Certify.ArrayCall.GatedRouteTieAt.of_not_thunk,
  `CertiLean.Tactic.Certify.ArrayCall.GatedRouteTie.of_not,
  `CertiLean.Tactic.Certify.ArrayCall.RouteTieAt.eq_gated,
  `CertiLean.Tactic.Certify.ArrayCall.RouteTie.eq_gated,
  `CertiLean.Tactic.Certify.ArrayCall.GatedRouteTie.self_eq,
  `CertiLean.Tactic.Certify.ArrayCall.CountedTie.eq_gated,
  `CertiLean.Tactic.Certify.ArrayCall.GatedCountedTie.of_false,
  `CertiLean.Tactic.Certify.ArrayCall.GatedRouteTieAt.replaceObject,
  `CertiLean.Tactic.Certify.ArrayCall.GatedRouteTie.increment,
  `CertiLean.Tactic.Certify.ArrayCall.GatedRouteTie.write_of_assign,
  `CertiLean.Tactic.Certify.ArrayCall.GatedRouteTieAt.keeps,
  `CertiLean.Tactic.Certify.ArrayCall.GatedRouteTie.keeps,
  `CertiLean.Tactic.Certify.ArrayCall.GatedCountedTie.arrayCallsRefineAt,
  `CertiLean.Tactic.Certify.ArrayCall.GatedRouteTie.arrayCallsRefineAt,
  `CertiLean.Tactic.Certify.ArrayCall.GatedRouteTie.bodiesRefineAt,
  -- The counted tie of the array route with the thunk tie under its own premise (`thunks`), its
  -- laws of `TieKeeps`, the bodies' refinement at every `thunks` and the base tie as its instance
  -- at `thunks := True` (CertiLean/Tactic/Certify/ArrayCounted.lean)
  `CertiLean.Tactic.Certify.ArrayCall.ArrayCountedTie.eq_gated,
  `CertiLean.Tactic.Certify.ArrayCall.GatedArrayCountedTie.keeps,
  `CertiLean.Tactic.Certify.ArrayCall.GatedArrayCountedTie.withCounts_eq,
  `CertiLean.Tactic.Certify.ArrayCall.GatedArrayCountedTie.replaceObject,
  `CertiLean.Tactic.Certify.ArrayCall.GatedArrayCountedTie.increment,
  `CertiLean.Tactic.Certify.ArrayCall.GatedArrayCountedTie.keepsIncrementZero,
  `CertiLean.Tactic.Certify.ArrayCall.GatedArrayCountedTie.keepsReplaceStore,
  `CertiLean.Tactic.Certify.ArrayCall.GatedArrayCountedTie.keepsPreserveTarget,
  `CertiLean.Tactic.Certify.ArrayCall.GatedArrayCountedTie.bodiesRefineAt,
  -- The tie of forced thunks keeps the laws of `TieKeeps`, survives a replaced or allocated object
  -- that is no forced thunk, and holds at the initial source state
  -- (CertiLean/Tactic/Certify/ThunkTie.lean)
  `CertiLean.Tactic.Certify.ThunkCall.ThunkTie.keeps,
  `CertiLean.Tactic.Certify.ThunkCall.ThunkTie.replaceObject,
  `CertiLean.Tactic.Certify.ThunkCall.ThunkTie.allocate,
  `CertiLean.Tactic.Certify.ThunkCall.ThunkTie.initialSource,
  -- The non-vacuity of the source step of `Thunk.get` on a forced thunk
  -- (CertiLean/Source/Claim/ArrayCall.lean)
  `CertiLean.Source.Model.ArrayOp.thunkGet_exists,
  -- The contract of `lean_string_utf8_set`: its non-vacuity, its two branches and its meaning
  -- (CertiLean/Runtime/Contract/StringSet.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.stringUtf8Set_model,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.StringUtf8Set.memory_cases,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.StringUtf8Set.result_rep,
  -- The contract of `lean_byte_array_push`: its non-vacuity, the stores on a byte array and its
  -- meaning (CertiLean/Runtime/Contract/ByteArrayPush.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.byteArrayPush_model,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.byteArrayRep_push,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.ByteArrayPushInPlace.result_rep,
  -- The writable string bytes at the counts, an instance of the tie of every heap object to its
  -- block: at no single-threaded count, the laws of `TieKeeps`, and the replaced or allocated
  -- object that is no string (CertiLean/Tactic/Certify/StringWritable.lean,
  -- CertiLean/Runtime/Contract/ObjectsTie.lean)
  `CertiLean.Tactic.Certify.StringCall.StringWritableAt.uncounted,
  `CertiLean.Tactic.Certify.StringCall.StringWritableAt.keeps,
  `CertiLean.Tactic.Certify.StringCall.StringWritableAt.replaceObject,
  `CertiLean.Tactic.Certify.StringCall.StringWritableAt.allocate,
  `CertiLean.Tactic.Certify.StringCall.StringWritableAt.replaceBytes,
  `CertiLean.Tactic.Certify.StringCall.StringWritableAt.increment,
  `CertiLean.Tactic.Certify.StringCall.StringBytesWritable.stringAllocation,
  `CertiLean.Tactic.Certify.StringCall.StringWritableAt.allocateString,
  -- the erasure of an object keeps the tie of every heap object to its block, a non-final
  -- decrement to a single-threaded count starts from one, and the writable string bytes hold at the
  -- source states of static objects and in the world of the initial memory with ground values
  -- (CertiLean/Runtime/Contract/ObjectsTie.lean, CertiLean/Tactic/Certify/StringWritable.lean,
  -- CertiLean/EndToEnd/Closing/ArrayGroundValues.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.ObjectsTie.eraseObject,
  `CertiLean.Runtime.RefCount.singleThreaded_of_decrementNonfinal,
  `CertiLean.Tactic.Certify.StringCall.StringWritableAt.initialSourceOf,
  `CertiLean.Tactic.Certify.StringCall.StringWritableAt.initialSource,
  `CertiLean.EndToEnd.GroundValueInitialWorld.writable,
  -- The covered check without calls, the call check of a call table for the covered check, and
  -- the covered module of bodies that pass the covered check
  -- (Simulation/Concrete/Body/CoveredCheck.lean, Simulation/Concrete/Body/CoveredCall.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredCallsChecked.none,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyModule.coveredCallsChecked,
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredModule.of_checked,
  -- The covered module of a profile with the facts of the covered check, and of the header
  -- profile (Simulation/Concrete/Body/CoveredCall.lean, Tactic/Body/CoveredProfile.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredModule.of_profile,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyProfile.header_covered,
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredModule.of_header,
  -- The covered signatures of a module whose generated bodies pass the covered check, the facts
  -- of a profile with the facts of the check, and the covered signatures at the header program
  -- (Simulation/Concrete/Body/CoveredCall.lean, Tactic/Body/CoveredProfile.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredModule.exists_of_callees,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyProfile.facts_of_covered,
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredModule.exists_of_header,
  -- covered signatures of a module of inputs (EndToEnd/Closing/CoveredModule.lean)
  `CertiLean.EndToEnd.Closing.moduleFunctions_mapped,
  `CertiLean.EndToEnd.Closing.Input.exists_coveredModule,
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredModule.coveredEntryRefines,
  `CertiLean.EndToEnd.Closing.Input.coveredEntryRefines,
  -- The callees of the Array table at the definitions of a program, and their externals
  -- (CertiLean/Simulation/Concrete/Body/ArrayCheck.lean,
  -- CertiLean/Tactic/Certify/ArrayClosing.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.mem_of_functionAt,
  `CertiLean.CompCert.V318.Concrete.Runtime.functionAt_of_mem,
  `CertiLean.CompCert.V318.Concrete.Runtime.ArrayCallees.Externals.defines,
  -- Field projections before closure applications at the inline-closure header
  -- (Simulation/Concrete/Closure/Projection.lean, Tactic/Body/ClosureProfile.lean,
  -- EndToEnd/Closing/ClosureHeader.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.closureProjectionLetRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyProfile.closureHeader,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyProfile.closureHeaderAt,
  `CertiLean.EndToEnd.inlineApplicationHeader,
  -- a table of contract callees refines at its function map in every caller
  `CertiLean.EndToEnd.CalleeRow.callRunAt,
  `CertiLean.EndToEnd.CalleeRow.callsRefineAt,
  `CertiLean.EndToEnd.CalleeRow.callsRefineAt_or,
  `CertiLean.CompCert.V318.Concrete.Runtime.CallsRefineAt.orCalls,
  -- The memory-reading invariant of the contract route across the count steps
  -- (CertiLean/Runtime/Contract/Increment.lean)
  `CertiLean.Runtime.State.payloads_replaceObject,
  `CertiLean.CompCert.V318.Concrete.Runtime.MpzGhost.Framed.storeCount,
  `CertiLean.CompCert.V318.Concrete.Runtime.MpzGhost.Framed.incrementMemory,
  `CertiLean.CompCert.V318.Concrete.Runtime.MpzTied.of_readings,
  `CertiLean.CompCert.V318.Concrete.Runtime.MpzGhost.Framed.keepsIncrementZero,
  `CertiLean.CompCert.V318.Concrete.Runtime.MpzGhost.Framed.keepsDecrement,
  `CertiLean.CompCert.V318.Concrete.Runtime.MpzGhost.Framed.keepsPreserveTarget,
  `CertiLean.CompCert.V318.Concrete.Runtime.MpzGhost.Framed.keepsRelease,
  `CertiLean.CompCert.V318.Concrete.Runtime.MpzGhost.Framed.keepsReplaceStore,
  -- Decrements before closure applications
  -- (Simulation/Concrete/Closure/Decrement.lean, Simulation/Concrete/Heap/CountedCascade.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedDecRecursiveWith,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.closureDecRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedDecCascadeRecursiveWith,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.closureDecCascadeRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedLocatedRecursiveWith.of_casesWith,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedDecLocalsRecursiveWith,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.closureDecLocalsRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedDecCallRecursiveWith,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureOwnedBodyReady.closureCountedRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureOwnedBodyReady.closureCountedRecursiveAt,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureOwnedBodyReady.closureCountedCallRunAt,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureCasesReadyOn.closureCountedCallRunAt,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureCasesReady.closureCountedCallRunAt,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureOwnedCallsRefineAt.of_closedCall,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureOwnedBodyReady.closureCountedCallRun,
  `CertiLean.CompCert.V318.Concrete.Runtime.keptArguments_true,
  `CertiLean.Runtime.OwnedLocalsReady.of_bindParamsKept,
  `CertiLean.EndToEnd.Closing.moduleClosedCallsRefine_linked,
  `CertiLean.EndToEnd.Closing.moduleEntryClosureOwnedRefines_closed,
  `CertiLean.EndToEnd.ModuleEntryClosureSpinesRefines.owned,
  `CertiLean.EndToEnd.ModuleEntryClosureSpinesRuns.owned,
  `CertiLean.EndToEnd.Closing.moduleEntryClosureSpinesRefines_closed,
  `CertiLean.EndToEnd.Closing.Input.LineCalleeReady.headerEntryClosureSpinesRefines,
  `CertiLean.EndToEnd.ModuleEntryClosureSpinesRefinesAt.spines,
  `CertiLean.EndToEnd.Closing.moduleEntryClosureSpinesRefinesAt_closed,
  -- Closure `cases` bodies with contract calls at the inline-closure header
  -- (EndToEnd/Closing/ClosureContracts.lean)
  `CertiLean.EndToEnd.Closing.Input.LineCalleeReady.headerEntryClosureContractsRefinesOver,
  `CertiLean.EndToEnd.Closing.Input.LineCalleeReady.headerEntryClosureContractsRefines,
  `CertiLean.EndToEnd.Closing.Input.headerClosureContractProfile,
  -- Checked contract call `let`s of the closure `cases` bodies
  -- (Runtime/Contract/ClosureContractLet.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureContractLetFresh.sound,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureCasesReadyOn.contractLet_of_check,
  -- Statics at scalar IR types beside once cells (EndToEnd/Closing/StaticOnce.lean)
  `CertiLean.EndToEnd.WarmCallRefines.mono,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.staticOnceCellsLinkedCallRefinesAt,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.staticOnceCellsCallRefinesAt,
  -- The decrement of the last reference frees the object and releases its children; the locals of
  -- uncounted objects survive every release (CertiLean/Runtime/RefCount/LastReference.lean)
  `CertiLean.Runtime.ReferenceDecrement.last_iff,
  `CertiLean.Runtime.ReferenceDecrement.last_frees,
  `CertiLean.Runtime.SynchronousRelease.heap_none,
  `CertiLean.Runtime.ReleaseReady.decrement,
  `CertiLean.Runtime.SynchronousRelease.heap_uncounted,
  `CertiLean.Runtime.PersistentLocals.release,
  `CertiLean.Runtime.PersistentLocals.decrement,
  `CertiLean.Runtime.lastPair_decrement,
  `CertiLean.Runtime.persistentCell_ready,
  -- Owned locals that reach only single-threaded objects, beside persistent locals, through every
  -- step of a counted body (CertiLean/Runtime/RefCount/LastReference.lean)
  `CertiLean.Runtime.OwnedSingleThreaded.release,
  `CertiLean.Runtime.OwnedSingleThreaded.increment,
  `CertiLean.Runtime.OwnedSingleThreaded.allocateConstructor,
  `CertiLean.Runtime.OwnedPersistentReady.perm,
  `CertiLean.Runtime.OwnedPersistentReady.increment,
  `CertiLean.Runtime.OwnedPersistentReady.projection,
  `CertiLean.Runtime.OwnedPersistentReady.write,
  `CertiLean.Runtime.OwnedPersistentReady.allocateConstructor,
  -- A ground read on the counted route (CertiLean/Simulation/Concrete/Heap/CountedGroundRead.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedGroundReadLetRecursive,
  -- A run on owned locals beside a table of statics (Simulation/Concrete/Heap/CountedCascade.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.LocalsRunReady.countedReturnRecursiveWith,
  -- Counted calls from caller worlds with placed statics
  -- (Simulation/Concrete/Heap/StaticsCall.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.LocalsRunReady.countedClightCallReturnAt,
  `CertiLean.Runtime.ArgumentsReady.counted,
  -- The checked counted route beside statics (Simulation/Concrete/Body/StaticsRun.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyProfile.checkRun_staticsCountedRefines,
  -- The same beside a tree of object cases, from tagged arguments
  -- (Simulation/Concrete/Body/StaticsRunCases.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyProfile.checkRunCases_taggedStaticsCountedRefines,
  -- A once read on the counted route (Simulation/Concrete/Heap/CountedOnceRead.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedOnceReadLetRecursive,
  -- A checked once read is a step of the run route (Simulation/Concrete/Body/RunValidate.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyModule.checkOnceRead_localsRunReady,
  -- An accepted dec of a reference takes one of its tokens (CertiLean/Source/Ownership/Decrement.lean)
  `CertiLean.Source.Ownership.Invariant.checkCodeWithFuel_dec_takes,
  `CertiLean.Source.Ownership.Invariant.Holds.check_dec_takes,
  -- The contract route with count steps (CertiLean/Runtime/Contract/CountedClosing.lean)
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.countedContractCallRefines_linked,
  `CertiLean.CompCert.V318.Concrete.Runtime.MpzGhost.withCounts_withWord,
  -- The Nat arithmetic calls under the counts of the heap
  -- (CertiLean/Tactic/Header/NatArithCounted.lean)
  `CertiLean.Tactic.Header.NatArithRun.clightCallRunAt_withCounts,
  `CertiLean.Tactic.Header.NatArithRun.clightCallRunAt_withCountsAnd,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.countedNatArithCallRefines_linked,
  `CertiLean.Tactic.Header.NatArithRun.withCounts_keeps,
  `CertiLean.Tactic.Header.NatArithRun.withCounts_grows,
  `CertiLean.Tactic.Header.NatArithRun.countsReady_retained,
  `CertiLean.Tactic.Header.NatArithRun.natMod_withCountsCallRunAt,
  `CertiLean.Tactic.Header.NatArithRun.callsRefineAt_selected_withCounts,
  -- the remainder `Nat.mod` among the selected kinds (Tactic/Header/NatRemainder.lean,
  -- NatArithRun.lean)
  `CertiLean.Tactic.Header.NatRemainder.prim_natMod_arguments,
  `CertiLean.Tactic.Header.NatRemainder.natModResult_read,
  `CertiLean.Tactic.Header.NatRemainder.callsRefineAt_natMod,
  `CertiLean.Tactic.Header.NatArithRun.Slice.modReturns,
  `CertiLean.Tactic.Header.NatArithRun.Slice.retainsApply,
  -- the remainders of the `Int` arithmetic under the counts of the heap
  -- (CertiLean/Tactic/Header/IntArithCounted.lean, IntRemainder.lean, IntArithRun.lean,
  -- IntArithRoute.lean, NatArithCounted.lean, NatRemainder.lean)
  `CertiLean.Tactic.Header.IntArithRun.prim_arguments,
  `CertiLean.Tactic.Header.IntArithRun.clightCallRunAt_withCounts,
  `CertiLean.Tactic.Header.IntArithRun.withCountsCallRunAt_retaining,
  `CertiLean.Tactic.Header.IntArithRun.SliceCore.withCountsCallRunAt,
  `CertiLean.Tactic.Header.IntArithRun.callsRefineAt_selected_withCounts,
  `CertiLean.Tactic.Header.IntArithRun.clightCallRunAt_ofResult,
  `CertiLean.Tactic.Header.IntArithRun.result_read,
  `CertiLean.Tactic.Header.IntArithRun.callsRefineAt_prim_of,
  `CertiLean.Tactic.Header.IntArithRun.divisionNames_nodup,
  `CertiLean.Tactic.Header.IntArithRun.SliceCore.divisionTargets,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.countedIntArithCallRefines_linked,
  `CertiLean.Tactic.Header.IntRemainder.intRemainder_callRetains,
  `CertiLean.Tactic.Header.IntRemainder.intRemainder_retainsApply,
  `CertiLean.Tactic.Header.IntRemainder.effect_built,
  `CertiLean.Tactic.Header.IntRemainder.intRemainder_clightCallRunAt,
  `CertiLean.Tactic.Header.NatRemainder.MpzCounted.intRetainedReads,
  `CertiLean.Tactic.Header.NatRemainder.retained_callRunAt_of,
  `CertiLean.Tactic.Header.NatArithRun.withCounts_growsObject,
  -- (CertiLean/Runtime/Contract/CountedClosing.lean)
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.countedPrimitivesRefineAt_fact,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClightCallRunAt.withCounts_true_iff,
  `CertiLean.CompCert.V318.Concrete.Runtime.CallsRefineAt.withCounts_true_iff,
  `CertiLean.CompCert.V318.Concrete.Runtime.CallsRefineAt.of_eq_none,
  -- (CertiLean/Runtime/Contract/CoveredContract.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredContractReady.countedReturnRecursiveWith,
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredContractReady.countedReturnRecursive_mpzTied,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedCallee.coveredContractBodyRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedCallee.coveredContractCallReturn,
  `CertiLean.CompCert.V318.Concrete.Runtime.checkCoveredContract_sound,
  `CertiLean.Source.Model.Prim.comparison_keeps,
  `CertiLean.CompCert.V318.Concrete.Runtime.comparisonCall_pure,
  -- (CertiLean/Runtime/Contract/CoveredHeader.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyModule.contractCall_sound,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.coveredContractCallRefines,
  -- Call contracts from caller worlds that satisfy a transported premise
  -- (Simulation/Concrete/Call/Warm.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.WarmTransport.and,
  `CertiLean.CompCert.V318.Concrete.Runtime.StaticValues.PlacedAt.warmTransport,
  `CertiLean.CompCert.V318.Concrete.Runtime.OnceStatics.Warm.warmTransport,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClightCallRun.warm,
  `CertiLean.CompCert.V318.Concrete.Runtime.CallsRefine.warm,
  -- Owned persistent locals at a persistent cell; consume after the covered route's consumeOwned
  `CertiLean.Runtime.persistentCell_ownedPersistentReady,
  `CertiLean.Source.Ownership.Invariant.consume_ownedListState_of_consumeOwned,
  -- Warm call claims as call contracts (EndToEnd/Closing/WarmCall.lean)
  `CertiLean.EndToEnd.WarmCallRefines.callRunWarm,
  -- Warm calls inside a framed body (Simulation/Concrete/Call/WarmLet.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.WarmMono.and,
  `CertiLean.CompCert.V318.Concrete.Runtime.StaticValues.PlacedAt.warmMono,
  `CertiLean.CompCert.V318.Concrete.Runtime.OnceStatics.Warm.warmMono,
  `CertiLean.CompCert.V318.Concrete.Runtime.WarmRoot.true,
  `CertiLean.CompCert.V318.Concrete.Runtime.RootFrame.WarmWithin.existing,
  `CertiLean.CompCert.V318.Concrete.Runtime.RootFrame.WarmWithin.assign,
  `CertiLean.CompCert.V318.Concrete.Runtime.CallsRefineWarm.within,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.drop_warmWithin,
  `CertiLean.CompCert.V318.Concrete.Runtime.moduleCallRunWith_of_closedCall,
  `CertiLean.CompCert.V318.Concrete.Runtime.callsRefineWith_closeCalls,
  `CertiLean.CompCert.V318.Concrete.Runtime.bodiesRefineWarm_of_callees,
  `CertiLean.CompCert.V318.Concrete.Runtime.warmTables,
  `CertiLean.CompCert.V318.Concrete.Runtime.lower_refines_warm,
  `CertiLean.CompCert.V318.Concrete.Runtime.CallsRefineWith.withWarmCells,
  `CertiLean.CompCert.V318.Concrete.Runtime.WarmModuleCallee.ofReady,
  `CertiLean.CompCert.V318.Concrete.Runtime.WarmModuleCallee.ofReadyCold,
  `CertiLean.CompCert.V318.Concrete.Runtime.WarmModuleCallee.ofTables,
  `CertiLean.CompCert.V318.Concrete.Runtime.closedCall_read,
  `CertiLean.EndToEnd.Closing.warmModuleCallRefines_linked_at,
  -- The contract module route with once reads (Runtime/Contract/OnceModule.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.ClightCallRunAtWarm.within,
  `CertiLean.CompCert.V318.Concrete.Runtime.CalleeBodyReadyWith.framedLocatedRecursive_within,
  `CertiLean.CompCert.V318.Concrete.Runtime.bodiesRefineAtWarm_of_ready,
  `CertiLean.CompCert.V318.Concrete.Runtime.closedCallRunAtWarm_of_ready,
  `CertiLean.EndToEnd.contractOnceModuleCallRefinesOver_of_ready,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.onceCallee,
  -- The integer arithmetic module route with once reads (Tactic/Header/IntArithOnceModule.lean)
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.intArithModulePrimitivesRefineAt,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.intArithOnceModuleCallRefinesOver_linked,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.intArithOnceModuleCallRefines_linked,
  -- The Nat arithmetic module route with once reads
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.natArithOnceModuleCallRefinesOver_linked,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.natArithOnceModuleCallRefines_linked,
  -- Scalar and size_t projection steps with the scalar areas as an entry premise
  -- (Simulation/Concrete/Data/ScalarProjLet.lean, Data/ScalarProjCall.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.GetterMembers.ofHeaderBoundary,
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarHeapReady.keepsPreserveTarget,
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarHeapReady.keepsLetAssign,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsReady.keepsLetAssign,
  `CertiLean.CompCert.V318.Concrete.Runtime.KeepsPreserveTarget.withCounts,
  `CertiLean.CompCert.V318.Concrete.Runtime.KeepsLetAssign.withCounts,
  `CertiLean.CompCert.V318.Concrete.Runtime.MpzGhost.Framed.keepsLetAssign,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.scalarProjectionLet,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.usizeProjectionLet,
  `CertiLean.CompCert.V318.Concrete.Runtime.heapInvariant_letPreserves_scalarProjection,
  `CertiLean.CompCert.V318.Concrete.Runtime.heapInvariant_letPreserves_usizeProjection,
  -- The counted scalar projection step with a further entry premise that gives the scalar areas
  -- (Simulation/Concrete/Heap/CountedScalarProj.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedScalarProjectionLetRecursiveWith,
  -- Covered bodies with join points after scalar field reads, at the scalar areas
  -- (Simulation/Concrete/Heap/CoveredScalarJoins.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredScalarJoinsReady.countedReturnRecursiveWith,
  -- Constructor values of the object locals, kept by scalar writes
  -- (Simulation/Concrete/Body/ObjectsTagged.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.ConstructorsTagged.objectsTagged,
  `CertiLean.CompCert.V318.Concrete.Runtime.ObjectsTagged.write,
  `CertiLean.CompCert.V318.Concrete.Runtime.ObjectsTagged.write_scalarLocal,
  `CertiLean.CompCert.V318.Concrete.Runtime.ObjectsTagged.write_projection,
  `CertiLean.CompCert.V318.Concrete.Runtime.ObjectsTagged.objectLocalsBoxed,
  -- Covered cases at any fact on the state that gives the discriminants
  -- (Simulation/Concrete/Body/CoveredCases.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredCasesReady.of_check,
  -- The joins fact with scalar locals (Simulation/Concrete/Body/CoveredJoinsCheck.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.JoinsFact.scalarJoinsFact,
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarJoinsFact.select,
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredJoinsReady.of_check,
  -- Scalar stores of the slow arm of a reset block
  -- (Simulation/Concrete/Body/CoveredJoinsCheck.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.scalarSlotFits_sound,
  -- Scalar field reads before covered bodies with join points
  -- (Simulation/Concrete/Body/CoveredScalarJoinsCheck.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarJoinsFact.write,
  `CertiLean.CompCert.V318.Concrete.Runtime.checkScalarJoins_sound,
  -- Releases of owned locals before the reuse switch of a reset block
  -- (Simulation/Concrete/Heap/ResetHeldDec.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetReuseEntryHeld.decrement,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedHeldDecRecursive,
  -- Calls and releases before the reuse switch of a reset block
  -- (Simulation/Concrete/Heap/ResetHeldSteps.lean, Simulation/Concrete/Body/ResetHeldCheck.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetBodyReady.toHeld,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedResetHeldCountedRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.resetHeldSteps_sound,
  -- Tagged boxes among the held steps: the facts hold at every built boxing extension (Simulation/Concrete/Heap/ResetHeldBox.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.TaggedBoxFacts.nonempty_of_build,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetReuseEntryHeld.writeFresh,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetCellFact.increment,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetReuseEntryHeld.increment,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedHeldProjectionRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetCellFact.reach_ne_cell,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetReuseEntryHeld.incrementArms,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetReuseEntryHeld.incrementReach,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedHeldIncRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedHeldProjectionIncRecursive,
  -- The covered reset block with releases before its reuse switch
  -- (Simulation/Concrete/Heap/ResetHeldJoin.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.JumpStructuralEnvironment.countedCoveredResetHeldJoinCountedRecursive,
  -- The fast-arm fact at several reuse cells (Simulation/Concrete/Heap/ResetCells.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetCellsFact.nil_iff,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetCellFact.exclusive,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetCellFact.present,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetCellFact.intro,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetCellsFact.write,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetCellsFact.moveCell,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetCellsFact.decrementReady,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetCellsFact.referenceDecrement,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetCellsFact.heap_cell_of_referenceDecrement,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetCellsFact.releaseCell,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetCellsFact.replaceCell,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetCellsFact.pend,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetCellsFact.storeField,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetCellsFact.pendTagged,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetCellsFact.setTag,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetCellsFact.perm,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetCellsFact.allocateConstructor,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetCellsFact.constructorLet,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetCellsFact.increment,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetCellsFact.unown,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetCellsFact.writeOwned,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetCellsFact.deleteLive,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetCellsFact.deleteObject,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetCellsFact.cellEdges,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetCellsFact.away,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetCellsFact.objectSet,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetArmCellsFact.projection,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetArmCellsFact.decrementReady,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetArmCellsFact.referenceDecrement,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetArmCellsFact.objectType,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetArmCellsFact.ofCellsFact,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetArmCellsFact.of_exclusiveLive,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetArmCellsFact.bindJump,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetCellsFact.bindErasedJump,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetReuseEntryHeldCells.writeFresh,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetReuseEntryHeldCells.incrementArms,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetReuseEntryHeldCells.decrement,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetReuseEntryHeldCells.writeOwned,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetReuseEntryHeldCells.away,
  -- the deletion of the token in the body of a `resetjp`
  -- (Simulation/Concrete/Heap/ResetDeleteToken.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetReuseEntryHeldCells.deleteToken,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetReuseEntryHeldCells.deleteLive,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedResetTokenDeleteRecursive,
  -- the arms of a reset block body with two local join points
  -- (Simulation/Concrete/Heap/ResetArms.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetArmsReady.emitJoinPoints_eq,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedResetArmsRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.checkResetArms_sound,
  -- and the deletion declaration of the LP64 header (Tactic/Body/Profile.lean)
  `CertiLean.EndToEnd.lp64DeleteHeader,
  -- and its check (Simulation/Concrete/Body/CoveredJoinsCheck.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.checkResetBlock_ready,
  `CertiLean.CompCert.V318.Concrete.Runtime.checkResetArmsBlock_sound,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedHeldDecCellsRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetCellsFact.away_frame,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetCellsFact.reach_ne_cell,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetReuseEntryHeldCells.incrementReach,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedHeldIncCellsRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedHeldBoxedScalarCellsRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedHeldProjectionCellsRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedHeldProjectionIncCellsRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetCellsFact.bindMove,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetCellsFact.replaceObject,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetCellsFact.scalarSet,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetCellsFact.usizeSet,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedResetHeldCellsRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetReuseEntryHeldCells.perm,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetReuseEntryHeldCells.constructorLet,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetReuseEntryHeldCells.naturalLet,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedResetLetsCellsRecursive,
  `CertiLean.Runtime.State.eraseObject_heapOwnedCountExcept,
  -- Natural literal `let`s in bodies with join points
  `CertiLean.CompCert.V318.Concrete.Runtime.FramedLocatedRecursiveUnder.naturalLet,
  `CertiLean.CompCert.V318.Concrete.Runtime.JoinBodyReady.naturalValue_sound,
  -- `box` lets under extending join environments
  `CertiLean.CompCert.V318.Concrete.Runtime.FramedLocatedRecursiveUnder.boxLet,
  -- Constructor lets under extending join environments
  `CertiLean.CompCert.V318.Concrete.Runtime.FramedLocatedRecursiveUnder.constructorLet,
  -- Box and constructor `let` steps of bodies with join points
  `CertiLean.CompCert.V318.Concrete.Runtime.JoinLetStep.stepRecursive,
  -- Buffered self tail temporaries (Simulation/Concrete/SelfTail/Buffered.lean)
  `CertiLean.Runtime.State.write_of_read,
  `CertiLean.EmitC.ToClight.lower_local_declaration,
  `CertiLean.CompCert.V318.Concrete.Runtime.AllocationCapturedLocalRead.bufferedDeclaration,
  `CertiLean.CompCert.V318.Concrete.Runtime.AllocationCapturedLocalRead.bufferedTemporary,
  `CertiLean.CompCert.V318.Concrete.Runtime.AllocationBufferedTemporaryRead.rebaseLoweringState,
  `CertiLean.CompCert.V318.Concrete.Runtime.AllocationBufferedTemporaryRead.bufferedCopy,
  `CertiLean.CompCert.V318.Concrete.Runtime.AllocationBufferedCopy.step,
  `CertiLean.CompCert.V318.Concrete.Runtime.AllocationBufferedCopy.afterCapturedReads,
  `CertiLean.CompCert.V318.Concrete.Runtime.AllocationBufferedCopy.afterTemporary,
  `CertiLean.CompCert.V318.Concrete.Runtime.bufferedCopies,
  -- Buffered self tail declarations (Simulation/Concrete/SelfTail/BufferedPass.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.AllocationBufferedDeclaration.afterTemporary,
  `CertiLean.CompCert.V318.Concrete.Runtime.bufferedDeclarations,
  -- Object `cases` in the counted simulations (Simulation/Concrete/Heap/CountedObjTag.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedObjectTagRecursive,
  -- Covered bodies that begin with object `cases` (Simulation/Concrete/Heap/CoveredObjTag.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredCasesReady.countedReturnRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredCasesReady.returns,
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredCasesReady.withCall,
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredModule.casesCallReturn,
  -- The check of covered bodies that begin with object `cases`
  -- (Simulation/Concrete/Body/CoveredCases.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.checkCoveredCases_sound,
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredModule.casesReturning_of_imageArguments,
  `CertiLean.EndToEnd.CalleeRow.resultTyped_of_relation,
  `CertiLean.EndToEnd.CalleeRow.callsTypedRefineAt,
  `CertiLean.EndToEnd.CalleeRow.rowCall_resultTyped,
  `CertiLean.EndToEnd.CalleeRow.callerCallRunAt,
  `CertiLean.EndToEnd.CalleeRow.moduleResultTyped,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyModule.checkRowCall_sound,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyModule.checkRowCall_congr,
  -- One table of statics and once cells for a module (EndToEnd/Closing/WarmTables.lean)
  `CertiLean.EndToEnd.Closing.tablesWarm_transport,
  `CertiLean.EndToEnd.Closing.tablesWarm_mono,
  `CertiLean.EndToEnd.Closing.exists_mem_of_tablesStored,
  `CertiLean.EndToEnd.Closing.of_tablesApart,
  `CertiLean.EndToEnd.Closing.of_tablesUnmapped,
  `CertiLean.EndToEnd.Closing.Input.LineCalleeReady.tablesCallee,
  `CertiLean.EndToEnd.Closing.tablesModuleCallRefines_linked_at,
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarShapedReadyWith.scalarHeapRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClightCallRun.readyCallRun,
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarHeapReady.of_bindParams,
  `CertiLean.CompCert.V318.Concrete.Runtime.ReadyCallRun.of_scalarHeapRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.lower_scalarHeapCallRun,
  `CertiLean.CompCert.V318.Concrete.Runtime.scalarFieldTypeOf?_sound,
  `CertiLean.CompCert.V318.Concrete.Runtime.isUSizeType_sound,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyProfile.checkFieldRead_sound,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyModule.validateScalarShaped_sound,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyModule.validateScalarShapedArms_sound,
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarShapedReady.closedCallRun,
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarShapedReady.scalarShapedCallRefines,
  `CertiLean.CompCert.V318.Concrete.Runtime.GetterMembers.ofProgram,
  `CertiLean.EndToEnd.Closing.Input.scalarShapedCallRefines_of_validateScalarShaped,
  -- The Boolean check of box and constructor `let` steps
  `CertiLean.CompCert.V318.Concrete.Runtime.JoinLetStep.check_sound,
  -- Calls of callees with join points and box and constructor `let`s
  `CertiLean.CompCert.V318.Concrete.Runtime.JoinedCallee.callRun_of_stepCheck,
  -- Module callees whose bodies may declare join points
  `CertiLean.CompCert.V318.Concrete.Runtime.bodiesRefine_of_joinedCallees,
  `CertiLean.CompCert.V318.Concrete.Runtime.JoinedModuleCallee.ofStepCheck,
  -- The callee of a declaration whose body may declare join points
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.joinedCallee,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.joinedCallee_eq,
  -- Module callees of declarations on the join route
  `CertiLean.CompCert.V318.Concrete.Runtime.JoinBodyReady.check_of_letCheck,
  `CertiLean.CompCert.V318.Concrete.Runtime.JoinBodyReady.checkAltsWith_of_letCheck,
  -- The join route with box and constructor `let`s
  `CertiLean.EndToEnd.Closing.Input.of_joinStepsCheck,
  `CertiLean.EndToEnd.Closing.Input.JoinsReady.toJoinStepsReady,
  `CertiLean.EndToEnd.Closing.Input.JoinStepsReady.joinedCallee,
  `CertiLean.EndToEnd.Closing.Input.JoinStepsReady.moduleCallee,
  `CertiLean.EndToEnd.Closing.Input.JoinStepsReady.bodiesRefine,
  `CertiLean.EndToEnd.Closing.Input.JoinStepsReady.callRefines,
  `CertiLean.EndToEnd.Closing.Input.of_joinStepsCheck_of_evaluation_eq,
  `CertiLean.EndToEnd.Closing.Input.JoinStepsReady.callRefines_unfiltered,
  -- The join route with call `let`s (Closing/JoinedCalls.lean, Jump/Calls.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.JoinCallStep.stepRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.JoinCallStep.check_sound,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.joinStepsCallee,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.joinStepsModuleCallee,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.callRefines_of_bodiesRefine,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.joinCallsRefine_linked,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.joinCallsRefine_profile,
  -- Projection and unbox `let`s on the join route with call `let`s (Jump/Data.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.JoinDataStep.stepRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.JoinDataStep.check_sound,
  `CertiLean.CompCert.V318.Concrete.Runtime.joinStepCheck_sound,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.joinDataModuleCallee,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.joinDataRefine_linked,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.joinDataRefine_profile,
  -- Jumps under entry premises that survive them (Jump/Premised.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.JumpStructuralEnvironment.premisedJumpRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.JoinedCallee.scalarHeapCallRun,
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarPrefix.recursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarPrefix.restFramedUnder,
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarPrefix.readyRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarPrefix.recursive_of_check,
  `CertiLean.CompCert.V318.Concrete.Runtime.JoinedCallee.scalarPrefixCallRun,
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarPrefix.joinBodyCheck_of_check,
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarPrefix.readCheck_value,
  `CertiLean.EndToEnd.Closing.Input.ScalarPrefixBody.joinStepsBody,
  `CertiLean.EndToEnd.Closing.Input.ScalarPrefixBody.of_check,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.scalarPrefixCallee,
  -- The closed call of bodies with a prefix of join points and field reads at the
  -- inline-closure header (EndToEnd/Closing/ScalarPrefixHeader.lean)
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.scalarPrefixCallRefines_linked,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.scalarPrefixCallRefines_header,
  `CertiLean.EndToEnd.Closing.Input.JoinStepsBody.of_check,
  `CertiLean.EndToEnd.Closing.Input.of_joinCallsEntryCheck_of_evaluation_eq,
  -- Closed scalar reads in bodies with join points (Jump/Reads.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.FramedLocatedRecursiveUnder.scalarGroundReadLet,
  `CertiLean.CompCert.V318.Concrete.Runtime.FramedLocatedRecursiveUnder.scalarGroundReadLet_of_check,
  -- Join routes from caller worlds with a premise (Jump/Returning.lean, Jump/Spine.lean,
  -- Jump/Steps.lean, Jump/Calls.lean, Closing/JoinedCallee.lean, Closing/JoinedStatics.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.JoinedCallee.returning_of_framedOnAt,
  `CertiLean.CompCert.V318.Concrete.Runtime.JoinedCallee.returning_of_checkAt,
  `CertiLean.CompCert.V318.Concrete.Runtime.JoinCallStep.withWarmCells,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.joinStepsCallRunWarm,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.joinStaticsRefineAt,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.joinStaticsRefineAt_profile,
  -- Once reads in bodies with join points (Body/Validate.lean, Jump/Reads.lean,
  -- Closing/JoinedOnce.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyModule.checkOnceReadAt_elim,
  `CertiLean.CompCert.V318.Concrete.Runtime.FramedLocatedRecursiveUnder.onceReadLet,
  `CertiLean.CompCert.V318.Concrete.Runtime.FramedLocatedRecursiveUnder.onceReadLet_of_check,
  `CertiLean.EndToEnd.Closing.Input.onceCallRefines_of_callRunWarm,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.joinOncesRefine,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.joinOncesRefine_profile,
  -- The join route after a head of the body that keeps part of the caller's blocks, and its claim
  -- from cold or warm once cells (Jump/Returning.lean, Jump/Spine.lean, Jump/Steps.lean,
  -- Closing/JoinedCallee.lean, Closing/JoinedOnceCold.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.JoinedCallee.returning_keptAt,
  `CertiLean.CompCert.V318.Concrete.Runtime.JoinedCallee.returning_of_headCheckAt,
  `CertiLean.CompCert.V318.Concrete.Runtime.JoinedCallee.callReturn_of_stepHeadCheck,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.joinStepsCallReturn,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.joinOncesColdRefine,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.joinOncesColdRefine_profile,
  `CertiLean.CompCert.V318.Concrete.Runtime.JoinBodyReady.framedUnder_joinPoints,
  -- Buffered self tail assignments (Simulation/Concrete/SelfTail/BufferedAssigned.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.bufferedAssignments,
  `CertiLean.CompCert.V318.Concrete.Runtime.AllocationBufferedAssignments.toPrefixResources,
  `CertiLean.CompCert.V318.Concrete.Runtime.BufferedArguments.ofPairs,
  -- Buffered self tail temporaries in the lowering (Simulation/Concrete/SelfTail/BufferedLowering.lean)
  `CertiLean.EmitC.ToClight.lowerStatements_bufferedBlock_temporaries,
  -- Buffered self tail calls at a located entry (Simulation/Concrete/SelfTail/BufferedLet.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.selfTailBufferedSimulation,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedCallee.selfTailBufferedFramed,
  -- The contract route at once reads at every scalar base runtime and map of further functions
  -- (CertiLean/Runtime/Contract/Closing.lean), and its instance with the `Int` arithmetic
  -- (CertiLean/Tactic/Header/IntArithClosing.lean)
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.contractOnceCallRefinesOver_with,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.intArithCallsRefineAt,
  -- The `Int` arithmetic after once reads at every base runtime, the inline-closure header included
  -- (CertiLean/Tactic/Header/IntArithClosing.lean)
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.intArithOnceCallRefinesOver_linked,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.objectProjectionLet,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClightCallRunBetween.externalUnion,
  `CertiLean.CompCert.V318.Concrete.Runtime.CallsRefineAt.externalUnion,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClightCallRunBetween.withExternalCall,
  `CertiLean.CompCert.V318.Concrete.Runtime.ContractModuleCallRefinesOver.externalUnion,
  -- The ownership tree lift and the owned-list entry of the covered route
  `CertiLean.Source.Ownership.Invariant.Holds.of_ownedList,
  `CertiLean.Source.Ownership.Invariant.Present.objectsPresent,
  `CertiLean.Source.Ownership.Invariant.scalarLiteral_of_evaluation,
  `CertiLean.Source.Ownership.Invariant.Holds.lift_finalTree,
  -- A body profile with the result types of a callee table
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyProfile.withRows,
  -- A checker state with the variables and records of an entry state is a permutation of it
  `CertiLean.Source.Ownership.Invariant.perm_of_get?,
  -- A call inside a counted run keeps the caller's owned locals ready
  `CertiLean.Runtime.runCallsKeep_empty,
  `CertiLean.Runtime.OwnedPersistentReady.call,
  `CertiLean.EvalArgs.filterMap_read,
  -- The counted `isShared` let step, its validator node and an instance of the node's premises
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedIsSharedLetRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyProfile.checkIsShared_sound,
  `CertiLean.CompCert.V318.Concrete.Runtime.ExclusiveChain.of_certificate,
  `CertiLean.CompCert.V318.Concrete.Runtime.ExclusiveChain.of_dataSetterBuild,
  `CertiLean.CompCert.V318.Concrete.Runtime.ExclusiveChain.of_inlineBuild,
  `CertiLean.EmitC.GeneratedMain.InlineRuntimeHeaderClight.exclusiveBoundaryCertificate_of_build,
  `CertiLean.EmitC.GeneratedMain.DataRuntimeHeaderClight.ExclusiveBoundaryCertificate.of_members,
  `CertiLean.EndToEnd.Closing.Input.of_joinLineCalleeCheck_of_evaluation_eq,
  `CertiLean.EndToEnd.Closing.Input.coveredJoinsEntryRefines,
  `CertiLean.EndToEnd.Closing.Input.coveredJoinsMembersRefines,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetCallsReady,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyProfile.ofExclusive_checkIsShared,
  `CertiLean.EndToEnd.MkPair32.exclusive_exists,
  `CertiLean.EndToEnd.MkPair32.exclusiveProfile_checkIsShared,
  -- The covered claim of a call-free body that begins with object `cases`
  -- (EndToEnd/Closing/CoveredCases.lean)
  `CertiLean.EndToEnd.Closing.Input.coveredCasesEntryRefines,
  -- The covered claim of a body that begins with object `cases` and calls covered members
  -- (EndToEnd/Closing/CoveredCases.lean)
  `CertiLean.EndToEnd.Closing.Input.coveredCasesModuleRefines,
  `CertiLean.EndToEnd.Closing.Input.coveredCasesMembersRefines,
  `CertiLean.Runtime.ReferenceDecrement.knownExclusive_release,
  -- The entry state of a join point after a checked jump carries `Tracks`
  -- (CertiLean/Source/Ownership/Jump.lean)
  `CertiLean.Source.Ownership.Invariant.mem_visible,
  `CertiLean.Source.Ownership.Invariant.Values.jump_site,
  `CertiLean.Source.Ownership.Invariant.Values.jump_entry,
  `CertiLean.Source.Ownership.Invariant.Values.jump_params,
  `CertiLean.Source.Ownership.Invariant.Tracks.jump_entry,
  -- A checked jump, and a join point followed by its jump, lift to counted runs
  -- (CertiLean/Source/Ownership/Jump.lean, CertiLean/Source/Ownership/Tree.lean)
  `CertiLean.Source.Ownership.Invariant.ObjectsPresent.evalArgs_heap,
  `CertiLean.Source.Ownership.Invariant.ObjectsPresent.bindParams,
  `CertiLean.Source.Ownership.Invariant.Tracks.lift_jump,
  `CertiLean.Source.Ownership.Invariant.checkCodeWithFuel_joinPoint_entry,
  `CertiLean.Source.Ownership.Invariant.Tracks.lift_joinPoint,
  -- The non-vacuity of the contract of `lean_string_dec_eq`
  -- (CertiLean/Runtime/Contract/StringDecEq.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.stringDecEq_model,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.externalCall_stringDecEq,
  -- No declaration of a module whose members are no primitives has the name of a modeled extern
  `CertiLean.EndToEnd.Closing.Input.canonical_ne_of_members,
  -- The contract module route with the Nat arithmetic of `lean.h`: its primitive calls, and the
  -- route at a base runtime and at the dispatcher
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.natArithModulePrimitivesRefineAt,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.natArithModuleCallRefinesOver_linked,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.natArithModuleCallRefines_linked,
  -- The members of a module with count steps refine under the counts and the closed calls
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.countedContractModuleCallRefines_linked,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.countedCallee,
  `CertiLean.EndToEnd.Closing.Input.countedModuleCallRefinesOver,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.countedContractModuleCallRefinesTied_linked,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.countedNatArithModuleCallRefinesOver_linked,
  -- The statics placed by the runs of their initializers, and the warm tables premise from them
  `CertiLean.CompCert.V318.Concrete.Runtime.InitializerRun.placedAt,
  `CertiLean.CompCert.V318.Concrete.Runtime.InitializerRun.cons_of_callRun,
  `CertiLean.EndToEnd.Closing.tablesWarm_of_initializerRun,
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredReadReady.countedReturnRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyModule.checkGroundRead_covered,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyModule.checkOnceRead_covered,
  `CertiLean.CompCert.V318.Concrete.Runtime.checkCoveredReads_sound,
  -- The claim of a body that applies closure parameters after partial applications, at every
  -- callee of its entry facts, and the line route after partial applications that gives it
  -- (EndToEnd/Closing/ClosureModule.lean, EndToEnd/Closing/PapLine.lean)
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.entryClosurePapRefines,
  `CertiLean.EndToEnd.Closing.Input.of_papLineCalleeCheck_of_evaluation_eq,
  `CertiLean.EndToEnd.Closing.Input.PapLineCalleeReady.callee,
  -- A ready body with scalar field reads that calls ready callees of its module refines its C
  -- function at the program of the module
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarShapedReady.moduleCallRefines,
  `CertiLean.EndToEnd.Closing.Input.scalarShapedModuleCallRefines_of_validateScalarShaped,
  -- Header-linked callees refine their calls, and a ready scalar-read body refines its C
  -- function through them
  `CertiLean.CompCert.V318.Concrete.Runtime.Header.closedCallsRefine_externLinks,
  `CertiLean.EndToEnd.Closing.Input.scalarShapedCallRefines_of_validateScalarShaped_linked,
  -- The call knot of a module with a self tail recursive declaration
  -- (Simulation/Concrete/SelfTail/ModuleKnot.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.SelfTailCallee.moduleCallRun_of_closedCall,
  `CertiLean.CompCert.V318.Concrete.Runtime.bodiesRefine_of_selfTail,
  -- The closing theorem of a counted self tail recursive body on shaped arguments
  -- (EndToEnd/Closing/CountedShaped.lean)
  `CertiLean.EndToEnd.Closing.Input.countedShapedCallRefines_of_validateCountedShapedTails,
  -- A self tail recursive body in a module with other declarations
  -- (EndToEnd/Closing/SelfTailModule.lean)
  `CertiLean.EndToEnd.Closing.selfTailsModuleCallRefines_at,
  -- The counted step of `dec x 1 c false (some n)`, the call `lean_dec_ref_known(x, n)`, and the
  -- worklist of an owned local of the covered fact (Simulation/Concrete/Heap/DecrementKnown.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedDecKnownCallRecursiveWith,
  `CertiLean.Runtime.ReleaseReady.of_cascadeHeap,
  `CertiLean.Source.Ownership.Invariant.subset_of_length_le,
  `CertiLean.Source.Ownership.Invariant.nodup_of_length_le,
  `CertiLean.Source.Ownership.Invariant.entryDomain_required,
  `CertiLean.Source.Ownership.Invariant.mem_of_entryDomain,
  `CertiLean.Source.Ownership.Invariant.nodup_of_entryDomain,
  `CertiLean.Source.Ownership.Invariant.FinalTree.bodyLifts,
  `CertiLean.Source.Ownership.Invariant.exists_zip_evalArgs,
  `CertiLean.Source.Ownership.Invariant.bindParams_heap,
  `CertiLean.Source.Ownership.Invariant.Values.pushFresh,
  -- A jump to any join point of a context whose join points lift, and a join point extending it
  -- (CertiLean/Source/Ownership/Tree.lean)
  `CertiLean.Source.Ownership.Invariant.JoinsLift.congr,
  `CertiLean.Source.Ownership.Invariant.JoinsLift.insert,
  `CertiLean.Source.Ownership.Invariant.JoinsLift.lookup,
  `CertiLean.Source.Ownership.Invariant.JoinsLift.lift_jump,
  `CertiLean.Source.Ownership.Invariant.JoinsLift.joinPoint,
  `CertiLean.Source.Ownership.Invariant.JoinsLift.lift_joinPoint,
  -- A predicate of every `let` reaches the alternatives of `cases`
  -- (CertiLean/Source/Ownership/Typed.lean)
  `CertiLean.Source.Ownership.Invariant.AltListLetsHold.mem,
  `CertiLean.Source.Ownership.Invariant.LetsHold.cases,
  `CertiLean.Source.Ownership.Invariant.CodeTyped.cases,
  -- The external call step of `String.decEq`
  -- (CertiLean/Source/Claim/ArrayCall.lean, CertiLean/Tactic/Certify/StringCall.lean)
  `CertiLean.Runtime.stringRuntimeBytes_inj,
  `CertiLean.Tactic.Certify.StringCall.decEqExternal_callRunAt,
  -- The contract of `lean_string_utf8_extract_fast` and the external call step of
  -- `String.extract` (CertiLean/Runtime/Contract/StringExtract.lean,
  -- CertiLean/Tactic/Certify/StringCall.lean, CertiLean/Tactic/Certify/ArrayCall.lean)
  `CertiLean.CompCert.V318.Concrete.Memory.drop_getCells,
  `CertiLean.CompCert.V318.Concrete.Memory.State.loadBytes_of_loadBytes_sub,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.stringExtractFast_memory,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.stringExtractFast_allocates,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.stringExtractFast_fresh,
  `CertiLean.Tactic.Certify.StringCall.StringTie.allocateString,
  `CertiLean.Tactic.Certify.ArrayCall.extractExternal_callRunAt,
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredReadReady.countedClightCallReturnAt,
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredTablesWarm.keepsPreserveTarget,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedClightCallReturnAt.callRunAbove,
  `CertiLean.CompCert.V318.Concrete.Runtime.WarmRoot.aboveAt,
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredTablesWarm.warmRoot,
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredTablesWarm.of_valid,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.coveredCallLetRecursiveAbove,
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredReadModule.coveredCallRunsAbove,
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredReadModule.coveredEntryRefinesWarm,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedReadModule.countedCallsRefineAbove,
  `CertiLean.CompCert.V318.Concrete.Runtime.ReadySignaturesAt.countedReadModule,
  `CertiLean.EndToEnd.Closing.warmModuleCountedRefines_linked,
  `CertiLean.CompCert.V318.Concrete.Runtime.HeapImage.heapBoundary_sourceFrom,
  `CertiLean.CompCert.V318.Concrete.Runtime.HeapImage.sourceFrom_entry,
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredReadModule.coveredEntryRefinesWarmFrom,
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredEntryRefinesWarmFrom.coveredEntryRefinesWarm,
  `CertiLean.CompCert.V318.Concrete.Runtime.ReadModule.of_checked,
  `CertiLean.CompCert.V318.Concrete.Runtime.ReadModule.exists_of_callees,
  `CertiLean.CompCert.V318.Concrete.Runtime.ReadModule.exists_of_header,
  `CertiLean.EndToEnd.Closing.Input.exists_readModule,
  `CertiLean.EndToEnd.Closing.tablesWarm_rebase,
  `CertiLean.EndToEnd.Closing.returns_of_coveredEntryRefinesWarm,
  `CertiLean.EndToEnd.Closing.returns_of_coveredEntryRefinesWarmFrom,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyProfile.headerWarm_covered,
  `CertiLean.CompCert.V318.Concrete.Runtime.UnboxEvaluation.heap_of_uint64,
  `CertiLean.CompCert.V318.Concrete.Runtime.UnboxEvaluation.scalarProjection_of_uint64,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedConstructorScalarHeapRelation.unboxUInt64GetRead,
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredFact.write_persistent,
  `CertiLean.CompCert.V318.Concrete.Runtime.checkPersistentReads_sound,
  `CertiLean.Exec.persistent,
  `CertiLean.CompCert.V318.Concrete.Runtime.PersistentReadReady.countedReturnRecursiveAboveWith,
  `CertiLean.CompCert.V318.Concrete.Runtime.PersistentReadReady.countedClightCallReturnAboveWith,
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredCallRunsAboveWith.of_calls,
  `CertiLean.CompCert.V318.Concrete.Runtime.PersistentReadReady.returns,
  `CertiLean.CompCert.V318.Concrete.Runtime.PersistentReadModule,
  `CertiLean.CompCert.V318.Concrete.Runtime.PersistentReadModule.coveredCalls,
  `CertiLean.EvalLet.withCallFrom,
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredRunReady.countedReturnRecursiveAboveWith,
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredKeeps.persistent,
  `CertiLean.Runtime.Primitives.KeepsUncounted.closedCall,
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredReadReady.countedReturnRecursiveAboveWith,
  `CertiLean.JoinEnv.empty_delFree,
  `CertiLean.JoinEnv.DelFree.insert,
  `CertiLean.JoinEnv.empty_setFree,
  `CertiLean.JoinEnv.SetFree.insert,
  `CertiLean.Exec.keepsSetFree,
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredRunReady.delFree,
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredReadReady.delFree,
  `CertiLean.CompCert.V318.Concrete.Runtime.PersistentReadReady.delFree,
  `CertiLean.Runtime.State.keepsBelow_refl,
  `CertiLean.Runtime.State.allocate_keepsBelow,
  `CertiLean.Runtime.ConstructorReleaseFields.preserves_heapBelowNext,
  `CertiLean.Runtime.ReferenceDecrement.preserves_heapBelowNext,
  `CertiLean.Runtime.Primitives.KeepsUncounted.withPartialApply,
  `CertiLean.Runtime.Primitives.KeepsUncounted.withWarmCells,
  `CertiLean.Source.Model.prims_keepsUncounted,
  `CertiLean.CompCert.V318.Concrete.Runtime.PersistentReadReady.mono,
  `CertiLean.CompCert.V318.Concrete.Runtime.ReadModule.callRefines,
  `CertiLean.CompCert.V318.Concrete.Runtime.ReadModule.covered,
  -- The same claim at the inline-closure header, and the declarations of the closure allocator
  -- and setter that the header leaves external (EndToEnd/Closing/ClosureHeader.lean,
  -- Tactic/Body/ClosureProfile.lean)
  `CertiLean.EndToEnd.inlinePartialApplicationHeader,
  -- The claim at the inline-closure header of a body that releases owned parameters before its
  -- partial applications (EndToEnd/Closing/ClosureOwned.lean)
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.headerEntryClosureOwnedPapRefines,
  -- A byte `if` keeps the entry premises of its arms
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.scalarIfRecursive,
  -- The inline `lean_nat_mul` of lean.h for every program with its call targets
  -- (Tactic/Header/NatMul.lean)
  `CertiLean.Tactic.Header.NatMul.smallNatLimitExpression_lp64,
  `CertiLean.Tactic.Header.Unbox.UnboxCall.callsReach,
  `CertiLean.Tactic.Header.NatMul.fits_iff,
  `CertiLean.Tactic.Header.NatMul.reach_natMul,
  `CertiLean.Tactic.Header.NatMul.computes_natMul_small,
  `CertiLean.Tactic.Header.NatMul.natMul_overflow_callReturn,
  `CertiLean.Tactic.Header.NatMul.natMul_big_callReturn,
  `CertiLean.Tactic.Header.NatMul.natMul_callReturn,
  `CertiLean.EmitC.NatMulClight.overflowName,
  -- The Clight1 `lean_int_to_nat` and `lean_nat_abs` of lean.h in any Clight model
  -- (Runtime/Header/NatAbs.lean)
  `CertiLean.EmitC.NatAbsClight.clight1_intToNat_scalar_steps,
  `CertiLean.EmitC.NatAbsClight.clight1_intToNat_heap_steps,
  `CertiLean.EmitC.NatAbsClight.function_body,
  `CertiLean.EmitC.NatAbsClight.toNatFunction_body,
  `CertiLean.EmitC.NatAbsClight.clight1_natAbs_negative_steps,
  `CertiLean.EmitC.NatAbsClight.clight1_natAbs_nonnegative_steps,
  `CertiLean.EmitC.NatAbsClight.toNatName,
  `CertiLean.EmitC.NatAbsClight.identifiersIn,
  `CertiLean.EmitC.NatAbsClight.bigExternal,
  -- The return of `lean_int_to_nat` on a tagged argument in the concrete model
  -- (Runtime/Contract/NatAbs.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatAbs.intToNat_tagged_callReturn,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatAbs.slice_slicesProgram,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatAbs.identifiersIn_lp64,
  -- A constructor and the stores into its new object, the object counted
  -- (Heap/CoveredRun.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedConstructorLetStripRecursive,
  -- No unboxed scalar in a local of object type, kept by writes and by steps that keep the locals
  -- (Heap/CoveredRun.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.ObjectLocalsBoxed.write,
  `CertiLean.CompCert.V318.Concrete.Runtime.ObjectLocalsBoxed.of_read,
  -- A projection at present children reads no unboxed scalar (Heap/CoveredRun.lean)
  `CertiLean.Runtime.ObjectProjection.present_of_childrenPresent,
  -- A constructor allocation keeps the room of the counts (Heap/CoveredRun.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsFit.allocateConstructor,
  -- The return of `lean_int_to_nat` on a nonnegative big argument, through the contract of
  -- `lean_big_int_to_nat` (Runtime/Contract/NatAbs.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatAbs.intToNat_heap_callReturn,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatAbs.bigTarget_slicesProgram,
  -- The contract of `lean_big_int_to_nat` in its own family, satisfiable at `MpzGhost.ofExtent`
  -- (Runtime/Contract/NatAbs.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatAbs.domain_exists,
  -- The deallocation of a released block at its last reference is the outcome of CompCert's `free`,
  -- and of `extcall_free_sem` on a block of `malloc` (Runtime/Contract/Extent.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.free_deallocates,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.mallocFree_deallocates,
  -- `lean_nat_abs` on an MPZ object (Tactic/Header/NatAbs.lean)
  `CertiLean.Runtime.RefCount.Encodes.decRef_incRefN_one,
  `CertiLean.Runtime.RefCount.decrementNonfinal_increment_one,
  `CertiLean.Runtime.RefCount.decrementNonfinal_increment_one_of_not_fits,
  `CertiLean.Runtime.RefCount.Encodes.decRef_incRefN_one_of_live,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.Releases.agreesAt_of_increment,
  `CertiLean.CompCert.V318.Concrete.Memory.functionEntry_freeLocalsAfterStore,
  `CertiLean.Tactic.Header.NatAbs.intToNat_heap_incremented_callReturn,
  `CertiLean.Tactic.Header.NatAbs.natAbs_heap_nonnegative_callReturn,
  `CertiLean.Tactic.Header.NatAbs.intToNat_consumed_callReturn,
  `CertiLean.Tactic.Header.NatAbs.natAbs_negative_callReturn,
  `CertiLean.Tactic.Header.NatAbs.natAbs_tagged_nonnegative_callReturn,
  `CertiLean.Tactic.Header.NatAbs.natAbs_callReturn,
  -- The source step of `Int.natAbs` on the call route (Tactic/Header/NatAbsRoute.lean)
  `CertiLean.Tactic.Header.NatAbs.clightCallRunAt,
  `CertiLean.Tactic.Header.NatAbs.callsRefineAt,
  `CertiLean.Tactic.Header.NatAbs.callsRefineAt_counted,
  -- The counted route of a body that calls `Int.natAbs` (Tactic/Header/NatAbsClosing.lean)
  `CertiLean.Tactic.Header.NatAbs.Targets.callsRefineAt_counted,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.countedNatAbsCallRefines_linked,
  `CertiLean.Tactic.Header.NatAbs.Targets.ofInput,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyProfile.natAbs,
  -- `Int.ofNat` under every invariant of its runs (Runtime/Contract/IntOfNat.lean) and under the
  -- counts of the heap (Tactic/Header/IntOfNatCounted.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.IntOfNat.admits_mpzTied,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.IntOfNat.callsRefineAt_prim_of,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.IntOfNat.clightCallRunAt_withCounts,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.IntOfNat.callsRefineAt_prim_withCounts,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.countedCallRunAt_withInt,
  -- the counted routes of the `Int` arithmetic and of `Int.natAbs` with or without `Int.ofNat`
  -- (Tactic/Header/IntArithCounted.lean, Tactic/Header/NatAbsClosing.lean)
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.countedIntArithCallRefines_withInt,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.countedNatAbsCallRefines_withInt,
  -- the contract routes with count steps and `Int.ofNat` (Tactic/Header/IntOfNatClosing.lean)
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.countedContractCallRefines_withInt,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.countedNatArithCallRefines_withInt,
  -- `lean_nat_land` and `lean_nat_lor`: the fast path on two tagged words, the small path of both
  -- Clight1 bodies, their slow path under the contracts of `Contract.NatArith` and the union
  -- (Tactic/Header/NatBitwise.lean)
  `CertiLean.EmitC.NatArithClight.TaggedBitwise.fastPath_tagged,
  `CertiLean.Tactic.Header.NatBitwise.computes_natBitwise_small,
  `CertiLean.Tactic.Header.NatBitwise.natBitwise_callReturn,
  -- `lean_nat_lxor`: the Clight1 body on small and on all numbers (Tactic/Header/NatXor.lean)
  `CertiLean.Tactic.Header.NatXor.computes_natXor_small,
  `CertiLean.Tactic.Header.NatXor.natXor_callReturn,
  -- The definitions of `lean_nat_abs` in the emitter (Runtime/Header/Inline/NatAbsDefinitions.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatAbs.definitionsIn_lp64,
  -- The selection of `lean_nat_abs` by the lowering and the selections of its callees
  -- (ToClight/Function.lean)
  `CertiLean.EmitC.ToClight.natAbsSelected_eq,
  `CertiLean.EmitC.ToClight.selectionDeclarationNames_of_natAbsSelected_eq_false,
  -- The selection of `lean_nat_div_exact` and `lean_int_div_exact` by the lowering and their
  -- definitions (ToClight/SelectionBytes.lean, ToClight/Function.lean)
  `CertiLean.EmitC.ToClight.divExactSymbolBytes_eq,
  `CertiLean.EmitC.ToClight.divExactBodies_eq,
  `CertiLean.EmitC.ToClight.exists_of_mem_divExactDefinitions,
  -- The step of an `isShared` let in the generated body (Simulation/Concrete/Data/IsSharedLet.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.isSharedLetSimulation,
  -- The run route's Bool check that no definition identifier is a local
  `CertiLean.CompCert.V318.Concrete.Runtime.globalsAbsent_sound,
  -- The call node of the run route: its call table and the arguments of a call
  `CertiLean.CompCert.V318.Concrete.Runtime.RunCallTarget.module,
  `CertiLean.Runtime.CountedArgumentsReady.left,
  -- A final tree lifts with the value invariant when every `cases` of the logical run meets
  -- the layout of its selected arm (Source/Ownership/TreeValues.lean, TreeFacts.lean)
  `CertiLean.Source.Ownership.Invariant.Tracks.lift_finalTree,
  `CertiLean.Source.Ownership.Invariant.CasesFit.cases,
  -- A jump at a leaf of a final tree, and a call that returns an object of the heap with one
  -- more reference (Source/Ownership/TreeFacts.lean, Source/Ownership/Final.lean)
  `CertiLean.Source.Ownership.Invariant.JumpsReady.lift_jump,
  `CertiLean.Source.Ownership.Invariant.Holds.share,
  -- One accepted call step keeps the value invariant when the callee meets its ownership
  -- contract (Source/Ownership/Call.lean)
  `CertiLean.Source.Ownership.Invariant.Tracks.check_owningCall,
  -- The string tie of the array route only in a program with a String extern
  `CertiLean.Tactic.Certify.ArrayCall.definesOps_iff,
  `CertiLean.Tactic.Certify.ArrayCall.RouteTie.of_not,
  `CertiLean.CompCert.V318.Concrete.Runtime.TieKeeps.imp,
  `CertiLean.EndToEnd.ArrayCallRefinesAt.arrays,
  `CertiLean.Source.Model.ArrayOp.rawExtract_eq_extract,
  -- So does a byte `switch`
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.byteSwitchRecursive,
  -- The counted step of `del x`, `lean_del_object(x)` (Simulation/Concrete/Heap/Delete.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedDeleteRecursive,
  -- A run keeps persistent values persistent (Simulation/Concrete/Heap/RunPersistent.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.LocalsRunReady.persistent,
  -- Executions and closed calls keep the heap below its next address
  -- (Simulation/Concrete/Call/HeapBelow.lean)
  `CertiLean.Exec.heapBelowNext,
  `CertiLean.closeCallsAt_heapBelowNext,
  -- Body runs as call relations of the run check (Simulation/Concrete/Body/RunTarget.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.RunCallTarget.closed_covers,
  `CertiLean.CompCert.V318.Concrete.Runtime.RunCallTarget.bodyRuns_callRun,
  `CertiLean.CompCert.V318.Concrete.Runtime.RunCallTarget.bodyRuns_persistent,
  -- Frames of counted runs (Runtime/RefCount/RunFrame.lean)
  `CertiLean.Runtime.CountedArgumentsReady.sub,
  `CertiLean.Runtime.CountedArgumentsReady.returned,
  `CertiLean.Runtime.CountedArgumentsReady.perm,
  `CertiLean.Runtime.CountedArgumentsReady.release,
  `CertiLean.Runtime.CountedArgumentsReady.increment,
  `CertiLean.Runtime.CountedArgumentsReady.allocateConstructor,
  `CertiLean.Source.Ownership.Invariant.Tracks.consumeCall,
  `CertiLean.Source.Ownership.Invariant.OwningCall.allocate,
  `CertiLean.Source.Ownership.Invariant.tokensOf_perm_of_return,
  `CertiLean.Source.Ownership.Invariant.Holds.lift_finalOwned,
  `CertiLean.Source.Ownership.Invariant.Tracks.lift_finalReturned,
  -- The checker state at the entry of a callee (Source/Ownership/Enter.lean)
  `CertiLean.Source.Ownership.Invariant.Tracks.enter,
  `CertiLean.Source.Ownership.Invariant.LiftedOwned.leave,
  `CertiLean.Runtime.State.Grows.trans,
  `CertiLean.Source.Ownership.Invariant.OwningStep.closedCall,
  `CertiLean.Runtime.State.Grows.leave,
  `CertiLean.Source.Ownership.Invariant.ObjectsPresent.enter,
  `CertiLean.Source.Ownership.Invariant.Tracks.enter_present,
  `CertiLean.Source.Ownership.Invariant.Entry.dropFront,
  `CertiLean.Source.Ownership.Invariant.Entry.of_sublist,
  `CertiLean.Source.Ownership.Invariant.boundTokens_paramVar_sublist,
  `CertiLean.Source.Ownership.Invariant.ObjectsPresent.leave,
  `CertiLean.Source.Ownership.Invariant.OwningStep.ofLift,
  `CertiLean.Source.Ownership.Invariant.Final.exec_childrenPresent,
  `CertiLean.Source.Ownership.Invariant.Holds.exec_final,
  `CertiLean.Source.Ownership.Invariant.OwningStep.ofTree,
  `CertiLean.Source.Ownership.Invariant.OwningCall.closedTree,
  `CertiLean.Source.Ownership.Invariant.OwningCall.ofFlags,
  `CertiLean.Source.Ownership.Invariant.declArgs_ofFlags,
  `CertiLean.Source.Ownership.Invariant.OwningCall.closedChecked,
  `CertiLean.Source.Ownership.Invariant.OwningCall.closedShaped,
  `CertiLean.Source.Ownership.Invariant.CallPremise.mono,
  `CertiLean.Source.Ownership.Invariant.CallPremise.ofSteps,
  `CertiLean.Source.Ownership.Invariant.ModelClass.premise,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.NumberDomain.rep_counted,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatComparison.prim_of_rep,
  `CertiLean.Source.Model.Prim.row_inv,
  `CertiLean.Source.Ownership.Invariant.signature_decl,
  `CertiLean.Source.Ownership.Invariant.OwningCall.closedModel,
  `CertiLean.Source.Ownership.Invariant.ModelClass.step_inv,
  `CertiLean.Source.Ownership.Invariant.ModelClass.closedCall_inv,
  `CertiLean.Runtime.State.Grows.replaceObject,
  `CertiLean.Source.Ownership.Invariant.ArgsTyped.bind,
  `CertiLean.Source.Ownership.Invariant.OwningCall.closedTyped,
  `CertiLean.Source.Ownership.Invariant.FunLetsHold.value,
  `CertiLean.Source.Ownership.Invariant.evalLet_restrict,
  `CertiLean.Source.Ownership.Invariant.exec_restrict,
  `CertiLean.Source.Ownership.Invariant.CasesFit.restrict,
  `CertiLean.Source.Ownership.Invariant.FunCasesFit.restrict,
  `CertiLean.Source.Ownership.Invariant.CasesCasesFit.restrict,
  `CertiLean.Source.Ownership.Invariant.AltsCasesFit.restrict,
  `CertiLean.Source.Ownership.Invariant.AltListCasesFit.restrict,
  `CertiLean.Source.Ownership.Invariant.AltCasesFit.restrict,
  `CertiLean.Source.Ownership.Invariant.OwningCall.closedLeaf,
  `CertiLean.Source.Ownership.Invariant.AltListCallsMeet.mem,
  `CertiLean.Source.Ownership.Invariant.CallsMeet.cases,
  `CertiLean.Source.Ownership.Invariant.CallsMeet.mono,
  `CertiLean.Source.Ownership.Invariant.CasesCallsMeet.mono,
  `CertiLean.Source.Ownership.Invariant.AltsCallsMeet.mono,
  `CertiLean.Source.Ownership.Invariant.AltListCallsMeet.mono,
  `CertiLean.Source.Ownership.Invariant.AltCallsMeet.mono,
  `CertiLean.Source.Ownership.Invariant.exec_restrictCalls,
  `CertiLean.Source.Ownership.Invariant.exec_restrictFit,
  `CertiLean.Source.Ownership.Invariant.ArgsTyped.ofEvalArgs,
  `CertiLean.Source.Ownership.Invariant.ArgsTyped.vars,
  `CertiLean.Source.Ownership.Invariant.VarsTyped.evalArg,
  `CertiLean.Source.Ownership.Invariant.VarsTyped.write,
  `CertiLean.Source.Ownership.Invariant.argsKind_typed,
  `CertiLean.Source.Ownership.Invariant.VarsTyped.ofLocals,
  `CertiLean.Source.Ownership.Invariant.VarsTyped.constructorAllocation,
  -- Checked `dec`s of variables that may hold tagged values (Source/Ownership/Final.lean)
  `CertiLean.Source.Ownership.Invariant.checkCodeWithFuel_dec_checked,
  `CertiLean.Source.Ownership.Invariant.Final.decsChecked,
  `CertiLean.Source.Ownership.Invariant.Entry.lift_finalTagged,
  -- Consuming arguments keeps whether a record is definite; `refineAlt` keeps the other records
  -- (Source/Ownership/TreeFacts.lean)
  `CertiLean.Source.Ownership.Invariant.definite_consume,
  `CertiLean.Source.Ownership.Invariant.definite_consumeArgs,
  `CertiLean.Source.Ownership.Invariant.get?_refineAlt_of_ne,
  -- The invariant that backs every alive variable by a root, and the presence of the objects of
  -- alive variables from it (Source/Ownership/Backed.lean)
  `CertiLean.Source.Ownership.Invariant.Backed.alivePresent,
  `CertiLean.Source.Ownership.Invariant.Keeps.of_below,
  `CertiLean.Source.Ownership.Invariant.alive_of_letValue_object,
  `CertiLean.Source.Ownership.Invariant.alive_of_letValue_args,
  `CertiLean.Source.Ownership.Invariant.alive_of_check_cases,
  `CertiLean.Source.Ownership.Invariant.alive_of_check_set,
  `CertiLean.Source.Ownership.Invariant.alive_of_check_increment,
  -- The borrowed read of an array element: its contract is met, its source step exists in every
  -- valid state, and its call runs under the array tie
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.arrayGetBorrowed_model,
  `CertiLean.Source.Model.ArrayOp.getBorrowed_exists,
  `CertiLean.Tactic.Certify.ArrayCall.getBorrowedExternal_callRunAt,
  -- The in-place update of an array element: its contract is met, its source step exists, and
  -- its call runs under the array tie
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.arraySet_model,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.ArraySetInPlace.after,
  `CertiLean.Source.Model.ArrayOp.set_exists,
  `CertiLean.Tactic.Certify.ArrayCall.setExternal_callRunAt,
  -- The unboxed size of an array: its contract is met and its source step exists; every call
  -- that reads one array in the same memory runs under the array tie
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.arrayUsize_model,
  `CertiLean.Source.Model.ArrayOp.usize_exists,
  `CertiLean.Tactic.Certify.ArrayCall.arrayReadExternal_callRunAt,
  -- A `let` that no claim names keeps the field invariant (Body/ScalarShaped.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.fieldInvariant_letPreserves_unclaimed,
  -- A checked body calls on shaped arguments, and the call knot on shaped arguments
  -- (Heap/ShapedCalls.lean)
  `CertiLean.Simulation.Concrete.Heap.HeapInvariant.exec_shapedCalls,
  `CertiLean.CompCert.V318.Concrete.Runtime.CallsRefineWith.shaped,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodiesRefineShapedWith.of_eq_none,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodiesRefineShapedWith.of_bodies,
  `CertiLean.CompCert.V318.Concrete.Runtime.callsRefineShapedWith_closeCalls,
  -- Modules whose members need shaped arguments (EndToEnd/Closing/ShapedMembers.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.bodiesRefineShaped_of_members,
  `CertiLean.CompCert.V318.Concrete.Runtime.ShapedBodyReady.shapedModuleCallRefines_of_members,
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarShapedReady.moduleCallRefines_of_members,
  `CertiLean.EndToEnd.Closing.Input.shapedModuleCallRefines_of_members,
  `CertiLean.EndToEnd.Closing.Input.scalarShapedModuleCallRefines_of_members,
  `CertiLean.CompCert.V318.Concrete.Runtime.ReadyCallee.moduleCallee,
  `CertiLean.CompCert.V318.Concrete.Runtime.ReadyCallee.entriesCallee,
  `CertiLean.EndToEnd.Closing.Input.LineCalleeReady.shapedCallee,
  `CertiLean.EndToEnd.Closing.Input.primsRefine_moduleLinked,
  `CertiLean.EndToEnd.Closing.Input.shapedModuleCallRefines_of_members_linked,
  `CertiLean.EndToEnd.Closing.Input.scalarShapedModuleCallRefines_of_members_linked,
  -- Tree values: constructor values whose recursive object fields are such values again
  -- (Simulation/Concrete/Heap/Shape.lean)
  `CertiLean.Simulation.Concrete.Heap.TreeHolds.constructor,
  `CertiLean.Simulation.Concrete.Heap.TreeHolds.of_lookup,
  `CertiLean.Simulation.Concrete.Heap.TreeHolds.mono,
  `CertiLean.Simulation.Concrete.Heap.TreeHolds.field,
  `CertiLean.Simulation.Concrete.Heap.TreeHolds.insert_replace,
  -- Calls on projected fields of claimed parameters (Body/FieldShapedCalls.lean)
  `CertiLean.Simulation.Concrete.Heap.FieldInvariant.exec_shapedCalls,
  `CertiLean.Simulation.Concrete.Heap.codeClaimShapeOk_of_codeShapeOk,
  -- The members of a module refine from the bodies of the module, also when they declare join
  -- points (EndToEnd/Closing/Module.lean, EndToEnd/Closing/JoinedModule.lean)
  `CertiLean.EndToEnd.Closing.moduleCallRefinesAt_of_bodiesRefine,
  `CertiLean.EndToEnd.Closing.moduleCallRefinesAt_of_joinedCallees,
  -- A member of the line route is a member of a module whose callees may declare join points
  `CertiLean.EndToEnd.Closing.moduleCallRefinesAt_of_joinedMembers,
  -- The counted step of `setTag x c`, `lean_ctor_set_tag(x, c)`
  -- (Simulation/Concrete/Heap/SetTag.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedSetTagRecursive,
  -- The counted step of `oset x[i] := y`, `lean_ctor_set(x, i, y)`
  -- (Simulation/Concrete/Heap/ObjectSet.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedObjectSetRecursive,
  -- The counted step of `oset x[i] := ◾`, `lean_ctor_set(x, i, lean_box(0))`
  -- (Simulation/Concrete/Heap/ObjectSet.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedErasedObjectSetRecursive,
  -- The deletion fact `DeleteLive t` at the entry of a `resetjp t f` that `resetSwitchOf?` reads
  -- (Simulation/Concrete/Heap/DeleteReset.lean)
  `CertiLean.Exec.resetSwitch_deleteLive,
  -- A counted `del` keeps `RelOutside` against the ghost logical `del`
  -- (Simulation/Concrete/Heap/DeleteReset.lean)
  `CertiLean.Source.Ownership.Invariant.RelOutside.deleteObject,
  `CertiLean.Exec.delete_relOutside,
  -- The counted `jp` step (Simulation/Concrete/Heap/CountedJoin.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedLocatedRecursiveWith.joinPoint,
  -- The counted `jmp` step (Simulation/Concrete/Heap/CountedJoin.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedLocatedRecursiveWith.anchor,
  `CertiLean.CompCert.V318.Concrete.Runtime.JumpStructuralEnvironment.countedJumpRecursive,
  -- the counted jump into `del token; rest` (Simulation/Concrete/Heap/ResetBlock.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.JumpStructuralEnvironment.countedDeleteJumpRecursive,
  -- the fast arm of the reset switch at the reuse cell (Simulation/Concrete/Heap/ResetBlock.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetCellFact.ofCoveredFact,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetCellFact.write,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetCellFact.decrementReady,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetCellFact.referenceDecrement,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetCellFact.deleteObject,
  -- both arms of the reset switch and their jumps into `del token; rest`
  -- (Simulation/Concrete/Heap/ResetBlock.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedReleasedFieldsAtCells,
  `CertiLean.CompCert.V318.Concrete.Runtime.JumpStructuralEnvironment.countedResetArmJumpRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.JumpStructuralEnvironment.countedResetFastArmRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.JumpStructuralEnvironment.countedResetSlowJumpRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.JumpStructuralEnvironment.countedResetSlowArmRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedResetSlowArmWith,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedResetSlowArmCellsWith,
  -- `ReleaseReady` without the names held by reuse cells (Runtime/RefCount/ReleaseReady.lean)
  `CertiLean.Runtime.State.heapRefsExcept_nil,
  `CertiLean.Runtime.State.heapRefsExcept_le,
  `CertiLean.Runtime.ReleaseReadyExcept.nil_iff,
  `CertiLean.Runtime.ReleaseReady.except,
  -- `DeleteLive` at a join body from the jump arguments (Simulation/Concrete/Heap/DeleteReset.lean)
  `CertiLean.EvalArgs.exists_mem_zip,
  `CertiLean.Runtime.DeleteLive.of_bindParams,
  -- `DeleteLive` kept by every concrete decrement (Simulation/Concrete/Heap/DeleteReset.lean)
  `CertiLean.Runtime.DeleteLive.of_heap,
  `CertiLean.Runtime.DeleteLive.eraseObject,
  `CertiLean.Runtime.DeleteLive.replaceReferences,
  `CertiLean.Runtime.DeleteLive.replaceObjectField,
  `CertiLean.Runtime.DeleteLive.synchronousRelease,
  `CertiLean.Runtime.DeleteLive.constructorReleaseFields,
  `CertiLean.Runtime.DeleteLive.referenceDecrement,
  `CertiLean.Runtime.DeleteLive.decrementNonfinal,
  -- `DeleteLive` where `isShared` answered `0` (Simulation/Concrete/Heap/DeleteReset.lean)
  `CertiLean.Runtime.DeleteLive.of_isShared,
  -- `isShared`, then an optimized `if` on its answer, in the counted simulation
  -- (Simulation/Concrete/Heap/DeleteReset.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedIsSharedIfRecursive,
  -- no code is both arms of the reset switch, and only the tag 0 selects its fast arm
  -- (Simulation/Concrete/Heap/DeleteReset.lean)
  `CertiLean.Source.Ownership.releasedFields_maskedFields_disjoint,
  `CertiLean.Source.Ownership.resetSwitchOf?_fast_selection,
  `CertiLean.Source.Ownership.resetSwitchOf?_shape,
  -- induction along the two arms of the reset switch (Simulation/Concrete/Heap/DeleteReset.lean)
  `CertiLean.Source.Ownership.releasedFields_induction,
  `CertiLean.Source.Ownership.maskedFields_induction,
  -- one field that the fast arm of the reset switch releases, in the counted simulation
  -- (Simulation/Concrete/Heap/DeleteReset.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedReleasedPairRecursive,
  -- every fast arm and every slow arm of the reset switch, in the counted simulation at any root
  -- (Simulation/Concrete/Heap/DeleteReset.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedReleasedFieldsRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedMaskedFieldsRecursive,
  -- the two arms of the reset switch and the whole switch, in the counted simulation at any root
  -- (Simulation/Concrete/Heap/DeleteReset.lean)
  `CertiLean.Source.Ownership.resetSwitchOf?_arms,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedResetSwitchRecursive,
  -- the optimized `if` on a byte with the selecting byte at the arm
  -- (Simulation/Concrete/Cases/If.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.scalarIfJoinsSimulationSelected,
  -- a `Nat` literal on the owned-locals fact (Simulation/Concrete/Heap/CoveredLiteral.lean)
  `CertiLean.Runtime.OwnedLocalsCovered.natLiteral,
  -- Counted bodies that call the Array externs: the tie keeps the increment of a live object
  -- and the bodies refine (Tactic/Certify/ArrayCounted.lean)
  `CertiLean.Tactic.Certify.ArrayCall.ArrayCountedTie.keepsIncrementZero,
  `CertiLean.Tactic.Certify.ArrayCall.ArrayCountedTie.bodiesRefineAt,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.countedArrayCallRefines,
  -- Runs on owned locals keep their caller's frame, so do the body runs of a strict run check
  -- (Simulation/Concrete/Heap/RunKeeps.lean, Simulation/Concrete/Body/RunTarget.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.LocalsRunReady.keeps,
  `CertiLean.CompCert.V318.Concrete.Runtime.RunCallTarget.bodyRuns_keeps,
  -- The run call target of a function of the module in its closed model
  -- (Simulation/Concrete/Body/RunClosed.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.RunCallTarget.ofClosed,
  -- `lean_del_core` on a big number: unique, never a constructor release, and simulated by the
  -- machine code of the deletion loop (Simulation/Concrete/Layers/RefCountFunctional.lean,
  -- Simulation/Concrete/Layers/RefCountLinked.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.MpzRelease.functional,
  `CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.ConstructorRelease.not_mpz,
  `CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.LinkedMpzRelease.simulate,
  -- the header of a big number and the final release of a big number of count 1
  -- (Simulation/Concrete/Data/Release.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.MpzHeader.mpzRelease,
  `CertiLean.CompCert.V318.Concrete.Runtime.MpzHeader.iff_of_agreesAt,
  `CertiLean.CompCert.V318.Concrete.Runtime.MpzHeader.iff_of_storeCount,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.exists_finalReleaseStep_of_mpz,
  -- the headed ghost (Simulation/Concrete/Data/ReleaseMpz.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.MpzGhost.Framed.headed,
  `CertiLean.CompCert.V318.Concrete.Runtime.MpzGhost.Ties.mpzHeader,
  -- A scalar store keeps the facts of the covered route and the room of the counts
  -- (Simulation/Concrete/Heap/CoveredStore.lean)
  `CertiLean.Runtime.OwnedLocalsCovered.scalarSet,
  `CertiLean.Source.Ownership.Invariant.ChildrenPresent.scalarSet,
  `CertiLean.Runtime.State.CascadeHeap.scalarSet,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsFit.scalarSet,
  -- and the heap below its frontier (Simulation/Concrete/Heap/CoveredKeeping.lean)
  `CertiLean.Runtime.ScalarSet.keepsBelow,
  -- and the covered fact (Simulation/Concrete/Heap/CoveredRun.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredFact.scalarSet,
  -- A machine-word store keeps the same facts, the heap below its frontier and the covered fact
  -- (Simulation/Concrete/Heap/CoveredStore.lean, CoveredKeeping.lean, CoveredRun.lean)
  `CertiLean.Runtime.OwnedLocalsCovered.usizeSet,
  `CertiLean.Source.Ownership.Invariant.ChildrenPresent.usizeSet,
  `CertiLean.Runtime.State.CascadeHeap.usizeSet,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsFit.usizeSet,
  `CertiLean.Runtime.USizeSet.keepsBelow,
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredFact.usizeSet,
  -- The knot of a module with `Array` calls, shared by the plain and the counted array route,
  -- and the claims of the certified bodies of a module with `Array` calls
  -- (Tactic/Certify/ArrayClosing.lean, Tactic/Certify/ArrayCounted.lean,
  -- Tactic/Certify/ArrayModule.lean)
  `CertiLean.EndToEnd.arrayModuleKnotRunAt,
  `CertiLean.EndToEnd.arrayModuleKnotRunOn,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.functions_unmapped,
  `CertiLean.EndToEnd.arrayModuleCallRunAt,
  `CertiLean.EndToEnd.arrayModuleCallRefines,
  `CertiLean.EndToEnd.countedArrayModuleCallRunAt,
  `CertiLean.EndToEnd.countedArrayModuleCallRefines,
  `CertiLean.EndToEnd.Closing.arrayMembersCallRefines,
  -- The borrowed read of an array element at a `USize` index: its contract is met, its source
  -- step exists in every valid state, and its call runs under the array tie, as does every call
  -- that reads one slot of an array
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.arrayUgetBorrowed_model,
  `CertiLean.Source.Model.ArrayOp.element_exists,
  `CertiLean.Source.Model.ArrayOp.ugetBorrowed_exists,
  `CertiLean.Tactic.Certify.ArrayCall.arraySlotExternal_callRunAt,
  `CertiLean.Tactic.Certify.ArrayCall.ugetBorrowedExternal_callRunAt,
  -- The borrowed read of an array element with a default value (`lean_array_get_borrowed`), in
  -- bounds: its contract is met, its source step exists in every valid state, and its call runs
  -- under the array tie after the default value
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.arrayGetBangBorrowed_model,
  `CertiLean.Source.Model.ArrayOp.getBangBorrowed_exists,
  `CertiLean.Tactic.Certify.ArrayCall.getBangBorrowedExternal_callRunAt,
  -- The tie of the byte array objects (Tactic/Certify/ByteArrayCall.lean): its laws, the calls of
  -- `lean_byte_array_size` and `lean_byte_array_fget` on a tied byte array, the tie at static
  -- objects and after an increment, and the ground byte array statics
  `CertiLean.Tactic.Certify.ByteArrayCall.PayloadTie.replaceObject,
  `CertiLean.Tactic.Certify.ByteArrayCall.PayloadTie.allocate,
  `CertiLean.Tactic.Certify.ByteArrayCall.byteArrayTie_keeps,
  `CertiLean.Tactic.Certify.ByteArrayCall.byteArraySizeExternal_callRunAt,
  `CertiLean.Tactic.Certify.ByteArrayCall.byteArrayFgetExternal_callRunAt,
  `CertiLean.Tactic.Certify.ByteArrayCall.PayloadTie.initialSourceOf,
  `CertiLean.Tactic.Certify.ByteArrayCall.byteArrayTie_increment,
  `CertiLean.CompCert.V318.Concrete.Global.GroundRepresents.byteArrayRep_holds,
  -- the laws of the drops of the byte array tie: the erasure, a release, a replacement by a
  -- constructor object, target-only activity, a count change, an increment, a decrement, an
  -- increment written in a later memory
  `CertiLean.Tactic.Certify.ByteArrayCall.PayloadTie.eraseObject,
  `CertiLean.Tactic.Certify.ByteArrayCall.PayloadTie.keepsRelease,
  `CertiLean.Tactic.Certify.ByteArrayCall.PayloadTie.keepsReplaceStore,
  `CertiLean.Tactic.Certify.ByteArrayCall.PayloadTie.keepsPreserveTarget,
  `CertiLean.Tactic.Certify.ByteArrayCall.byteArrayTie_withReferences,
  `CertiLean.Tactic.Certify.ByteArrayCall.byteArrayTie_keepsIncrementZero,
  `CertiLean.Tactic.Certify.ByteArrayCall.byteArrayTie_keepsDecrement,
  `CertiLean.Tactic.Certify.ByteArrayCall.byteArrayTie_keepsRetained,
  -- the byte array tie at statics none of which is a byte array, as the ground strings
  `CertiLean.Tactic.Certify.ByteArrayCall.byteArrayTie_initialSourceOf,
  `CertiLean.Tactic.Certify.ByteArrayCall.byteArrayTie_initialSource,
  `CertiLean.Source.Model.ArrayOp.uset_exists,
  `CertiLean.Tactic.Certify.ArrayCall.arrayStoreExternal_callRunAt,
  `CertiLean.Tactic.Certify.ArrayCall.usetExternal_callRunAt,
  -- The contract of the owned reads of an array element (`lean_array_fget`, `lean_array_uget`)
  -- is met (Runtime/Contract/ArrayGet.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.arrayGetOwned_model,
  -- A closure body that begins with a `cases` on an object parameter: the parameters a
  -- binding keeps, the tag step and its arms, and their call
  -- (Simulation/Concrete/Closure/OwnedBody.lean, Simulation/Concrete/Closure/ObjTag.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.keptArguments_of_bindParams,
  `CertiLean.CompCert.V318.Concrete.Runtime.keptArguments_false,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.ClosureCountedRecursive.strengthen,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureCasesReady.closureCountedRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureCasesReady.closureCountedCallRunTo,
  -- the closed calls of the generated functions whose bodies are such
  -- (Simulation/Concrete/Closure/OwnedCalls.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureOwnedCallsRefine.of_closedCall,
  -- and the call of such a function from owned locals
  -- (Simulation/Concrete/Closure/OwnedBody.lean, Simulation/Concrete/Closure/OwnedCalls.lean)
  `CertiLean.Runtime.OwnedLocalsReady.argumentsReady,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureOwnedCallsRefine.ownedCallRun,
  -- and the kept arguments of distinct owned locals
  -- (Simulation/Concrete/Closure/OwnedCalls.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.keptArguments_evalArgs,
  `CertiLean.CompCert.V318.Concrete.Runtime.keptArguments_count_le,
  -- and the call of such a function whose body partially applies functions, from owned locals
  -- (Simulation/Concrete/Closure/OwnedPapCall.lean,
  -- Simulation/Concrete/Closure/OwnedCallCheck.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureOwnedCallsRefine.ownedPapCallRun,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureOwnedBodyReady.papCallNode,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureOwnedBodyReady.ofCheckCallWith,
  -- the claim of a body whose calls pass owned locals to callees that release them
  -- (EndToEnd/Closing/ClosureOwnedCalls.lean)
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.headerEntryClosureOwnedCallsRefines,
  -- the checked decrement of the counted route split at run time, with a further entry premise
  -- (Simulation/Concrete/Heap/CountedRelease.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedCheckedDecFreeableRecursiveWith,
  -- the zero-count `lean_dec_ref` and `lean_dec` calls on a persistent object
  -- (Simulation/Concrete/Data/GetRc.lean, Data/Decrement.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.DecRef.exists_decRefZeroExecution,
  `CertiLean.CompCert.V318.Concrete.Runtime.DecRef.exists_decHeapZeroExecution,
  -- the reads of `lean_del_core` on a closure block and its release rule
  -- (Simulation/Concrete/Closure/Release.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureBlockRelation.fixedArgumentLoad,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureBlockRelation.closureRelease,
  `CertiLean.CompCert.V318.Concrete.Runtime.FundefCallRunWith,
  `CertiLean.CompCert.V318.Concrete.Runtime.ReadyCallRun.fundefCallRunWith,
  `CertiLean.CompCert.V318.Concrete.Runtime.argumentsClaimed_sound,
  `CertiLean.CompCert.V318.Concrete.Runtime.memberRuns,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyModule.checkMemberTail_sound,
  `CertiLean.EndToEnd.Closing.Input.scalarMemberTailCallRefines_of_memberClaims,
  `CertiLean.CompCert.V318.Concrete.Runtime.MemberCallRefines.weaken,
  -- The shape check of a module whose heap-keeping members need none, and the closed calls of
  -- such a module (Simulation/Concrete/Heap/ShapeKeeping.lean), and the heap-keeping primitive
  -- calls of the names of the callees of a module of inputs
  `CertiLean.Simulation.Concrete.Heap.checkModuleKeeping_sound,
  `CertiLean.Simulation.Concrete.Heap.closedCall_callsShaped_keeping,
  `CertiLean.EndToEnd.Closing.Input.readNames_primKeeps,
  -- The scalar heap relation after a local write, a release and the allocation of a constructor
  -- without a scalar area, its form with the laws of `TieKeeps`, and the framed simulation of a
  -- body with scalar field reads with that form at its returns, and the call of such a body
  -- (Simulation/Concrete/Body/ScalarHeapPost.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarHeapSince.keeps,
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarHeapReady.since,
  `CertiLean.CompCert.V318.Concrete.Runtime.FreshScalarFree.refl,
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarHeapSince.callsRefineAt_externLinks,
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarShapedWitness.contractLine_return,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyModule.sinceCallRun,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyModule.heapReadyCallRun,
  -- A source run whose let values allocate no object with a scalar area, under primitives that
  -- allocate none either, allocates none; the modeled externs and the closed calls of a module
  -- whose bodies allocate none allocate none (Simulation/Concrete/Body/ScalarFreeRun.lean)
  `CertiLean.Exec.scalarFreeKept,
  `CertiLean.Source.Model.prims_keepsScalarFree,
  `CertiLean.Source.Model.keepsScalarFree,
  `CertiLean.Runtime.Primitives.KeepsScalarFree.closed,
  -- The Boolean check of the let values of every body of a module is sound
  `CertiLean.CompCert.V318.Concrete.Runtime.scalarFreeModule_sound,
  -- Closed calls of a module keep the field invariant at the empty contexts
  `CertiLean.CompCert.V318.Concrete.Runtime.fieldInvariant_closeCallsAt_empty,
  -- Shaped closed calls that keep the claims on field paths keep the field invariant
  `CertiLean.CompCert.V318.Concrete.Runtime.fieldInvariant_kept_of_callsShaped,
  -- The claim of a member to the scalar heap relation, and the check of a `let` of a call of a
  -- member followed by a certified body
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyModule.memberCallRefines,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyModule.checkMemberLet_sound,
  -- Closed calls of bodies with no store whose `let`s only read the heap keep the heap
  `CertiLean.Source.closedCall_heap_eq,
  -- A primitive step of a name with a header row keeps the state
  `CertiLean.Source.Model.Prim.state_eq_of_mem_rowNames,
  -- The closing theorem of a body with calls of members, the member claim of a body with scalar
  -- field reads, and the calls of members of a module of inputs
  -- (EndToEnd/Closing/ScalarShaped.lean, EndToEnd/Closing/ScalarMember.lean)
  `CertiLean.EndToEnd.Closing.Input.scalarShapedCallRefines_of_memberCalls,
  `CertiLean.Runtime.Primitives.KeepsScalarFree.withPartialApply,
  `CertiLean.Source.Model.closeCalls_keepsScalarFree,
  `CertiLean.EndToEnd.Closing.Input.scalarMemberCallRefines,
  `CertiLean.EndToEnd.Closing.Input.memberCallsOf,
  -- Closed calls over a call table of `lean.h` functions at any run relation, and the closing
  -- theorem of a body with calls of members and of `lean.h` functions
  `CertiLean.CompCert.V318.Concrete.Runtime.Header.closedCallsRefineWith_externLinks,
  `CertiLean.EndToEnd.Closing.Input.scalarShapedCallRefines_of_memberCalls_linked,
  -- The owned reads under the counts: the source steps of `Array.getInternal` and
  -- `Array.uget` run in every valid state of their domain.
  `CertiLean.Source.Model.ArrayOp.getInternal_exists,
  `CertiLean.Source.Model.ArrayOp.uget_exists,
  -- A program without the C function of an owned read takes the array route without counts
  `CertiLean.Tactic.Certify.ArrayCall.not_ownedDefined,
  -- The closure heap relation survives an erasure alone and the free of a block of no live
  -- object (Simulation/Concrete/Closure/Counts.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedClosureHeapRelation.keepsErase,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedClosureHeapRelation.keepsFree,
  -- A release of a local whose object another reference keeps alive, its instance at a closure
  -- object of count 2, and the facts of the object `cases` route that survive it
  -- (Simulation/Concrete/Closure/Shared.lean)
  `CertiLean.Runtime.SharedValues.decrement,
  `CertiLean.Runtime.State.sharedClosure_sharedValues,
  `CertiLean.CompCert.V318.Concrete.Runtime.DecrementReady.of_sharedValues,
  `CertiLean.CompCert.V318.Concrete.Runtime.ObjectTagDiscriminant.of_constructors,
  -- the checked decrement of a big number on the counted route under the tie of a headed ghost
  -- (Simulation/Concrete/Heap/CountedRelease.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedCheckedDecMpzRecursiveWith,
  -- the payloads that a source release and a source decrement leave (Runtime/Contract/Increment.lean)
  `CertiLean.Runtime.SynchronousRelease.payloads,
  `CertiLean.Runtime.ReferenceDecrement.payloads,
  -- the big numbers that a scalar and a machine-word field write keep (Runtime/Contract/Increment.lean)
  `CertiLean.Runtime.ScalarSet.mpzKept,
  `CertiLean.Runtime.USizeSet.mpzKept,
  -- the big numbers that a payload-keeping step keeps, at an address (Runtime/Contract/Increment.lean)
  `CertiLean.Runtime.MpzKept.of_payloads,
  `CertiLean.Runtime.MpzKept.bigAt,
  -- the payloads that a source increment keeps (Runtime/Contract/Increment.lean)
  `CertiLean.Runtime.Increment.payloads,
  -- the big numbers that no step and two steps keep (Runtime/Contract/Increment.lean)
  `CertiLean.Runtime.MpzKept.refl,
  `CertiLean.Runtime.MpzKept.trans,
  -- the big numbers that a local write keeps (Runtime/Contract/Increment.lean)
  `CertiLean.Runtime.State.write_mpzKept,
  -- the heap objects that an allocation keeps below `next` (Runtime/Contract/Increment.lean)
  `CertiLean.Runtime.State.allocate_lookup_of_below,
  -- the big numbers at the decremented locals that a local write and an allocation keep
  -- (Runtime/Contract/Drops.lean)
  `CertiLean.Runtime.State.DropsBig.write,
  `CertiLean.Runtime.State.DropsBig.allocate,
  -- the big numbers at the decremented locals that every reference decrement keeps
  -- (Runtime/Contract/Drops.lean)
  `CertiLean.Runtime.State.DropsBig.decrement,
  -- the big numbers below the frontier that no step, two steps, a step that keeps the big numbers
  -- and the frontier, and an allocation keep (Runtime/Contract/Drops.lean)
  `CertiLean.Runtime.MpzKeptBelow.refl,
  `CertiLean.Runtime.MpzKeptBelow.trans,
  `CertiLean.Runtime.MpzKept.below,
  `CertiLean.Runtime.State.allocate_mpzKeptBelow,
  -- the big numbers and the frontier that an erasure, a constructor field release and every
  -- reference decrement keep (Runtime/Contract/Drops.lean)
  `CertiLean.Runtime.State.eraseObject_mpzKept,
  `CertiLean.Runtime.ConstructorReleaseField.mpzKept,
  `CertiLean.Runtime.ConstructorReleaseFields.mpzKept,
  `CertiLean.Runtime.ReferenceDecrement.mpzKept,
  `CertiLean.Runtime.ReferenceDecrement.preserves_next,
  -- the big numbers at the decremented locals that a step keeping the locals and the big numbers
  -- below the frontier keeps (Runtime/Contract/Drops.lean)
  `CertiLean.Runtime.State.DropsBig.of_kept,
  -- the steps, runs and closed calls that keep the heap below its frontier and the big numbers
  -- below it (Runtime/Contract/Drops.lean)
  `CertiLean.Runtime.State.keepsBigBelow_refl,
  `CertiLean.Runtime.State.allocate_keepsBigBelow,
  `CertiLean.Runtime.State.replaceObject_keepsBigBelow,
  `CertiLean.Runtime.Increment.keepsBigBelow,
  `CertiLean.Runtime.ReferenceDecrement.keepsBigBelow,
  `CertiLean.Runtime.LiteralEvaluation.keepsBigBelow,
  `CertiLean.Exec.keepsBig,
  `CertiLean.Runtime.Primitives.KeepsBig.closedCall,
  `CertiLean.Source.Model.Prim.keepsBigBelow,
  `CertiLean.Source.Model.prims_keepsBig,
  -- the `let` evaluations, the `Array` calls and the primitives with them that keep the big
  -- numbers and the locals, and the `let` steps that keep the big numbers at the decremented
  -- locals (Runtime/Contract/Drops.lean)
  `CertiLean.Runtime.State.KeepsBigBelow.dropsBig,
  `CertiLean.EvalLet.keepsBigBelow,
  `CertiLean.Source.Model.ArrayOp.Step.keepsBigBelow,
  `CertiLean.Runtime.Primitives.KeepsBig.withArrayCalls,
  `CertiLean.Runtime.State.DropsBig.letPreserves,
  `CertiLean.Runtime.BigLet.of_fresh,
  `CertiLean.Runtime.State.DropsBig.letPreserves_bigLet,
  `CertiLean.Runtime.State.BigAt.kept,
  `CertiLean.Runtime.State.allocate_bigAt,
  `CertiLean.Runtime.LiteralEvaluation.bigAt,
  `CertiLean.Source.Model.Prim.bigAt,
  `CertiLean.Runtime.BigLet.of_bigLetValue,
  `CertiLean.Runtime.BigLet.of_bigCalls,
  `CertiLean.Source.Model.ArrayOp.Step.not_heap,
  `CertiLean.Runtime.BigLet.of_bigLetValueArray,
  `CertiLean.Runtime.immediateLetValue_sound,
  `CertiLean.Runtime.BigLet.of_immediateBigLets,
  `CertiLean.CompCert.V318.Concrete.Runtime.countedBigLets_sound,
  -- the big naturals and integers on the heap of a state below its frontier
  -- (Runtime/Contract/Drops.lean)
  `CertiLean.Source.Model.NatRep.bigAt,
  `CertiLean.Source.Model.IntRep.bigAt,
  -- the field, tag, `size_t` and scalar stores that keep the heap below its frontier, the big
  -- numbers and the locals (Runtime/Contract/Drops.lean)
  `CertiLean.Runtime.ObjectSet.keepsBigBelow,
  `CertiLean.Runtime.SetTag.keepsBigBelow,
  `CertiLean.Runtime.USizeSet.keepsBigBelow,
  `CertiLean.Runtime.ScalarSet.keepsBigBelow,
  -- the entry of a callee has the big numbers at its parameters (Runtime/Contract/Drops.lean)
  `CertiLean.Runtime.State.DropsBig.of_enter_bindParams,
  -- the steps that keep the heap fields of the constructor objects below the frontier, the
  -- locals that read objects whose heap fields are big numbers, and the projections of their
  -- fields (Runtime/Contract/BigFields.lean)
  `CertiLean.Runtime.FieldsKeptBelow.trans,
  `CertiLean.Runtime.State.allocate_fieldsKeptBelow,
  `CertiLean.Runtime.ReferenceDecrement.fieldsKeptBelow,
  `CertiLean.Runtime.Increment.fieldsKeptBelow,
  `CertiLean.Runtime.SetTag.fieldsKeptBelow,
  `CertiLean.Runtime.USizeSet.fieldsKeptBelow,
  `CertiLean.Runtime.ScalarSet.fieldsKeptBelow,
  `CertiLean.Runtime.State.FieldsBig.of_kept,
  `CertiLean.Runtime.State.FieldsBig.write,
  `CertiLean.Runtime.BigFieldLet.of_bigLet,
  `CertiLean.Runtime.BigFieldLet.of_objectProjection,
  -- the runs and closed calls of bodies with no `del` and no `oset` that keep the big numbers and
  -- the heap fields below the frontier (Runtime/Contract/BigFieldsRun.lean)
  `CertiLean.Source.Model.Prim.fieldsKeptBelow,
  `CertiLean.Source.Model.prims_keepsBigFields,
  `CertiLean.Runtime.Primitives.KeepsBigFields.withPartialApply,
  `CertiLean.EvalLet.fieldsKeptBelow,
  `CertiLean.Exec.keepsBigFields,
  `CertiLean.Runtime.Primitives.KeepsBigFields.closedCall,
  -- the members of a module from the calls of a precondition, and of a module with checked drops
  -- that projects the fields of its parameters, at lists of locals and depths per declaration
  -- (Runtime/Contract/FieldsModule.lean)
  `CertiLean.EndToEnd.DeepSetsModuleCallRefines,
  `CertiLean.EndToEnd.HeaderDeepSetsModuleCallRefines,
  `CertiLean.EndToEnd.Closing.Input.deepSetsModuleCallRefinesOver,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.deepSetsModuleCallRefinesOver_linked,
  -- the members of a module with checked drops, projected parameter fields and the Nat arithmetic
  -- (Tactic/Header/NatArithFieldsModule.lean)
  `CertiLean.EndToEnd.DeepSetsNatArithModuleCallRefines,
  `CertiLean.EndToEnd.HeaderDeepSetsNatArithModuleCallRefines,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.deepSetsNatArithModuleCallRefinesOver_linked,
  -- the call and the bodies of a module with checked drops that project nested constructor
  -- objects, at a list of locals with a depth each, and the lets and arguments at depths 0 and 1
  -- (Runtime/Contract/DeepFields.lean, Runtime/Contract/DeepFieldsRun.lean), and the bodies of a
  -- module that passes one Bool check at a list of locals and depths per declaration
  -- (Runtime/Contract/DeepSets.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.MpzGhost.Framed.deepFieldsCallRun,
  `CertiLean.CompCert.V318.Concrete.Runtime.MpzGhost.Framed.deepSetsBodiesRefineOn,
  `CertiLean.CompCert.V318.Concrete.Runtime.MpzGhost.Framed.deepSetsModuleBodiesRefineOn,
  `CertiLean.Runtime.DeepFieldLet.of_objectProjection,
  `CertiLean.Runtime.DeepFieldLet.of_bigFieldLet,
  `CertiLean.Runtime.State.DeepParams.of_bigParams,
  -- the body simulation of the contract route with count steps on the states of an invariant
  -- that every `let`, increment and scalar store of the body keeps (Runtime/Contract/Counted.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.CalleeBodyReadyWith.countedFramedLocatedRecursiveOn,
  -- Run bodies that begin with object `cases` (Simulation/Concrete/Heap/RunObjTag.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.RunCasesReady.countedReturnRecursiveWith,
  -- The claim of a function whose body begins with a call of a tagged run call target, beside
  -- statics and once cells (Simulation/Concrete/Body/TaggedRunTarget.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyProfile.checkRunTaggedCall_taggedStaticsCountedRefines,
  -- The claim of a function of a module whose body begins with a call of a member whose body
  -- begins with object `cases` (EndToEnd/Closing/TaggedRunClosed.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyProfile.checkRunTaggedCall_closedCases,
  -- A body that passes the check of run bodies after a tree of object cases on one local, at
  -- any fact under which that local holds a constructor value
  -- (Simulation/Concrete/Body/TaggedRunCases.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyProfile.checkRunCases_soundAt,
  -- The refinement of a body that passes the check of run bodies after a tree of object cases,
  -- from tagged arguments, at the header program of an input (EndToEnd/Closing/RunCases.lean)
  `CertiLean.EndToEnd.Closing.Input.checkRunCases_taggedArgumentsCountedRefines,
  -- The members of a module with `Array` calls, count steps or owned reads refine under the
  -- calls of the module and the counts (Tactic/Certify/ArrayModule.lean)
  `CertiLean.EndToEnd.Closing.moduleFunctions_unmapped,
  `CertiLean.EndToEnd.Closing.countedArrayMembersCallRefines,
  -- The counted call of a generated function whose body applies closures, from the callers that
  -- hold the closure blocks to the counts after the return
  -- (Simulation/Concrete/Closure/ApplicationLet.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedClightCallRunAboveTo.of_closureCountedRecursive,
  -- The counted reset join point: the `isShared` switch, both arms and their jumps, from the reuse
  -- body (Simulation/Concrete/Heap/RunReset.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedResetJoinRecursive,
  -- The counted reuse switch: the `if` on the flag, the stores into the reused cell and the
  -- allocation with its scalar stores (Simulation/Concrete/Heap/RunReuse.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedReuseSwitchRecursive,
  -- The closed calls of a module whose bodies drop big-number locals with checked decrements
  -- refine from the calls on big-number arguments (Runtime/Contract/CountedDrops.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.MpzGhost.Framed.countedDropsCallsRefineOn,
  -- The bodies of such a module refine at every framed ghost, and its checked lines are free of
  -- `del` (Runtime/Contract/BigResults.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.MpzGhost.Framed.countedDropsBigBodiesRefineOn,
  `CertiLean.CompCert.V318.Concrete.Runtime.ContractLine.checkCountedWith_delFree,
  `CertiLean.CompCert.V318.Concrete.Runtime.ContractLine.checkCountedWithAlternativeList_delFree,
  `CertiLean.CompCert.V318.Concrete.Runtime.ContractLine.checkCountedWith_free,
  `CertiLean.CompCert.V318.Concrete.Runtime.ContractLine.checkCountedWithAlternativeList_free,
  -- The ghost with `malloc` objects at the blocks outside the entry world: framed, tied, and its
  -- headed ghost satisfiable with fresh objects that have the big-number header
  -- (Runtime/Contract/MallocGhost.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.MpzGhost.ofMalloc_malloc,
  `CertiLean.CompCert.V318.Concrete.Runtime.MpzGhost.ofMalloc_framed,
  `CertiLean.CompCert.V318.Concrete.Runtime.MpzGhost.ofMalloc_preserved,
  `CertiLean.CompCert.V318.Concrete.Runtime.MpzGhost.withMalloc_ties,
  `CertiLean.CompCert.V318.Concrete.Runtime.MpzGhost.withMalloc_framed,
  `CertiLean.CompCert.V318.Concrete.Runtime.MpzGhost.tagRead_of_load,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.mallocHeaded_allocates,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.mallocHeaded_satisfiable,
  `CertiLean.CompCert.V318.Concrete.Runtime.MpzGhost.withWord_route,
  `CertiLean.CompCert.V318.Concrete.Runtime.MpzGhost.mallocHeaded_route,
  -- The primitive calls of a module with count steps and the Nat arithmetic refine at every ghost
  -- of the route (Tactic/Header/NatArithCountedModule.lean)
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.countedNatArithPrimitivesRefineAt,
  -- The members of a module with checked drops and the Nat arithmetic refine from big-number
  -- arguments (Tactic/Header/NatArithDropsModule.lean)
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.countedDropsNatArithModuleCallRefinesOver_linked,
  -- The drops claim of a module with the Nat arithmetic at the closed runtime, at the names whose
  -- bodies return big numbers, with `Int.ofNat` or not (Tactic/Header/NatArithDropsModule.lean)
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.countedDropsNatArithModuleCallRefines_linked,
  -- The drops claim of a self tail recursive body with the Nat arithmetic, its declaration left
  -- out of the function map (Tactic/Header/NatArithDropsTail.lean)
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.countedDropsNatArithTailCallRefines_linked,
  -- The deep-sets claim of a self tail recursive body with the Nat arithmetic, its declaration
  -- left out of the function map (Tactic/Header/NatArithFieldsTail.lean)
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.deepSetsNatArithTailCallRefines_linked,
  -- The counted claim of a module of bodies with self tail calls and checked drops, each a C call
  -- from the non-void entries (Runtime/Contract/CountedDropsMembers.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.SelfTailCallee.countedMembersCallRefinesAt,
  -- The counted claim of a module whose bodies have self tail calls, at the arguments that are big
  -- numbers at the dropped and passed locals (Runtime/Contract/CountedDropsModuleTails.lean)
  `CertiLean.EndToEnd.Closing.Input.countedDropsModuleTailsCallRefinesOver,
  -- The drops claim of a module whose bodies have self tail calls, with the Nat arithmetic
  -- (Tactic/Header/NatArithDropsTail.lean)
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.countedDropsNatArithModuleTailsCallRefines_linked,
  -- The counted claim of a module of bodies with self tail calls and checked drops at projected
  -- fields (Runtime/Contract/DeepSetsTail.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.SelfTailCallee.deepSetsMembersCallRefinesAt,
  -- The members of a module with self tail calls and checked drops, from the arguments at its deep
  -- sets (Runtime/Contract/CountedDropsModuleTails.lean)
  `CertiLean.EndToEnd.Closing.Input.deepSetsModuleTailsCallRefinesOver,
  -- The deep-sets claim of a module whose bodies have self tail calls, with the Nat arithmetic
  -- (Tactic/Header/NatArithFieldsTail.lean)
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.deepSetsNatArithModuleTailsCallRefinesOver_linked,
  -- The arguments of the calls of a body with checked drops at the marked positions are big
  -- numbers (Runtime/Contract/MarkedDrops.lean)
  `CertiLean.Runtime.State.DropsBig.evalArgsAt,
  `CertiLean.Runtime.State.bigAtPositions_none_iff,
  `CertiLean.CompCert.V318.Concrete.Runtime.mem_countedCallIdsAt,
  -- The precondition of the calls of a module at a marking and the call arguments of the bodies
  -- (Runtime/Contract/CountedDrops.lean, Runtime/Contract/MarkedDrops.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.countedBigArguments_dropsPre,
  `CertiLean.CompCert.V318.Concrete.Runtime.countedBigArgumentsAt_of_bigAtPositions,
  `CertiLean.CompCert.V318.Concrete.Runtime.countedBigArgumentsAt_dropsPre,
  -- The members of a module with checked drops at marked call positions: the kernel's test of a
  -- marking, its soundness, the marking of every call of the module, and the module route
  -- (Runtime/Contract/MarkedModule.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.countedBigLetsModuleAt_sound,
  `CertiLean.CompCert.V318.Concrete.Runtime.closedMarks_sound,
  `CertiLean.CompCert.V318.Concrete.Runtime.fullMarks_results,
  `CertiLean.CompCert.V318.Concrete.Runtime.countedMarkedModule_sound,
  `CertiLean.CompCert.V318.Concrete.Runtime.countedCallIdsAt_memberMarks,
  `CertiLean.CompCert.V318.Concrete.Runtime.countedBigArgumentsAt_memberMarks,
  `CertiLean.CompCert.V318.Concrete.Runtime.countedBigLetsModuleAt_memberMarks,
  `CertiLean.CompCert.V318.Concrete.Runtime.closedMarks_memberMarks,
  `CertiLean.CompCert.V318.Concrete.Runtime.fullMarks_memberMarks,
  `CertiLean.CompCert.V318.Concrete.Runtime.countedMarkedModule_memberMarks,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.countedMarkedModuleCallRefinesOver_linked,
  -- The shaped certificate at `tails`, its validator with self tail calls, the located bodies of
  -- self tail recursive shaped members on shaped entries and the module route over them
  -- (Simulation/Concrete/Body/Shaped.lean, Body/ShapedValidate.lean, SelfTail/Shaped.lean,
  -- EndToEnd/Closing/ShapedMembers.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.ShapedBodyReadyWith.emitJoinPoints_eq,
  `CertiLean.CompCert.V318.Concrete.Runtime.ShapedBodyReadyWith.framedLocatedRecursiveOn,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyModule.validateShapedWith_sound,
  `CertiLean.CompCert.V318.Concrete.Runtime.SelfTailCallee.bodiesRefineShaped_of_tails,
  `CertiLean.CompCert.V318.Concrete.Runtime.SelfTailCallee.shapedModuleBody_of_ready,
  `CertiLean.CompCert.V318.Concrete.Runtime.bodiesRefineShaped_except_of_members,
  `CertiLean.CompCert.V318.Concrete.Runtime.ShapedBodyReady.shapedModuleCallRefines_of_bodies,
  `CertiLean.EndToEnd.Closing.Input.declaration_unique,
  `CertiLean.EndToEnd.Closing.Input.bodiesRefineShaped_of_tails_linked,
  `CertiLean.EndToEnd.Closing.Input.shapedModuleCallRefines_of_tails_linked,
  `CertiLean.EndToEnd.Closing.Input.scalarShapedModuleCallRefines_of_bodies_linked,
  -- The counted simulation of bodies that read the tables of a unit after projections,
  -- persistent increments and calls (Simulation/Concrete/Heap/ReadRun.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.ReadRunReady.countedReturnRecursiveAboveWith,
  -- the value of a ground body in the source semantics (Program/Ground/Source.lean)
  `CertiLean.EmitC.ToClight.groundOf?_returns,
  `CertiLean.EmitC.ToClight.groundCalls_none,
  `CertiLean.EmitC.ToClight.groundCallsIn_none,
  `CertiLean.EmitC.ToClight.GroundCallIn.groundCall,
  `CertiLean.EmitC.ToClight.GroundCall.groundCallAt,
  `CertiLean.EmitC.ToClight.groundTable,
  `CertiLean.EmitC.ToClight.byteArrayMkSteps_withArrayCalls,
  -- the values of the ground declarations in the closed source semantics
  -- (Program/Ground/SourceCalls.lean)
  `CertiLean.EmitC.ToClight.groundCalls_closedCall,
  `CertiLean.EmitC.ToClight.groundTable_returns,
  `CertiLean.EmitC.ToClight.groundSource_of_lookup,
  `CertiLean.EmitC.ToClight.GroundSource.withoutByteArrayCalls,
  `CertiLean.EmitC.ToClight.groundSource_of_check,
  -- the pointer global of a ground declaration refines its body (Program/Ground/Refines.lean)
  `CertiLean.EmitC.ToClight.GroundRefines.of_source,
  -- The internal call of a callee with join points under a predicate of the memory
  -- (Runtime/Contract/JoinedCall.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.ClightCallRunAt.of_joinedRecursive,
  -- A `let` run as a call and an assignment, under entry premises, and its scalar literal
  -- instance (Simulation/Concrete/Data/PremisedLet.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.premisedLet,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.premisedScalarLet,
  -- Bodies with join points and jumps under entry premises
  -- (Simulation/Concrete/Jump/PremisedReady.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.JoinBodyReady.premisedRecursive,
  -- The field reads of a body with join points under entry premises
  -- (Simulation/Concrete/Jump/PremisedReady.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarPrefix.premisedReadStep,
  -- The internal call of a callee with join points that keeps the scalar areas of the heap
  -- (Runtime/Contract/JoinedCall.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.JoinedCallee.scalarHeapCallRunAt,
  -- The call `let`s of a body with join points under the scalar areas of the heap
  -- (Simulation/Concrete/Jump/PremisedReady.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarHeapReady.afterCallStore,
  `CertiLean.CompCert.V318.Concrete.Runtime.JoinCallStep.scalarHeapStepRecursive,
  -- The internal call of a callee with join points whose steps are calls and field reads
  -- (Runtime/Contract/JoinedCall.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.JoinedCallee.scalarHeapCallRunAt_of_steps,
  -- The call of a callee with a prefix of join points and field reads that keeps the scalar
  -- areas of the heap (EndToEnd/Closing/ScalarPrefixKeep.lean)
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.scalarPrefixCallRunAt,
  -- The closed calls of a module over header links under a kept invariant, and at
  -- `ScalarHeapReady` over the header program of an input (EndToEnd/Closing/ScalarShaped.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.Header.closedCallsRefineAt_externLinks,
  `CertiLean.EndToEnd.Closing.Input.closedCallsRefineAt_links,
  -- The call of a callee with a prefix of join points and field reads in a module, from and to
  -- the scalar areas of the heap (EndToEnd/Closing/ScalarPrefixKeep.lean)
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.scalarPrefixModuleRunAt,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.scalarPrefixModuleRunAt_header,
  -- The member claim of such a callee over the header program of a caller
  -- (EndToEnd/Closing/ScalarPrefixKeep.lean)
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.scalarPrefixMemberCallRefines,
  -- A call `let` keeps the field invariant when its calls do, and the scalar literal and extern
  -- call `let`s between field reads (Simulation/Concrete/Body/ScalarShaped.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.fieldInvariant_letPreserves_call,
  -- The checks of scalar literal and extern call `let`s between field reads
  -- (Simulation/Concrete/Body/ScalarLetCheck.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyProfile.checkScalarLiteralLet_sound,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyModule.checkExternLet_sound,
  -- The counted reuse join point: the switch and its two jumps into the join body
  -- (Simulation/Concrete/Heap/RunReuse.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedReuseJoinRecursive,
  -- The counted reset join point whose body is a reuse join point: the reset switch, the reuse
  -- switch and the jumps into both join points (Simulation/Concrete/Heap/RunReuse.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedResetReuseJoinRecursive,
  -- The object of an owned local of a run on owned locals is a constructor
  -- (Simulation/Concrete/Heap/RunReset.lean)
  `CertiLean.Runtime.OwnedPersistentReady.constructor_of_owned,
  -- The slow arm of the reset switch at owned locals, for every jump into the join point
  -- (Simulation/Concrete/Heap/RunReset.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedMaskedFieldsOwned,
  -- The steps of the slow arm of the reset switch at owned locals: the increments of borrowed
  -- locals, the final decrement and the jump (Simulation/Concrete/Heap/RunReset.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.MaskedOwnedFact.increment,
  `CertiLean.CompCert.V318.Concrete.Runtime.MaskedOwnedFact.ready,
  `CertiLean.CompCert.V318.Concrete.Runtime.MaskedOwnedFact.jump,
  -- The entry of the slow arm of the reset switch at owned locals, from its parse and borrowed
  -- increments (Simulation/Concrete/Heap/RunReset.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.IncrementsIn.of_maskedFields,
  `CertiLean.CompCert.V318.Concrete.Runtime.MaskedOwnedFact.entry,
  -- The write of the isShared result keeps the owned locals ready
  -- (Simulation/Concrete/Heap/RunReset.lean)
  `CertiLean.Runtime.OwnedLocalsReady.isShared_write,
  -- Values that represent natural numbers or integers in a state below its heap frontier are
  -- big-number arguments (Runtime/Contract/CountedDrops.lean)
  `CertiLean.Runtime.State.BigValues.of_reps,
  -- A body certified with no checked decrement is certified at every value of the drops flag
  -- (Runtime/Contract/CountedDrops.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.CalleeBodyReadyWith.liftDrops,
  -- The members of a module with checked drops refine from big-number arguments
  -- (Runtime/Contract/CountedDropsModule.lean)
  `CertiLean.EndToEnd.Closing.Input.countedDropsModuleCallRefinesOver,
  -- the covered run of a whole `resetjp` block (Simulation/Concrete/Heap/ResetJoin.lean)
  `CertiLean.Source.Ownership.IsAlternative.typed,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetSplit.write,
  `CertiLean.CompCert.V318.Concrete.Runtime.filterMap_getElem?_range,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetSplit.of_positions,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetCellFact.toCoveredFact,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetCellFact.objectSet,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetCellFact.replaceCell,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetCellFact.pend,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetCellFact.storeField,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetCellFact.pendTagged,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetCellFact.setTag,
  `CertiLean.CompCert.V318.Concrete.Runtime.FieldPositions.set,
  `CertiLean.CompCert.V318.Concrete.Runtime.FieldPositions.perm,
  `CertiLean.CompCert.V318.Concrete.Runtime.FieldPositions.of_reads,
  `CertiLean.CompCert.V318.Concrete.Runtime.storedFields_oset,
  `CertiLean.CompCert.V318.Concrete.Runtime.ReuseCellFact.objectSetWith,
  `CertiLean.CompCert.V318.Concrete.Runtime.ReuseCellsFact.objectSetWith,
  `CertiLean.CompCert.V318.Concrete.Runtime.ReuseCellFact.objectSet,
  `CertiLean.CompCert.V318.Concrete.Runtime.ReuseCellsFact.objectSet,
  `CertiLean.CompCert.V318.Concrete.Runtime.ReuseCellFact.objectSetErased,
  `CertiLean.CompCert.V318.Concrete.Runtime.ReuseCellsFact.objectSetErased,
  `CertiLean.CompCert.V318.Concrete.Runtime.ReuseCellFact.setTag,
  `CertiLean.CompCert.V318.Concrete.Runtime.ReuseCellsFact.setTag,
  `CertiLean.CompCert.V318.Concrete.Runtime.ReuseCellFact.toCoveredFact,
  `CertiLean.CompCert.V318.Concrete.Runtime.ReuseCellsFact.toCellsFact,
  `CertiLean.CompCert.V318.Concrete.Runtime.ReuseCellsFact.shape,
  `CertiLean.CompCert.V318.Concrete.Runtime.ReuseCellsFact.reuseArmFact,
  `CertiLean.CompCert.V318.Concrete.Runtime.reuseArmFact_setTag,
  `CertiLean.CompCert.V318.Concrete.Runtime.reuseArmFact_objectSet,
  `CertiLean.CompCert.V318.Concrete.Runtime.reuseArmFact_objectSetErased,
  `CertiLean.CompCert.V318.Concrete.Runtime.reuseArmFact_select,
  `CertiLean.CompCert.V318.Concrete.Runtime.JumpStructuralEnvironment.countedCoveredResetJoinRecursive,
  -- the covered run of a whole `resetjp` block whose body is a reuse join point and a reuse
  -- switch (Simulation/Concrete/Heap/CoveredReuse.lean, Heap/CoveredResetEntry.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetPositions.write,
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredFact.bindMove,
  `CertiLean.CompCert.V318.Concrete.Runtime.JumpStructuralEnvironment.countedCoveredResetReuseJoinRecursive,
  -- the whole reset block inside open reuse cells (Simulation/Concrete/Heap/CoveredResetEntry.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetCellsFact.child_ne_cell,
  `CertiLean.CompCert.V318.Concrete.Runtime.JumpStructuralEnvironment.countedCoveredResetEntryCellsRecursive,
  `CertiLean.Runtime.Increment.heap_of_ne,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetCellsFact.constructorAway,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedHeldReuseJoinKeptRecursive,
  -- a reset block in the body of an enclosing reset block (Simulation/Concrete/Heap/ResetNested.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetCellsFact.cons_owned_iff,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetOuterFast.of_reads,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetOuterFast.write,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetOuterFast.replaceObject,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetOuterFast.scalarSet,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetOuterFast.usizeSet,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetOuterFast.entry,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetOuterSlow.of_reads,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetOuterSlow.write,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetOuterSlow.bind,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetOuterSlow.entry,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetFieldsShaped.write,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetFieldsShaped.of_countErasure,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetFieldsShaped.shape,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetFieldsShaped.of_shapes,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetFieldsShaped.write_field,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetFieldsShaped.shape_of_covered,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetFieldsShaped.keep_boxed,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetReuseEntryHeldCells.write_projection,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetReuseEntryHeldCells.write_first,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetReuseEntryHeldCells.write_first_kept,
  `CertiLean.CompCert.V318.Concrete.Runtime.JumpStructuralEnvironment.countedCoveredResetNestedRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.JumpStructuralEnvironment.countedCoveredResetNestedLiteralsReuseRecursive,
  -- a reset block on a field local of an enclosing reset block, then the enclosing reuse switch
  -- (Simulation/Concrete/Heap/ResetNestedJoin.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.JumpStructuralEnvironment.countedCoveredResetNestedJoinRecursive,
  -- object `cases` emitted as an `if` whose arms declare join points
  -- (Simulation/Concrete/Body/ObjTag.lean, Simulation/Concrete/Heap/CountedObjTag.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.framedObjectTagIfJoinsRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.invariant_iff_premise,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedObjectTagJoinsRecursive,
  -- covered bodies whose object `cases` arms declare reset blocks
  -- (Simulation/Concrete/Heap/CoveredJoins.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredJoinsReady.countedReturnRecursive,
  -- a field read before a reset block keeps the reset positions
  -- (Simulation/Concrete/Heap/CoveredJoins.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetPositions.write_projection,
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredJoinsReady.resetProjection,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetPositions.of_shape,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetPositions.write_first,
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredJoinsReady.firstResetProjection,
  `CertiLean.CompCert.V318.Concrete.Runtime.AltSelected.layoutFields,
  `CertiLean.CompCert.V318.Concrete.Runtime.uniqueLayoutTag_sound,
  `CertiLean.CompCert.V318.Concrete.Runtime.JoinedCallee.functionNames,
  -- the counted call of a callee whose body may declare join points
  -- (Simulation/Concrete/Heap/JoinedRun.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedClightCallReturn.of_joinedRecursive,
  -- the top-level counted call of a callee whose body is `CoveredJoinsReady`
  -- (Simulation/Concrete/Heap/CoveredJoinsCall.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredJoinsReady.countedClightCallReturn,
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredJoinsReady.withCall,
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredModule.joinsCallReturn,
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredModule.joinsReturning_of_imageArguments,
  -- the check of covered bodies whose object `cases` arms declare reset blocks
  -- (Simulation/Concrete/Body/CoveredJoinsCheck.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.checkResetBlock_sound,
  `CertiLean.CompCert.V318.Concrete.Runtime.checkResetPrefix_sound,
  `CertiLean.CompCert.V318.Concrete.Runtime.checkCoveredJoins_sound,
  `CertiLean.CompCert.V318.Concrete.Runtime.JoinsFact.of_imageArguments,
  -- the covered claim of a checked body whose object `cases` arms declare reset blocks
  -- (EndToEnd/Closing/CoveredJoins.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredModule.joinsReturning_of_checked,
  -- the reuse switch that the ownership checker accepts (Source/Ownership/ReuseCheck.lean)
  `CertiLean.Source.Ownership.reuseSwitch_spec,
  `CertiLean.Exec.storedFields_cell,
  `CertiLean.Exec.reuseSwitch_fast_cell,
  `CertiLean.Exec.storedScalars_payload,
  `CertiLean.Exec.reuseSwitch_slow_allocate,
  `CertiLean.Exec.reuseSwitch_slow_payload,
  `CertiLean.Exec.reuseSwitch_related,
  `CertiLean.Exec.storedFields_cell_of_eval,
  `CertiLean.Exec.reuseSwitch_fast_cell_of_eval,
  `CertiLean.Exec.reuseSwitch_related_of_cell,
  `CertiLean.Exec.reuseSwitch_related_of_logical,
  `CertiLean.Runtime.DeleteObject.retains,
  `CertiLean.Exec.delete_checked,
  `CertiLean.Source.Ownership.Invariant.checkCodeWithFuel_jp_entry,
  `CertiLean.Runtime.Decrements.retains,
  `CertiLean.Source.Ownership.Invariant.Values.maskedSlow,
  `CertiLean.Source.Ownership.Invariant.Values.resetEntry,
  `CertiLean.Exec.resetSwitch_mixed_entry,
  `CertiLean.Exec.resetSwitch_lockstep_entry,
  `CertiLean.Exec.maskedFields_of_increments,
  `CertiLean.Exec.resetSwitch_of_arm,
  `CertiLean.Exec.resetSwitch_shared_of_arm,
  `CertiLean.Runtime.Increments.retains,
  `CertiLean.Source.Ownership.Invariant.Values.resetSlowSite,
  `CertiLean.Source.Ownership.Invariant.Tracks.resetEntry,
  `CertiLean.Source.Ownership.Invariant.ChildrenPresent.increments,
  `CertiLean.Source.Ownership.Invariant.ChildrenPresent.referenceDecrement,
  -- the array statics of Lean 4.35 in CompCert's initial memory (Program/Ground/ArrayObject.lean)
  `CertiLean.EmitC.ToClight.GroundObject.array_initializers,
  `CertiLean.EmitC.Program.Certificate.groundArrayObject_readback,
  -- the typed body runs of the ownership proof (Source/Ownership/TypedRun.lean)
  `CertiLean.Source.Ownership.Invariant.prims_keepsLocals,
  `CertiLean.Source.Ownership.Invariant.prims_fitsKinds,
  `CertiLean.Source.Ownership.Invariant.exec_typed,
  `CertiLean.Source.Ownership.Invariant.CasesFit.ofEveryAlt,
  -- the object fields of the heap in the ownership proof (Source/Ownership/HeapFields.lean)
  `CertiLean.Source.Ownership.Invariant.prims_keepsFields,
  `CertiLean.Source.Ownership.Invariant.evalLet_fieldsObjects,
  `CertiLean.Source.Ownership.Invariant.FieldsObjects.bindParams,
  `CertiLean.Source.Ownership.Invariant.exec_fieldsObjects,
  `CertiLean.Source.Ownership.Invariant.closedCall_typed,
  `CertiLean.Source.Ownership.Invariant.bodies_fields,
  `CertiLean.Source.Ownership.Invariant.FieldsObjects.prim,
  -- The constructor of the result of a call, as a `cases` after the call
  `CertiLean.Source.Ownership.closedCall_annotateResults,
  `CertiLean.Source.Ownership.closedCall_annotateResults_model,
  `CertiLean.Source.Ownership.closedCall_annotateResultCtors_model,
  `CertiLean.Source.Ownership.closedCall_annotateResultCtors_outside,
  `CertiLean.Source.Ownership.closedCall_of_annotateResults,
  `CertiLean.Source.Ownership.Invariant.OwningCall.of_annotateResultCtors,
  `CertiLean.Source.Ownership.Invariant.OwningCall.of_annotateResultCtors_model,
  `CertiLean.Source.Ownership.resultTags_prim,
  `CertiLean.Source.Ownership.Invariant.casesFit_annotateResultCtors,
  `CertiLean.Source.Ownership.Invariant.OwningCall.closedFields_annotateResultCtors,
  `CertiLean.Source.Ownership.Invariant.OwningCall.closedFieldsModel,
  `CertiLean.Source.Ownership.Invariant.OwningCall.closedFieldsLayouts,
  `CertiLean.Source.Ownership.Invariant.OwningCall.closedFieldsLayouts_annotateResultCtors,
  `CertiLean.Source.Ownership.Invariant.OwningCall.closedFieldsAt,
  `CertiLean.Source.Ownership.Invariant.OwningCall.typed_of_annotateResultCtors,
  `CertiLean.Source.Ownership.Invariant.OwningCall.closedFieldsAt_annotateResultCtors,
  `CertiLean.Source.Ownership.Invariant.OwningCall.closedFieldsModelAt,
  `CertiLean.Source.Ownership.Invariant.layoutRuns_annotateResultCtors,
  `CertiLean.Source.Ownership.Invariant.OwningCall.closedFieldsLayoutsModel,
  `CertiLean.Source.Ownership.Invariant.typedModelCheck_sound,
  `CertiLean.Source.Ownership.Invariant.bodiesAll_sound,
  `CertiLean.Source.Ownership.Invariant.OwningCall.closedFieldsLayoutsModelChecked,
  `CertiLean.Source.Ownership.Invariant.OwningCall.closedFieldsModelChecked,
  `CertiLean.Source.Ownership.Invariant.callLayoutTypedCheck_sound,
  `CertiLean.Source.Ownership.Invariant.paramValues_decl,
  `CertiLean.Source.Ownership.Invariant.OwningCall.closedFieldsLayoutsVerdict,
  `CertiLean.Source.Ownership.Invariant.AltValue.ofCasesScalar,
  `CertiLean.Source.Ownership.Invariant.CasesFit.ofTyped,
  `CertiLean.Source.Ownership.Invariant.OwningCall.closedFieldsTyped,
  `CertiLean.Source.Ownership.Invariant.OwningCall.closedFieldsTypedModel,
  `CertiLean.Source.Ownership.Invariant.typedCasesCheck_sound,
  `CertiLean.Source.Ownership.Invariant.OwningCall.closedFieldsTypedVerdict,
  `CertiLean.Source.Ownership.Invariant.CasesFit.ofTypedWith,
  `CertiLean.Source.Ownership.Invariant.CasesFit.ofLayoutsWith,
  `CertiLean.Source.Ownership.Invariant.CasesFit.ofMixed,
  `CertiLean.Source.Ownership.Invariant.closedCall_layoutsKeptWith,
  `CertiLean.Source.Ownership.Invariant.exec_layoutsRestrictWith,
  `CertiLean.Source.Ownership.Invariant.mixedRuns,
  `CertiLean.Source.Ownership.Invariant.OwningCall.closedFieldsMixed,
  `CertiLean.Source.Ownership.Invariant.OwningCall.closedFieldsMixedModel,
  `CertiLean.Source.Ownership.Invariant.mixedCasesCheck_sound,
  `CertiLean.Source.Ownership.Invariant.OwningCall.closedFieldsMixedVerdict,
  `CertiLean.Source.Ownership.Invariant.exec_layoutsRestrictLets,
  `CertiLean.Source.Ownership.Invariant.exec_layoutsRestrictResults,
  `CertiLean.Source.Ownership.Invariant.exec_layoutsKeptLets,
  `CertiLean.Source.Ownership.Invariant.exec_returnRead,
  `CertiLean.Source.Ownership.Invariant.exec_returnLayout,
  `CertiLean.Source.Ownership.Invariant.closedCall_resultLayouts,
  `CertiLean.Source.Ownership.Invariant.closedCall_letLayouts,
  `CertiLean.Source.Ownership.Invariant.DeepAt.objectProjection,
  `CertiLean.Source.Ownership.Invariant.HeapTyped.kept,
  `CertiLean.Source.Ownership.Invariant.HeapTyped.constructorAllocation,
  `CertiLean.Source.Ownership.Invariant.HeapTyped.objectSet,
  `CertiLean.Source.Ownership.Invariant.readsWrite,
  `CertiLean.Source.Ownership.Invariant.DeepsHold.layoutsHold,
  `CertiLean.Source.Ownership.Invariant.DeepsHold.writeProjection,
  `CertiLean.Source.Ownership.Invariant.DeepsHold.writeProjectionTyped,
  `CertiLean.Source.Ownership.Invariant.DeepsHold.objectSet,
  `CertiLean.Source.Ownership.Invariant.CellsKept.usizeSet,
  `CertiLean.Source.Ownership.Invariant.CellsKept.scalarSet,
  `CertiLean.Source.Ownership.Invariant.DeepsHold.kept,
  `CertiLean.Source.Ownership.Invariant.VarsDeep.ofEvalArgs,
  `CertiLean.Source.Ownership.Invariant.DeepsHold.writeCtor,
  `CertiLean.Source.Ownership.Invariant.CellsKept.trans,
  `CertiLean.Source.Ownership.Invariant.CellsKept.allocate,
  `CertiLean.Source.Ownership.Invariant.CellsKept.constructorAllocation,
  `CertiLean.Source.Ownership.Invariant.DeepsHold.writeUntyped,
  `CertiLean.Source.Ownership.Invariant.DeepsHold.writeLet,
  -- the kept cells through the primitive steps and a let, and DeepsHold through an untyped let
  -- (CertiLean/Source/Ownership/FieldTypes.lean)
  `CertiLean.Source.Ownership.Invariant.CellsKept.refl,
  `CertiLean.Runtime.Primitives.KeepsCells.keepsLayouts,
  `CertiLean.Source.Ownership.Invariant.prims_keepsCells,
  `CertiLean.Source.Ownership.Invariant.evalLet_cellsKept,
  `CertiLean.Source.Ownership.Invariant.DeepsHold.writeUntypedLet,
  -- the runs whose steps keep a condition of states, and DeepsHold through a run
  -- (CertiLean/Source/Ownership/StepsKeep.lean, CasesFitLayout.lean, DeepRun.lean)
  `CertiLean.Source.Ownership.Invariant.bindParams_untyped,
  `CertiLean.Source.Ownership.Invariant.osetsChecked_true,
  `CertiLean.Source.Ownership.Invariant.CasesFit.ofSteps,
  `CertiLean.Source.Ownership.Invariant.exec_stepsRestrict,
  `CertiLean.Source.Ownership.Invariant.LayoutsHold.ofLet,
  `CertiLean.Source.Ownership.Invariant.LayoutsHold.steps,
  `CertiLean.Source.Ownership.Invariant.DeepsHold.steps,
  `CertiLean.Source.Ownership.Invariant.DeepsHold.writeDeeps,
  `CertiLean.Source.Ownership.Invariant.CasesFit.ofDeeps,
  `CertiLean.Source.Ownership.Invariant.exec_deepsRestrict,
  -- the relation runs, their instances at the kept layouts and cells, and DeepsHold at the end of a
  -- run (CertiLean/Source/Ownership/CasesLayoutSteps.lean, StepsKeep.lean, DeepRun.lean)
  `CertiLean.Runtime.Increment.keeps,
  `CertiLean.Runtime.DecrementNonfinal.keeps,
  `CertiLean.Source.Model.Prim.keeps,
  `CertiLean.Source.Ownership.Invariant.exec_steps,
  `CertiLean.Source.Ownership.Invariant.exec_stepsKeep,
  `CertiLean.Source.Ownership.Invariant.StepsRel.refl,
  `CertiLean.Source.Ownership.Invariant.StepsRel.bindParams,
  `CertiLean.Source.Ownership.Invariant.StepsRel.stepsKeep,
  `CertiLean.Source.Ownership.Invariant.LayoutsKept.stepsRel,
  `CertiLean.Source.Ownership.Invariant.exec_keeps,
  `CertiLean.Source.Ownership.Invariant.closedCall_keeps,
  `CertiLean.Source.Ownership.Invariant.CellsKept.prim,
  `CertiLean.Source.Ownership.Invariant.CellsKept.stepsRel,
  `CertiLean.Source.Ownership.Invariant.closedCall_cellsKept,
  `CertiLean.Source.Ownership.Invariant.exec_deepsHold,
  -- the runs at the case tags known in the alternatives of a cases, and DeepsHold at the end of
  -- such a run (CertiLean/Source/Ownership/StepsKeep.lean, DeepRun.lean)
  `CertiLean.Source.Ownership.Invariant.exec_stepsKnown,
  `CertiLean.Source.Ownership.Invariant.knownCheckedLets_value,
  `CertiLean.Source.Ownership.Invariant.casesKnownCheckedLets_alt,
  `CertiLean.Source.Ownership.Invariant.layoutCheckedLets_known,
  `CertiLean.Source.Ownership.Invariant.TagsKnown.nil,
  `CertiLean.Source.Ownership.Invariant.TagsKnown.cons,
  `CertiLean.Source.Ownership.Invariant.TagsKnown.kept,
  `CertiLean.Source.Ownership.Invariant.TagsKnown.write,
  `CertiLean.Source.Ownership.Invariant.mem_of_any_name,
  `CertiLean.Source.Ownership.Invariant.DeepsHold.writeProjectionKnown,
  `CertiLean.Source.Ownership.Invariant.DeepsHold.stepsKnown,
  `CertiLean.Source.Ownership.Invariant.DeepsHold.writeKnown,
  `CertiLean.Source.Ownership.Invariant.exec_deepsKnown,
  -- DeepsHold above a base typing, kept by every step lemma of DeepsHold
  -- (CertiLean/Source/Ownership/FieldTypes.lean)
  `CertiLean.Source.Ownership.Invariant.DeepsAbove.deepsHold,
  `CertiLean.Source.Ownership.Invariant.DeepsHold.above,
  `CertiLean.Source.Ownership.Invariant.DeepsAbove.kept,
  `CertiLean.Source.Ownership.Invariant.DeepsAbove.writeTyped,
  `CertiLean.Source.Ownership.Invariant.DeepsAbove.writeUntyped,
  `CertiLean.Source.Ownership.Invariant.DeepsAbove.writeUntypedLet,
  `CertiLean.Source.Ownership.Invariant.DeepsAbove.writeProjection,
  `CertiLean.Source.Ownership.Invariant.DeepsAbove.writeProjectionTyped,
  `CertiLean.Source.Ownership.Invariant.DeepsAbove.objectSetDeep,
  `CertiLean.Source.Ownership.Invariant.DeepsAbove.objectSet,
  `CertiLean.Source.Ownership.Invariant.DeepsAbove.objectSetTyped,
  `CertiLean.Source.Ownership.Invariant.DeepsAbove.writeCtor,
  `CertiLean.Source.Ownership.Invariant.DeepsAbove.writeLet,
  `CertiLean.Source.Ownership.Invariant.DeepsAbove.writeLarger,
  `CertiLean.Source.Ownership.Invariant.DeepsAbove.writeCall,
  `CertiLean.Source.Ownership.Invariant.VarsDeep.ofArgsTyped,
  `CertiLean.Source.Ownership.Invariant.DeepsAbove.writeCallTyped,
  `CertiLean.Source.Ownership.Invariant.StepsKeep.ofIff,
  `CertiLean.Source.Ownership.Invariant.DeepsAbove.steps,
  `CertiLean.Source.Ownership.Invariant.letDeeps_call,
  `CertiLean.Source.Ownership.Invariant.DeepsAbove.writeDeepsCall,
  `CertiLean.Source.Ownership.Invariant.exec_deepsCall,
  -- the shapes after a release, final decrements included
  -- (CertiLean/Simulation/Concrete/Heap/ReleaseShapes.lean)
  `CertiLean.Runtime.Heap.restrict_self,
  `CertiLean.Simulation.Concrete.Heap.ObjectShape.Holds.restrictOwnCell,
  `CertiLean.Simulation.Concrete.Heap.ObjectShape.Holds.heap_isSome,
  `CertiLean.Runtime.SynchronousRelease.absent,
  `CertiLean.Runtime.SynchronousReleaseStep.shapesKept,
  `CertiLean.Runtime.SynchronousRelease.shapesKept,
  `CertiLean.Runtime.ReferenceDecrement.shapesKept,
  `CertiLean.Runtime.SynchronousRelease.constructorKept,
  `CertiLean.Runtime.Heap.restrict_insert_away,
  `CertiLean.Runtime.Heap.restrict_erase_away,
  `CertiLean.Runtime.Heap.restrict_erase,
  `CertiLean.Runtime.SynchronousRelease.shapesKeptOn,
  `CertiLean.Runtime.ConstructorReleaseFields.absent,
  `CertiLean.Runtime.ConstructorReleaseFields.shapesKeptOn,
  `CertiLean.Simulation.Concrete.Heap.LocalsShaped.restrictOwnCell,
  `CertiLean.Simulation.Concrete.Heap.HeapInvariant.decrement,
  `CertiLean.Simulation.Concrete.Heap.HeapInvariant.releaseCovered,
  `CertiLean.Simulation.Concrete.Heap.ShapeContext.drop_isSome,
  `CertiLean.Simulation.Concrete.Heap.LocalsShaped.drop,
  `CertiLean.Simulation.Concrete.Heap.HeapInvariant.decrementCovered,
  `CertiLean.Simulation.Concrete.Heap.HeapInvariant.decrementOwnedCovered,
  `CertiLean.Simulation.Concrete.Heap.HeapInvariant.decrementOwned,
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredCasesReady.shapedDecCall,
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredCasesReady.shapedDecKnownCall,
  `CertiLean.Source.Ownership.Invariant.DeepAt.erased,
  `CertiLean.Source.Ownership.Invariant.DeepsHold.objectSetDeep,
  `CertiLean.Source.Ownership.Invariant.DeepsHold.objectSetTyped,
  `CertiLean.Source.Ownership.Invariant.CasesFit.ofLayoutsLets,
  `CertiLean.Source.Ownership.Invariant.closedCall_layoutsKeptLets,
  `CertiLean.Source.Ownership.Invariant.CasesFit.ofMixedLets,
  `CertiLean.Source.Ownership.Invariant.mixedRunsLets,
  `CertiLean.Source.Ownership.Invariant.OwningCall.closedFieldsMixedLets,
  `CertiLean.Source.Ownership.Invariant.OwningCall.closedFieldsMixedModelLets,
  `CertiLean.Source.Ownership.Invariant.resultsCasesCheck_sound,
  `CertiLean.Source.Ownership.Invariant.OwningCall.closedFieldsResultsVerdict,
  -- The call knot of the module members run at the arguments that their C functions take, and
  -- the primitive calls that name no member
  `CertiLean.CompCert.V318.Concrete.Runtime.callsRefineEntries_of_moduleCallees,
  `CertiLean.CompCert.V318.Concrete.Runtime.primsCall_outside,
  -- The calls of a let from the arguments that the C function takes, at the void parameters of the
  -- declarations of a name
  `CertiLean.CompCert.V318.Concrete.Runtime.CallsRefineWith.presentCalls,
  `CertiLean.CompCert.V318.Concrete.Runtime.voidMask_of_nodup,
  -- The checked ordinary call of a target at the arguments that its C function takes, and the
  -- checked call of another member of the module at those arguments
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyModule.checkPresentCallAt_elim,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyModule.checkMemberCall_sound,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyModule.checkMemberCall_congr,
  -- The contracts of `lean_string_utf8_next` and `lean_string_utf8_prev` and the external call
  -- step of a position operation on strings
  -- (CertiLean/Runtime/Contract/StringPosition.lean, CertiLean/Tactic/Certify/StringCall.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.StringPosition.lt_of_next,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.StringPosition.prev_lt,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.stringPositionRead_of_position,
  `CertiLean.Tactic.Certify.StringCall.positionExternal_callRunAt,
  `CertiLean.Tactic.Certify.StringCall.stringPositionExternal_callRunAt,
  -- The counted `lean_dec` step at the states whose object at a final count may also be a big
  -- number with the header of a big number (Simulation/Concrete/Heap/DecrementCall.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.DecrementReadyAt,
  `CertiLean.CompCert.V318.Concrete.Runtime.DecrementReady.readyAt,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedDecCallAtRecursiveWith,
  -- Its premise at the checked drops of big numbers under the tie of a headed ghost
  -- (Simulation/Concrete/Heap/DecrementMpz.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.DecrementReadyAt.of_dropsReady,
  `CertiLean.CompCert.V318.Concrete.Runtime.DecrementReadyAt.of_ties,
  `CertiLean.CompCert.V318.Concrete.Runtime.DecrementReadyAt.of_dropsBig,
  -- The ordinary call of a module member at its void parameters inside a warm root frame
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.ordinaryCallLetWarm,
  -- The calls that refine from the arguments that the C functions take, from the warm worlds
  `CertiLean.CompCert.V318.Concrete.Runtime.CallsRefineEntries.warm,
  -- The calls of a module without void parameters from the arguments that the C functions take
  `CertiLean.CompCert.V318.Concrete.Runtime.CallsRefineWith.entries_of_nonvoid,
  -- The bodies of a module each of whose declarations has a void parameter
  `CertiLean.CompCert.V318.Concrete.Runtime.bodiesRefine_of_void,
  -- the closure statics of Lean 4.35 in CompCert's initial memory
  -- (Program/Ground/ClosureObject.lean)
  `CertiLean.EmitC.Program.Certificate.groundClosureObject_readback,
  -- the calls that build a `Name` (Program/Ground/Name.lean, Program/Ground/NameSource.lean)
  `CertiLean.EmitC.ToClight.nameOpNames_facts,
  `CertiLean.EmitC.ToClight.nameCall?_mem,
  `CertiLean.EmitC.ToClight.nameSteps_of_not_call,
  `CertiLean.EmitC.ToClight.nameStepsIn_of_not_call,
  `CertiLean.EmitC.ToClight.nameStrs_ground,
  `CertiLean.EmitC.ToClight.nameSteps_withNameCalls,
  `CertiLean.EmitC.ToClight.nameStepsIn_withNameCalls,
  `CertiLean.EmitC.ToClight.arraySteps_withNameCalls,
  `CertiLean.EmitC.ToClight.nameSteps_prims,
  `CertiLean.EmitC.ToClight.nameStepsIn_prims,
  -- The claim of a counted member from the scalar heap relation and the counts, and the claim of
  -- a scalar-shaped body at either entry premise (Body/CountedMember.lean,
  -- EndToEnd/Closing/ScalarShaped.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedShapedCallRefines.memberCallRefines,
  `CertiLean.EndToEnd.Closing.Input.scalarShapedCallRefinesWith_of_memberCalls,
  -- (CertiLean/Runtime/Contract/ArrayReplicate.lean, CertiLean/Tactic/Certify/ArrayCall.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.ArrayPushInPlace.model,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.ArrayPushes.foldlM,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.ArrayPushes.det,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.ArrayPushes.validAccess,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.ArrayPushes.preservesExistingBlocks,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.ArrayReplicate.det,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.arrayReplicate_model,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.arrayReplicate_pointer,
  `CertiLean.Tactic.Certify.ArrayCall.replicate_callRunAt,
  -- The contracts of `lean_string_utf8_get`, `lean_string_get_byte_fast`,
  -- `lean_string_utf8_get_fast` and `lean_string_utf8_next_fast` and the external call step of
  -- their reads
  -- (CertiLean/Runtime/Contract/StringByte.lean, StringGet.lean,
  -- CertiLean/Tactic/Certify/StringCall.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.StringRead.result_eq,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.StringRead.det,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.StringRead.memory_eq,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.stringRead_model,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.stringByteRead_of_lt,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.stringCharRead_of_isSome,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.stringNextFastRead_of_next,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.stringUtf8GetRead_of_position,
  `CertiLean.Tactic.Certify.StringCall.stringReadExternal_callRunAt,
  -- The entry state of a join point is backed after a checked jump, and a checked jump and a
  -- join point followed by its jump lift with the token of a returned value
  -- (CertiLean/Source/Ownership/JumpBacked.lean, TreeFacts.lean, JumpOwned.lean)
  `CertiLean.Source.Ownership.Invariant.Backed.jump_entry,
  `CertiLean.Source.Ownership.Invariant.Tracks.lift_jumpOwned,
  `CertiLean.Source.Ownership.Invariant.Tracks.lift_joinPointOwned,
  -- a join point whose continuation is a tree with jumps
  -- (CertiLean/Source/Ownership/JoinTree.lean)
  `CertiLean.Source.Ownership.Invariant.JoinsLift.lift_joinPointTree,
  -- a sequence of join points in front of a tree with jumps
  -- (CertiLean/Source/Ownership/JoinTree.lean)
  `CertiLean.Source.Ownership.Invariant.FinalTree.readyLifts,
  `CertiLean.Source.Ownership.Invariant.ReadyLifts.joinPoint,
  -- a jump at a leaf of a tree with jumps, with the token of a returned value
  -- (CertiLean/Source/Ownership/TreeFacts.lean)
  `CertiLean.Source.Ownership.Invariant.JumpsReady.lift_jumpOwned,
  -- the call contract of a callee whose body has join points
  -- (CertiLean/Source/Ownership/EnterJoin.lean)
  `CertiLean.Source.Ownership.Invariant.OwningStep.ofReadyLifts,
  -- the call contract of every call of a program whose bodies have join points
  -- (CertiLean/Source/Ownership/EnterJoin.lean)
  `CertiLean.Source.Ownership.Invariant.OwningCall.closedReady,
  -- the reuse switch at the entry of a `resetjp`, and a write of a value below `next` keeps
  -- `BelowNext` (CertiLean/Source/Ownership/ResetReuse.lean)
  `CertiLean.Source.Ownership.Invariant.checkCodeWithFuel_cases_flag,
  `CertiLean.Source.Ownership.Invariant.tokenOf?_of_entryKinds,
  `CertiLean.Source.Ownership.Invariant.get?_flag_of_entryKinds,
  `CertiLean.Source.Ownership.Invariant.BelowNext.write,
  `CertiLean.Exec.resetSwitch_mixed_reuse,
  `CertiLean.Exec.resetSwitch_mixed_delete,
  `CertiLean.Exec.delete_tracks,
  `CertiLean.Exec.resetSwitch_lockstep_delete,
  -- the lift of every sequence of join points in front of a tree with jumps that a decidable
  -- check accepts (CertiLean/Source/Ownership/EnterJoin.lean)
  `CertiLean.Source.Ownership.Invariant.ReadyLifts.ofJoinShape,
  -- the closed calls of a program when that check accepts every body (same file)
  `CertiLean.Source.Ownership.Invariant.OwningCall.closedJoinShaped,
  -- the same with the typing of the arguments (same file)
  `CertiLean.Source.Ownership.Invariant.OwningCall.closedJoinTyped,
  -- the same at the decidable check of the calls of each body
  -- (CertiLean/Source/Ownership/JoinTyped.lean)
  `CertiLean.Source.Ownership.Invariant.OwningCall.closedJoinFields,
  -- the same with the jump facts and the cases of each body from the decidable checks
  -- (CertiLean/Source/Ownership/JoinCases.lean)
  `CertiLean.Source.Ownership.Invariant.OwningCall.closedJoinChecked,
  -- its objects premise at the parameters of type obj of each join point (same file)
  `CertiLean.Source.Ownership.Invariant.refParams_bodyVars,
  -- the join tables of a whole program for its checks (same file)
  `CertiLean.Source.Ownership.Invariant.programJoinParams,
  `CertiLean.Source.Ownership.Invariant.programJoinVars,
  -- the representation of the scrutinee of cases from the layouts of its type
  -- (CertiLean/Source/Ownership/CasesLayout.lean)
  `CertiLean.Source.Ownership.Invariant.AltValue.ofLayout,
  -- the same at each cases from the layouts of the variables (same file)
  `CertiLean.Source.Ownership.Invariant.AltValue.ofLayoutsHold,
  -- LayoutsHold through a step that keeps the layouts (same file)
  `CertiLean.Source.Ownership.Invariant.LayoutsKept.refl,
  `CertiLean.Source.Ownership.Invariant.LayoutsHold.kept,
  -- the steps of the source model that keep the layouts
  -- (CertiLean/Source/Ownership/CasesLayoutSteps.lean)
  `CertiLean.Source.Ownership.Invariant.LayoutsKept.objectSet,
  `CertiLean.Source.Ownership.Invariant.LayoutsKept.usizeSet,
  `CertiLean.Source.Ownership.Invariant.LayoutsKept.scalarSet,
  `CertiLean.Source.Ownership.Invariant.prims_keepsLayouts,
  `CertiLean.Source.Ownership.Invariant.LayoutsKept.prim,
  `CertiLean.Source.Ownership.Invariant.evalLet_layoutsKept,
  -- the primitive steps of any relation of states, and a let through them (same file)
  `CertiLean.Runtime.Primitives.Keeps.mono,
  `CertiLean.Source.Ownership.Invariant.prims_keeps,
  `CertiLean.Source.Ownership.Invariant.evalLet_keeps,
  `CertiLean.Source.Ownership.Invariant.LayoutsHold.bindParams,
  -- the fit of cases from the layouts of typed variables, and the closed calls with it
  -- (CertiLean/Source/Ownership/CasesFitLayout.lean)
  `CertiLean.Source.Ownership.Invariant.OwningCall.closedJoinLayouts,
  `CertiLean.Source.Ownership.Invariant.CasesFit.ofLayouts,
  `CertiLean.Source.Ownership.Invariant.closedCall_layoutsKept,
  `CertiLean.Source.Ownership.Invariant.AltValue.ofCasesLayout,
  `CertiLean.Source.Ownership.Invariant.LayoutsHold.ofArgsLayouts,
  `CertiLean.Source.Ownership.Invariant.ArgsLayouts.ofScalar,
  `CertiLean.Source.Ownership.Invariant.ArgsLayouts.ofEvalArgs,
  `CertiLean.Source.Ownership.Invariant.exec_layoutsRestrict,
  `CertiLean.Source.Ownership.Invariant.exec_bodyLayouts,
  `CertiLean.Source.Ownership.Invariant.OwningCall.closedJoinCallLayouts,
  `CertiLean.Source.Ownership.reuseSwitch_slow_check,
  `CertiLean.Exec.reuseSwitch_slow_jump,
  `CertiLean.Exec.reuseSwitch_slow_of_jump,
  `CertiLean.EvalArgs.ofLogical,
  `CertiLean.EvalArgs.of_read_eq,
  `CertiLean.Exec.reuseSwitch_slow_tracks,
  `CertiLean.Exec.resetSwitch_lockstep_reuse,
  `CertiLean.Source.Ownership.resetSwitchOf?_cases,
  `CertiLean.Exec.resetSwitch_lockstep_target,
  `CertiLean.EvalLet.ghostOfLogical,
  `CertiLean.ExecResult.ghostOfLogical,
  `CertiLean.Exec.ghostOfLogical,
  `CertiLean.Exec.resetSwitch_shared_lift,
  `CertiLean.Exec.resetSwitch_shared_steps,
  `CertiLean.Exec.resetSwitch_slow_steps,
  `CertiLean.Exec.resetSwitch_shared_lift_logical,
  -- the release outside the reuse cells (Source/Ownership/Invariant.lean) and the fast arm of
  -- the `isShared` switch at count 1 (Source/Ownership/ResetEntry.lean)
  `CertiLean.Source.Ownership.Invariant.heapOwnedCountExcept_pos_of_mem,
  `CertiLean.Source.Ownership.Invariant.ReleasableExcept.step_of_heap,
  `CertiLean.Source.Ownership.Invariant.ReleasableExcept.exists_release,
  `CertiLean.Source.Ownership.Invariant.ReleasableExcept.of_covers,
  `CertiLean.Source.Ownership.Invariant.ReleasableExcept.step,
  `CertiLean.Source.Ownership.Invariant.ReleasableExcept.release,
  `CertiLean.Source.Ownership.Invariant.ReleasableExcept.childrenPresent,
  `CertiLean.Source.Ownership.Invariant.SynchronousRelease.present_of_root,
  `CertiLean.Source.Ownership.Invariant.Decrements.exists_of_coversExcept,
  `CertiLean.Source.Ownership.Invariant.Decrements.exists_exclusiveArm,
  `CertiLean.Decrements.locals_eq,
  `CertiLean.Exec.releasedFields_of_decrements,
  `CertiLean.Exec.resetSwitch_exclusive_of_arm,
  `CertiLean.Exec.resetSwitch_fast_steps,
  `CertiLean.Source.Ownership.Invariant.Tracks.resetEntry_fast,
  `CertiLean.Exec.resetSwitch_fast_entry,
  `CertiLean.Decrements.preserves_next,
  `CertiLean.Exec.resetSwitch_mixed_entry_logical,
  `CertiLean.Exec.resetSwitch_mixed_reuse_logical,
  `CertiLean.Exec.resetSwitch_mixed_delete_logical,
  `CertiLean.Source.Ownership.Invariant.Tracks.deleteCell,
  `CertiLean.Source.Ownership.Invariant.Tracks.resetEntry_fast_delete,
  `CertiLean.Source.Ownership.Invariant.ChildrenPresent.eraseObject,
  `CertiLean.Source.Ownership.Invariant.Decrements.children_outside,
  `CertiLean.Source.Ownership.Invariant.ChildrenPresent.exclusiveArm_eraseObject,
  `CertiLean.Source.Ownership.Invariant.Backed.resetEntry_fast_delete,
  `CertiLean.Exec.resetSwitch_mixed_delete_lift_entry,
  `CertiLean.Runtime.Exec.agreesOn_dead,
  `CertiLean.Runtime.ReadsIn.of_codeReadsOnly,
  `CertiLean.Source.Model.prims_letObservation,
  `CertiLean.Runtime.Primitives.LetObservation.withPartialApply,
  `CertiLean.Runtime.Primitives.LetObservation.closeCalls,
  `CertiLean.Source.Model.prims_letRenaming,
  `CertiLean.Runtime.ConstructorAllocation.renames,
  `CertiLean.Runtime.State.RenamedOn.write,
  `CertiLean.Runtime.HeapObject.SupportIn.field,
  `CertiLean.Runtime.Primitives.LetRenaming.withPartialApply,
  `CertiLean.Runtime.Primitives.LetRenaming.withConcreteReferenceEffects,
  `CertiLean.Runtime.State.RenamedOn.evalLet,
  `CertiLean.Runtime.State.RenamedOn.caseTag?_rename,
  `CertiLean.Runtime.State.RenamedOn.bindParams,
  `CertiLean.Runtime.State.RenamedOn.bindParams_live,
  `CertiLean.Runtime.State.RenamedOn.objectSet,
  `CertiLean.Runtime.State.RenamedOn.usizeSet,
  `CertiLean.Runtime.State.RenamedOn.scalarSet,
  `CertiLean.Runtime.State.RenamedOn.setTag,
  `CertiLean.Runtime.State.RenamedOn.letStep,
  `CertiLean.Runtime.Exec.rename,
  `CertiLean.Runtime.State.RenamedOn.reuseMoved,
  `CertiLean.Runtime.State.reuseMoved_write,
  `CertiLean.Source.Ownership.Invariant.RelOutside.reuse_moved,
  `CertiLean.Source.Ownership.Invariant.RelOutside.write,
  `CertiLean.Source.Ownership.Invariant.Holds.reuse_moved,
  `CertiLean.Source.Ownership.Invariant.Tracks.reuse_moved,
  `CertiLean.Source.Ownership.Invariant.Allocation.objectFields_reuseRename,
  `CertiLean.Source.Ownership.Invariant.Values.not_cell,
  `CertiLean.Source.Ownership.Invariant.Tracks.cell_reader,
  `CertiLean.Source.Ownership.Invariant.Tracks.not_cell,
  `CertiLean.Source.Ownership.Invariant.Tracks.cellAlias,
  `CertiLean.Source.Ownership.Invariant.BackedThrough.not_alive,
  `CertiLean.Source.Ownership.Invariant.Backed.alivePresent_or_child,
  `CertiLean.Source.Ownership.Invariant.Descends.heapOwnedCountExcept_pos,
  `CertiLean.Source.Ownership.Invariant.Tracks.forgetCell,
  `CertiLean.Source.Ownership.Invariant.Backed.forgetCell,
  `CertiLean.Source.Ownership.Invariant.NoSwitch.forgetCell,
  `CertiLean.Source.Ownership.Invariant.Tracks.forgetCell_not_cell,
  `CertiLean.Source.Ownership.Invariant.Tracks.factsOff_slow,
  `CertiLean.Source.Ownership.Invariant.Decrements.exclusiveArm_edges_next,
  `CertiLean.Source.Ownership.Invariant.Tracks.reuse_slow_moved,
  `CertiLean.Source.Ownership.Invariant.PresentOutside.heap_support,
  `CertiLean.Source.Ownership.Invariant.State.RenamedOn.reuseMoved_present,
  `CertiLean.Source.Ownership.Invariant.Decrements.exclusiveArm_presentExcept,
  `CertiLean.Source.Ownership.Invariant.ChildrenPresentExcept.allocateConstructor_write,
  `CertiLean.Source.Ownership.Invariant.Tracks.consumeArgs_not_cell,
  `CertiLean.Source.Ownership.Invariant.Descends.supportIn_presentOutside,
  `CertiLean.Source.Ownership.Invariant.Backs.supportIn_presentOutside,
  `CertiLean.Source.Ownership.Invariant.Backed.supportIn_presentOutside,
  `CertiLean.Source.Ownership.Invariant.Holds.frame_presentOutside,
  `CertiLean.Source.Ownership.Invariant.Tracks.base_presentOutside,
  `CertiLean.Source.Ownership.Invariant.Tracks.alive_presentOutside,
  `CertiLean.Source.Ownership.Invariant.Tracks.reuse_slow_present,
  `CertiLean.Source.Ownership.Invariant.Tracks.renamedOn_reuseMoved,
  `CertiLean.Runtime.CellStores.withLocals,
  `CertiLean.Source.Ownership.Invariant.Tracks.reuse_slow_moved_of_args,
  `CertiLean.Exec.reuseSwitch_slow_present,
  `CertiLean.Exec.resetSwitch_mixed_slow_present,
  `CertiLean.Exec.resetSwitch_mixed_moved_tracks,
  `CertiLean.Exec.resetSwitch_mixed_moved_entry,
  `CertiLean.Exec.resetSwitch_mixed_moved_run,
  `CertiLean.Exec.resetSwitch_mixed_moved_counted,
  `CertiLean.Exec.resetSwitch_mixed_moved_parts,
  `CertiLean.Exec.resetSwitch_mixed_moved_lift,
  `CertiLean.Source.Ownership.Invariant.RelRenamedOutside.agreesOn_reuseMoved,
  `CertiLean.Source.Ownership.Invariant.alive_of_checkCodeWithFuel_jump,
  `CertiLean.Source.Ownership.Invariant.Tracks.frame_tail,
  `CertiLean.Source.Ownership.Invariant.Backed.reuseMoved,
  `CertiLean.Source.Ownership.Invariant.backer_alive_of_checkCodeWithFuel_jump,
  `CertiLean.Source.Ownership.Invariant.Backed.reuseMoved_entry,
  `CertiLean.Runtime.CellStores.reuseMoved_heap,
  `CertiLean.Source.Ownership.Invariant.paramKind_of_checkCodeWithFuel_jump,
  `CertiLean.Source.Ownership.Invariant.Backed.reuseMoved_jump,
  `CertiLean.Source.Ownership.Invariant.readsObject_reuseMoved,
  `CertiLean.Source.Ownership.Invariant.VarsTyped.reuseMoved,
  `CertiLean.Source.Ownership.Invariant.FieldsObjects.reuseMoved,
  `CertiLean.Source.Ownership.Invariant.FieldsObjects.reuseMoved_entry,
  `CertiLean.Exec.resetSwitch_mixed_reuse_lift_logical,
  `CertiLean.Source.Ownership.Invariant.VarsTyped.writeHeap,
  `CertiLean.Source.Ownership.Invariant.readsObject_writeHeap,
  `CertiLean.EvalArgs.toLogical,
  `CertiLean.Exec.resetSwitch_shared_reuse_lift_logical,
  `CertiLean.Source.Ownership.Invariant.EvalArgs.allObjectValues_logical,
  `CertiLean.Exec.resetSwitch_mixed_delete_lift_logical,
  `CertiLean.LogicalBodyLifts.of_finalTree,
  `CertiLean.Source.Ownership.Invariant.checkCodeWithFuel_resetJoin_delete,
  `CertiLean.Exec.resetSwitch_mixed_delete_lift_entry_of_body,
  `CertiLean.Exec.resetSwitch_mixed_delete_lift_of_body,
  `CertiLean.Exec.resetSwitch_shared_delete_lift_of_body,
  `CertiLean.Exec.resetSwitch_delete_lift_of_body,
  `CertiLean.Exec.resetSwitch_shared_reuse_lift_of_body,
  `CertiLean.Exec.resetSwitch_mixed_moved_lift_of_body,
  `CertiLean.Exec.resetSwitch_mixed_moved_lift_reads_of_body,
  `CertiLean.Exec.resetSwitch_mixed_reuse_lift_of_body,
  `CertiLean.LogicalBodyLifts.delete_erased,
  `CertiLean.Exec.resetSwitch_shared_lift_of_body,
  `CertiLean.LogicalBodyLifts.reuseJoin_slow,
  `CertiLean.LogicalBodyLifts.letScalar,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedClightCallReturnAt.of_joinedRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedClightCallReturnAt.of_joinedRecursiveWith,
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredScalarJoinsReady.countedClightCallReturnAt,
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredScalarJoinsReady.withCall,
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredModule.scalarJoinsCallReturn,
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredModule.scalarJoinsReturning_of_imageArguments,
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredModule.scalarJoinsReturning_of_checked,
  `CertiLean.EndToEnd.Closing.Input.inlineHeaderFacts,
  `CertiLean.EndToEnd.Closing.Input.coveredScalarJoinsModuleRefines,
  `CertiLean.EndToEnd.Closing.Input.noneCoveredModule,
  `CertiLean.EndToEnd.Closing.Input.coveredScalarJoinsEntryRefines,
  `CertiLean.EndToEnd.Closing.Input.coveredJoinsEntryRefines_of_scalarJoins,
  -- The contract module route with count steps and drops (Runtime/Contract/DropsModule.lean)
  -- and the validator at `drops` (Simulation/Concrete/Body/Validate.lean)
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.countedDropsModuleCallRefinesOver_linked,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyModule.validateAtWith_sound,
  `CertiLean.EndToEnd.lp64DecrementHeader,
  -- Arguments that are big numbers at the dropped parameters (Runtime/Contract/Drops.lean) and
  -- the precondition of the calls of a module with checked drops
  -- (Runtime/Contract/CountedDrops.lean)
  `CertiLean.Runtime.State.BigParams.of_all,
  `CertiLean.CompCert.V318.Concrete.Runtime.countedBigArguments_of_bigValues,
  -- members of the prefix route that call members: the member claims as refined calls
  -- (Simulation/Concrete/Body/ScalarHeapMember.lean), the function of a callee
  -- (EndToEnd/Closing/ScalarMember.lean) and the member claim from the claims of the callees
  -- (EndToEnd/Closing/ScalarPrefixMembers.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.MemberCallRefinesWith.callsRefineAt,
  `CertiLean.EndToEnd.Closing.moduleFunctions_member,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.scalarPrefixMemberCallRefines_of_callees,
  -- object `cases` in join bodies: the step from object-tag discriminants
  -- (Simulation/Concrete/Jump/ObjTag.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.ObjectCasesPremised.of_objectTag,
  -- join parameters, shape-checked `let`s and object `cases` discriminants on the heap-shape
  -- invariant (Simulation/Concrete/Jump/Shaped.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.heapInvariant_jumpPreserves,
  `CertiLean.CompCert.V318.Concrete.Runtime.heapInvariant_letPreserves,
  `CertiLean.Simulation.Concrete.Heap.constructorShaped_sound,
  `CertiLean.CompCert.V318.Concrete.Runtime.JoinBodyReady.checkShaped_sound,
  `CertiLean.CompCert.V318.Concrete.Runtime.JoinBodyReady.shapedFramed,
  -- the run and the shaped call refinement of a joined callee whose body passes the
  -- shape-checked join check (Simulation/Concrete/Jump/ShapedRun.lean), and the shaped join route
  -- at the inline-closure header (EndToEnd/Closing/JoinShaped.lean), also with call `let`s of
  -- other functions (EndToEnd/Closing/JoinShapedCalls.lean)
  `CertiLean.Simulation.Concrete.Heap.evalLet_noCall,
  `CertiLean.CompCert.V318.Concrete.Runtime.JoinedCallee.callRun_of_shapedCheck,
  `CertiLean.CompCert.V318.Concrete.Runtime.JoinedCallee.shapedCallRefines,
  `CertiLean.EndToEnd.Closing.Input.of_joinShapedCheck,
  `CertiLean.EndToEnd.Closing.Input.of_joinShapedCheck_of_evaluation_eq,
  `CertiLean.EndToEnd.Closing.Input.JoinShapedReady.shapedCallRefines,
  `CertiLean.EndToEnd.Closing.Input.JoinShapedCallsBody.of_check_of_evaluation_eq,
  -- the return of a literal evaluation (Tactic/Header/NatArithRun.lean) and the external call of
  -- a runtime function of the Nat arithmetic (Tactic/Header/NatExternal.lean)
  `CertiLean.Tactic.Header.NatArithRun.literalReturn,
  `CertiLean.Tactic.Header.NatExternal.step_callRunAt,
  `CertiLean.CompCert.V318.Concrete.Runtime.countedBigArguments_of_not_member,
  -- the source steps of the exported Nat runtime functions (Source/Claim/NatCall.lean), their
  -- calls (Simulation/Concrete/Call/NatCalls.lean) and their refinement under the contracts
  -- (Tactic/Header/NatExternal.lean)
  `CertiLean.Source.Model.NatCallOp.Step.frame,
  `CertiLean.Source.Model.NatCallOp.Step.unique,
  `CertiLean.Source.Model.call_withNatCalls_prims,
  `CertiLean.Source.Model.call_withArrayCalls_withNatCalls,
  `CertiLean.Source.Model.not_call_withNatCalls_prims,
  `CertiLean.Source.Model.NatCallOp.call_of_withArrayCalls,
  `CertiLean.Tactic.Header.NatExternal.natCallsRefineAt,
  `CertiLean.Tactic.Header.NatExternal.CallInvariant.mpzTied,
  `CertiLean.Tactic.Header.NatExternal.natCallsRefineAtWith,
  `CertiLean.Source.Model.NatCallOp.not_closedCall_withArrayCalls,
  `CertiLean.Tactic.Header.NatExternal.defines_of_externals,
  `CertiLean.Source.Model.NatCallOp.name_ne_arrayOp,
  `CertiLean.Source.closedCall_of_le,
  `CertiLean.CompCert.V318.Concrete.Runtime.CallResultType.closedCall_of_checkExtern,
  -- the claim of a certified body with calls of the exported `Nat` runtime functions, and the
  -- profile of the body validator with those calls (Tactic/Certify/NatClosing.lean)
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.natCallRefines,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyProfile.natCall,
  -- the claim of a certified body with calls of the exact quotients, and the profile of the
  -- body validator with those calls (Tactic/Certify/ExactClosing.lean)
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.exactCallRefines,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyProfile.exactCall,
  -- the contract family of the exported `Nat` runtime functions (Runtime/Contract/NatCall.lean),
  -- the guards of the table at zeros (Source/Claim/NatCall.lean) and lists related elementwise
  -- (Source/Forall2.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatCall.Domain.unique,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatCall.family,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatCall.domain_exists,
  `CertiLean.Source.Model.NatCallOp.guard_ones,
  `CertiLean.List.Forall₂.unique,
  -- closure applications that keep the readiness of their values
  -- (Simulation/Concrete/Closure/OwnedSteps.lean, Simulation/Concrete/Closure/OwnedApply.lean)
  `CertiLean.Runtime.applicationsKeepReady_empty,
  `CertiLean.Runtime.applicationsKeepReady_tagged,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsFit.eraseObject,
  `CertiLean.CompCert.V318.Concrete.Runtime.ApplicationsKeepCounts.keepsRoom,
  `CertiLean.CompCert.V318.Concrete.Runtime.applicationsKeepCounts_tagged,
  `CertiLean.Runtime.ArgumentsReady.eraseExclusiveClosure,
  `CertiLean.CompCert.V318.Concrete.Runtime.MatchedApplyClosure.keepsReady_exclusive,
  `CertiLean.CompCert.V318.Concrete.Runtime.CallsKeepReady.on,
  `CertiLean.CompCert.V318.Concrete.Runtime.MatchedApplyClosure.keepsReadyOn_exclusive,
  -- (Simulation/Concrete/Closure/OwnedApplyCalls.lean)
  `CertiLean.Runtime.State.replaceObject_heap_some,
  `CertiLean.Runtime.ArgumentsReady.perm,
  `CertiLean.Runtime.ArgumentsReady.tagged,
  `CertiLean.Runtime.ArgumentsReady.release,
  `CertiLean.Runtime.ArgumentsReady.increment,
  `CertiLean.Runtime.Reaches.increment,
  `CertiLean.Runtime.Increments.keeps,
  `CertiLean.Runtime.ArgumentsReady.increments,
  `CertiLean.Runtime.RefCount.IncrementFits.increment_sub,
  `CertiLean.Runtime.Increments.keepsRoom,
  `CertiLean.Runtime.SynchronousRelease.keepsRoom,
  `CertiLean.CompCert.V318.Concrete.Runtime.MatchedApplyClosure.keepsReady_shared,
  `CertiLean.CompCert.V318.Concrete.Runtime.MatchedApplyClosure.keepsReady,
  `CertiLean.Runtime.Increments.keepsBigBelow,
  `CertiLean.CompCert.V318.Concrete.Runtime.MatchedApplyClosure.keepsReadyOn_shared,
  `CertiLean.CompCert.V318.Concrete.Runtime.MatchedApplyClosure.keepsReadyOn,
  `CertiLean.CompCert.V318.Concrete.Runtime.MatchedApplyClosure.keepsReadyBig,
  `CertiLean.CompCert.V318.Concrete.Runtime.MatchedApplyClosure.keepsCounts,
  `CertiLean.CompCert.V318.Concrete.Runtime.TaggedWordCalls.keepsReady,
  `CertiLean.CompCert.V318.Concrete.Runtime.TaggedWordCalls.keepsReadyOn,
  `CertiLean.CompCert.V318.Concrete.Runtime.TaggedWordCalls.takesCounted,
  `CertiLean.CompCert.V318.Concrete.Runtime.TaggedWordCalls.keepsCounts,
  `CertiLean.Runtime.RefCount.IncrementFits.decrementNonfinal_succ,
  `CertiLean.Runtime.SynchronousRelease.eraseObject_ready,
  `CertiLean.Runtime.SynchronousRelease.of_tagged,
  `CertiLean.CompCert.V318.Concrete.Runtime.ReleasingWordCalls.keepsReady,
  `CertiLean.CompCert.V318.Concrete.Runtime.ReleasingWordCalls.takesCounted,
  `CertiLean.CompCert.V318.Concrete.Runtime.ReleasingWordCalls.keepsCounts,
  `CertiLean.CompCert.V318.Concrete.Runtime.TaggedWordCalls.releasing,
  `CertiLean.Runtime.SynchronousReleaseStep.keepsUnreached,
  `CertiLean.Runtime.SynchronousRelease.keepsUnreached,
  `CertiLean.Runtime.SynchronousRelease.heap_of_kept,
  `CertiLean.Runtime.Increment.reaches_of,
  `CertiLean.Runtime.Increments.reaches_of,
  `CertiLean.Runtime.Increments.heap_of_not_mem,
  `CertiLean.CompCert.V318.Concrete.Runtime.MatchedApplyClosure.keepsUnreached,
  `CertiLean.CompCert.V318.Concrete.Runtime.ReleasingWordCalls.keepsUnreached,
  -- the ownership rule of a closure application: the checker's step keeps `Tracks`
  -- (Source/Ownership/Apply.lean)
  `CertiLean.Source.Ownership.Invariant.letValue_of_closureApplication,
  `CertiLean.Source.Ownership.Invariant.Tracks.check_closureApplication,
  `CertiLean.CompCert.V318.Concrete.Runtime.ApplicationsKeepUnreached.applyClosure,
  `CertiLean.CompCert.V318.Concrete.Runtime.TaggedApart.of_kept,
  `CertiLean.CompCert.V318.Concrete.Runtime.TaggedApart.applyClosure,
  `CertiLean.CompCert.V318.Concrete.Runtime.TaggedApart.release,
  `CertiLean.CompCert.V318.Concrete.Runtime.TaggedApart.decrement,
  `CertiLean.CompCert.V318.Concrete.Runtime.TaggedApart.of_bindParams,
  `CertiLean.CompCert.V318.Concrete.Runtime.TaggedApart.of_shapesOf,
  `CertiLean.CompCert.V318.Concrete.Runtime.TaggedApart.write,
  `CertiLean.CompCert.V318.Concrete.Runtime.TaggedApart.writeOwned,
  -- a closure body with closure applications in front of its `cases` part
  -- (Simulation/Concrete/Closure/ObjTag.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.TaggedApart.decrementShared,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureCasesReadyWith.closureCountedRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureCasesReadyWith.closureCountedRecursiveWith,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureCasesReadyOn.closureCountedRecursiveOn,
  `CertiLean.CompCert.V318.Concrete.Runtime.ObjectHeaderDiscriminant.of_kinded,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureCasesReadyWith.closureCountedCallRunTo,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureCasesReadyWith.closureCountedCallRunToWith,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureCasesReadyOn.closureCountedCallRunToOn,
  -- the byte array statics of Lean 4.35 in CompCert's initial memory
  -- (Program/Ground/ByteArrayObject.lean)
  `CertiLean.EmitC.Program.Certificate.groundByteArrayObject_readback,
  -- the source step of `ByteArray.mk`: a valid byte array object, and a step on an array of count
  -- one (Source/Claim/ByteArrayCall.lean)
  `CertiLean.Source.Model.byteArrayObject_valid,
  `CertiLean.Source.Model.byteArrayMkStep_of_final,
  -- the contract simulation of a counted self tail body with object `cases`, at the contract
  -- entry premise of an `MpzGhost` (Runtime/Contract/CountedShaped.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.SelfTailCallee.countedShapedCallRefinesAt_mpzTied,
  `CertiLean.Source.Ownership.Invariant.keys_assume,
  `CertiLean.Source.Ownership.Invariant.tokensOf_assume,
  `CertiLean.Source.Ownership.Invariant.Tracks.assume,
  `CertiLean.Source.Ownership.Invariant.Tracks.assumedState,
  `CertiLean.Source.Ownership.Invariant.AssumedCtors.allocateConstructor,
  `CertiLean.Source.Ownership.Invariant.assumedState_nil,
  `CertiLean.Source.Ownership.Invariant.check_body_assumed,
  `CertiLean.Source.Ownership.Invariant.AssumedCtors.allocateConstructor_self,
  `CertiLean.Source.Ownership.Invariant.CtorAt.of_rel,
  `CertiLean.Source.Ownership.Invariant.AssumedCtors.of_rel,
  `CertiLean.Source.Ownership.Invariant.Backed.assume,
  `CertiLean.Source.Ownership.Invariant.OwningStep.ofLiftAssumed,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.headerContractShapedCallRefines_linked,
  `CertiLean.Source.Ownership.Invariant.get?_assume,
  `CertiLean.Source.Ownership.Invariant.takesTokenAt_assume,
  `CertiLean.Source.Ownership.Invariant.get?_assume_definite,
  `CertiLean.Source.Ownership.Invariant.noFlags_assume,
  `CertiLean.Source.Ownership.Invariant.AssumedCtors.nil,
  `CertiLean.Source.Ownership.Invariant.startsFrom_paramState,
  `CertiLean.Source.Ownership.Invariant.ctorsFit_nil,
  `CertiLean.Source.Ownership.Invariant.AssumedCtors.ofBind,
  `CertiLean.Source.Ownership.Invariant.AssumedCtors.lookup_nil,
  `CertiLean.Source.Ownership.Invariant.CtorAt.of_rel_present,
  `CertiLean.Source.Ownership.Invariant.Values.ctorAt_logical,
  `CertiLean.Source.Ownership.Invariant.Values.ctorAt_args,
  `CertiLean.Source.Ownership.Invariant.mem_zip_of_mem_zip_nodup,
  `CertiLean.Source.Ownership.Invariant.Values.ctorAt_params,
  `CertiLean.Source.Ownership.Invariant.exists_mem_zip_zip_of_length_eq,
  `CertiLean.Source.Ownership.Invariant.knownCtors_of_args,
  `CertiLean.Source.Ownership.Invariant.Values.ctorAt_params_of_args,
  `CertiLean.Source.Ownership.Invariant.knownArgs_of_beq,
  -- the owned call of a callee that is one object `cases` block with partial applications in its
  -- arms, with the constructor tags of its discriminant from its own run
  -- (Simulation/Concrete/Closure/OwnedPapCall.lean,
  -- Simulation/Concrete/Closure/OwnedPapCases.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureOwnedCallsRefine.ownedPapCallRunTagged,
  `CertiLean.CompCert.V318.Concrete.Runtime.ObjectTagDiscriminant.keptTags_of_closedCall_cases,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureOwnedBodyReady.papCallNodeCases,
  `CertiLean.Source.Ownership.argsHaveCtors_eq_true,
  `CertiLean.Source.Ownership.Invariant.argsHaveCtors_ctorAt,
  `CertiLean.Source.Ownership.Invariant.letValue_argsHaveCtors,
  `CertiLean.Source.Ownership.Invariant.letValue_ctorAt,
  `CertiLean.Source.Ownership.Invariant.ctorsAt_nil,
  `CertiLean.Source.Ownership.Invariant.mem_zip_swap,
  `CertiLean.Source.Ownership.Invariant.argsHaveCtors_ctorsAt,
  `CertiLean.Source.Ownership.Invariant.letValue_ctorsAt,
  `CertiLean.Source.Ownership.Invariant.CtorsFit.ofCtorsAt,
  `CertiLean.Source.Ownership.Invariant.OwningCall.closedCheckedCtors,
  -- The tie of the array route at every count of the references and the read tie at the
  -- uncounted count with its laws of the drops (CertiLean/Tactic/Certify/ArrayTie.lean,
  -- ArrayCallLet.lean, ReadTie.lean), and the call run of a body with checked drops at every tie
  -- with these laws (CertiLean/Runtime/Contract/CountedDrops.lean)
  `CertiLean.Tactic.Certify.ArrayCall.RouteTieAt.keeps,
  `CertiLean.Tactic.Certify.ArrayCall.RouteTieAt.eraseObject,
  `CertiLean.Tactic.Certify.ArrayCall.RouteTieAt.keepsRelease,
  `CertiLean.Tactic.Certify.ArrayCall.RouteTieAt.keepsReplaceStore,
  `CertiLean.Tactic.Certify.ArrayCall.RouteTieAt.keepsPreserveTarget,
  `CertiLean.Tactic.Certify.ArrayCall.ReadTie.withReferences,
  `CertiLean.Tactic.Certify.ArrayCall.ReadTie.keepsIncrementZero,
  `CertiLean.Tactic.Certify.ArrayCall.ReadTie.keepsDecrement,
  `CertiLean.Tactic.Certify.ArrayCall.ReadTie.dropsKeeps,
  `CertiLean.Tactic.Certify.ArrayCall.RouteTie.read,
  `CertiLean.Tactic.Certify.ArrayCall.ReadTie.route,
  `CertiLean.Tactic.Certify.ArrayCall.ReadTie.arrayCallsRefineAt,
  `CertiLean.Tactic.Certify.ArrayCall.ReadTie.moduleCallRunOn,
  `CertiLean.CompCert.V318.Concrete.Runtime.DropsKeeps.and,
  `CertiLean.CompCert.V318.Concrete.Runtime.MpzGhost.Framed.dropsKeeps,
  `CertiLean.CompCert.V318.Concrete.Runtime.DropsKeeps.dropsCallRun,
  `CertiLean.CompCert.V318.Concrete.Runtime.DropsKeeps.dropsBodiesRefineOn,
  `CertiLean.Runtime.Primitives.KeepsBig.withNatCalls,
  `CertiLean.Source.Model.NatCallOp.call_bigAt,
  `CertiLean.Source.Model.prims_withNatCalls_bigAt,
  `CertiLean.CompCert.V318.Concrete.Runtime.DropsKeeps.callRunNats,
  `CertiLean.CompCert.V318.Concrete.Runtime.DropsKeeps.dropsCallRunNats,
  `CertiLean.CompCert.V318.Concrete.Runtime.DropsKeeps.dropsBodiesRefineOnNats,
  `CertiLean.CompCert.V318.Concrete.Runtime.bigResult_closedCallWith,
  `CertiLean.CompCert.V318.Concrete.Runtime.bigLets_of_results,
  `CertiLean.Tactic.Header.NatExternal.callRunAt_of_domain,
  `CertiLean.Tactic.Header.NatExternal.callRunAt,
  `CertiLean.EndToEnd.Closing.Input.countedDropsModuleCallRefinesAt_of,
  `CertiLean.EndToEnd.Closing.Input.countedDropsModuleCallRefinesOverNats,
  `CertiLean.Tactic.Header.NatExternal.CallInvariant.withCounts,
  `CertiLean.Tactic.Header.NatExternal.includesOf_extend,
  `CertiLean.Tactic.Header.NatExternal.callsRefineAt_extend,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.countedDropsNatCallModuleCallRefines_linked,
  `CertiLean.Tactic.Header.NatArithRun.selectedFunctions_eq_none,
  `CertiLean.EndToEnd.selectedFunctions_natCallOp,
  `CertiLean.EndToEnd.Closing.Input.contractSources_natCallOp,
  `CertiLean.EndToEnd.Closing.Input.contractModuleFunctionsNat_natCallOp,
  `CertiLean.CompCert.V318.Concrete.Runtime.ObjectTagDiscriminant.increment,
  `CertiLean.Runtime.SharedValues.increment,
  `CertiLean.CompCert.V318.Concrete.Runtime.TaggedApart.increment,
  `CertiLean.CompCert.V318.Concrete.Runtime.CasesOnPaths.of_casesOnPaths,
  `CertiLean.CompCert.V318.Concrete.Runtime.taggedPaths_of_pathsTagged,
  `CertiLean.CompCert.V318.Concrete.Runtime.ObjectTagDiscriminant.of_payloads,
  `CertiLean.CompCert.V318.Concrete.Runtime.PathsFact.constructors,
  `CertiLean.CompCert.V318.Concrete.Runtime.CasesOnPathsWith.fact_of_exec,
  `CertiLean.CompCert.V318.Concrete.Runtime.CasesOnPathsWith.fact_of_body,
  `CertiLean.CompCert.V318.Concrete.Runtime.CasesOnPathsWith.keptFacts_of_closedCall,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureOwnedBodyReady.papCallNodePaths,
  -- The header tag of every heap object and its keeping by the count steps
  -- (CertiLean/Simulation/Concrete/Heap/HeaderHeap.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedHeaderHeapRelation.empty,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedHeaderHeapRelation.keepsIncrementZero,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedHeaderHeapRelation.keepsDecrement,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedHeaderHeapRelation.keepsRelease,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedHeaderHeapRelation.keepsErase,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedHeaderHeapRelation.keepsFree,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedHeaderHeapRelation.keepsPreserveTarget,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedHeaderHeapRelation.ofConstructorsClosures,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedHeaderHeapRelation.ofKinds,
  -- The header tag of fresh objects of every kind and of heaps with big numbers
  -- (CertiLean/Simulation/Concrete/Heap/HeaderAlloc.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedHeaderHeapRelation.allocate,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedHeaderHeapRelation.allocateString,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedHeaderHeapRelation.allocateMpz,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedHeaderHeapRelation.ofTies,
  -- The header tags of the objects other than constructors along the contract line
  -- (CertiLean/Simulation/Concrete/Heap/HeaderHeap.lean,
  -- CertiLean/Simulation/Concrete/Heap/HeaderKeeps.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.HeaderTagRelation.agrees,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedHeaderHeapRelation.ofConstructors,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedHeaderHeapRelation.others,
  `CertiLean.CompCert.V318.Concrete.Runtime.OtherHeaders.headers,
  `CertiLean.CompCert.V318.Concrete.Runtime.OtherHeaders.write,
  `CertiLean.CompCert.V318.Concrete.Runtime.OtherHeaders.freeList,
  `CertiLean.CompCert.V318.Concrete.Runtime.OtherHeaders.allocateConstructor,
  `CertiLean.CompCert.V318.Concrete.Runtime.OtherHeaders.allocate,
  `CertiLean.CompCert.V318.Concrete.Runtime.OtherHeaders.keepsIncrementZero,
  `CertiLean.CompCert.V318.Concrete.Runtime.OtherHeaders.keepsDecrement,
  `CertiLean.CompCert.V318.Concrete.Runtime.OtherHeaders.keepsRelease,
  `CertiLean.CompCert.V318.Concrete.Runtime.OtherHeaders.keepsErase,
  `CertiLean.CompCert.V318.Concrete.Runtime.OtherHeaders.keepsFree,
  `CertiLean.CompCert.V318.Concrete.Runtime.OtherHeaders.keepsPreserveTarget,
  `CertiLean.CompCert.V318.Concrete.Runtime.OtherHeaders.keepsReplaceStore,
  `CertiLean.CompCert.V318.Concrete.Runtime.OtherHeaders.tieKeeps,
  `CertiLean.CompCert.V318.Concrete.Runtime.ObjectTagCalleeRuns.of_others,
  -- (CertiLean/Simulation/Concrete/Heap/HeaderSteps.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.OtherHeaders.keepsLetAssign,
  `CertiLean.CompCert.V318.Concrete.Runtime.OtherHeaders.keepsJump,
  -- (CertiLean/Runtime/Contract/ShapedHeaders.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.KeepsIncrementZero.and,
  `CertiLean.CompCert.V318.Concrete.Runtime.KeepsReplaceStore.and,
  `CertiLean.CompCert.V318.Concrete.Runtime.KeepsPreserveTarget.and,
  `CertiLean.CompCert.V318.Concrete.Runtime.KeepsLetAssign.and,
  `CertiLean.CompCert.V318.Concrete.Runtime.KeepsJump.and,
  `CertiLean.CompCert.V318.Concrete.Runtime.ObjectTagCalleeRuns.of_shapeHeaders,
  `CertiLean.CompCert.V318.Concrete.Runtime.SelfTailCallee.countedShapedCallRefinesAt_mpzTiedHeaders,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedShapedReadyWith.notLive,
  `CertiLean.CompCert.V318.Concrete.Runtime.SelfTailCallee.countedShapedCallRefinesAt_validateHeaders,
  -- The contract claim at the inline-closure header with object `cases` on every object shape
  -- (CertiLean/Runtime/Contract/HeaderShapedHeaders.lean)
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.headerContractShapedHeadersCallRefines_linked,
  -- The validator of counted bodies with object `cases` at every object check
  -- (CertiLean/Simulation/Concrete/Body/CountedShaped.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyModule.validateCountedShapedOnWith_sound,
  -- The check of an object `cases` at any heap object shape
  -- (CertiLean/Simulation/Concrete/Body/ObjectCasesHeaders.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.checkObjectCasesHeaders_sound,
  -- The counted closure call at further entry premises, and at every result relation
  -- (CertiLean/Simulation/Concrete/Closure/ApplicationLet.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedClightCallRunAboveTo.of_closureCountedRecursiveWith,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedClightCallRunAboveTo.of_closureCountedRecursiveOn,
  -- Object `cases` on a discriminant of any kind in the closure simulations
  -- (CertiLean/Simulation/Concrete/Closure/ObjTagOthers.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureCountedRecursiveWith.objectTag,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureCountedRecursiveWith.objectTagOthers,
  -- Reference-count steps in the closure simulations at further entry premises
  -- (CertiLean/Simulation/Concrete/Closure/RefCountWith.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureCountedRecursiveWith.decCall,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureCountedRecursiveWith.decKnownCall,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureCountedRecursiveWith.incZero,
  -- A field projection in the closure simulations at further entry premises
  -- (CertiLean/Simulation/Concrete/Closure/Projection.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureCountedRecursiveWith.projectionLet,
  -- A closure application in the closure simulations at further entry premises
  -- (CertiLean/Simulation/Concrete/Closure/ApplicationLet.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureCountedRecursiveWith.closureApplicationLet,
  -- The closure application contract at further entry premises
  -- (CertiLean/Simulation/Concrete/Closure/Application.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.countedApplicationsRefineWith,
  `CertiLean.CompCert.V318.Concrete.Runtime.CalleesRunWith.of_computes,
  -- The header tags of the objects other than constructors through the `Nat` runtime calls
  -- (CertiLean/Tactic/Header/NatHeaders.lean)
  `CertiLean.Tactic.Header.NatExternal.CallInvariant.others,
  -- The discriminants of any kind from the heap-shape invariant
  -- (CertiLean/Simulation/Concrete/Heap/HeaderShape.lean)
  `CertiLean.Simulation.Concrete.Heap.ObjectShape.Holds.headerDiscriminant,
  `CertiLean.Simulation.Concrete.Heap.HeapInvariant.headerDiscriminants,
  -- The heaps of constructors and closures, and the header tags after the closure of `pairWith`
  -- (CertiLean/Simulation/Concrete/Heap/HeaderHeap.lean,
  -- CertiLean/EndToEnd/PairWith/HeaderRun.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.ConstructorClosureHeap.insert_withReferences,
  `CertiLean.CompCert.V318.Concrete.Runtime.ConstructorClosureHeap.erase,
  `CertiLean.EndToEnd.PairWith.closure_headerHeapRelation,
  -- The tag of an object of any kind (CertiLean/Simulation/Concrete/Cases/ObjTagHeader.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.ObjectHeaderDiscriminant.of_objectTag,
  `CertiLean.CompCert.V318.Concrete.Runtime.exists_clight1ObjectTagHeaderCallee,
  `CertiLean.CompCert.V318.Concrete.Runtime.objectTagCallee_of_headers,
  -- The condition of the tag from any run of the callee
  -- (CertiLean/Simulation/Concrete/Cases/ObjTag.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.exists_framedObjectTagCondition_of_callee,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.objectTagIfSimulation_of_callee,
  -- The calls of the Nat arithmetic with `Nat.mod` beside every tie with the laws of the counted
  -- Nat arithmetic, and the read tie with these laws
  -- (CertiLean/Tactic/Header/NatArithCounted.lean, CertiLean/Tactic/Certify/ReadTie.lean)
  `CertiLean.Tactic.Header.NatArithRun.NatArithKeeps.trivial,
  `CertiLean.Tactic.Header.NatArithRun.natMod_withCountsCallRunAtAnd,
  `CertiLean.Tactic.Header.NatArithRun.callsRefineAt_selected_withCountsAnd,
  `CertiLean.Tactic.Certify.ArrayCall.ReadTie.keepsRetained,
  `CertiLean.Tactic.Certify.ArrayCall.ReadTie.natArithKeeps,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.countedModulePrimitivesRefineAt_of,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.countedNatArithPrimitivesRefineAtAnd,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.countedContractArrayModuleCallRefinesOver_linked,
  `CertiLean.Runtime.State.DropsBig.release,
  `CertiLean.Runtime.Reaches.kept,
  `CertiLean.Runtime.ReleaseReady.reaches_kept,
  `CertiLean.Runtime.ReleaseReady.kept,
  `CertiLean.Runtime.OwnedLocalsReady.kept,
  `CertiLean.Runtime.OwnedLocalsReady.allocateUnnamed,
  `CertiLean.Runtime.OwnedLocalsReady.literal,
  `CertiLean.Runtime.OwnedLocalsReady.writeFresh,
  `CertiLean.Runtime.OwnedLocalsReady.not_reaches,
  `CertiLean.Runtime.OwnedLocalsReady.releaseUnreached,
  `CertiLean.Runtime.OwnedLocalsReady.decrementBig,
  `CertiLean.Runtime.OwnedLocalsReady.decrementOwned,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedDecOwnedRecursiveWith,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedDecBigRecursiveWith,
  `CertiLean.Runtime.OwnedLocalsReady.not_reaches_bigAt,
  `CertiLean.Runtime.OwnedLocalsReady.replaceUnreached,
  `CertiLean.Runtime.OwnedLocalsReady.incrementBig,
  `CertiLean.Runtime.OwnedLocalsReady.decrementNonfinalBig,
  `CertiLean.Source.Model.Prim.ownedLocalsReady,
  -- the constructor `let`s at the entry of a reset block's body, and their check
  -- (Simulation/Concrete/Heap/CoveredReuse.lean, Simulation/Concrete/Body/CoveredJoinsCheck.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.heapOwnedCountExcept_next_of_present,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetCellFact.allocateConstructor,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetCellFact.constructorLet,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetReuseEntry.constructorLet,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedResetLetsRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.resetLets_sound,
  `CertiLean.CompCert.V318.Concrete.Runtime.OwnedBigReady.countedReturnRecursiveWith,
  `CertiLean.CompCert.V318.Concrete.Runtime.OwnedBigReady.countedReturnRecursive_mpzTied,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedReturnRecursiveAt,
  `CertiLean.CompCert.V318.Concrete.Runtime.OwnedBigReady.countedReturnRecursiveAt_return,
  `CertiLean.CompCert.V318.Concrete.Runtime.OwnedBigReady.decBig_mpzTied,
  `CertiLean.CompCert.V318.Concrete.Runtime.OwnedBigReady.callReturnCalls_of_refinesOn,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedCallee.ownedBigCallReturn,
  `CertiLean.CompCert.V318.Concrete.Runtime.ownedBigCallRefinesAtPrims_of,
  `CertiLean.CompCert.V318.Concrete.Runtime.countedBigArguments_of_bigCallArguments,
  `CertiLean.CompCert.V318.Concrete.Runtime.ownedBigArguments_of_not_member,
  `CertiLean.CompCert.V318.Concrete.Runtime.ownedBigEntry,
  `CertiLean.EndToEnd.Closing.Input.moduleCallsRefineOn_of,
  `CertiLean.EndToEnd.Closing.Input.countedDropsOwnedBigCallRefinesAt_of,
  `CertiLean.CompCert.V318.Concrete.Runtime.checkOwnedBig_sound,
  `CertiLean.CompCert.V318.Concrete.Runtime.OwnedBigReady.callReturn_of_bigCallArguments,
  `CertiLean.EndToEnd.Closing.Input.countedDropsOwnedBigCallRefinesAt_of_check,
  `CertiLean.CompCert.V318.Concrete.Runtime.OwnedBigReady.run_of_checkRun,
  `CertiLean.CompCert.V318.Concrete.Runtime.checkOwnedBig_sound_within,
  `CertiLean.CompCert.V318.Concrete.Runtime.checkOwnedBig_sound_checkRun,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyModule.ownedBigCall_sound,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyModule.closedContractCall_sound,
  `CertiLean.Runtime.Primitives.closeCalls_withPartialApply,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyProfile.facts_of_ownedBig,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.countedDropsOwnedBigCallRefines_linked,
  `CertiLean.CompCert.V318.Concrete.Runtime.MpzGhost.Framed.ownedBigDropsBodiesRefineOn,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyModule.ownedBigMember_sound,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.ownersOwnedBigCallRefines_linked,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.ownersFieldsOwnedBigCallRefines_linked,
  `CertiLean.CompCert.V318.Concrete.Runtime.selfTailVoidErased_of_check,
  `CertiLean.CompCert.V318.Concrete.Runtime.SelfTailCallee.ownCallsRefine,
  -- the contract of `lean_nat_big_div_exact` (Runtime/Contract/NatDivExact.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatDivExact.family,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatDivExact.domain_exists,
  -- the slow path under the contract of a member of any family on `Nat` with the outcomes of
  -- `NatArith.Returns`
  `CertiLean.Tactic.Header.NatArithBig.family_callReturn,
  `CertiLean.Tactic.Header.NatDivision.natDivision_familyCallReturn,
  -- `lean_nat_div_exact` under the contract of `lean_nat_big_div_exact`
  -- (Tactic/Header/NatDivExact.lean)
  `CertiLean.Tactic.Header.NatDivExact.natDivExact_callReturn,
  `CertiLean.Tactic.Header.NatDivExact.Slice.divExactReturns,
  `CertiLean.Tactic.Header.NatDivExact.definitions_lp64,
  `CertiLean.Tactic.Header.NatDivExact.divExactDefinitions_lp64,
  -- the contract of `lean_int_big_div_exact` (Runtime/Contract/IntDivExact.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.IntDivExact.family,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.IntDivExact.domain_exists,
  -- the contracts the registry generates for `Int.divExact`, and the includes of a concatenation
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.IntDivExact.callEntries_eq,
  `CertiLean.CompCert.V318.Concrete.Runtime.ContractLayer.IncludesOf.append,
  -- the slow path of a body of the shape of `lean_int_add` under any family on `Int`
  `CertiLean.Tactic.Header.IntArithBig.heap_familyCallReturnInt,
  -- `lean_int_div_exact` under the contract of `lean_int_big_div_exact`
  -- (Tactic/Header/IntDivExact.lean)
  `CertiLean.Tactic.Header.IntDivExact.intDivExact_callReturn,
  `CertiLean.Tactic.Header.IntDivExact.Slice.divExactReturns,
  `CertiLean.Tactic.Header.IntDivExact.definitions_lp64,
  `CertiLean.Tactic.Header.IntDivExact.divExactDefinitions_lp64,
  -- the source steps of `Nat.divExact` and `Int.divExact` as a table of calls
  -- (Source/Claim/ExactCall.lean)
  `CertiLean.Source.Model.ExactOp.name_outside,
  `CertiLean.Source.Model.ExactOp.Step.frame,
  `CertiLean.Source.Model.ExactOp.Step.reads,
  `CertiLean.Source.Model.ExactOp.Step.unique,
  `CertiLean.Source.Model.ExactOp.name_ne_arrayOp,
  `CertiLean.Source.Model.ExactOp.name_ne_natCallOp,
  `CertiLean.Source.Model.ExactOp.call_of_withNatCalls,
  -- the calls of the exact quotients under the MPZ tie (Tactic/Header/DivExactCalls.lean)
  `CertiLean.Tactic.Header.DivExact.exactCallsRefineAt,
  -- the check of a call of an exact quotient (Simulation/Concrete/Body/ExactCheck.lean)
  `CertiLean.Source.Model.ExactOp.checkCall_sound,
  -- the runs over the primitives with the exact quotients (Runtime/Contract/Route.lean,
  -- Runtime/Contract/Counted.lean, Simulation/Concrete/Call/TableCalls.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.CallResultType.externType?_exactOp,
  `CertiLean.CompCert.V318.Concrete.Runtime.CallResultType.closedCall_of_checkExtern_table,
  `CertiLean.CompCert.V318.Concrete.Runtime.CalleeBodyReadyWith.framedLocatedRecursive_withinExacts,
  `CertiLean.CompCert.V318.Concrete.Runtime.CalleeBodyReadyWith.countedFramedLocatedRecursiveOnExacts,
  `CertiLean.CompCert.V318.Concrete.Runtime.ReadyCallee.bodiesRefineAt_of_callsExacts,
  `CertiLean.CompCert.V318.Concrete.Runtime.ReadyCallee.bodiesRefineAt_withExacts,
  `CertiLean.CompCert.V318.Concrete.Runtime.ObjectTagCalleeRuns.of_shape,
  `CertiLean.CompCert.V318.Concrete.Runtime.ObjectTagCalleeRuns.of_headers,
  `CertiLean.Runtime.CallContract.around,
  `CertiLean.Runtime.CallFrameKeep.frameOut,
  `CertiLean.Runtime.Exec.frameKeep,
  `CertiLean.Runtime.closedCall_frameKeep,
  `CertiLean.Source.Model.prim_frameKeep,
  `CertiLean.Source.Model.prims_letFrame,
  `CertiLean.Source.Model.prims_referenceEffectFrame,
  `CertiLean.Source.Model.prims_closeCallsAt_frameOut,
  `CertiLean.Runtime.State.CellOut.heapRenamed_compactCell,
  `CertiLean.CompCert.V318.Concrete.Runtime.AllocationStateRelation.compactCell,
  `CertiLean.CompCert.V318.Concrete.Runtime.AllocationStateRelation.expandCell,
  `CertiLean.Runtime.State.CellOut.heapRenamedOn_compactCell,
  `CertiLean.Runtime.State.HeapRenamedOn.heapRenamed_skipAddress,
  `CertiLean.Source.Model.prims_letHeapRenaming,
  `CertiLean.Source.Model.prims_referenceEffectHeapRenaming,
  `CertiLean.Source.Model.Prim.heapRenames,
  `CertiLean.Runtime.ConstructorAllocation.heapRenames,
  `CertiLean.Runtime.EvalLet.heapRenamedOn,
  `CertiLean.Runtime.Exec.heapRenamedOn,
  `CertiLean.Source.Model.prims_closeCallsAt_heapRenames,
  `CertiLean.Source.Model.prims_closeCallsAt_compactCall,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsReady.compactCell,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsReady.entry_of_agreesAt,
  -- a closure application whose arguments include erased ones (passed as `lean_box(0)`)
  `CertiLean.Runtime.OwnedLocalsReady.applyClosure_erased,
  `CertiLean.EvalArgs.perm_erased,
  `CertiLean.CompCert.V318.Concrete.Runtime.ApplicationsKeepUnreached.applyClosure_erased,
  `CertiLean.CompCert.V318.Concrete.Runtime.TaggedApart.applyClosure_erased,
  -- entry premises that survive a jump with a growing frontier
  `CertiLean.CompCert.V318.Concrete.Runtime.KeepsJump.up,
  `CertiLean.CompCert.V318.Concrete.Runtime.KeepsJumpUp.and,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedClosureHeapRelation.keepsJumpUp,
  -- constructor spines: the fields at given positions of a constructor value are constructor values
  `CertiLean.CompCert.V318.Concrete.Runtime.SpineConstructors.objectTag,
  `CertiLean.CompCert.V318.Concrete.Runtime.SpineConstructors.projection,
  `CertiLean.CompCert.V318.Concrete.Runtime.SpineConstructors.of_payloads,
  `CertiLean.CompCert.V318.Concrete.Runtime.SpineConstructors.of_heap_eq,
  `CertiLean.CompCert.V318.Concrete.Runtime.SpineConstructors.increment,
  `CertiLean.CompCert.V318.Concrete.Runtime.SpineConstructors.of_reached,
  `CertiLean.CompCert.V318.Concrete.Runtime.SpineConstructors.of_shapesOf,
  `CertiLean.CompCert.V318.Concrete.Runtime.SpineConstructors.release,
  `CertiLean.CompCert.V318.Concrete.Runtime.SpineConstructors.applyClosure,
  `CertiLean.CompCert.V318.Concrete.Runtime.SpineConstructors.caseTagBounded,
  `CertiLean.CompCert.V318.Concrete.Runtime.SpineConstructors.of_treeHolds,
  `CertiLean.Runtime.ReferenceDecrement.release_of_unknown,
  -- applications of calls that keep the payloads of what the further values of the caller reach
  `CertiLean.Runtime.Increments.keepsPayloads,
  `CertiLean.Runtime.Reaches.of_payloads,
  `CertiLean.Runtime.SynchronousRelease.keepsPayloads,
  `CertiLean.CompCert.V318.Concrete.Runtime.MatchedApplyClosure.keepsFrameShapes,
  `CertiLean.CompCert.V318.Concrete.Runtime.ReleasingWordCalls.keepsFrameShapes,
  `CertiLean.CompCert.V318.Concrete.Runtime.SpineConstructors.applyClosure_erased,
  -- spine values of the locals of a body
  `CertiLean.CompCert.V318.Concrete.Runtime.LocalsSpines.nil,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocalsSpines.mono,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocalsSpines.caseTagBounded,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocalsSpines.objectTag,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocalsSpines.of_reads,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocalsSpines.write,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocalsSpines.write_spine,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocalsSpines.projection,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocalsSpines.write_of_spines,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocalsSpines.projection_of_mem,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocalsSpines.increment,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocalsSpines.release,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocalsSpines.applyClosure_erased,
  -- spine values across a call
  `CertiLean.EvalArgs.exists_arg_of_mem_zip,
  `CertiLean.CompCert.V318.Concrete.Runtime.ParametersSpines.of_evalArgs,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocalsSpines.of_bindParams,
  -- spine values of the live locals of a body
  `CertiLean.CompCert.V318.Concrete.Runtime.LiveSpines.of_localsSpines,
  `CertiLean.CompCert.V318.Concrete.Runtime.LiveSpines.caseTagBounded,
  `CertiLean.CompCert.V318.Concrete.Runtime.LiveSpines.objectTag,
  `CertiLean.CompCert.V318.Concrete.Runtime.LiveSpines.mono,
  `CertiLean.CompCert.V318.Concrete.Runtime.LiveSpines.of_reads,
  `CertiLean.CompCert.V318.Concrete.Runtime.SpineConstructors.of_constructors,
  `CertiLean.CompCert.V318.Concrete.Runtime.LiveSpines.of_constructors,
  `CertiLean.CompCert.V318.Concrete.Runtime.LiveSpines.write,
  `CertiLean.CompCert.V318.Concrete.Runtime.LiveSpines.projection,
  `CertiLean.CompCert.V318.Concrete.Runtime.LiveSpines.increment,
  `CertiLean.CompCert.V318.Concrete.Runtime.LiveSpines.release,
  `CertiLean.CompCert.V318.Concrete.Runtime.LiveSpines.applyClosure_erased,
  `CertiLean.CompCert.V318.Concrete.Runtime.ParametersSpines.of_liveSpines,
  `CertiLean.CompCert.V318.Concrete.Runtime.spinesPassed_sound,
  `CertiLean.CompCert.V318.Concrete.Runtime.ParametersSpines.of_spinesPassed,
  `CertiLean.CompCert.V318.Concrete.Runtime.spinesProjected_sound,
  `CertiLean.CompCert.V318.Concrete.Runtime.ParametersSpines.keptSpines,
  `CertiLean.CompCert.V318.Concrete.Runtime.spinesCovered_sound,
  `CertiLean.CompCert.V318.Concrete.Runtime.LiveSpines.of_enter,
  `CertiLean.Source.closedCall_transfer,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedValueRelation.rename,
  `CertiLean.CompCert.V318.Concrete.Runtime.BlockAllocation.ArgumentsRelation.compactCell,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsReady.expandCell,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedClightCallRun.expandCell,
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedValueType.of_rename,
  `CertiLean.Runtime.closedCall_ignoresLocals,
  `CertiLean.Source.Model.prim_ignoresLocals,
  `CertiLean.Source.Model.prims_closeCallsAt_ignoresLocals,
  `CertiLean.Source.Model.prims_closeCallsAt_compactCallAt,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedClightCallRun.ofSameHeap,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedClightCallRun.ofCompactCall,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetCellFact.cellEdges,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetCellFact.eraseCell,
  `CertiLean.Runtime.Heap.ownedCountUpTo_compactCell,
  `CertiLean.Runtime.State.compactCell_heapOwnedCount,
  `CertiLean.Source.Ownership.Invariant.ChildrenPresent.compactCell,
  `CertiLean.Source.Ownership.Invariant.Entry.compactCell,
  `CertiLean.Runtime.State.CascadeHeap.compactCell,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsFit.compactCell,
  `CertiLean.CompCert.V318.Concrete.Runtime.ParametersTyped.rename,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetCellFact.toFrame,
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredCallRuns.runAround,
  `CertiLean.Runtime.CallImages.toBase,
  `CertiLean.Runtime.CallImages.succ,
  `CertiLean.Runtime.CallImages.le,
  `CertiLean.Runtime.CallImages.of_step,
  `CertiLean.Runtime.closedCall_callImages,
  `CertiLean.Source.Model.prims_closeCallsAt_callImages,
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredCallRuns.runImages,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetCellFact.away,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetCellFact.call,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetReuseEntryHeld.call,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedShapedModuleCallRefines.cons_of_letsAll,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedShapedModuleCallRefines.wrapper_of_readyCallee_cons,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedShapedReady.countedShapedModuleCallRefines_of_bodies,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedShapedCallRefines.moduleCallRefines_of_nonvoid,
  `CertiLean.EndToEnd.Closing.Input.countedShapedModuleCallRefines_of_validateCountedShapedMember,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetCellFact.cellOut,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetCellFact.arguments,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedResetCallsRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.JumpStructuralEnvironment.countedCoveredResetCallsJoinRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.resetCallLets_sound,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetReuseEntryHeld.writeOwned,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedHeldBoxedScalarRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedResetBodyRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.resetBodyLets_sound,
  `CertiLean.CompCert.V318.Concrete.Runtime.countedBodiesRefineShaped_of_members,
  `CertiLean.EndToEnd.Closing.Input.countedShapedModuleCallRefines_of_members_linked,
  `CertiLean.EndToEnd.Closing.Input.LineCalleeReady.exists_countedShapedCallee,
  -- The counted claim of a module of bodies with self tail calls and checked drops over a table of
  -- calls (Runtime/Contract/CountedDropsMembers.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.SelfTailCallee.countedMembersCallRefinesAtCalls,
  -- The members of a module with self tail calls, checked drops and calls of the `Nat` table
  -- (Runtime/Contract/CountedDropsModuleTails.lean)
  `CertiLean.EndToEnd.Closing.Input.countedDropsModuleTailsCallRefinesOverNats,
  -- The drops claim of a module whose bodies have self tail calls, with the Nat arithmetic and the
  -- calls of the `Nat` table (Tactic/Header/NatCallDropsModule.lean)
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.countedDropsNatCallModuleTailsCallRefines_linked,
  -- The `let`s of a module with deep sets over a table of calls (Runtime/Contract/DeepSets.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.deepSetsModule_deepFieldLetsWith,
  -- The claim of a module of bodies with self tail calls, checked drops and deep sets over a table
  -- of calls (Runtime/Contract/DeepSetsTail.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.SelfTailCallee.deepSetsMembersCallRefinesAtCalls,
  -- The members of a module with self tail calls, checked drops, deep sets and calls of the `Nat`
  -- table (Runtime/Contract/CountedDropsModuleTails.lean)
  `CertiLean.EndToEnd.Closing.Input.deepSetsModuleTailsCallRefinesOverNats,
  -- The calls of the `Int` arithmetic under the counts at every ghost of the route
  -- (Tactic/Header/IntArithCounted.lean)
  `CertiLean.Tactic.Header.IntArithRun.clightCallRunAt_withCountsRoute,
  `CertiLean.Tactic.Header.IntArithRun.withCountsCallRunAt_retainingRoute,
  `CertiLean.Tactic.Header.IntArithRun.SliceCore.withCountsCallRunAtRoute,
  `CertiLean.Tactic.Header.IntArithRun.callsRefineAt_selected_withCountsRoute,
  -- The primitive calls of a module with count steps and the `Int` arithmetic at every ghost of the
  -- route (Tactic/Header/NatArithDropsModule.lean, Tactic/Header/IntArithDropsModule.lean)
  `CertiLean.EndToEnd.Closing.Input.callsRefineAt_contractModuleFunctions_or,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.countedIntArithPrimitivesRefineAt,
  -- The members of a module with checked drops and the `Int` arithmetic
  -- (Tactic/Header/IntArithDropsModule.lean)
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.countedDropsIntArithModuleCallRefines_linked,
  -- The closure blocks up to a return, outside the laws of `TieKeeps`
  -- (CertiLean/Simulation/Concrete/Closure/Return.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedClosureHeapRelation.of_preservesExistingBlocks,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedClosureHeapRelation.write_of_assignLocation,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedClosureHeapRelation.freeList,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedClosureHeapRelation.of_heap_eq,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedClosureHeapRelation.allocateConstructor,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsReady.freeList,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureCountedRecursiveWith.returnAt,
  -- the closure cases at every result relation, with `return` and scalar literals
  -- (Simulation/Concrete/Closure/ObjTag.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureCasesReadyOn.write_fact,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureCasesReadyOn.closureCountedRecursiveAt,
  -- The entry facts of a closure call over a callee that cases on parameters of any object kind
  -- (CertiLean/Simulation/Concrete/Closure/KindedEntry.lean)
  `CertiLean.Simulation.Concrete.Heap.ParametersShaped.caseTagBounded,
  `CertiLean.CompCert.V318.Concrete.Runtime.HeapImage.otherHeaders,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureCasesReadyOn.closureCountedCallRunToShaped,
  -- Spine arguments from tree shapes
  -- (CertiLean/Simulation/Concrete/Closure/SpineShaped.lean)
  `CertiLean.Simulation.Concrete.Heap.ParametersShaped.parametersSpines,
  -- The warm contract claim of a shaped body that reads statics and once cells
  -- (CertiLean/Runtime/Contract/WarmShaped.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.GeneratedCallee.warmShapedCallRefinesAt,
  -- The warm contract claim of a shaped body at the inline-closure header
  -- (CertiLean/Runtime/Contract/HeaderWarmShaped.lean)
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.headerContractWarmShapedCallRefines_linked,
  -- The warm contract claim at every claim other than `live`
  -- (CertiLean/Runtime/Contract/HeaderWarmShaped.lean)
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.headerContractWarmShapedHeadersCallRefines_linked,
  -- Reset blocks whose field reads are interleaved with scalar field reads
  -- (Simulation/Concrete/Body/CoveredScalarJoinsCheck.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.checkScalarResetPrefix_sound,
  `CertiLean.CompCert.V318.Concrete.Runtime.checkScalarReset_sound,
  -- A nonpersistent `inc` before covered join points
  -- (Simulation/Concrete/Body/CoveredJoinsCheck.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.ObjectsTagged.increment,
  `CertiLean.Runtime.Increment.caseTag?_eq,
  `CertiLean.CompCert.V318.Concrete.Runtime.AltSelected.increment,
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarJoinsFact.increment,
  -- A nonpersistent single `dec` before covered join points
  -- (Simulation/Concrete/Body/CoveredJoinsCheck.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.selectedBy_chosen,
  `CertiLean.Runtime.State.CountErasure.caseTag?_eq,
  `CertiLean.CompCert.V318.Concrete.Runtime.ObjectTagDiscriminant.of_countErasure,
  `CertiLean.Simulation.Concrete.Heap.ObjectShape.Holds.constructor_of_countErasure,
  `CertiLean.CompCert.V318.Concrete.Runtime.AltSelected.of_countErasure,
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredFact.present,
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredFact.decrement,
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarJoinsFact.ownedJoinsFact,
  `CertiLean.CompCert.V318.Concrete.Runtime.OwnedJoinsFact.select,
  `CertiLean.CompCert.V318.Concrete.Runtime.OwnedJoinsFact.objectLocalsBoxed,
  `CertiLean.CompCert.V318.Concrete.Runtime.OwnedJoinsFact.decrement,
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredJoinsReady.of_checkOn,
  -- Object field reads before covered join points, with the field layouts of the locals read
  -- (Simulation/Concrete/Body/CoveredJoinsCheck.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.FieldShapes.write,
  `CertiLean.CompCert.V318.Concrete.Runtime.FieldShapes.shapeStep,
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarJoinsFact.write_field,
  `CertiLean.CompCert.V318.Concrete.Runtime.ownedBigCallRefinesFromAtPrims_of,
  `CertiLean.CompCert.V318.Concrete.Runtime.checkOwnedBigOn_eq_incOn,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyProfile.incrementHeader_of_ownedBig,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodyModule.ownedCallWithRoom_sound,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.countedDropsOwnedBigCallRefinesFrom_linked,
  `CertiLean.EndToEnd.Closing.Input.countedShapedCallRefines_of_validateCountedShapedTails_member,
  -- the closing theorem of a call-free counted body with object `cases` and scalar field reads
  -- (EndToEnd/Closing/CountedScalarShaped.lean)
  `CertiLean.EndToEnd.Closing.Input.countedScalarShapedCallRefines_of_validateCountedScalarShaped,
  -- the module route of a counted body with object `cases` and scalar field reads
  -- (EndToEnd/Closing/CountedScalarShapedModule.lean)
  `CertiLean.EndToEnd.Closing.Input.countedScalarShapedModuleCallRefines_of_members_linked,
  `CertiLean.CompCert.V318.Concrete.Runtime.SelfTailCallee.countedShapedCallRefinesAt_member,
  -- the runs of the closed calls of a self tail callee certified by the closure cases
  -- (Simulation/Concrete/Closure/Restart.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.keptArguments_sublist,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureCasesReadyOn.startRunsAt,
  -- the run and the shaped call refinement of a joined callee whose `let`s are calls, projections
  -- or unboxes (Simulation/Concrete/Jump/ShapedCallsRun.lean), and the shaped join route at the
  -- inline-closure header with these `let`s (EndToEnd/Closing/JoinShapedCalls.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.JoinedCallee.callRun_of_shapedStepsCheck,
  `CertiLean.CompCert.V318.Concrete.Runtime.JoinedCallee.shapedStepsRefines,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.joinShapedStepsRefines_linked,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.joinShapedDataRefines_linked,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.headerContractShapedCallRefines_member,
  -- The bodies of the functions that build a `Name` (Program/Ground/NameBodies.lean) and the
  -- closed calls of programs that define them (Program/Ground/SourceCalls.lean)
  `CertiLean.EmitC.ToClight.stuckCode_not_returned,
  `CertiLean.EmitC.ToClight.groundOf?_nameChain,
  `CertiLean.EmitC.ToClight.bindLocals_holds,
  `CertiLean.EmitC.ToClight.nameBodyIn_of_stuck,
  `CertiLean.EmitC.ToClight.nameBodyIn_of_chain,
  `CertiLean.EmitC.ToClight.noStepCheck_absent,
  `CertiLean.EmitC.ToClight.nameStepsIn_closedCall_of_bodies,
  `CertiLean.EmitC.ToClight.groundSource_of_lookup_names,
  -- the shaped join route with object `cases`, calls and scalar or `size_t` field reads at
  -- `ScalarHeapReady` (EndToEnd/Closing/JoinShapedReads.lean)
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.joinShapedReadsRefines_linked,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.joinShapedReadsRefines_header,
  -- the comparisons of `NatComparison` under the invariant of the counted closure runs
  -- (Runtime/Contract/ClosureCompare.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatComparison.closureCallRunAt,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatComparison.closureCallsRefineAt,
  `CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatComparison.closureCallRunAt_mpzTied,
  `CertiLean.CompCert.V318.Concrete.Runtime.MpzGhost.keepsErase,
  `CertiLean.CompCert.V318.Concrete.Runtime.MpzGhost.Framed.keepsFree,
  `CertiLean.CompCert.V318.Concrete.Runtime.MpzTied.of_heap_eq,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.closurePrimitivesRefineAt,
  -- the shapes and field shapes of the arguments of a covered body with join points at its entry
  -- (Simulation/Concrete/Body/CoveredJoinsCheck.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.bindParams_shapes,
  `CertiLean.CompCert.V318.Concrete.Runtime.FieldShapes.of_imageArguments,
  -- the typed claim of the shaped route: values of the constructors of the parameter types have
  -- the parameter shapes (EndToEnd/Closing/Typed.lean)
  `CertiLean.Simulation.Concrete.Heap.ConstructorLayout.Represents.holds,
  `CertiLean.Simulation.Concrete.Heap.ParametersRepresent.shaped,
  `CertiLean.Source.Claim.Represent.layout_represents,
  `CertiLean.CompCert.V318.Concrete.Runtime.ShapedModuleCallRefines.typed,
  `CertiLean.CompCert.V318.Concrete.Runtime.ShapedCallRefines.typed,
  -- the typed claim of the counted shaped route (EndToEnd/Closing/CountedTyped.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedShapedModuleCallRefines.typed,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedShapedCallRefines.typed,
  -- the typed claims of the shaped route with parameter claims (EndToEnd/Closing/ClaimedTyped.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.FieldShapedCallRefines.typed,
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarShapedCallRefinesWith.typed,
  -- the run of a direct initialization `name = initializer();` of a module initializer
  -- (Simulation/Init/DirectInitialize.lean)
  `CertiLean.EmitC.InitializationClight.directInitialize_lowering,
  `CertiLean.EmitC.InitializationClight.directInitializeClight_steps,
  `CertiLean.EmitC.InitializationClight.directInitializeClight_run,
  `CertiLean.EmitC.InitializationClight.directInitializePrefix,
  -- statement prefixes in sequence, and the direct initializations of a list of statics as one
  -- prefix (Simulation/Init/Sequence.lean)
  `CertiLean.EmitC.SemanticBridge.StatementPrefixExecution.append,
  `CertiLean.EmitC.InitializationClight.DirectInitializationsRun.statementPrefix,
  -- a direct initialization of a static extends the initializer runs, and the call claim after
  -- the initializer runs (EndToEnd/Closing/InitAssign.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.OnceColdRuntimeLayer.InitSilent.callReturn,
  `CertiLean.CompCert.V318.Concrete.Runtime.InitializerRun.cons_of_directInitializeRun,
  `CertiLean.CompCert.V318.Concrete.Runtime.InitializerRun.cons_of_directInitialize,
  `CertiLean.EndToEnd.StaticCallRefinesAt.initialized,
  -- the direct initializations of a list of statics, run (EndToEnd/Closing/InitSequence.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.InitializerRun.directInitializations,
  -- the local statements of a module initializer that are direct initializations
  -- (Simulation/Init/DirectLocals.lean)
  `CertiLean.EmitC.InitializationRemainderExecution.directLocalStatements,
  -- the base allocation-witness lookups, derived through `FunctionEntry1LocalAllocation.elim`
  -- the laws of the join route at the counted entry premises and at the tie of a framed ghost
  -- (Runtime/Contract/JoinCounted.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.TieKeeps.joinLaws,
  `CertiLean.CompCert.V318.Concrete.Runtime.MpzGhost.Framed.joinLaws,
  -- the contract claim of the join route (EndToEnd/Closing/JoinContract.lean)
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.joinContractDataRefines_linked,
  -- the join claim over a runtime family and the Nat arithmetic claim of the join route
  -- (EndToEnd/Closing/JoinContract.lean, Tactic/Header/NatArithJoin.lean)
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.joinCallsRefinesOver,
  `CertiLean.EndToEnd.Closing.Input.closedCallsRefineAt_contractCellFunctionsOr,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.joinNatArithDataRefines_linked,
  `CertiLean.Runtime.SetGuard.All.counted,
  `CertiLean.Runtime.SetGuard.objectOf?_mem,
  `CertiLean.Runtime.State.CountedAt.keep,
  `CertiLean.Runtime.SetGuard.All.keep,
  `CertiLean.Runtime.State.KeepsCounted.refl,
  `CertiLean.Runtime.State.KeepsCounted.replaceObject,
  `CertiLean.Runtime.ConstructorAllocation.keepsCounted,
  `CertiLean.Runtime.SetTag.keepsCounted,
  `CertiLean.Runtime.ObjectSet.keepsCounted,
  `CertiLean.Runtime.USizeSet.keepsCounted,
  `CertiLean.Runtime.ScalarSet.keepsCounted,
  `CertiLean.Runtime.Increment.keepsCounted,
  `CertiLean.Runtime.EvalLet.keepsCounted,
  `CertiLean.Runtime.SetGuard.Holds.write,
  `CertiLean.Runtime.SetGuard.All.afterLet,
  `CertiLean.Runtime.SetGuard.All.isShared,
  `CertiLean.Runtime.SetGuard.All.constructor,
  `CertiLean.Runtime.SetGuard.All.select,
  `CertiLean.Runtime.setsGuardedAltList_mem,
  `CertiLean.Runtime.SetGuard.All.jump,
  `CertiLean.Runtime.JoinsReady.find,
  `CertiLean.Runtime.JoinsReady.insert,
  `CertiLean.Runtime.GuardedAt.letStep,
  `CertiLean.Runtime.GuardedAt.joinPoint,
  `CertiLean.Runtime.GuardedAt.jump,
  `CertiLean.Runtime.GuardedAt.cases,
  `CertiLean.Runtime.GuardedAt.objectSet,
  `CertiLean.Runtime.GuardedAt.usizeSet,
  `CertiLean.Runtime.GuardedAt.scalarSet,
  `CertiLean.Runtime.GuardedAt.setTag,
  `CertiLean.Runtime.GuardedAt.increment,
  `CertiLean.Runtime.GuardedAt.decrement,
  `CertiLean.Runtime.GuardedAt.delete,
  `CertiLean.Runtime.GuardedAt.write,
  `CertiLean.Runtime.GuardedAt.keep,
  `CertiLean.Runtime.GuardedAt.passScalarSet,
  `CertiLean.Runtime.GuardedAt.passUSizeSet,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.scalarSwitchSimulationSelected,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedScalarSwitchSelectedRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.CalleeBodyReadyWith.countedReturnRecursiveGuarded,
  `CertiLean.Exec.keepsCounted,
  `CertiLean.Runtime.Primitives.KeepsCounted.closedCall,
  `CertiLean.Source.Model.prims_keepsCounted,
  `CertiLean.Runtime.Primitives.KeepsCounted.withPartialApply,
  `CertiLean.Runtime.Primitives.KeepsCounted.withWarmCells,
  `CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.IncrementMemory.of_count_zero,
  `CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.exists_incrementMemory_of_encodes,
  -- the contract module route with checked drops over ground statics and once cells
  -- (Runtime/Contract/DropsOnceModule.lean)
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.countedDropsTablesModuleCallRefines_linked,
  -- the same route with calls of `Int.natAbs` (Tactic/Header/NatAbsDropsTables.lean)
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.countedDropsNatAbsTablesModuleCallRefines_linked,
  -- the same route with calls of `Int.natAbs` and of the Nat arithmetic primitives
  -- (Tactic/Header/NatAbsNatArithTables.lean)
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.countedDropsNatArithNatAbsTablesModuleCallRefines_linked,
  -- the same route with the `Int` arithmetic primitives (Tactic/Header/IntArithDropsTables.lean)
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.countedDropsIntArithTablesModuleCallRefines_linked,
  `CertiLean.EmitC.KeyTrie.lookup_bucket_ofList,
  `CertiLean.EndToEnd.Table.getIn_eq,
  -- the function table of a function section: its index, and its one-pass resolution, equal to the resolution of
  -- the tree before it (EmitC/Resolve.lean, tests/CertiLeanTest/EndToEnd/FunctionTableBefore185.lean)
  `CertiLean.EmitC.Resolve.FunctionTable.indexed_eq,
  `CertiLean.EmitC.Resolve.FunctionSection.context_functionInfo,
  -- the 21 bits of a source identifier's character code, written out below 128 (ToClight/LP64.lean)
  `CertiLean.EmitC.LP64ClightContext.appendIdentifierBits_add,
  `CertiLean.EmitC.LP64ClightContext.appendAscii_eq,
  `CertiLean.EmitC.LP64ClightContext.appendCode_eq,
  `CertiLean.EmitC.LP64ClightContext.appendIdentifierCharacter_eq,
  -- the initializer addresses looked up in a trie of the numbers of the defined identifiers (ToClight/Function.lean)
  `CertiLean.EmitC.ToClight.lookup_numbers_isNone,
  `CertiLean.EmitC.ToClight.unresolvedAddresses_eq_unresolvedAddressesByBits,
  -- the number of a positive identifier by its recursor, and the recursor compiled (CompCert/V318/PositiveNumber.lean)
  `CertiLean.CompCert.V318.Clight.Positive.rec_eq_recCompiled,
  `CertiLean.CompCert.V318.Clight.Positive.number_eq_toNat,
  -- the statics of a ground read looked up in a trie of their name keys (Program/Ground/Shapes.lean)
  `CertiLean.EmitC.ToClight.lookup_staticKeys,
  `CertiLean.EmitC.ToClight.lookup_staticPositions,
  `CertiLean.EmitC.ToClight.ShapeWord.ofWord_eq_ofWordByScan,
  -- sets of numbers in a trie, and the distinct members of a list in one pass (EmitC/NumberTrie.lean)
  `CertiLean.EmitC.KeyTrie.isSome_lookup_unitEntries,
  `CertiLean.EmitC.KeyTrie.hasNumber_ofNumbers,
  `CertiLean.EmitC.KeyTrie.hasNumber_ofList,
  `CertiLean.EmitC.KeyTrie.nodupStep_trie,
  `CertiLean.EmitC.KeyTrie.nodupStep_distinct,
  `CertiLean.EmitC.KeyTrie.nodupCheck_cons,
  `CertiLean.EmitC.KeyTrie.nodupCheck_eq_decide,
  -- the one-pass tests equal the tests of every two numbers (EndToEnd/Evaluation/Globals.lean)
  `CertiLean.EndToEnd.hasNumber_ofNumbers_eq_any,
  `CertiLean.EndToEnd.nodupCheck_eq_natNodupCheck,
  `CertiLean.EndToEnd.all_not_hasNumber_ofNumbers,
  -- a reset block of an owned local of an enclosing reset block, after its field reads
  -- (Simulation/Concrete/Heap/ResetHeldNested.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.HolderFields.write,
  `CertiLean.CompCert.V318.Concrete.Runtime.HolderFields.of_countErasure,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetPositions.write_holder,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetPositions.maskedBoxed,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetReuseEntryHeldCells.nestedEntry,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedHolderReadsRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedHolderFieldsReadsRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.JumpStructuralEnvironment.countedHeldNestedResetRecursive,
  -- the covered reset block whose body resets a field local
  -- (Simulation/Concrete/Heap/ResetHolderJoin.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.JumpStructuralEnvironment.countedCoveredResetHolderJoinRecursive,
  -- the base 32- and 64-bit word operations, equal to the `FixedWord` ones
  -- the base statements of the theorems over the word operations
  -- the base inclusion structures of six runtime layers
  -- (CertiLean/Runtime/Contract/HeaderWarmShapedInitial.lean)
  `CertiLean.EndToEnd.HeaderContractWarmShapedCallRefines.cellInitialRuns,
  -- (CertiLean/Runtime/Contract/HeaderWarmShapedInitial.lean)
  `CertiLean.EndToEnd.mpzTied_emptySourceAt,
  -- (CertiLean/Runtime/Contract/HeaderWarmShapedGround.lean)
  `CertiLean.EndToEnd.HeaderContractWarmShapedCallRefines.staticInitialRuns,
  -- (CertiLean/Runtime/Contract/HeaderWarmShapedGround.lean)
  `CertiLean.EndToEnd.GroundValueInitialWorld.persistent_values,
  -- (CertiLean/Runtime/Contract/WarmShapedTails.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.SelfTailCallee.warmShapedOnCallRefinesAt,
  -- (CertiLean/Runtime/Contract/HeaderWarmShapedTails.lean)
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.headerContractWarmShapedTailsCallRefines_linked,
  -- the check of a reset block whose body resets a field local of the reset local
  -- (Simulation/Concrete/Body/CoveredJoinsCheck.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.checkResetNested_sound,
  -- the layouts of a field local read before a reset block
  -- (Simulation/Concrete/Body/CoveredJoinsCheck.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetFieldsShaped.write_read,
  -- a `cases` on a byte emitted as an `if` whose arms keep their join points
  -- (Simulation/Concrete/Cases/IfJoins.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.scalarIfJoins,
  -- The covered claim of a wrapper of a body that begins with object `cases`, and the covered call
  -- `let` from the runs of its callee (EndToEnd/Closing/CoveredWrapper.lean,
  -- Simulation/Concrete/Heap/CoveredKeeping.lean)
  `CertiLean.EndToEnd.Closing.Input.coveredCasesWrapperRefines,
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredCasesEntryRefines.swap,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.coveredCallLetRecursiveOfRun,
  -- the call of a body that passes the joins check, from a caller state
  -- (EndToEnd/Closing/CoveredJoinsWrapper.lean)
  `CertiLean.EndToEnd.Closing.Input.joinsMemberCallReturn,
  -- the field shapes at the entry of a call and the field layouts check at no field layouts
  -- (EndToEnd/Closing/CoveredJoinsWrapper.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.FieldShapes.callEntry,
  `CertiLean.CompCert.V318.Concrete.Runtime.joinsLayoutsLinked_none,
  -- the call of a wrapper `let y := f ids; return y` from the runs of its callee
  -- (EndToEnd/Closing/CoveredJoinsWrapper.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.lower_callReturnOfRun,
  -- the covered claim of a wrapper of a joins member
  -- (EndToEnd/Closing/CoveredJoinsWrapper.lean)
  -- the check of a reset block whose body reads several fields of a held local and resets it
  -- (Simulation/Concrete/Body/CoveredJoinsCheck.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.checkResetHolder_sound,
  -- the field reads of a holder before its reset block
  -- (Simulation/Concrete/Body/HolderReadsCheck.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.holderBlock?_some,
  `CertiLean.CompCert.V318.Concrete.Runtime.holderReadsChecked_sound,
  `CertiLean.CompCert.V318.Concrete.Runtime.length_reorderedIndices,
  `CertiLean.CompCert.V318.Concrete.Runtime.map_eq_map_iff_forall_zip,
  `CertiLean.CompCert.V318.Concrete.Runtime.ResetPositions.of_perm,
  `CertiLean.CompCert.V318.Concrete.Runtime.HolderFields.of_shaped,
  -- the field reads of a holder with scalar field reads
  -- (Simulation/Concrete/Heap/HolderScalarReads.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.HolderScalarReads.ofReads,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedHolderScalarReadsRecursiveWith,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedHolderFieldsScalarReadsRecursiveWith,
  -- the check of the field reads of a holder with scalar field reads
  -- (Simulation/Concrete/Body/HolderScalarReadsCheck.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.holderScalarReadsChecked_sound,
  -- the scalar areas of the heap along count steps
  -- (Simulation/Concrete/Heap/ScalarHeapKeeps.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.ConstructorScalarRelation.store_int32_zero,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedConstructorScalarHeapRelation.insert_withReferences,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedConstructorScalarHeapRelation.store_int32_zero,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedConstructorScalarHeapRelation.increment,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedConstructorScalarHeapRelation.decrement,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedConstructorScalarHeapRelation.erase,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedConstructorScalarHeapRelation.release,
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarHeapReady.keepsIncrementZero,
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarHeapReady.keepsDecrement,
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarHeapReady.keepsRelease,
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarHeapReady.keepsErase,
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarHeapReady.keepsFree,
  -- the arms of the reset switch under a further entry premise
  -- (Simulation/Concrete/Heap/ResetArmsWith.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedReleasedPairRecursiveWith,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedReleasedFieldsRecursiveWith,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedMaskedFieldsRecursiveWith,
  -- the shape invariant through join points and jumps, and the shaped closed calls of a module
  -- whose bodies pass the join-aware shape check (Simulation/Concrete/Heap/ShapeJoins.lean)
  `CertiLean.Simulation.Concrete.Heap.HeapInvariant.execJoins,
  `CertiLean.Simulation.Concrete.Heap.closedCall_callsShapedJoins,
  `CertiLean.Simulation.Concrete.Heap.ModuleShaped.joins,
  `CertiLean.Simulation.Concrete.Heap.checkModuleJoins_sound,
  -- the claim over a body with join points under a restriction of its calls and the entry tie
  -- (EndToEnd/Closing/JoinWrapper.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.ShapedCallRefinesAt.moduleCallsRefineAt,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.joinRestrictedRefinesOver,
  -- shaped calls through join points, and the caller claim over a body with join points
  -- (Simulation/Concrete/Heap/ShapedCalls.lean, EndToEnd/Closing/JoinCaller.lean)
  `CertiLean.Simulation.Concrete.Heap.HeapInvariant.execJoins_shapedCalls,
  `CertiLean.CompCert.V318.Concrete.Runtime.BodiesRefineShapedWith.of_moduleJoins,
  `CertiLean.CompCert.V318.Concrete.Runtime.ShapedCallRefinesAt.shapedCallsRefineAt,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.joinCallerRefinesOver,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.joinHeaderCallerRefines,
  `CertiLean.EndToEnd.Closing.Input.coveredJoinsWrapperRefines,
  -- the values of the types of a type table and their shapes (Simulation/Concrete/Heap/TypeTable.lean)
  `CertiLean.Simulation.Concrete.Heap.ConstructorLayout.Matches.index_lt,
  `CertiLean.Simulation.Concrete.Heap.TypeTable.Holds.constructor,
  `CertiLean.Simulation.Concrete.Heap.TypeTable.Holds.tree,
  `CertiLean.Simulation.Concrete.Heap.TypeTable.Holds.treeAt,
  `CertiLean.Simulation.Concrete.Heap.TypeTable.Holds.fields,
  `CertiLean.Simulation.Concrete.Heap.TypeTable.Holds.shape,
  `CertiLean.Simulation.Concrete.Heap.ParametersOfTypes.shaped,
  -- the typed claim of the contract shaped route (EndToEnd/Closing/ContractTyped.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.ShapedCallRefinesAt.ofTypes,
  `CertiLean.EndToEnd.HeaderContractShapedCallRefines.typed,
  -- Counted simulations where only counted objects have writable count words
  `CertiLean.CompCert.V318.Concrete.Runtime.CalleeBodyReadyWith.countedReturnRecursiveAtGuarded,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.of_setsGuarded,
  `CertiLean.CompCert.V318.Concrete.Runtime.CalleeBodyReadyWith.closureReturnAtGuarded,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureBodyReadyOn.guardedRecursive,
  `CertiLean.Source.Model.closurePrims_keepsCountedSteps,
  `CertiLean.CompCert.V318.Concrete.Runtime.ReuseCellsFact.countedAt,
  -- the closure claims at the initial memory (EndToEnd/Closing/ClosureOwnedInitial.lean)
  `CertiLean.EndToEnd.ClosureHeapInitial.of_world,
  `CertiLean.EndToEnd.ModuleEntryClosureOwnedRefinesAt.initial,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.headerEntryClosureOwnedPapRefinesAt,
  `CertiLean.EndToEnd.ModuleEntryClosureCountedRefinesAt.initial,
  `CertiLean.CompCert.V318.Concrete.Runtime.checkScalarCasesWith_of_scalarJoins,
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredModule.scalarJoinsReturning_of_checkedWith,
  `CertiLean.EndToEnd.Closing.Input.coveredScalarJoinsModuleRefinesWith,
  `CertiLean.EndToEnd.Closing.Input.coveredScalarJoinsEntryRefinesWith,
  `CertiLean.EndToEnd.Closing.Input.coveredScalarJoinsMembersRefinesWith,
  `CertiLean.CompCert.V318.Concrete.Runtime.checkScalarJoinsOn_sound,
  `CertiLean.CompCert.V318.Concrete.Runtime.checkScalarCasesOn_sound,
  -- the per-format float bit operations of the tree before the float format class, and the
  -- statements over them
  -- the scalar stores at the head of a body (Simulation/Concrete/Body/HeadStores.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.headStores_sound,
  -- (Runtime/Contract/BigResults.lean)
  `CertiLean.Runtime.BigLet.of_results,
  `CertiLean.CompCert.V318.Concrete.Runtime.bigResult_closedCallOn,
  -- (Runtime/Contract/MarkedResults.lean)
  `CertiLean.Runtime.State.BigParams.append_of_fresh,
  `CertiLean.CompCert.V318.Concrete.Runtime.bigResult_closedCallAt,
  `CertiLean.CompCert.V318.Concrete.Runtime.bigResultMembersAt_sound,
  `CertiLean.CompCert.V318.Concrete.Runtime.unreadLets_sound,
  -- (Runtime/Contract/MarkedWarm.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.warmBigLetsModuleAt_bigLet,
  `CertiLean.CompCert.V318.Concrete.Runtime.markedWarmModule_sound,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.countedMarkedTablesModuleCallRefines_linked,
  `CertiLean.EndToEnd.Closing.mem_names_of_tablesStored,
  -- (Tactic/Header/IntArithMarkedTables.lean)
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.countedMarkedIntArithTablesModuleCallRefines_linked,
  -- (Runtime/Contract/DropsOnceModule.lean, at any precondition)
  `CertiLean.EndToEnd.countedDropsWarmModuleCallRefinesOn_of,
  `CertiLean.EndToEnd.Closing.Input.countedDropsTablesWarmOn_of,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.countedDropsTablesModuleCallRefinesOn_linked,
  -- the same route with the Nat and the `Int` arithmetic primitives
  -- (Tactic/Header/NatIntArithTables.lean)
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.countedDropsNatIntArithTablesModuleCallRefines_linked,
  -- the recursive step of a natural let at least UInt32.size (Simulation/Concrete/Let/BigNatStep.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.cstrNaturalLet,
  -- the string globals of a function whose string table lies in the final one
  `CertiLean.CompCert.V318.Concrete.Runtime.ErasedLetProgramEnvironment.literalStringGlobalAvailable,
  -- the string addresses of a function from an initial memory and the generated string names
  `CertiLean.CompCert.V318.Concrete.Runtime.ErasedLetProgramEnvironment.literalStringAddressAvailable,
  -- the recursive step of a natural let at least UInt32.size from the final string table
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.cstrNaturalLetOfFinal,
  -- the recursive step of a let of every natural literal over the lean_cstr_to_nat layer
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.natLiteralLet,
  -- the complete-program frame at a callee's entry and after a call that keeps the initialized blocks
  `CertiLean.CompCert.V318.Concrete.Global.ProgramMemoryBaseline.localFrameOfEntry,
  `CertiLean.CompCert.V318.Concrete.Global.ProgramLocalFrameBaseline.preserveReserved,
  -- the recursive step of a string-literal let over the literal layer
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.stringLet,
  -- the recursive step of a let of every natural or string literal
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.allocatingLiteralLet,
  -- the literal layers kept under further rules and inside the literal stack
  `CertiLean.CompCert.V318.Concrete.Runtime.CstrToNatRuntimeLayer.Includes.lift,
  `CertiLean.CompCert.V318.Concrete.Runtime.LiteralRuntimeLayer.includes_extend,
  -- a root frame whose reserved blocks cover the initial program memory, as a warm root
  `CertiLean.CompCert.V318.Concrete.Global.ProgramRooted.atInitial,
  `CertiLean.CompCert.V318.Concrete.Global.ProgramRooted.warmRoot,
  -- the literal let at such a root frame without an entry premise
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.allocatingLiteralLetRooted,
  -- the call claim after the initializers ran from the initial memory
  -- (EndToEnd/Closing/InitWorld.lean)
  `CertiLean.EndToEnd.StaticCallRefinesAt.initializedRefines,
  -- the initializer calls of statics whose initializers leave the source state unchanged
  -- (EndToEnd/Closing/InitWorld.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.InitializerCallsRun.of_initRefines,
  `CertiLean.EmitC.GeneratedMainSimulation.FunctionAllocation.nonempty,
  -- one allocation of a lowered function for generated `main` and the module initializer
  `CertiLean.EmitC.GeneratedMainSimulation.FunctionAllocation.ofMemoryLaws,
  `CertiLean.EmitC.GeneratedMainSimulation.FunctionAllocation.localAbsent,
  `CertiLean.EmitC.GeneratedMainSimulation.FunctionAllocation.block,
  `CertiLean.EmitC.GeneratedMainSimulation.FunctionAllocation.lookup,
  -- the call target of an initializer that the program defines (EndToEnd/Closing/InitWorld.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.DirectStatic.target_of_mem,
  -- the warm module route with ground statics and once cells, from the initial memory with the
  -- values of the cells stored (EndToEnd/Closing/WarmCellInitial.lean)
  `CertiLean.EndToEnd.Closing.WarmModuleCallRefinesAt.cellInitialRuns,
  `CertiLean.EndToEnd.Closing.Input.of_cellsApartCheck,
  -- the contract module route with ground statics and once cells, and with once reads only, from
  -- the initial memory with the values of the cells stored
  -- (Runtime/Contract/TablesCellInitial.lean)
  `CertiLean.EndToEnd.ContractWarmModuleCallRefinesOver.cellInitialRuns,
  `CertiLean.EndToEnd.ContractTablesModuleCallRefines.cellInitialRuns,
  `CertiLean.EndToEnd.ContractOnceModuleCallRefinesOver.tables,
  `CertiLean.EndToEnd.ContractOnceModuleCallRefinesOver.cellInitialRuns,
  `CertiLean.EmitC.Simulation.ArgReads.nonempty,
  `CertiLean.EndToEnd.ObjectInitRefines.of_callRefines,
  `CertiLean.EndToEnd.OnceObjectInitialRefines.of_cold,
  `CertiLean.EndToEnd.ObjectInitRefines.coldRead,
  `CertiLean.CompCert.V318.Concrete.Runtime.ConstructorReach.markPersistent,
  `CertiLean.Runtime.MarkPersistentRun.keepsReach,
  `CertiLean.EndToEnd.withOnceCells_cellsReach,
  `CertiLean.EndToEnd.constructorsCheck_reach_cold,
  `CertiLean.EndToEnd.constructorsCheck_keeps,
  `CertiLean.EndToEnd.constructorsCheck_keepsReach,
  `CertiLean.EndToEnd.ClosedInitRun.keepsReach,
  `CertiLean.EndToEnd.onceInitsAt_cold,
  -- the calls of Nat.sub beside the closure heap relation and the contract calls of the closure
  -- route (Tactic/Header/NatArithClosure.lean)
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.closureNatSubRefineAt,
  `CertiLean.Tactic.Header.NatArithRun.callsRefineAt_sub_closureHeap,
  `CertiLean.Runtime.Prim.natSub_object,
  `CertiLean.CompCert.V318.Concrete.Runtime.Prim.natSub_generatedValueType,
  `CertiLean.CompCert.V318.Concrete.Runtime.CallLetTarget.countedRunAbove,
  -- the Nat.sub let in front of a closure application of a checked module
  -- (Runtime/Contract/ClosureNatSubLet.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureOwnedBodyReady.natArithApply_ofCallLet,
  `CertiLean.CompCert.V318.Concrete.Runtime.ClosureOwnedBodyReady.natSubApply_of_check,
  -- the claim of the closure contract route with Nat.sub calls
  -- (Tactic/Header/NatArithClosureClaim.lean)
  `CertiLean.EndToEnd.Closing.Input.headerClosureNatRuntime,
  `CertiLean.EndToEnd.Closing.Input.headerClosureNatProfile,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.headerClosureNatRefineAt,
  -- closure applications beside big numbers (Simulation/Concrete/Closure/KeepBig.lean)
  `CertiLean.Runtime.ApplicationsKeepReadyBig.keepReady,
  `CertiLean.Runtime.applicationsKeepReadyBig_empty,
  `CertiLean.Runtime.applicationsKeepReadyBig_tagged,
  -- join bodies that call module members
  `CertiLean.CompCert.V318.Concrete.Runtime.JoinMemberLet.stepRecursiveAt,
  `CertiLean.CompCert.V318.Concrete.Runtime.JoinMemberCall.fap,
  `CertiLean.CompCert.V318.Concrete.Runtime.JoinMemberCall.check_sound,
  `CertiLean.CompCert.V318.Concrete.Runtime.JoinMemberCall.joinMemberLet,
  `CertiLean.CompCert.V318.Concrete.Runtime.JoinMemberCall.joinMemberLetAt,
  `CertiLean.CompCert.V318.Concrete.Runtime.JoinedCallee.memberRefinesAt,
  `CertiLean.CompCert.V318.Concrete.Runtime.JoinedCallee.memberShapedRefines,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.joinMembersRefines_linked,
  `CertiLean.EndToEnd.Closing.cellTarget_of_scalar,
  `CertiLean.EndToEnd.Closing.cellTargets_of_scalar,
  `CertiLean.EndToEnd.Closing.cellTarget_of_tagged,
  `CertiLean.EndToEnd.Closing.cellTargets_of_words,
  -- The Clight bodies of lean_byte_array_size, lean_array_get_core, lean_array_uget_borrowed and
  -- lean_array_fget_borrowed (Tactic/Header/ObjectSize.lean, ArrayGet.lean, ArrayFget.lean)
  `CertiLean.Tactic.Header.ObjectSize.callReturnsFrom_getSizeWord,
  `CertiLean.Tactic.Header.ObjectSize.callReturnsFrom_byteArraySize,
  `CertiLean.Tactic.Header.ArrayGet.slotOffset_toNat,
  `CertiLean.Tactic.Header.ArrayGet.callReturnsFrom_getCore,
  `CertiLean.Tactic.Header.ArrayGet.callReturnsFrom_ugetBorrowed,
  `CertiLean.Tactic.Header.ArrayGet.callReturnsFrom_ugetBorrowed_of_contract,
  `CertiLean.Tactic.Header.Unbox.UnboxCall.callsReturnFrom,
  `CertiLean.Tactic.Header.ArrayGet.callReturnsFrom_fgetBorrowed,
  `CertiLean.Tactic.Header.ArrayGet.callReturnsFrom_fgetBorrowed_of_contract,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.joinMembersRefines_header,
  -- The counted claims from the initial memory with its statics
  -- (CertiLean/EndToEnd/Closing/CountedStaticInitial.lean)
  `CertiLean.EndToEnd.entryCountedStaticInitialRuns_nil,
  `CertiLean.EndToEnd.EntryCountedRefines.staticInitialRuns,
  `CertiLean.EndToEnd.moduleEntryCountedStaticInitialRunsWith_nil,
  `CertiLean.EndToEnd.ModuleEntryCountedRefinesWith.staticInitialRuns,
  -- the count of a cell written into a local (Simulation/Concrete/Heap/ResetNested.lean)
  `CertiLean.Runtime.State.CountedAt.write_heap,
  -- the counted claims from the memories reached from the initial memory
  -- (EndToEnd/Closing/CountedReached.lean)
  `CertiLean.EndToEnd.CountedReachedRun.of_countedRun,
  `CertiLean.EndToEnd.EntryCountedRefines.reachedRuns,
  `CertiLean.EndToEnd.ModuleEntryCountedRefinesWith.reachedRuns,
  `CertiLean.EndToEnd.ModuleEntryCountedRefinesAt.reachedRuns,
  `CertiLean.EndToEnd.ModuleEntryCountedRefines.reachedRuns,
  -- the counted contract claims from the memories reached from the initial memory
  -- (EndToEnd/Closing/CountedContractReached.lean)
  -- The array claims over the function map linked with header rows
  -- (CertiLean/Tactic/Certify/ArrayClosing.lean, CertiLean/Tactic/Certify/ArrayCounted.lean)
  `CertiLean.EndToEnd.arrayModuleKnotRunWith,
  `CertiLean.EndToEnd.arrayModuleCallRunAt_linked,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.singletonCode,
  `CertiLean.EndToEnd.Closing.Input.notLinked_of_all,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.arrayCallRefines_linked,
  `CertiLean.EndToEnd.countedArrayModuleCallRunAt_linked,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.countedArrayCallRefines_linked,
  `CertiLean.Source.Model.Prim.leafCovered,
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredFact.leafCovered,
  `CertiLean.Source.Model.Prim.leafCovered_write,
  `CertiLean.Runtime.LeafCovered.move,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.coveredLeafDecCallRecursiveWith,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.coveredLeafIncRecursiveWith,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.coveredLeafProjectionLetRecursiveWith,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.coveredLeafConstructorLetRecursiveWith,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.coveredLeafNaturalLetRecursiveWith,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.coveredLeafScalarLiteralLetRecursiveWith,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.coveredLeafBoxedScalarLetRecursiveWith,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.coveredLeafUnboxLetRecursiveWith,
  -- The general data header build and its reference-count certificates
  `CertiLean.EmitC.GeneratedMain.DataRuntimeHeaderClight.releaseBoundaryCertificate_of_buildWith,
  `CertiLean.EmitC.GeneratedMain.DataRuntimeHeaderClight.exclusiveBoundaryCertificate_of_buildWith,
  `CertiLean.EndToEnd.CountedReachedRuns.of_contract,
  `CertiLean.EndToEnd.CountedReachedRuns.of_tied,
  `CertiLean.EndToEnd.CountedReachedRuns.of_drops,
  `CertiLean.EndToEnd.CountedReachedRuns.of_fields,
  `CertiLean.EndToEnd.CountedReachedRuns.of_array,
  `CertiLean.EndToEnd.ClosureEntryReached.routeTieAt,
  `CertiLean.EmitC.ExternalCallExecution.resultSteps,
  `CertiLean.EmitC.ExternalCallExecution.voidSteps,
  `CertiLean.EmitC.GeneratedMainSimulation.ResultIsOkLoweringData.nonempty,
  `CertiLean.EmitC.GeneratedMainSimulation.ResultIsOkLoweringData.entryBindings,
  `CertiLean.EmitC.Simulation.LocalBindingOrigin.capturedBinding_eq,
  `CertiLean.CompCert.V318.Concrete.Runtime.JoinBodyReadiness.empty,
  `CertiLean.CompCert.V318.Concrete.Runtime.JoinBodyReadiness.addVariable,
  `CertiLean.CompCert.V318.Concrete.Runtime.JoinBodyReadiness.addParams,
  `CertiLean.CompCert.V318.Concrete.Runtime.JoinBodyReadiness.restrict,
  `CertiLean.CompCert.V318.Concrete.Runtime.JoinBodyReadiness.insert,
  `CertiLean.EmitC.RuntimeRefinement.CapturedLocalReadWith.toTargetRead,
  `CertiLean.EmitC.ExternalFunctionExecution.Resolution.evaluation,
  `CertiLean.EmitC.ResolvedFundefTarget.ofProgramResolution,
  `CertiLean.EmitC.NamedVoidExternal.ofExternalFunction,
  `CertiLean.EmitC.InitializationSimulation.ReturnSkipIfLowering.finalState_eq_returnState,
  `CertiLean.EmitC.GeneratedMainSimulation.ofType_voidObjectArgumentFunction,
  `CertiLean.EmitC.VoidCallLowering.nonempty_of_resultCall,
  `CertiLean.EmitC.IfLowering.ofLowering,
  `CertiLean.EmitC.IfLowering.statement_ne_skip,
  `CertiLean.EmitC.lowerStatement_skip_eq,
  -- reset blocks nested at every depth (Simulation/Concrete/Heap/ResetNested.lean,
  -- ResetHolderHeldJoin.lean, ResetNestedChain.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.JumpStructuralEnvironment.countedCoveredResetNestedKeptRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.JumpStructuralEnvironment.countedCoveredResetNestedHeldReuseKeptRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.NestedResetSimulation.held,
  `CertiLean.CompCert.V318.Concrete.Runtime.NestedResetSimulation.holder,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedHolderFieldsReadsGuarded,
  `CertiLean.CompCert.V318.Concrete.Runtime.JumpStructuralEnvironment.countedCoveredResetHolderNestedJoinWith,
  -- the nested reset block with no held step, for all primitives (Simulation/Concrete/Heap/CoveredJoins.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredJoinsReadyWith.resetReuseNested,
  -- the ready premise of nested reset blocks at every depth
  -- (Simulation/Concrete/Heap/ResetNestedReady.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.NestedResetReady.simulation,
  -- the check of a reset block over a chain of nested reset blocks at every depth
  -- (Simulation/Concrete/Body/ResetChainCheck.lean, CoveredJoinsCheck.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.resetChain?_sound,
  `CertiLean.CompCert.V318.Concrete.Runtime.checkResetChain_sound,
  -- the contract claim of the join route with scalar field reads (EndToEnd/Closing/JoinContractReads.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.JoinLaws.withCountsAnd,
  `CertiLean.CompCert.V318.Concrete.Runtime.MpzGhost.Framed.scalarJoinLaws,
  `CertiLean.CompCert.V318.Concrete.Runtime.ScalarPrefix.premisedReadStepOf,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.joinCallsReadsRefinesOver,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.joinContractReadsDataRefines_linked,
  -- the contract claim of the join route with calls of module members (EndToEnd/Closing/JoinContractMembers.lean)
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.closedCallsRefineAt_contractCellModule,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.joinContractMembersRefines_linked,
  -- the contract claim of a module of inputs with join points at the kernel's checks (EndToEnd/Closing/JoinContractModule.lean)
  `CertiLean.EndToEnd.Closing.Input.joinContractMembersCheck_sound,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.joinContractMembersDataRefines_linked,
  `CertiLean.EndToEnd.intLiteral?_some,
  `CertiLean.EndToEnd.ClosedInitRun.of_intLiteral,
  `CertiLean.EndToEnd.ClosedInitRun.intLiteral,
  `CertiLean.EndToEnd.ObjectInitRefines.of_intLiteral,
  `CertiLean.CompCert.V318.Concrete.Runtime.MpzHeaders.keepsErase,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedDecKnownCallAtRecursiveWith,
  `CertiLean.Runtime.OwnedLocalsCovered.decrementKnownWith,
  `CertiLean.Runtime.LeafCovered.decrementKnown,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.coveredLeafDecKnownCallRecursiveWith,
  `CertiLean.Runtime.ReleaseReady.of_kindHeap,
  `CertiLean.Runtime.CallContractWith.imp,
  `CertiLean.Runtime.OwnedLocalsCovered.call_frameWith,
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredFact.decrement_kindHeap,
  `CertiLean.CompCert.V318.Concrete.Runtime.coveredArguments_of_owned,
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredRunReady.returnsAt,
  -- the once cells stored at the world of the initial memory, and the warm tables at the memory
  -- reached by those stores (EndToEnd/Closing/WarmCellInitial.lean, CellStaticReached.lean)
  `CertiLean.EndToEnd.Closing.Input.cellStores,
  `CertiLean.EndToEnd.ClosureCallerReady.storeReserved,
  `CertiLean.EndToEnd.Closing.Input.cellStaticReached,
  -- the counted drops claims with tables at the memories reached from an initial world with
  -- statics (EndToEnd/Closing/CountedStaticReached.lean)
  `CertiLean.EndToEnd.ClosureStaticReached.payload_ne,
  `CertiLean.EndToEnd.ClosureStaticReached.mpzTied,
  `CertiLean.EndToEnd.CountedStaticReachedRuns.of_drops,
  `CertiLean.EndToEnd.CountedStaticReachedRuns.of_dropsAt,
  -- the counted statics claims from the memories reached from an initial world with statics
  -- (EndToEnd/Closing/StaticsReached.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.CountsFit.allocate,
  `CertiLean.EndToEnd.ClosureStaticReached.countsFit,
  `CertiLean.EndToEnd.ClosureStaticReached.countsReady,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedClightCallReturnAt.staticReached,
  `CertiLean.CompCert.V318.Concrete.Runtime.StaticsCountedRefines.staticReached,
  `CertiLean.CompCert.V318.Concrete.Runtime.TaggedStaticsCountedRefines.staticReached,
  `CertiLean.CompCert.V318.Concrete.Runtime.CountedClightCallReturnAt.staticReachedOf,
  -- the claim of the read routes from the memories reached from an initial world with statics
  -- (EndToEnd/Closing/ReadReached.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredCallAbove.staticReached,
  `CertiLean.CompCert.V318.Concrete.Runtime.ReadCallRefines.staticReached,
  -- the scalar heap relation across a tag update and an object field store
  -- (Simulation/Concrete/Heap/SetTag.lean, Simulation/Concrete/Heap/ObjectSet.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedConstructorScalarHeapRelation.setTag,
  `CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedConstructorScalarHeapRelation.objectSet,
  -- covered bodies whose reset blocks jump to enclosing join points
  -- (Simulation/Concrete/Heap/CoveredJumps.lean; no route uses it yet)
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredJumpsReady.countedReturnRecursive,
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredJumpsReady.countedReturnRecursiveWith,
  -- the object cold call from one run of the initializer
  -- (CertiLean/Simulation/Concrete/Body/OnceColdRun.lean)
  `CertiLean.CompCert.V318.Concrete.Runtime.OnceColdRuntimeLayer.Call.cold_warm_of_run,
  `CertiLean.CompCert.V318.Concrete.Runtime.OnceColdRuntimeLayer.clight1OnceCold_callReturn_of_run,
  -- object initializers that read once cells, and the object once read from them
  -- (CertiLean/EndToEnd/Closing/OnceObjectReads.lean)
  `CertiLean.EndToEnd.InitRunsWith.of_onceInitRunsWith,
  `CertiLean.EndToEnd.InitRunsWith.of_callRefinesAt,
  `CertiLean.EndToEnd.InitRunsWith.initRun,
  `CertiLean.EndToEnd.InitRunsWith.objectCallReturn,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.onceObjectInitReadLet,
  `CertiLean.EndToEnd.Closing.Input.ObjectColdRead.locatedRunsWith,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.onceObjectInitRunsCallRefines,
  `CertiLean.EndToEnd.InitRunsWith.of_objectInitRefines,
  `CertiLean.EndToEnd.OnceCellsCallRefinesAt.cells,
  `CertiLean.EndToEnd.InitRunsWith.mono,
  `CertiLean.EndToEnd.InitRunsWith.of_cellsCallRefinesAt,
  `CertiLean.EndToEnd.Closing.Input.ObjectColdRead.chainRunsWith,
  `CertiLean.EndToEnd.CellsRun.keepsReach,
  `CertiLean.EndToEnd.KeepsReach.objectFacts,
  `CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.onceObjectNestedCallRefines,
  `CertiLean.EndToEnd.KeepsReach.of_intLiteral,
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredFact.bindParams_kindHeap,
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredModule.callContractWith,
  `CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.coveredKindCallLetRecursiveWith,
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredCallRunsKindAbove.none,
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredRunReady.leafRecursiveAbove,
  `CertiLean.CompCert.V318.Concrete.Runtime.CoveredRunReady.leafRecursiveAboveAt,
  ]

run_cmd do
  let env ← getEnv
  let missing := targets.filter fun name => !env.contains name
  unless missing.isEmpty do
    throwError "audit targets missing from the library: {missing}"
  CertiLean.Tactic.Axioms.assertAxioms targets
    CertiLean.Tactic.Axioms.defaultAllowed

end CertiLean.Audit.Axioms

#assert_axioms prefix CertiLean


-- Every excluded audit target must be absent from the public environment.
run_cmd do
  let env ← Lean.getEnv
  let excluded : Array Lean.Name := #[
    `CertiLeanTest.Before175.CertiLean.EndToEnd.Closing.LineReady.selfCallsReady,
    `CertiLeanTest.Before175.CertiLean.EndToEnd.Closing.PapCasesReady.selfCallsReady,
    `CertiLeanTest.Before175.CertiLean.EndToEnd.Closing.PapLineReady.selfCallsReady,
    `CertiLeanTest.Before175.CertiLean.EndToEnd.Closing.callArgumentsReady_of_variables,
    `CertiLeanTest.Before175.CertiLean.EndToEnd.Closing.selfCallReady_of_lineValueCheck,
    `CertiLeanTest.Before182.CertiLean.CompCert.V318.Concrete.Binary64.signed_cast_i16,
    `CertiLeanTest.Before182.CertiLean.CompCert.V318.Concrete.Binary64.signed_cast_i8,
    `CertiLeanTest.Before182.CertiLean.CompCert.V318.Concrete.Runtime.Clight1Literal.unsignedLessEqual_smallNatLimitWord,
    `CertiLeanTest.Before182.CertiLean.CompCert.V318.Concrete.Runtime.Contract.IntOfNat.unsignedLessEqual_ofNat,
    `CertiLeanTest.Before182.CertiLean.CompCert.V318.Concrete.Runtime.IsExclusive.equal_one,
    `CertiLeanTest.Before182.CertiLean.CompCert.V318.Concrete.Runtime.dataOffset_add_scaledOffset,
    `CertiLeanTest.Before182.CertiLean.CompCert.V318.Concrete.Runtime.emittedConstructorSizeAddition,
    `CertiLeanTest.Before182.CertiLean.CompCert.V318.Concrete.Runtime.emittedConstructorSizeMultiplication,
    `CertiLeanTest.Before182.CertiLean.CompCert.V318.Concrete.Runtime.evalConstructorObjectBytes_unique,
    `CertiLeanTest.Before182.CertiLean.CompCert.V318.Concrete.Runtime.evalConstructorTotalBytes_unique,
    `CertiLeanTest.Before182.CertiLean.CompCert.V318.Concrete.Runtime.scalarLocation_evalLValue,
    `CertiLeanTest.Before182.CertiLean.CompCert.V318.Concrete.Runtime.usizeLocation_evalLValue,
    `CertiLeanTest.Before182.CertiLean.CompCert.V318.Concrete.Scalar.boolValue_int,
    `CertiLeanTest.Before182.CertiLean.CompCert.V318.Concrete.Scalar.valueOfBool_not_equal_of_bool_canonical,
    `CertiLeanTest.Before182.CertiLean.CompCert.V318.Concrete.Word32.add_eq,
    `CertiLeanTest.Before182.CertiLean.CompCert.V318.Concrete.Word32.bitAnd_eq,
    `CertiLeanTest.Before182.CertiLean.CompCert.V318.Concrete.Word32.bitNot_eq,
    `CertiLeanTest.Before182.CertiLean.CompCert.V318.Concrete.Word32.bitOr_eq,
    `CertiLeanTest.Before182.CertiLean.CompCert.V318.Concrete.Word32.bitXor_eq,
    `CertiLeanTest.Before182.CertiLean.CompCert.V318.Concrete.Word32.div_eq,
    `CertiLeanTest.Before182.CertiLean.CompCert.V318.Concrete.Word32.equal_eq,
    `CertiLeanTest.Before182.CertiLean.CompCert.V318.Concrete.Word32.equal_one_zero,
    `CertiLeanTest.Before182.CertiLean.CompCert.V318.Concrete.Word32.equal_self,
    `CertiLeanTest.Before182.CertiLean.CompCert.V318.Concrete.Word32.mul_eq,
    `CertiLeanTest.Before182.CertiLean.CompCert.V318.Concrete.Word32.neg_eq,
    `CertiLeanTest.Before182.CertiLean.CompCert.V318.Concrete.Word32.rem_eq,
    `CertiLeanTest.Before182.CertiLean.CompCert.V318.Concrete.Word32.shiftLeftLong_eq,
    `CertiLeanTest.Before182.CertiLean.CompCert.V318.Concrete.Word32.shiftLeft_eq,
    `CertiLeanTest.Before182.CertiLean.CompCert.V318.Concrete.Word32.shiftRightLong_eq,
    `CertiLeanTest.Before182.CertiLean.CompCert.V318.Concrete.Word32.shiftRight_eq,
    `CertiLeanTest.Before182.CertiLean.CompCert.V318.Concrete.Word32.signedLessEqual_eq,
    `CertiLeanTest.Before182.CertiLean.CompCert.V318.Concrete.Word32.signedLess_eq,
    `CertiLeanTest.Before182.CertiLean.CompCert.V318.Concrete.Word32.signed_eq,
    `CertiLeanTest.Before182.CertiLean.CompCert.V318.Concrete.Word32.sub_eq,
    `CertiLeanTest.Before182.CertiLean.CompCert.V318.Concrete.Word32.unsignedLessEqual_eq,
    `CertiLeanTest.Before182.CertiLean.CompCert.V318.Concrete.Word32.unsignedLess_eq,
    `CertiLeanTest.Before182.CertiLean.CompCert.V318.Concrete.Word32.unsigned_eq,
    `CertiLeanTest.Before182.CertiLean.CompCert.V318.Concrete.Word64.add_eq,
    `CertiLeanTest.Before182.CertiLean.CompCert.V318.Concrete.Word64.add_ofNat,
    `CertiLeanTest.Before182.CertiLean.CompCert.V318.Concrete.Word64.bitAnd_eq,
    `CertiLeanTest.Before182.CertiLean.CompCert.V318.Concrete.Word64.bitNot_eq,
    `CertiLeanTest.Before182.CertiLean.CompCert.V318.Concrete.Word64.bitOr_eq,
    `CertiLeanTest.Before182.CertiLean.CompCert.V318.Concrete.Word64.bitXor_eq,
    `CertiLeanTest.Before182.CertiLean.CompCert.V318.Concrete.Word64.div_eq,
    `CertiLeanTest.Before182.CertiLean.CompCert.V318.Concrete.Word64.equal_eq,
    `CertiLeanTest.Before182.CertiLean.CompCert.V318.Concrete.Word64.mul_eq,
    `CertiLeanTest.Before182.CertiLean.CompCert.V318.Concrete.Word64.mul_ofNat,
    `CertiLeanTest.Before182.CertiLean.CompCert.V318.Concrete.Word64.mul_repr_nat,
    `CertiLeanTest.Before182.CertiLean.CompCert.V318.Concrete.Word64.mul_repr_signedIndex,
    `CertiLeanTest.Before182.CertiLean.CompCert.V318.Concrete.Word64.neg_eq,
    `CertiLeanTest.Before182.CertiLean.CompCert.V318.Concrete.Word64.rem_eq,
    `CertiLeanTest.Before182.CertiLean.CompCert.V318.Concrete.Word64.repr_eq,
    `CertiLeanTest.Before182.CertiLean.CompCert.V318.Concrete.Word64.shiftLeftInt_eq,
    `CertiLeanTest.Before182.CertiLean.CompCert.V318.Concrete.Word64.shiftLeft_eq,
    `CertiLeanTest.Before182.CertiLean.CompCert.V318.Concrete.Word64.shiftRightInt_eq,
    `CertiLeanTest.Before182.CertiLean.CompCert.V318.Concrete.Word64.shiftRight_eq,
    `CertiLeanTest.Before182.CertiLean.CompCert.V318.Concrete.Word64.signedLessEqual_eq,
    `CertiLeanTest.Before182.CertiLean.CompCert.V318.Concrete.Word64.signedLess_eq,
    `CertiLeanTest.Before182.CertiLean.CompCert.V318.Concrete.Word64.signed_eq,
    `CertiLeanTest.Before182.CertiLean.CompCert.V318.Concrete.Word64.sub_eq,
    `CertiLeanTest.Before182.CertiLean.CompCert.V318.Concrete.Word64.unsignedLessEqual_eq,
    `CertiLeanTest.Before182.CertiLean.CompCert.V318.Concrete.Word64.unsignedLess_eq,
    `CertiLeanTest.Before182.CertiLean.CompCert.V318.Concrete.Word64.unsigned_eq,
    `CertiLeanTest.Before182.CertiLean.Runtime.Header.Inline.UIntWidth.add_toUInt32,
    `CertiLeanTest.Before182.CertiLean.Runtime.Header.Inline.UIntWidth.complement_toUInt32,
    `CertiLeanTest.Before182.CertiLean.Runtime.Header.Inline.UIntWidth.land_toUInt32,
    `CertiLeanTest.Before182.CertiLean.Runtime.Header.Inline.UIntWidth.lor_toUInt32,
    `CertiLeanTest.Before182.CertiLean.Runtime.Header.Inline.UIntWidth.neg_toUInt32,
    `CertiLeanTest.Before182.CertiLean.Runtime.Header.Inline.UIntWidth.signedLessEqual_toUInt32,
    `CertiLeanTest.Before182.CertiLean.Runtime.Header.Inline.UIntWidth.signedLess_toUInt32,
    `CertiLeanTest.Before182.CertiLean.Runtime.Header.Inline.UIntWidth.sub_toUInt32,
    `CertiLeanTest.Before182.CertiLean.Runtime.Header.Inline.UIntWidth.xor_toUInt32,
    `CertiLeanTest.Before182.CertiLean.Tactic.Header.Checked.abs_steps,
    `CertiLeanTest.Before182.CertiLean.Tactic.Header.Checked.abs_words,
    `CertiLeanTest.Before182.CertiLean.Tactic.Header.Checked.neg_int,
    `CertiLeanTest.Before182.CertiLean.Tactic.Header.Checked.neg_long,
    `CertiLeanTest.Before182.CertiLean.Tactic.Header.Checked.signedLess_zero,
    `CertiLeanTest.Before182.CertiLean.Tactic.Header.Division.longMinimum_value,
    `CertiLeanTest.Before182.CertiLean.Tactic.Header.Division.longMinusOne_value,
    `CertiLeanTest.Before182.CertiLean.Tactic.Header.ISize.amount_exec,
    `CertiLeanTest.Before182.CertiLean.Tactic.Header.ISize.amount_steps,
    `CertiLeanTest.Before182.CertiLean.Tactic.Header.ISize.amount_toNat,
    `CertiLeanTest.Before182.CertiLean.Tactic.Header.ISize.shiftRight_return_exec,
    `CertiLeanTest.Before182.CertiLean.Tactic.Header.ISize.shiftRight_word,
    `CertiLeanTest.Before182.CertiLean.Tactic.Header.IntArith.div?_ofNat_tdiv,
    `CertiLeanTest.Before182.CertiLean.Tactic.Header.IntArith.edivCorrection_word,
    `CertiLeanTest.Before182.CertiLean.Tactic.Header.IntArith.emodCorrection_word,
    `CertiLeanTest.Before182.CertiLean.Tactic.Header.IntArith.emodFastPath_word,
    `CertiLeanTest.Before182.CertiLean.Tactic.Header.IntArith.equal_zero_ofNat_emod,
    `CertiLeanTest.Before182.CertiLean.Tactic.Header.IntArith.minimum_signedLessEqual,
    `CertiLeanTest.Before182.CertiLean.Tactic.Header.IntArith.rem?_ofNat_emod,
    `CertiLeanTest.Before182.CertiLean.Tactic.Header.IntArith.rem?_ofNat_tmod,
    `CertiLeanTest.Before182.CertiLean.Tactic.Header.IntArith.signedLessEqual_maximum,
    `CertiLeanTest.Before182.CertiLean.Tactic.Header.IntArithBig.int64Word_signedLessEqual_maximum,
    `CertiLeanTest.Before182.CertiLean.Tactic.Header.IntArithBig.minimum_signedLessEqual_int64Word,
    `CertiLeanTest.Before182.CertiLean.Tactic.Header.NatDivision.divRem?_ofNat,
    `CertiLeanTest.Before182.CertiLean.Tactic.Header.Shift.amount_eval,
    `CertiLeanTest.Before182.CertiLean.Tactic.Header.Shift.binary_add_int,
    `CertiLeanTest.Before182.CertiLean.Tactic.Header.Shift.binary_add_long,
    `CertiLeanTest.Before182.CertiLean.Tactic.Header.UInt16.add_toUInt32,
    `CertiLeanTest.Before182.CertiLean.Tactic.Header.UInt16.complement_toUInt32,
    `CertiLeanTest.Before182.CertiLean.Tactic.Header.UInt16.land_toUInt32,
    `CertiLeanTest.Before182.CertiLean.Tactic.Header.UInt16.lor_toUInt32,
    `CertiLeanTest.Before182.CertiLean.Tactic.Header.UInt16.neg_toUInt32,
    `CertiLeanTest.Before182.CertiLean.Tactic.Header.UInt16.signedLessEqual_toUInt32,
    `CertiLeanTest.Before182.CertiLean.Tactic.Header.UInt16.signedLess_toUInt32,
    `CertiLeanTest.Before182.CertiLean.Tactic.Header.UInt16.sub_toUInt32,
    `CertiLeanTest.Before182.CertiLean.Tactic.Header.UInt16.xor_toUInt32,
    `CertiLeanTest.Before182.CertiLean.Tactic.Header.UInt8.add_toUInt32,
    `CertiLeanTest.Before182.CertiLean.Tactic.Header.UInt8.complement_toUInt32,
    `CertiLeanTest.Before182.CertiLean.Tactic.Header.UInt8.land_toUInt32,
    `CertiLeanTest.Before182.CertiLean.Tactic.Header.UInt8.lor_toUInt32,
    `CertiLeanTest.Before182.CertiLean.Tactic.Header.UInt8.neg_toUInt32,
    `CertiLeanTest.Before182.CertiLean.Tactic.Header.UInt8.signedLessEqual_toUInt32,
    `CertiLeanTest.Before182.CertiLean.Tactic.Header.UInt8.signedLess_toUInt32,
    `CertiLeanTest.Before182.CertiLean.Tactic.Header.UInt8.sub_toUInt32,
    `CertiLeanTest.Before182.CertiLean.Tactic.Header.UInt8.xor_toUInt32,
    `CertiLeanTest.Before182.CertiLean.Tactic.Header.UIntType.binary_mul_uint32Type,
    `CertiLeanTest.Before182.CertiLean.Tactic.Header.UIntType.word32_one_mul,
    `CertiLeanTest.Before182.ClosureRuntimeLayer.includes_iff,
    `CertiLeanTest.Before182.ConstructorRuntimeLayer.includes_iff,
    `CertiLeanTest.Before182.FunctionEntry1LocalAllocation.localAbsent,
    `CertiLeanTest.Before182.FunctionEntry1LocalAllocation.localLookup,
    `CertiLeanTest.Before182.FunctionEntry1LocalAllocation.variableLookup,
    `CertiLeanTest.Before182.IsScalarRuntimeLayer.includes_iff,
    `CertiLeanTest.Before182.RefCountRuntimeLayer.includes_iff,
    `CertiLeanTest.Before182.ScalarBoxingRuntimeLayer.includes_iff,
    `CertiLeanTest.Before182.ScalarSetRuntimeLayer.includes_iff,
    `CertiLeanTest.Before183.CertiLean.EmitC.EntryPointClight.lowerFunction_zeroParameterMain,
    `CertiLeanTest.Before183.CertiLean.EmitC.EntryPointClight.mainDefinition_body_agree,
    `CertiLeanTest.Before183.CertiLean.EmitC.GeneratedMain.BodyLowering.ofChain,
    `CertiLeanTest.Before183.CertiLean.EmitC.GeneratedMain.SetupArgumentsLowering.ofLowering,
    `CertiLeanTest.Before183.CertiLean.EmitC.GeneratedMain.argumentVector_ne_void,
    `CertiLeanTest.Before183.CertiLean.EmitC.GeneratedMain.sourceBody_eq_mainDefinition,
    `CertiLeanTest.Before183.CertiLean.EmitC.GeneratedMainSimulation.ExitCodeExpressionLoweringData.ofLowering,
    `CertiLeanTest.Before183.CertiLean.EmitC.GeneratedMainSimulation.ObjectVoidCallLowering.ofLowering,
    `CertiLeanTest.Before183.CertiLean.EmitC.GeneratedMainSimulation.ResultIsOkLoweringData.ofLowering,
    `CertiLeanTest.Before183.CertiLean.EmitC.GeneratedMainSimulation.RunMainAssignmentLowering.ofLowering,
    `CertiLeanTest.Before183.CertiLean.EmitC.GeneratedMainSimulation.runAfterInitialization_declarationFree,
    `CertiLeanTest.Before183.CertiLean.EmitC.GeneratedMainSimulation.setupArguments_declarationFree,
    `CertiLeanTest.Before183.Scalar.compareWord32_eq,
    `CertiLeanTest.Before183.Scalar.compareWord64_eq,
    `CertiLeanTest.Before183.ofSignedness_surjective,
    `CertiLeanTest.Before184.CertiLean.CompCert.V318.Concrete.Binary32.ofWord32_eq,
    `CertiLeanTest.Before184.CertiLean.CompCert.V318.Concrete.Binary32.ofWord32_signed_int16,
    `CertiLeanTest.Before184.CertiLean.CompCert.V318.Concrete.Binary32.ofWord32_signed_int32,
    `CertiLeanTest.Before184.CertiLean.CompCert.V318.Concrete.Binary32.ofWord32_signed_int8,
    `CertiLeanTest.Before184.CertiLean.CompCert.V318.Concrete.Binary32.ofWord32_unsigned,
    `CertiLeanTest.Before184.CertiLean.CompCert.V318.Concrete.Binary32.ofWord32_unsigned_uint16,
    `CertiLeanTest.Before184.CertiLean.CompCert.V318.Concrete.Binary32.ofWord32_unsigned_uint8,
    `CertiLeanTest.Before184.CertiLean.CompCert.V318.Concrete.Binary32.ofWord64_eq,
    `CertiLeanTest.Before184.CertiLean.CompCert.V318.Concrete.Binary32.ofWord64_signed_int64,
    `CertiLeanTest.Before184.CertiLean.CompCert.V318.Concrete.Binary32.ofWord64_unsigned,
    `CertiLeanTest.Before184.CertiLean.CompCert.V318.Concrete.Binary32.ofWord64_unsigned_usize,
    `CertiLeanTest.Before184.CertiLean.CompCert.V318.Concrete.Binary32.toWord32_eq,
    `CertiLeanTest.Before184.CertiLean.CompCert.V318.Concrete.Binary32.toWord64_eq,
    `CertiLeanTest.Before184.CertiLean.CompCert.V318.Concrete.Binary64.ofWord32_eq,
    `CertiLeanTest.Before184.CertiLean.CompCert.V318.Concrete.Binary64.ofWord32_signed_int16,
    `CertiLeanTest.Before184.CertiLean.CompCert.V318.Concrete.Binary64.ofWord32_signed_int32,
    `CertiLeanTest.Before184.CertiLean.CompCert.V318.Concrete.Binary64.ofWord32_signed_int8,
    `CertiLeanTest.Before184.CertiLean.CompCert.V318.Concrete.Binary64.ofWord32_unsigned,
    `CertiLeanTest.Before184.CertiLean.CompCert.V318.Concrete.Binary64.ofWord32_unsigned_uint16,
    `CertiLeanTest.Before184.CertiLean.CompCert.V318.Concrete.Binary64.ofWord32_unsigned_uint8,
    `CertiLeanTest.Before184.CertiLean.CompCert.V318.Concrete.Binary64.ofWord64_eq,
    `CertiLeanTest.Before184.CertiLean.CompCert.V318.Concrete.Binary64.ofWord64_signed_int64,
    `CertiLeanTest.Before184.CertiLean.CompCert.V318.Concrete.Binary64.ofWord64_unsigned,
    `CertiLeanTest.Before184.CertiLean.CompCert.V318.Concrete.Binary64.ofWord64_unsigned_usize,
    `CertiLeanTest.Before184.CertiLean.CompCert.V318.Concrete.Binary64.toWord32_eq,
    `CertiLeanTest.Before184.CertiLean.CompCert.V318.Concrete.Binary64.toWord64_eq,
    `CertiLeanTest.Before184.CertiLean.CompCert.V318.Concrete.Word32.repr_eq,
    `CertiLeanTest.Before184.CertiLean.CompCert.V318.Concrete.Word64.mul_repr_nat,
    `CertiLeanTest.Before184.CertiLean.CompCert.V318.Concrete.Word64.mul_repr_signedIndex,
    `CertiLeanTest.Before184.CertiLean.CompCert.V318.Concrete.Word64.repr_eq,
    `CertiLeanTest.Before184.CertiLean.CompCert.V318.Concrete.Word64.repr_eq_offsetOfInt,
    `CertiLeanTest.Before184.CertiLean.EmitC.DeleteExecution.resolvedTarget_of_function_entry,
    `CertiLeanTest.Before184.CertiLean.EmitC.ScalarSetExecution.resolvedTarget_of_function_entry,
    `CertiLeanTest.Before184.CertiLean.EmitC.SetTagExecution.resolvedTarget_of_function_entry,
    `CertiLeanTest.Before184.CertiLean.EmitC.USizeSetExecution.resolvedTarget_of_function_entry,
    `CertiLeanTest.Before184.CertiLean.EmitC.UnreachableExecution.resolvedTarget_of_function_entry,
    `CertiLeanTest.Before184.CertiLean.Tactic.Header.Float.computes_ofInt16,
    `CertiLeanTest.Before184.CertiLean.Tactic.Header.Float.computes_ofInt32,
    `CertiLeanTest.Before184.CertiLean.Tactic.Header.Float.computes_ofInt64,
    `CertiLeanTest.Before184.CertiLean.Tactic.Header.Float.computes_ofInt8,
    `CertiLeanTest.Before184.CertiLean.Tactic.Header.Float.computes_ofUInt16,
    `CertiLeanTest.Before184.CertiLean.Tactic.Header.Float.computes_ofUInt32,
    `CertiLeanTest.Before184.CertiLean.Tactic.Header.Float.computes_ofUInt64,
    `CertiLeanTest.Before184.CertiLean.Tactic.Header.Float.computes_ofUInt8,
    `CertiLeanTest.Before184.CertiLean.Tactic.Header.Float.computes_ofUSize,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary32.add_eq,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary32.binary_eq,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary32.div_eq,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary32.equal_eq,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary32.equal_eq_beq,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary32.exponent_neg,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary32.exponent_quietNaN,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary32.greaterEqual_eq,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary32.greater_eq,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary32.isNaN_eq,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary32.lessEqual_eq,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary32.lessEqual_eq_le,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary32.less_eq,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary32.less_eq_lt,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary32.mantissa_neg,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary32.mantissa_quietNaN,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary32.model_add,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary32.model_binary,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary32.model_div,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary32.model_mul,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary32.model_neg,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary32.model_sub,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary32.mul_eq,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary32.neg_eq,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary32.notEqual_eq,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary32.ofBits_add,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary32.ofBits_div,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary32.ofBits_mul,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary32.ofBits_neg,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary32.ofBits_sub,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary32.ofWord32_signed_int16,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary32.ofWord32_signed_int32,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary32.ofWord32_signed_int8,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary32.ofWord32_unsigned,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary32.ofWord32_unsigned_uint16,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary32.ofWord32_unsigned_uint8,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary32.ofWord64_signed_int64,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary32.ofWord64_unsigned,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary32.ofWord64_unsigned_usize,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary32.ofWord_eq,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary32.quietNaN_eq,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary32.sign_neg,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary32.sub_eq,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary32.toWord_eq,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary32.truth_eq,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary32.unpack_neg,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary32.unpack_of_isNaN,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary32.unpack_quietNaN,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary64.add_eq,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary64.binary_eq,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary64.div_eq,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary64.equal_eq,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary64.equal_eq_beq,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary64.exponent_neg,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary64.exponent_quietNaN,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary64.greaterEqual_eq,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary64.greater_eq,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary64.isNaN_eq,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary64.lessEqual_eq,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary64.lessEqual_eq_le,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary64.less_eq,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary64.less_eq_lt,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary64.mantissa_neg,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary64.mantissa_quietNaN,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary64.model_add,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary64.model_binary,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary64.model_div,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary64.model_mul,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary64.model_neg,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary64.model_sub,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary64.mul_eq,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary64.neg_eq,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary64.notEqual_eq,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary64.ofBits_add,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary64.ofBits_div,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary64.ofBits_mul,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary64.ofBits_neg,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary64.ofBits_sub,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary64.ofWord32_signed_int16,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary64.ofWord32_signed_int32,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary64.ofWord32_signed_int8,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary64.ofWord32_unsigned,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary64.ofWord64_signed_int64,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary64.ofWord64_unsigned,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary64.ofWord64_unsigned_usize,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary64.ofWord_eq,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary64.quietNaN_eq,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary64.sign_neg,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary64.sub_eq,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary64.toWord_eq,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary64.truth_eq,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary64.unpack_neg,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary64.unpack_of_isNaN,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Binary64.unpack_quietNaN,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Scalar.compareBinary32_eq,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Scalar.compareBinary64_eq,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Scalar.evaluateBinary32_eq,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Scalar.evaluateBinary32_relocate,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Scalar.evaluateBinary64_eq,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Scalar.evaluateBinary64_relocate,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Scalar.evaluateWord32_eq,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Scalar.evaluateWord32_relocate,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Scalar.evaluateWord64_eq,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Scalar.evaluateWord64_relocate,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Scalar.nonPointer_of_evaluateBinary32,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Scalar.nonPointer_of_evaluateBinary64,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Scalar.nonPointer_of_evaluateWord32,
    `CertiLeanTest.Before185.CertiLean.CompCert.V318.Concrete.Scalar.nonPointer_of_evaluateWord64,
    `CertiLeanTest.Before185.CertiLean.EmitC.Resolve.resolveFunctionTable,
    `CertiLeanTest.Before185.CertiLean.EndToEnd.CallChain.calledExternals_eq,
    `CertiLeanTest.Before185.CertiLean.EndToEnd.Examples.getOr0_eq,
    `CertiLeanTest.Before185.CertiLean.EndToEnd.Examples.isSome'_eq,
    `CertiLeanTest.Before185.CertiLean.EndToEnd.WrapOf.calledExternals_eq,
    `CertiLeanTest.Before185.CertiLean.Tactic.Header.Float.computes_add,
    `CertiLeanTest.Before185.CertiLean.Tactic.Header.Float.computes_beq,
    `CertiLeanTest.Before185.CertiLean.Tactic.Header.Float.computes_decLe,
    `CertiLeanTest.Before185.CertiLean.Tactic.Header.Float.computes_decLt,
    `CertiLeanTest.Before185.CertiLean.Tactic.Header.Float.computes_div,
    `CertiLeanTest.Before185.CertiLean.Tactic.Header.Float.computes_mul,
    `CertiLeanTest.Before185.CertiLean.Tactic.Header.Float.computes_negate,
    `CertiLeanTest.Before185.CertiLean.Tactic.Header.Float.computes_ofInt16,
    `CertiLeanTest.Before185.CertiLean.Tactic.Header.Float.computes_ofInt32,
    `CertiLeanTest.Before185.CertiLean.Tactic.Header.Float.computes_ofInt64,
    `CertiLeanTest.Before185.CertiLean.Tactic.Header.Float.computes_ofInt8,
    `CertiLeanTest.Before185.CertiLean.Tactic.Header.Float.computes_ofUInt16,
    `CertiLeanTest.Before185.CertiLean.Tactic.Header.Float.computes_ofUInt32,
    `CertiLeanTest.Before185.CertiLean.Tactic.Header.Float.computes_ofUInt64,
    `CertiLeanTest.Before185.CertiLean.Tactic.Header.Float.computes_ofUInt8,
    `CertiLeanTest.Before185.CertiLean.Tactic.Header.Float.computes_ofUSize,
    `CertiLeanTest.Before185.CertiLean.Tactic.Header.Float.computes_sub,
    `CertiLeanTest.Before185.CertiLean.Tactic.Header.Float32.computes_add,
    `CertiLeanTest.Before185.CertiLean.Tactic.Header.Float32.computes_beq,
    `CertiLeanTest.Before185.CertiLean.Tactic.Header.Float32.computes_decLe,
    `CertiLeanTest.Before185.CertiLean.Tactic.Header.Float32.computes_decLt,
    `CertiLeanTest.Before185.CertiLean.Tactic.Header.Float32.computes_div,
    `CertiLeanTest.Before185.CertiLean.Tactic.Header.Float32.computes_mul,
    `CertiLeanTest.Before185.CertiLean.Tactic.Header.Float32.computes_negate,
    `CertiLeanTest.Before185.CertiLean.Tactic.Header.Float32.computes_sub,
    `CertiLeanTest.Before185.CertiLean.Tactic.Header.FloatCast.computes_cast,
    `CertiLeanTest.Before185.CertiLean.Tactic.Header.FloatCast.computes_cast_of,
    `CertiLeanTest.Before185.CertiLean.Tactic.Header.FloatCast.computes_cast_single,
    `CertiLeanTest.Before185.CertiLean.Tactic.Header.FloatCast.lessEqual_zero_of_notEqual,
    `CertiLeanTest.Before185.CertiLean.Tactic.Header.FloatCast.notEqual_self,
    `CertiLeanTest.Before185.CertiLean.Tactic.Header.FloatSingle.lessEqual_zero_ofSingle,
    `CertiLeanTest.Before185.CertiLean.Tactic.Header.FloatSingle.less_bound_ofSingle,
    `CertiLeanTest.Before185.CertiLean.Tactic.Header.FloatSingle.less_ofSingle,
    `CertiLeanTest.Before185.CertiLean.Tactic.Header.FloatSingle.less_ofSingle_iff,
    `CertiLeanTest.Before185.CertiLean.Tactic.Header.FloatSingle.model_nan32,
    `CertiLeanTest.Before185.CertiLean.Tactic.Header.FloatSingle.model_ofSingle,
    `CertiLeanTest.Before185.CertiLean.Tactic.Header.FloatSingle.model_ofSingle_infinity,
    `CertiLeanTest.Before185.CertiLean.Tactic.Header.FloatSingle.model_ofSingle_nan,
    `CertiLeanTest.Before185.CertiLean.Tactic.Header.FloatSingle.model_ofSingle_zero,
    `CertiLeanTest.Before185.CertiLean.Tactic.Header.FloatSingle.neg_less_ofSingle_iff,
    `CertiLeanTest.Before185.CertiLean.Tactic.Header.FloatSingle.notEqual_ofSingle,
    `CertiLeanTest.Before186.CertiLean.CompCert.V318.Concrete.Runtime.AllocationCapturedLocalRead.generatedLocalBindingCertificate_eq,
    `CertiLeanTest.Before186.CertiLean.CompCert.V318.Concrete.Runtime.AllocationCapturedLocalRead.lowerExpression,
    `CertiLeanTest.Before186.CertiLean.CompCert.V318.Concrete.Runtime.AllocationCapturedLocalRead.toGeneratedLocalRead_eq,
    `CertiLeanTest.Before186.CertiLean.CompCert.V318.Concrete.Runtime.AllocationJumpDestination.toLocalBindingOrigin_eq,
    `CertiLeanTest.Before186.CertiLean.CompCert.V318.Concrete.Runtime.AllocationJumpDestinationBoundary.toParameterOrigins_eq,
    `CertiLeanTest.Before186.CertiLean.CompCert.V318.Concrete.Runtime.GeneratedCallee.functionNames_eq,
    `CertiLeanTest.Before186.CertiLean.EmitC.GeneratedMainSimulation.ReturnResultErrorExecutionResources.branchTraces_eq,
    `CertiLeanTest.Before186.CertiLean.EmitC.GeneratedMainSimulation.ReturnResultErrorExecutionResources.traces_eq,
    `CertiLeanTest.Before186.CertiLean.EmitC.GeneratedMainSimulation.ReturnResultExitCodeExecutionResources.branchTraces_eq,
    `CertiLeanTest.Before186.CertiLean.EmitC.GeneratedMainSimulation.ReturnResultExitCodeExecutionResources.traces_eq,
    `CertiLeanTest.Before186.CertiLean.EmitC.GeneratedMainSimulation.ReturnResultNoExitExecutionResources.branchTraces_eq,
    `CertiLeanTest.Before186.CertiLean.EmitC.GeneratedMainSimulation.ReturnResultNoExitExecutionResources.traces_eq,
    `CertiLeanTest.Before186.CertiLean.EmitC.GeneratedMainSimulation.RunAfterInitializationSkippedExecutionResources.traces_eq,
    `CertiLeanTest.Before186.CertiLean.EmitC.GeneratedMainSimulation.RunAfterInitializationSuccessExecutionResources.branchTraces_eq,
    `CertiLeanTest.Before186.CertiLean.EmitC.GeneratedMainSimulation.RunAfterInitializationSuccessExecutionResources.traces_eq,
    `CertiLeanTest.Before186.CertiLean.EmitC.SemanticBridge.BasicBlockSimulation.selfTailCallFromStoreResources,
    `CertiLeanTest.Before186.CertiLean.EmitC.Simulation.JumpDestinationEmission.toLocalBindingOrigin_eq,
    `CertiLeanTest.Before186.CertiLean.EmitC.Simulation.JumpDestinationEmissionBoundary.toParameterOrigins_eq,
    `CertiLeanTest.Before186.CertiLean.Source.Classify.classify_clight,
    `CertiLeanTest.Before186.CertiLean.Source.ColorCode.colorCode_clight,
    `CertiLeanTest.Before186.CertiLean.Source.Mixed.mixed_clight,
    `CertiLeanTest.Before186.CertiLean.Source.Pick.pick_clight,
    `CertiLeanTest.Before187.Aliases.CertiLean.CompCert.V318.Concrete.Runtime.IOResult.Target.result_eq,
    `CertiLeanTest.Before187.Aliases.CertiLean.EmitC.Clight1.BoxCallExecution.NatArgumentExecution.converted,
    `CertiLeanTest.Before187.Aliases.CertiLean.EmitC.Clight1.BoxCallExecution.argumentExecution_eq,
    `CertiLeanTest.Before187.Aliases.CertiLean.EmitC.Clight1.BoxCallExecution.natArgumentExecution_eq,
    `CertiLeanTest.Before187.Aliases.CertiLean.EmitC.Clight1.BoxCallExecution.zeroLiteralSizeCastAvailable_eq,
    `CertiLeanTest.Before187.Aliases.CertiLean.EmitC.Clight1.LiteralCallExecution.unsignedArgumentExecution_eq,
    `CertiLeanTest.Before187.Aliases.CertiLean.EmitC.Clight1.ScalarBoxingHeader.boxSpec_eq,
    `CertiLeanTest.Before187.Aliases.CertiLean.EmitC.GeneratedMain.Clight1Execution.Setter.identifiers_eq,
    `CertiLeanTest.Before187.Aliases.CertiLean.EmitC.GeneratedMainRuntimeExecution.operation_eq,
    `CertiLeanTest.Before187.CertiLean.CompCert.V318.Concrete.Runtime.IOResult.RepresentationCertificate.ofCurrent_toCurrent,
    `CertiLeanTest.Before187.CertiLean.CompCert.V318.Concrete.Runtime.IOResult.RepresentationCertificate.toCurrent_ofCurrent,
    `CertiLeanTest.Before187.CertiLean.CompCert.V318.Concrete.Runtime.checkJoinsMember_eq,
    `CertiLeanTest.Before187.CertiLean.EmitC.Clight1.BoxCallExecution.CallAssignmentExecution.ofCurrent_toCurrent,
    `CertiLeanTest.Before187.CertiLean.EmitC.Clight1.BoxCallExecution.CallAssignmentExecution.rebaseContinuation_eq,
    `CertiLeanTest.Before187.CertiLean.EmitC.Clight1.BoxCallExecution.CallAssignmentExecution.steps,
    `CertiLeanTest.Before187.CertiLean.EmitC.Clight1.BoxCallExecution.CallAssignmentExecution.toCurrent_ofCurrent,
    `CertiLeanTest.Before187.CertiLean.EmitC.Clight1.BoxCallExecution.LiteralCallAssignmentExecution.ofCurrent_toCurrent,
    `CertiLeanTest.Before187.CertiLean.EmitC.Clight1.BoxCallExecution.LiteralCallAssignmentExecution.rebaseContinuation_eq,
    `CertiLeanTest.Before187.CertiLean.EmitC.Clight1.BoxCallExecution.LiteralCallAssignmentExecution.steps,
    `CertiLeanTest.Before187.CertiLean.EmitC.Clight1.BoxCallExecution.LiteralCallAssignmentExecution.toCurrent_ofCurrent,
    `CertiLeanTest.Before187.CertiLean.EmitC.Clight1.InternalExecution.BinaryCallReturnExecution.callee_eq,
    `CertiLeanTest.Before187.CertiLean.EmitC.Clight1.InternalExecution.BinaryInternalCalleeExecution.ofCurrent_toCurrent,
    `CertiLeanTest.Before187.CertiLean.EmitC.Clight1.InternalExecution.BinaryInternalCalleeExecution.toCurrent_ofCurrent,
    `CertiLeanTest.Before187.CertiLean.EmitC.Clight1.InternalExecution.CallReturnExecution.callee_eq,
    `CertiLeanTest.Before187.CertiLean.EmitC.Clight1.LiteralCallExecution.UnsignedCallAssignmentExecution.ofCurrent_toCurrent,
    `CertiLeanTest.Before187.CertiLean.EmitC.Clight1.LiteralCallExecution.UnsignedCallAssignmentExecution.rebaseContinuation_eq,
    `CertiLeanTest.Before187.CertiLean.EmitC.Clight1.LiteralCallExecution.UnsignedCallAssignmentExecution.steps,
    `CertiLeanTest.Before187.CertiLean.EmitC.Clight1.LiteralCallExecution.UnsignedCallAssignmentExecution.toCurrent_ofCurrent,
    `CertiLeanTest.Before187.CertiLean.EmitC.Clight1BoxedScalarAssignmentExecution.ofCurrent_toCurrent,
    `CertiLeanTest.Before187.CertiLean.EmitC.Clight1BoxedScalarAssignmentExecution.toCurrent_ofCurrent,
    `CertiLeanTest.Before187.CertiLean.EmitC.Clight1ErasedAssignmentExecution.ofCurrent_toCurrent,
    `CertiLeanTest.Before187.CertiLean.EmitC.Clight1ErasedAssignmentExecution.toCurrent_ofCurrent,
    `CertiLeanTest.Before187.CertiLean.EmitC.Clight1NaturalAssignmentExecution.ofCurrent_toCurrent,
    `CertiLeanTest.Before187.CertiLean.EmitC.Clight1NaturalAssignmentExecution.toCurrent_ofCurrent,
    `CertiLeanTest.Before187.CertiLean.EmitC.GeneratedMainSimulation.ResolvedSequentialCallAssignmentResources.traces_eq,
    `CertiLeanTest.Before187.CertiLean.EmitC.GeneratedMainSimulation.ReturnResultErrorExecutionResources.traces_eq,
    `CertiLeanTest.Before187.CertiLean.EmitC.GeneratedMainSimulation.ReturnResultErrorLoweringData.decrementStatement_eq,
    `CertiLeanTest.Before187.CertiLean.EmitC.GeneratedMainSimulation.ReturnResultErrorLoweringData.showErrorStatement_eq,
    `CertiLeanTest.Before187.CertiLean.EmitC.GeneratedMainSimulation.ReturnResultExitCodeExecutionResources.declarationTraces_eq,
    `CertiLeanTest.Before187.CertiLean.EmitC.GeneratedMainSimulation.ReturnResultExitCodeExecutionResources.traces_eq,
    `CertiLeanTest.Before187.CertiLean.EmitC.GeneratedMainSimulation.ReturnResultExitCodeLoweringData.decrementStatement_eq,
    `CertiLeanTest.Before187.CertiLean.EmitC.GeneratedMainSimulation.ReturnResultExitCodeLoweringData.returnStatement_eq,
    `CertiLeanTest.Before187.CertiLean.EmitC.GeneratedMainSimulation.ReturnResultNoExitExecutionResources.traces_eq,
    `CertiLeanTest.Before187.CertiLean.EmitC.GeneratedMainSimulation.ReturnResultNoExitLoweringData.decrementStatement_eq,
    `CertiLeanTest.Before187.CertiLean.EmitC.GeneratedMainSimulation.ReturnResultNoExitLoweringData.returnStatement_eq,
    `CertiLeanTest.Before187.CertiLean.EmitC.GeneratedMainSimulation.RunAfterInitializationLoweringData.decrementStatement_eq,
    `CertiLeanTest.Before187.CertiLean.EmitC.GeneratedMainSimulation.RunAfterInitializationSkippedExecutionResources.traces_eq,
    `CertiLeanTest.Before187.CertiLean.EmitC.GeneratedMainSimulation.RunAfterInitializationSuccessExecutionResources.traces_eq,
    `CertiLeanTest.Before187.CertiLean.EmitC.InitializationSimulation.ResolvedSequentialCallReturnResources.traces_eq,
    `CertiLeanTest.Before187.CertiLean.EmitC.LeanObjectTagClight.PointerTagBodyExecution.toUnaryReturn_eq,
    `CertiLeanTest.Before187.CertiLean.EmitC.LeanObjectTagClight.UnaryReturnExecution.ofCurrent_toCurrent,
    `CertiLeanTest.Before187.CertiLean.EmitC.LeanObjectTagClight.UnaryReturnExecution.steps,
    `CertiLeanTest.Before187.CertiLean.EmitC.LeanObjectTagClight.UnaryReturnExecution.toCurrent_ofCurrent,
    `CertiLeanTest.Before187.CertiLean.EmitC.LeanObjectTagClight.UnboxBodyExecution.toUnaryReturn_eq,
    `CertiLeanTest.Before187.CertiLean.EmitC.RuntimeRefinement.InternalCalleeExecution.ofCurrent_toCurrent,
    `CertiLeanTest.Before187.CertiLean.EmitC.RuntimeRefinement.InternalCalleeExecution.toCurrent_ofCurrent,
    `CertiLeanTest.Before188.Aliases.CertiLean.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Parameters.uint32Readback_eq,
    `CertiLeanTest.Before188.Aliases.CertiLean.EmitC.Clight1.InternalExecution.internalFunctionResolution_eq,
    `CertiLeanTest.Before188.Aliases.CertiLean.EmitC.GeneratedMainSimulation.integerZeroExpression_eq,
    `CertiLeanTest.Before188.Aliases.CertiLean.EmitC.GeneratedMainSimulation.uint32Type_eq,
    `CertiLeanTest.Before188.Aliases.CertiLean.EmitC.ObjectSetExecution.boxArgumentExecution_eq,
    `CertiLeanTest.Before188.Aliases.CertiLean.EmitC.Simulation.jumpAssignmentMemoryLaws_eq,
    `CertiLeanTest.Before188.Aliases.CertiLean.EmitC.Simulation.jumpStoreAvailabilityLaws_eq,
    `CertiLeanTest.Before188.Aliases.CertiLean.EmitC.Simulation.selfTailDestination_eq,
    `CertiLeanTest.Before188.CertiLean.CompCert.V318.Concrete.Runtime.GeneratedMain.Representation.iOResultView_eq,
    `CertiLeanTest.Before188.CertiLean.CompCert.V318.Concrete.Runtime.GeneratedMain.Representation.isOk_eq,
    `CertiLeanTest.Before188.CertiLean.CompCert.V318.Concrete.Runtime.GeneratedMain.Representation.payload_eq,
    `CertiLeanTest.Before188.CertiLean.CompCert.V318.Concrete.Runtime.GeneratedMain.Representation.tag_eq,
    `CertiLeanTest.Before188.CertiLean.EmitC.GeneratedMainSimulation.GeneratedMainAllocationResources.ofCurrent_toCurrent,
    `CertiLeanTest.Before188.CertiLean.EmitC.GeneratedMainSimulation.GeneratedMainAllocationResources.toCurrent_ofCurrent,
    `CertiLeanTest.Before188.CertiLean.EmitC.InitializationSimulation.InitializationAllocationResources.ofCurrent_toCurrent,
    `CertiLeanTest.Before188.CertiLean.EmitC.InitializationSimulation.InitializationAllocationResources.toCurrent_ofCurrent,
    `CertiLeanTest.Before188.Statements.CertiLean.CompCert.V318.Concrete.Runtime.GeneratedMain.Representation.IOResultView.ext,
    `CertiLeanTest.Before188.Statements.CertiLean.EmitC.GeneratedMainSimulation.GeneratedMainAllocationResources.argcBlock_nonempty,
    `CertiLeanTest.Before188.Statements.CertiLean.EmitC.GeneratedMainSimulation.GeneratedMainAllocationResources.argvBlock_nonempty,
    `CertiLeanTest.Before188.Statements.CertiLean.EmitC.GeneratedMainSimulation.GeneratedMainAllocationResources.localAbsent,
    `CertiLeanTest.Before188.Statements.CertiLean.EmitC.GeneratedMainSimulation.GeneratedMainAllocationResources.nonempty,
    `CertiLeanTest.Before188.Statements.CertiLean.EmitC.GeneratedMainSimulation.GeneratedMainAllocationResources.ofMemoryLaws,
    `CertiLeanTest.Before188.Statements.CertiLean.EmitC.GeneratedMainSimulation.GeneratedMainAllocationResources.resultBlock_nonempty,
    `CertiLeanTest.Before188.Statements.CertiLean.EmitC.GeneratedMainSimulation.GeneratedMainAllocationResources.returnBlock_nonempty,
    `CertiLeanTest.Before188.Statements.CertiLean.EmitC.InitializationSimulation.InitializationAllocationResources.builtinBlock_nonempty,
    `CertiLeanTest.Before188.Statements.CertiLean.EmitC.InitializationSimulation.InitializationAllocationResources.nonempty,
    `CertiLeanTest.Before188.Statements.CertiLean.EmitC.InitializationSimulation.InitializationAllocationResources.ofMemoryLaws,
    `CertiLeanTest.Before188.Statements.CertiLean.EmitC.InitializationSimulation.InitializationAllocationResources.resultBlock_nonempty,
    `CertiLeanTest.Before189.CertiLean.CompCert.V318.Concrete.Runtime.AllocationRemainingFVarReads,
    `CertiLeanTest.Before189.CertiLean.CompCert.V318.Concrete.Runtime.CapturedArgumentRead,
    `CertiLeanTest.Before189.CertiLean.CompCert.V318.Concrete.Runtime.ScopedCapturedReadBoundary.ofCurrent,
    `CertiLeanTest.Before189.CertiLean.CompCert.V318.Concrete.Runtime.ScopedCapturedReadBoundary.ofCurrent_toCurrent,
    `CertiLeanTest.Before189.CertiLean.CompCert.V318.Concrete.Runtime.ScopedCapturedReadBoundary.toCurrent,
    `CertiLeanTest.Before189.CertiLean.CompCert.V318.Concrete.Runtime.ScopedCapturedReadBoundary.toCurrent_ofCurrent,
    `CertiLeanTest.Before189.CertiLean.CompCert.V318.Concrete.Runtime.allocationRemainingFVarReads_eq,
    `CertiLeanTest.Before189.CertiLean.CompCert.V318.Concrete.Runtime.capturedArgumentRead_eq,
    `CertiLeanTest.Before189.CertiLean.EmitC.Clight1.ScalarBoxing.boxClightParameters,
    `CertiLeanTest.Before189.CertiLean.EmitC.Clight1.ScalarBoxing.boxClightParameters_eq,
    `CertiLeanTest.Before189.CertiLean.EmitC.Clight1.ScalarBoxing.boxClightResult,
    `CertiLeanTest.Before189.CertiLean.EmitC.Clight1.ScalarBoxing.boxClightResult_eq,
    `CertiLeanTest.Before189.CertiLean.EmitC.Clight1.ScalarBoxing.boxExternal,
    `CertiLeanTest.Before189.CertiLean.EmitC.Clight1.ScalarBoxing.boxExternal_eq,
    `CertiLeanTest.Before189.CertiLean.EmitC.Clight1.ScalarBoxing.boxFunctionType,
    `CertiLeanTest.Before189.CertiLean.EmitC.Clight1.ScalarBoxing.boxFunctionType_eq,
    `CertiLeanTest.Before189.CertiLean.EmitC.Clight1.ScalarBoxing.boxSurfaceParameters,
    `CertiLeanTest.Before189.CertiLean.EmitC.Clight1.ScalarBoxing.boxSurfaceParameters_eq,
    `CertiLeanTest.Before189.CertiLean.EmitC.Clight1.ScalarBoxing.boxSurfaceResult,
    `CertiLeanTest.Before189.CertiLean.EmitC.Clight1.ScalarBoxing.boxSurfaceResult_eq,
    `CertiLeanTest.Before189.CertiLean.EmitC.InternalFunctionProgram.resolveInternal,
    `CertiLeanTest.Before189.CertiLean.EmitC.InternalFunctionProgram.resolveInternal_eq,
    `CertiLeanTest.Before189.CertiLean.EmitC.LeanObjectTagClight.ProgramGlobalEnvironment.resolveInternalMember,
    `CertiLeanTest.Before189.CertiLean.EmitC.LeanObjectTagClight.ProgramGlobalEnvironment.resolveInternalMember_eq,
    `CertiLeanTest.Before189.CertiLean.EmitC.RuntimeRefinement.CapturedArgumentRead,
    `CertiLeanTest.Before189.CertiLean.EmitC.RuntimeRefinement.RemainingFVarReads,
    `CertiLeanTest.Before189.CertiLean.EmitC.RuntimeRefinement.capturedArgumentRead_eq,
    `CertiLeanTest.Before189.CertiLean.EmitC.RuntimeRefinement.remainingFVarReads_eq,
    `CertiLeanTest.Before189.CertiLean.EmitC.ScalarBoxingHeaderClight.ScalarBoxingType,
    `CertiLeanTest.Before189.CertiLean.EmitC.ScalarBoxingHeaderClight.ScalarBoxingType_eq,
    `CertiLeanTest.Before189.CertiLean.EmitC.Simulation.ScopedJumpCapturedReadBoundary.ofCurrent,
    `CertiLeanTest.Before189.CertiLean.EmitC.Simulation.ScopedJumpCapturedReadBoundary.ofCurrent_toCurrent,
    `CertiLeanTest.Before189.CertiLean.EmitC.Simulation.ScopedJumpCapturedReadBoundary.toCurrent,
    `CertiLeanTest.Before189.CertiLean.EmitC.Simulation.ScopedJumpCapturedReadBoundary.toCurrent_ofCurrent,
    `CertiLeanTest.Before189.Statements.CertiLean.CompCert.V318.Concrete.Runtime.AllocationRemainingFVarReads.fvarHead,
    `CertiLeanTest.Before189.Statements.CertiLean.CompCert.V318.Concrete.Runtime.AllocationRemainingFVarReads.fvarHead_eq,
    `CertiLeanTest.Before189.Statements.CertiLean.CompCert.V318.Concrete.Runtime.AllocationRemainingFVarReads.tail,
    `CertiLeanTest.Before189.Statements.CertiLean.CompCert.V318.Concrete.Runtime.AllocationRemainingFVarReads.tail_eq,
    `CertiLeanTest.Before189.Statements.CertiLean.CompCert.V318.Concrete.Runtime.ScopedCapturedReadBoundary.evalArgsRemainingFVarReads,
    `CertiLeanTest.Before189.Statements.CertiLean.CompCert.V318.Concrete.Runtime.ScopedCapturedReadBoundary.evalArgsRemainingFVarReadsNonempty,
    `CertiLeanTest.Before189.Statements.CertiLean.CompCert.V318.Concrete.Runtime.ScopedCapturedReadBoundary.evalArgsRemainingFVarReads_eq,
    `CertiLeanTest.Before189.Statements.CertiLean.CompCert.V318.Concrete.Runtime.ScopedCapturedReadBoundary.reindexVariables,
    `CertiLeanTest.Before189.Statements.CertiLean.CompCert.V318.Concrete.Runtime.ScopedCapturedReadBoundary.reindexVariables_eq,
    `CertiLeanTest.Before189.Statements.CertiLean.CompCert.V318.Concrete.Runtime.ScopedCapturedReadBoundary.restrict,
    `CertiLeanTest.Before189.Statements.CertiLean.CompCert.V318.Concrete.Runtime.ScopedCapturedReadBoundary.restrict_eq,
    `CertiLeanTest.Before189.Statements.CertiLean.EmitC.RuntimeRefinement.RemainingFVarReads.fvarHead,
    `CertiLeanTest.Before189.Statements.CertiLean.EmitC.RuntimeRefinement.RemainingFVarReads.tail,
    `CertiLeanTest.Before189.Statements.CertiLean.EmitC.RuntimeRefinement.evalArgsRemainingFVarReads,
    `CertiLeanTest.Before189.Statements.CertiLean.EmitC.RuntimeRefinement.evalArgsRemainingFVarReadsNonempty,
    `CertiLeanTest.Before189.Statements.CertiLean.EmitC.RuntimeRefinement.evalArgsRemainingFVarReads_eq,
    `CertiLeanTest.Before189.Statements.CertiLean.EmitC.RuntimeRefinement.fvarHead_eq,
    `CertiLeanTest.Before189.Statements.CertiLean.EmitC.RuntimeRefinement.tail_eq,
    `CertiLeanTest.Before189.Statements.CertiLean.EmitC.Simulation.ScopedJumpCapturedReadBoundary.evalArgsRemainingFVarReads,
    `CertiLeanTest.Before189.Statements.CertiLean.EmitC.Simulation.ScopedJumpCapturedReadBoundary.evalArgsRemainingFVarReadsNonempty,
    `CertiLeanTest.Before189.Statements.CertiLean.EmitC.Simulation.ScopedJumpCapturedReadBoundary.evalArgsRemainingFVarReads_eq,
    `CertiLeanTest.Before189.Statements.CertiLean.EmitC.Simulation.ScopedJumpCapturedReadBoundary.restrict,
    `CertiLeanTest.Before189.Statements.CertiLean.EmitC.Simulation.ScopedJumpCapturedReadBoundary.restrict_eq,
    `CertiLeanTest.Before190.CertiLean.CompCert.V318.Concrete.Runtime.ConstructorRuntimeLayer.extend,
    `CertiLeanTest.Before190.CertiLean.CompCert.V318.Concrete.Runtime.ConstructorRuntimeLayer.extend_eq,
    `CertiLeanTest.Before190.CertiLean.CompCert.V318.Concrete.Runtime.GeneratedMain.extend,
    `CertiLeanTest.Before190.CertiLean.CompCert.V318.Concrete.Runtime.GeneratedMain.extend_eq,
    `CertiLeanTest.Before190.CertiLean.CompCert.V318.Concrete.Runtime.OnceColdRuntimeLayer.extend,
    `CertiLeanTest.Before190.CertiLean.CompCert.V318.Concrete.Runtime.OnceColdRuntimeLayer.extend_eq,
    `CertiLeanTest.Before190.CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.extend,
    `CertiLeanTest.Before190.CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.extend_eq,
    `CertiLeanTest.Before190.CertiLean.CompCert.V318.Concrete.Runtime.ScalarSetRuntimeLayer.extend,
    `CertiLeanTest.Before190.CertiLean.CompCert.V318.Concrete.Runtime.ScalarSetRuntimeLayer.extend_eq,
    `CertiLeanTest.Before191.Aliases.CertiLean.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer.tagIds_eq,
    `CertiLeanTest.Before191.CertiLean.CompCert.V318.Concrete.Runtime.AllocationCapturedLocalRead.ofCurrent,
    `CertiLeanTest.Before191.CertiLean.CompCert.V318.Concrete.Runtime.AllocationCapturedLocalRead.ofCurrent_toCurrent,
    `CertiLeanTest.Before191.CertiLean.CompCert.V318.Concrete.Runtime.AllocationCapturedLocalRead.rebaseLoweringStatePreserving_eq,
    `CertiLeanTest.Before191.CertiLean.CompCert.V318.Concrete.Runtime.AllocationCapturedLocalRead.relocateLoweringState_eq,
    `CertiLeanTest.Before191.CertiLean.CompCert.V318.Concrete.Runtime.AllocationCapturedLocalRead.toCurrent,
    `CertiLeanTest.Before191.CertiLean.CompCert.V318.Concrete.Runtime.AllocationCapturedLocalRead.toCurrent_ofCurrent,
    `CertiLeanTest.Before191.CertiLean.CompCert.V318.Concrete.Runtime.AllocationRemainingFVarReads.rebaseLoweringStatePreserving_eq,
    `CertiLeanTest.Before191.CertiLean.CompCert.V318.Concrete.Runtime.ScopedCapturedReadBoundary.rebaseLoweringStatePreserving_eq,
    `CertiLeanTest.Before191.CertiLean.CompCert.V318.Concrete.Runtime.ScopedCapturedReadBoundary.relocateLoweringState_eq,
    `CertiLeanTest.Before191.CertiLean.EmitC.BoxExecution.ArgumentExecution.ofCurrent,
    `CertiLeanTest.Before191.CertiLean.EmitC.BoxExecution.ArgumentExecution.ofCurrent_toCurrent,
    `CertiLeanTest.Before191.CertiLean.EmitC.BoxExecution.ArgumentExecution.toCurrent,
    `CertiLeanTest.Before191.CertiLean.EmitC.BoxExecution.ArgumentExecution.toCurrent_ofCurrent,
    `CertiLeanTest.Before191.CertiLean.EmitC.BoxExecution.NatArgumentExecution.ofCurrent,
    `CertiLeanTest.Before191.CertiLean.EmitC.BoxExecution.NatArgumentExecution.ofCurrent_toCurrent,
    `CertiLeanTest.Before191.CertiLean.EmitC.BoxExecution.NatArgumentExecution.toCurrent,
    `CertiLeanTest.Before191.CertiLean.EmitC.BoxExecution.NatArgumentExecution.toCurrent_ofCurrent,
    `CertiLeanTest.Before191.CertiLean.EmitC.Clight1.BoxCallExecution.CallAssignmentExecution.ofCurrent,
    `CertiLeanTest.Before191.CertiLean.EmitC.Clight1.BoxCallExecution.CallAssignmentExecution.ofCurrent_toCurrent,
    `CertiLeanTest.Before191.CertiLean.EmitC.Clight1.BoxCallExecution.CallAssignmentExecution.toCurrent,
    `CertiLeanTest.Before191.CertiLean.EmitC.Clight1.BoxCallExecution.CallAssignmentExecution.toCurrent_ofCurrent,
    `CertiLeanTest.Before191.CertiLean.EmitC.Clight1.BoxCallExecution.LiteralCallAssignmentExecution.ofCurrent,
    `CertiLeanTest.Before191.CertiLean.EmitC.Clight1.BoxCallExecution.LiteralCallAssignmentExecution.ofCurrent_toCurrent,
    `CertiLeanTest.Before191.CertiLean.EmitC.Clight1.BoxCallExecution.LiteralCallAssignmentExecution.toCurrent,
    `CertiLeanTest.Before191.CertiLean.EmitC.Clight1.BoxCallExecution.LiteralCallAssignmentExecution.toCurrent_ofCurrent,
    `CertiLeanTest.Before191.CertiLean.EmitC.LeanObjectTagClight.InternalDefinitionResolution.ofCurrent,
    `CertiLeanTest.Before191.CertiLean.EmitC.LeanObjectTagClight.InternalDefinitionResolution.ofCurrent_toCurrent,
    `CertiLeanTest.Before191.CertiLean.EmitC.LeanObjectTagClight.InternalDefinitionResolution.toCurrent,
    `CertiLeanTest.Before191.CertiLean.EmitC.LeanObjectTagClight.InternalDefinitionResolution.toCurrent_ofCurrent,
    `CertiLeanTest.Before191.CertiLean.EmitC.RuntimeRefinement.CapturedLocalRead.ofCurrent,
    `CertiLeanTest.Before191.CertiLean.EmitC.RuntimeRefinement.CapturedLocalRead.ofCurrent_toCurrent,
    `CertiLeanTest.Before191.CertiLean.EmitC.RuntimeRefinement.CapturedLocalRead.rebaseLoweringStatePreserving_eq,
    `CertiLeanTest.Before191.CertiLean.EmitC.RuntimeRefinement.CapturedLocalRead.rebaseLoweringState_eq,
    `CertiLeanTest.Before191.CertiLean.EmitC.RuntimeRefinement.CapturedLocalRead.relocateLoweringState_eq,
    `CertiLeanTest.Before191.CertiLean.EmitC.RuntimeRefinement.CapturedLocalRead.toCurrent,
    `CertiLeanTest.Before191.CertiLean.EmitC.RuntimeRefinement.CapturedLocalRead.toCurrent_ofCurrent,
    `CertiLeanTest.Before191.CertiLean.EmitC.RuntimeRefinement.RemainingFVarReads.rebaseLoweringState_eq,
    `CertiLeanTest.Before191.CertiLean.EmitC.Simulation.ScopedJumpCapturedReadBoundary.rebaseLoweringStatePreserving_eq,
    `CertiLeanTest.Before191.CertiLean.EmitC.Simulation.ScopedJumpCapturedReadBoundary.rebaseLoweringState_eq,
    `CertiLeanTest.Before191.CertiLean.EmitC.Simulation.ScopedJumpCapturedReadBoundary.relocateLoweringState_eq,
    `CertiLeanTest.Before192.CertiLean.CompCert.V318.Concrete.Runtime.AllocationCapturedLocalRead.origin_binding_eq,
    `CertiLeanTest.Before192.CertiLean.CompCert.V318.Concrete.Runtime.AllocationCapturedLocalRead.toTargetRead_eq,
    `CertiLeanTest.Before192.CertiLean.CompCert.V318.Concrete.Runtime.Clight1FVarArgumentExecution.ofCurrent,
    `CertiLeanTest.Before192.CertiLean.CompCert.V318.Concrete.Runtime.Clight1FVarArgumentExecution.ofCurrent_toCurrent,
    `CertiLeanTest.Before192.CertiLean.CompCert.V318.Concrete.Runtime.Clight1FVarArgumentExecution.toCurrent,
    `CertiLeanTest.Before192.CertiLean.CompCert.V318.Concrete.Runtime.Clight1FVarArgumentExecution.toCurrent_ofCurrent,
    `CertiLeanTest.Before192.CertiLean.CompCert.V318.Concrete.Runtime.CountedLocatedRecursiveWith.of_casesWith,
    `CertiLeanTest.Before192.CertiLean.CompCert.V318.Concrete.Runtime.EntryCountedCallRun_eq,
    `CertiLeanTest.Before192.CertiLean.CompCert.V318.Concrete.Runtime.ReferenceConstructorProgramEnvironment.ofCurrent,
    `CertiLeanTest.Before192.CertiLean.CompCert.V318.Concrete.Runtime.ReferenceConstructorProgramEnvironment.ofCurrent_toCurrent,
    `CertiLeanTest.Before192.CertiLean.CompCert.V318.Concrete.Runtime.ReferenceConstructorProgramEnvironment.toCurrent,
    `CertiLeanTest.Before192.CertiLean.CompCert.V318.Concrete.Runtime.ReferenceConstructorProgramEnvironment.toCurrent_ofCurrent,
    `CertiLeanTest.Before192.CertiLean.CompCert.V318.Concrete.Runtime.ReturnJoinReadiness.addParams,
    `CertiLeanTest.Before192.CertiLean.CompCert.V318.Concrete.Runtime.ReturnJoinReadiness.addVariable,
    `CertiLeanTest.Before192.CertiLean.CompCert.V318.Concrete.Runtime.ReturnJoinReadiness.empty,
    `CertiLeanTest.Before192.CertiLean.CompCert.V318.Concrete.Runtime.ReturnJoinReadiness.insert,
    `CertiLeanTest.Before192.CertiLean.CompCert.V318.Concrete.Runtime.ReturnJoinReadiness.ofCurrent,
    `CertiLeanTest.Before192.CertiLean.CompCert.V318.Concrete.Runtime.ReturnJoinReadiness.ofCurrent_toCurrent,
    `CertiLeanTest.Before192.CertiLean.CompCert.V318.Concrete.Runtime.ReturnJoinReadiness.restrict,
    `CertiLeanTest.Before192.CertiLean.CompCert.V318.Concrete.Runtime.ReturnJoinReadiness.toCurrent,
    `CertiLeanTest.Before192.CertiLean.CompCert.V318.Concrete.Runtime.ReturnJoinReadiness.toCurrent_ofCurrent,
    `CertiLeanTest.Before192.CertiLean.CompCert.V318.Concrete.Runtime.ScalarJoinReadiness.addParams,
    `CertiLeanTest.Before192.CertiLean.CompCert.V318.Concrete.Runtime.ScalarJoinReadiness.addVariable,
    `CertiLeanTest.Before192.CertiLean.CompCert.V318.Concrete.Runtime.ScalarJoinReadiness.empty,
    `CertiLeanTest.Before192.CertiLean.CompCert.V318.Concrete.Runtime.ScalarJoinReadiness.insert,
    `CertiLeanTest.Before192.CertiLean.CompCert.V318.Concrete.Runtime.ScalarJoinReadiness.ofCurrent,
    `CertiLeanTest.Before192.CertiLean.CompCert.V318.Concrete.Runtime.ScalarJoinReadiness.ofCurrent_toCurrent,
    `CertiLeanTest.Before192.CertiLean.CompCert.V318.Concrete.Runtime.ScalarJoinReadiness.restrict,
    `CertiLeanTest.Before192.CertiLean.CompCert.V318.Concrete.Runtime.ScalarJoinReadiness.toCurrent,
    `CertiLeanTest.Before192.CertiLean.CompCert.V318.Concrete.Runtime.ScalarJoinReadiness.toCurrent_ofCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.DeleteExecution.ArgumentExecution.ofCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.DeleteExecution.ArgumentExecution.ofCurrent_toCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.DeleteExecution.ArgumentExecution.toCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.DeleteExecution.ArgumentExecution.toCurrent_ofCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.DeleteExecution.ResolvedTarget.ofCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.DeleteExecution.ResolvedTarget.ofCurrent_toCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.DeleteExecution.ResolvedTarget.toCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.DeleteExecution.ResolvedTarget.toCurrent_ofCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.ExternalFunctionExecution.Resolution.evaluation,
    `CertiLeanTest.Before192.CertiLean.EmitC.ExternalFunctionExecution.Resolution.ofCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.ExternalFunctionExecution.Resolution.ofCurrent_toCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.ExternalFunctionExecution.Resolution.toCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.ExternalFunctionExecution.Resolution.toCurrent_ofCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.GeneratedMainRuntimeExecution.ExternalExecution.ofCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.GeneratedMainRuntimeExecution.ExternalExecution.ofCurrent_toCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.GeneratedMainRuntimeExecution.ExternalExecution.resultSteps,
    `CertiLeanTest.Before192.CertiLean.EmitC.GeneratedMainRuntimeExecution.ExternalExecution.toCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.GeneratedMainRuntimeExecution.ExternalExecution.toCurrent_ofCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.GeneratedMainRuntimeExecution.ExternalExecution.voidSteps,
    `CertiLeanTest.Before192.CertiLean.EmitC.GeneratedMainRuntimeExecution.ResolvedTarget.ofCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.GeneratedMainRuntimeExecution.ResolvedTarget.ofCurrent_toCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.GeneratedMainRuntimeExecution.ResolvedTarget.toCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.GeneratedMainRuntimeExecution.ResolvedTarget.toCurrent_ofCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.GeneratedMainSimulation.BlockBlockIfLowering.ofCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.GeneratedMainSimulation.BlockBlockIfLowering.ofCurrent_toCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.GeneratedMainSimulation.BlockBlockIfLowering.toCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.GeneratedMainSimulation.BlockBlockIfLowering.toCurrent_ofCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.GeneratedMainSimulation.BlockSkipIfLowering.ofCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.GeneratedMainSimulation.BlockSkipIfLowering.ofCurrent_toCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.GeneratedMainSimulation.BlockSkipIfLowering.toCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.GeneratedMainSimulation.BlockSkipIfLowering.toCurrent_ofCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.GeneratedMainSimulation.FinalizeTaskManagerLoweringData.ofCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.GeneratedMainSimulation.FinalizeTaskManagerLoweringData.ofCurrent_toCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.GeneratedMainSimulation.FinalizeTaskManagerLoweringData.toCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.GeneratedMainSimulation.FinalizeTaskManagerLoweringData.toCurrent_ofCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.GeneratedMainSimulation.InitializationPrefixLoweringData.resultIsOk_nonempty,
    `CertiLeanTest.Before192.CertiLean.EmitC.GeneratedMainSimulation.InitializationPrefixLoweringData.returnResultCondition_nonempty,
    `CertiLeanTest.Before192.CertiLean.EmitC.GeneratedMainSimulation.ResultIsOkLoweringWitness.ofCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.GeneratedMainSimulation.ResultIsOkLoweringWitness.ofCurrent_toCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.GeneratedMainSimulation.ResultIsOkLoweringWitness.toCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.GeneratedMainSimulation.ResultIsOkLoweringWitness.toCurrent_ofCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.GeneratedMainSimulation.ReturnResultConditionLoweringData.ofCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.GeneratedMainSimulation.ReturnResultConditionLoweringData.ofCurrent_toCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.GeneratedMainSimulation.ReturnResultConditionLoweringData.toCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.GeneratedMainSimulation.ReturnResultConditionLoweringData.toCurrent_ofCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.InitializationSimulation.ImportedDecrementLoweringData.ofCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.InitializationSimulation.ImportedDecrementLoweringData.ofCurrent_toCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.InitializationSimulation.ImportedDecrementLoweringData.toCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.InitializationSimulation.ImportedDecrementLoweringData.toCurrent_ofCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.ObjectSetExecution.ErasedSetterArgumentExecution.ofCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.ObjectSetExecution.ErasedSetterArgumentExecution.ofCurrent_toCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.ObjectSetExecution.ErasedSetterArgumentExecution.toCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.ObjectSetExecution.ErasedSetterArgumentExecution.toCurrent_ofCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.OwnershipDecrementExecution.ArgumentExecution.ofCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.OwnershipDecrementExecution.ArgumentExecution.ofCurrent_toCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.OwnershipDecrementExecution.ArgumentExecution.toCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.OwnershipDecrementExecution.ArgumentExecution.toCurrent_ofCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.OwnershipDecrementExecution.ExternalExecution.ofCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.OwnershipDecrementExecution.ExternalExecution.ofCurrent_toCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.OwnershipDecrementExecution.ExternalExecution.toCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.OwnershipDecrementExecution.ExternalExecution.toCurrent_ofCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.OwnershipDecrementExecution.ExternalExecution.voidSteps,
    `CertiLeanTest.Before192.CertiLean.EmitC.OwnershipDecrementExecution.ResolvedDecrementTarget.ofCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.OwnershipDecrementExecution.ResolvedDecrementTarget.ofCurrent_toCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.OwnershipDecrementExecution.ResolvedDecrementTarget.toCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.OwnershipDecrementExecution.ResolvedDecrementTarget.toCurrent_ofCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.OwnershipDecrementExecution.SelectedExternalCertificate.ofCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.OwnershipDecrementExecution.SelectedExternalCertificate.ofCurrent_toCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.OwnershipDecrementExecution.SelectedExternalCertificate.toCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.OwnershipDecrementExecution.SelectedExternalCertificate.toCurrent_ofCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.OwnershipIncrementExecution.ResolvedOwnershipTarget.ofCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.OwnershipIncrementExecution.ResolvedOwnershipTarget.ofCurrent_toCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.OwnershipIncrementExecution.ResolvedOwnershipTarget.toCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.OwnershipIncrementExecution.ResolvedOwnershipTarget.toCurrent_ofCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.OwnershipIncrementExecution.SelectedExternalCertificate.ofCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.OwnershipIncrementExecution.SelectedExternalCertificate.ofCurrent_toCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.OwnershipIncrementExecution.SelectedExternalCertificate.toCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.OwnershipIncrementExecution.SelectedExternalCertificate.toCurrent_ofCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.RuntimeRefinement.CapturedLocalRead.objectPointerCast,
    `CertiLeanTest.Before192.CertiLean.EmitC.RuntimeRefinement.CapturedLocalRead.objectPointerType,
    `CertiLeanTest.Before192.CertiLean.EmitC.SetTagExecution.ArgumentExecution.ofCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.SetTagExecution.ArgumentExecution.ofCurrent_toCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.SetTagExecution.ArgumentExecution.toCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.SetTagExecution.ArgumentExecution.toCurrent_ofCurrent,
    `CertiLeanTest.Before192.CertiLean.EmitC.Simulation.LocalBindingOrigin.capturedBinding_eq,
    `CertiLeanTest.Before192.CertiLean.Runtime.ExplicitCodePlan.Preserves.usizeSet,
    `CertiLeanTest.Before192.CertiLean.Runtime.ExplicitUSizeSetPreservation,
    `CertiLeanTest.Before192.CertiLean.Runtime.ExplicitUSizeSetPreservation.ofCurrent,
    `CertiLeanTest.Before192.CertiLean.Runtime.ExplicitUSizeSetPreservation.ofCurrent_toCurrent,
    `CertiLeanTest.Before192.CertiLean.Runtime.ExplicitUSizeSetPreservation.toCurrent,
    `CertiLeanTest.Before192.CertiLean.Runtime.ExplicitUSizeSetPreservation.toCurrent_ofCurrent,
    `CertiLeanTest.Before193.CertiLean.CompCert.V318.Concrete.Runtime.ClightCallRunAt.externalUnion,
    `CertiLeanTest.Before193.CertiLean.CompCert.V318.Concrete.Runtime.ClightCallRunAt.readyCallRun,
    `CertiLeanTest.Before193.CertiLean.CompCert.V318.Concrete.Runtime.ClightCallRunAt.withExternalCall,
    `CertiLeanTest.Before193.CertiLean.CompCert.V318.Concrete.Runtime.CountedClightCallRun.entryCountedCallRun,
    `CertiLeanTest.Before193.CertiLean.CompCert.V318.Concrete.Runtime.CountedClightCallRun.externalUnion,
    `CertiLeanTest.Before193.CertiLean.EmitC.InitializationSimulation.ReturnSkipIfLowering.finalState_eq_returnState,
    `CertiLeanTest.Before193.CertiLean.EmitC.InitializationSimulation.ReturnSkipIfLowering.ofCurrent,
    `CertiLeanTest.Before193.CertiLean.EmitC.InitializationSimulation.ReturnSkipIfLowering.ofCurrent_toCurrent,
    `CertiLeanTest.Before193.CertiLean.EmitC.InitializationSimulation.ReturnSkipIfLowering.toCurrent,
    `CertiLeanTest.Before193.CertiLean.EmitC.InitializationSimulation.ReturnSkipIfLowering.toCurrent_ofCurrent,
    `CertiLeanTest.Before193.CertiLean.EmitC.InitializationSimulation.ofType_decrementFunction,
    `CertiLeanTest.Before193.CertiLean.EmitC.SemanticBridge.OptimizedIfLowering.ofCurrent,
    `CertiLeanTest.Before193.CertiLean.EmitC.SemanticBridge.OptimizedIfLowering.ofCurrent_toCurrent,
    `CertiLeanTest.Before193.CertiLean.EmitC.SemanticBridge.OptimizedIfLowering.toCurrent,
    `CertiLeanTest.Before193.CertiLean.EmitC.SemanticBridge.OptimizedIfLowering.toCurrent_ofCurrent,
    `CertiLeanTest.Before193.CertiLean.Runtime.CodeReadyWithJoinNames.decrementNext,
    `CertiLeanTest.Before193.CertiLean.Runtime.CodeReadyWithJoinNames.deleteNext,
    `CertiLeanTest.Before193.CertiLean.Runtime.CodeReadyWithJoinNames.incrementNext,
    `CertiLeanTest.Before193.CertiLean.Runtime.CodeReadyWithJoinNames.objectSetNext,
    `CertiLeanTest.Before193.CertiLean.Runtime.CodeReadyWithJoinNames.scalarSetNext,
    `CertiLeanTest.Before193.CertiLean.Runtime.CodeReadyWithJoinNames.setTagNext,
    `CertiLeanTest.Before193.CertiLean.Runtime.CodeReadyWithJoinNames.usizeSetNext,
    `CertiLeanTest.Before193.CertiLean.Runtime.ExplicitCastPlan.Evaluation.toScalarSetExec,
    `CertiLeanTest.Before193.CertiLean.Runtime.ExplicitCastPlan.Evaluation.toUSizeSetExec,
    `CertiLeanTest.Before193.CertiLean.Tactic.Certify.ArrayCall.RouteTieAt.replaceObject,
    `CertiLeanTest.Before195.CertiLean.CompCert.V318.Concrete.Runtime.filterMap_read_of_evalArgs,
    `CertiLeanTest.Before60.CertiLean.EndToEnd.EntryCheck.Render.declarationStatements_render,
    `CertiLeanTest.Before60.CertiLean.EndToEnd.EntryCheck.Render.initialization_render,
    `CertiLeanTest.Before60.CertiLean.EndToEnd.EntryCheck.Render.localStatements_render,
    `CertiLeanTest.Before60.CertiLean.EndToEnd.EntryCheck.Render.mapM_render,
    `CertiLeanTest.Before60.CertiLean.EndToEnd.EntryCheck.Render.of_initializersCheck,
    `CertiLeanTest.Before60.CertiLean.EndToEnd.EntryCheck.Render.phaseSection_render,
    `CertiLeanTest.Before60.CertiLean.EndToEnd.EntryCheck.Render.render_eq_of_valid,
    `CertiLeanTest.Before60.CertiLean.EndToEnd.EntryCheck.Render.sections_render,
    `CertiLeanTest.Before62.CertiLean.EmitC.ToClight.externalFunction,
    `CertiLeanTest.Before62.CertiLean.EmitC.Utf8.startsWith,
    `CertiLeanTest.Before62.CertiLean.EndToEnd.EntryCheck.reservedNumbers,
    `CertiLeanTest.Before62.CertiLean.EndToEnd.EntryCheck.typeCheck,
    `CertiLeanTest.Before62.CertiLean.EndToEnd.argumentsCheck,
    `CertiLeanTest.Before62.CertiLean.EndToEnd.lexicalCheckBody,
    `CertiLeanTest.Before62.CertiLean.EndToEnd.lexicalCheckBodyAlternative,
    `CertiLeanTest.Before62.CertiLean.EndToEnd.lexicalCheckBodyAlternativeList,
    `CertiLeanTest.Before62.CertiLean.EndToEnd.lexicalCheckBodyAlternatives,
    `CertiLeanTest.Before62.CertiLean.EndToEnd.valueBound,
    `CertiLeanTest.Before64.CertiLean.CompCert.V318.Clight.instDecidableEqExternalFunction.decEq,
    `CertiLeanTest.Before64.CertiLean.CompCert.V318.Concrete.Runtime.LocatedRoot.body_of_countedRecursive,
    `CertiLeanTest.Before64.CertiLean.EmitC.ToClight.headerBodies,
    `CertiLeanTest.Before64.CertiLean.EmitC.ToClight.headerBodies_eq,
    `CertiLeanTest.Before64.CertiLean.EmitC.ToClight.headerBodies_eq.discharge_items,
    `CertiLeanTest.Before64.CertiLean.EmitC.ToClight.headerBodies_eq.discharge_nil,
    `CertiLeanTest.Before64.CertiLean.EmitC.UIntHeaderClight.definitions,
    `CertiLeanTest.Before64.CertiLean.EndToEnd.EntryCheck.Calls.check,
    `CertiLeanTest.Before64.CertiLean.Runtime.Header.Inline.CallsReturn,
    `CertiLeanTest.Before64.CertiLeanTest.EndToEnd.EntryCheck.Calls.nextTwice_refused,
    `CertiLeanTest.Before64.CertiLeanTest.EndToEnd.EntryCheck.Calls.nextTwice_stops,
    `CertiLeanTest.Before65.CertiLean.EmitC.GeneratedMain.InlineRuntimeHeaderClight.externalSpecs_eq,
    `CertiLeanTest.Before65.CertiLean.EmitC.RuntimeHeaderClight.closureApplySmallSpecs_eq,
    `CertiLeanTest.Before67.CertiLean.CompCert.V318.Concrete.Runtime.CasesLineReady.isUInt8,
    `CertiLeanTest.Before67.CertiLean.EmitC.GeneratedMain.DataRuntimeHeaderClight.externalSpecs,
    `CertiLeanTest.Before67.CertiLean.EmitC.GeneratedMain.DataRuntimeHeaderClight.externalSpecsWithInitializers,
    `CertiLeanTest.Before67.CertiLean.EmitC.GeneratedMain.DataRuntimeHeaderClight.externalSpecsWithInitializers_eq,
    `CertiLeanTest.Before67.CertiLean.EmitC.GeneratedMain.DataRuntimeHeaderClight.externalSpecs_eq,
    `CertiLeanTest.Before67.CertiLean.EmitC.GeneratedMain.DataSetterRuntimeHeaderClight.externalSpecs,
    `CertiLeanTest.Before67.CertiLean.EmitC.GeneratedMain.DataSetterRuntimeHeaderClight.externalSpecsWithInitializers,
    `CertiLeanTest.Before67.CertiLean.EmitC.GeneratedMain.DataSetterRuntimeHeaderClight.externalSpecsWithInitializers_eq,
    `CertiLeanTest.Before67.CertiLean.EmitC.GeneratedMain.DataSetterRuntimeHeaderClight.externalSpecs_eq,
    `CertiLeanTest.Before67.CertiLean.EmitC.GeneratedMain.InlineRuntimeHeaderClight.externalSpecsWithInitializers,
    `CertiLeanTest.Before67.CertiLean.EmitC.GeneratedMain.InlineRuntimeHeaderClight.externalSpecsWithInitializers_eq,
    `CertiLeanTest.Before67.CertiLean.EmitC.Program.externalDeclarationBEq,
    `CertiLeanTest.Before67.CertiLean.EmitC.RuntimeHeaderClight.externalSpecsWithInitializers,
    `CertiLeanTest.Before67.CertiLean.EmitC.RuntimeHeaderClight.externalSpecsWithInitializers_eq,
    `CertiLeanTest.Before67.CertiLean.EndToEnd.Closing.Input.checkWithoutNumbers,
    `CertiLeanTest.Before68.CertiLean.EmitC.Direct.boxOperationName,
    `CertiLeanTest.Before68.CertiLean.EmitC.Direct.closedTermReadName,
    `CertiLeanTest.Before68.CertiLean.EmitC.Direct.isObjectType,
    `CertiLeanTest.Before68.CertiLean.EmitC.Direct.ofImpureType?,
    `CertiLeanTest.Before68.CertiLean.EmitC.Direct.scalarProjectionName?,
    `CertiLeanTest.Before68.CertiLean.EmitC.GeneratedLabelCertificate.checkDeclaration,
    `CertiLeanTest.Before68.CertiLean.EmitC.Initialization.unboxOpName,
    `CertiLeanTest.Before68.CertiLean.EmitC.JoinResolutionReadiness.checkCodeWithFuel,
    `CertiLeanTest.Before68.CertiLean.EmitC.NameReadiness.certifyJumpCNamesStable,
    `CertiLeanTest.Before68.CertiLean.EmitC.NameReadiness.checkCodeWithFuel,
    `CertiLeanTest.Before68.CertiLean.EmitC.NameReadiness.checkDecl,
    `CertiLeanTest.Before68.CertiLean.EmitC.PartialApplicationCallableReadiness.checkSurfaceOccurrence,
    `CertiLeanTest.Before68.CertiLean.EmitC.Surface.instDecidableEqFunctionDeclaration.decEq,
    `CertiLeanTest.Before68.CertiLean.EmitC.Surface.instDecidableEqParameter,
    `CertiLeanTest.Before68.CertiLean.EmitC.Surface.instDecidableEqParameter.decEq,
    `CertiLeanTest.Before68.CertiLean.EmitC.ToClight.decBody,
    `CertiLeanTest.Before68.CertiLean.EmitC.ToClight.findLocal?,
    `CertiLeanTest.Before68.CertiLean.EmitC.ToClight.intOfNatBodies,
    `CertiLeanTest.Before68.CertiLean.EmitC.ToClight.isOnceCellDefinition,
    `CertiLeanTest.Before68.CertiLean.EmitC.ToClight.isOnceCellNamed,
    `CertiLeanTest.Before68.CertiLean.EmitC.ToClight.lowerItems,
    `CertiLeanTest.Before68.CertiLean.EmitC.ToClight.natToIntBody,
    `CertiLeanTest.Before68.CertiLean.EmitC.ToClight.ofBitVecBodies,
    `CertiLeanTest.Before68.CertiLean.EmitC.ToClight.ofIntBodies,
    `CertiLeanTest.Before68.CertiLean.EmitC.ToClight.ofNatBodies,
    `CertiLeanTest.Before68.CertiLean.EmitC.ToClight.redeclares,
    `CertiLeanTest.Before68.CertiLean.EmitC.ToClight.registerString,
    `CertiLeanTest.Before68.CertiLean.EmitC.ToClight.scalarToInt64Bodies,
    `CertiLeanTest.Before69.CertiLean.EndToEnd.EntryCheck.Calls.callRun_of_entryInputCheckAt,
    `CertiLeanTest.Before69.CertiLean.EndToEnd.EntryCheck.Calls.eq_of_callRun_of_closedCheck,
    `CertiLeanTest.Before69.CertiLean.EndToEnd.EntryCheck.Calls.eq_of_callRun_of_entryInputCheckAt,
    `CertiLeanTest.Before69.CertiLean.EndToEnd.EntryCheck.Calls.inputCheckAt_of_entryInputCheckAt,
    `CertiLeanTest.Before69.CertiLean.EndToEnd.EntryCheck.Calls.returns_of_inputCheckAt,
    `CertiLeanTest.Before69.CertiLean.EndToEnd.EntryCheck.Certificate.embed,
    `CertiLeanTest.Before69.CertiLean.EndToEnd.EntryCheck.Certificate.input?,
    `CertiLeanTest.Before69.CertiLean.EndToEnd.EntryCheck.Certificate.target?,
    `CertiLeanTest.Before69.CertiLean.EndToEnd.EntryCheck.check,
    `CertiLeanTest.Before69.CertiLean.EndToEnd.EntryCheck.checkAt,
    `CertiLeanTest.Before69.CertiLean.EndToEnd.EntryCheck.checkAt_sound,
    `CertiLeanTest.Before69.CertiLean.EndToEnd.EntryCheck.check_eq,
    `CertiLeanTest.Before69.CertiLean.EndToEnd.EntryCheck.check_sound,
    `CertiLeanTest.Before69.CertiLeanTest.EndToEnd.EntryCheck.answer_check,
    `CertiLeanTest.Before69.CertiLeanTest.EndToEnd.EntryCheck.answer_checkAt,
    `CertiLeanTest.Before69.CertiLeanTest.EndToEnd.EntryCheck.answer_target,
    `CertiLeanTest.Before69.CertiLeanTest.EndToEnd.EntryCheck.classify_check,
    `CertiLeanTest.Before69.CertiLeanTest.EndToEnd.EntryCheck.classify_checkAt,
    `CertiLeanTest.Before69.CertiLeanTest.EndToEnd.EntryCheck.classify_target,
    `CertiLeanTest.Before69.CertiLeanTest.EndToEnd.EntryCheck.identity_check,
    `CertiLeanTest.Before69.CertiLeanTest.EndToEnd.EntryCheck.identity_checkAt,
    `CertiLeanTest.Before69.CertiLeanTest.EndToEnd.EntryCheck.identity_target,
    `CertiLeanTest.Before69.CertiLeanTest.EndToEnd.EntryCheck.mask_check,
    `CertiLeanTest.Before69.CertiLeanTest.EndToEnd.EntryCheck.second_check,
    `CertiLeanTest.Before70.CertiLean.EmitC.Direct.boxOperationParameterTypes,
    `CertiLeanTest.Before70.CertiLean.EmitC.Direct.scalarUpdateName?,
    `CertiLeanTest.Before70.CertiLean.EmitC.Direct.scalarUpdateParameterTypes,
    `CertiLeanTest.Before70.CertiLean.EmitC.Direct.unboxOperationName,
    `CertiLeanTest.Before70.CertiLean.EmitC.Direct.unboxOperationResultType,
    `CertiLeanTest.Before70.CertiLean.EmitC.Initialization.unboxOpName,
    `CertiLeanTest.Before70.CertiLean.EmitC.PartialApplicationCallableReadiness.SurfaceOccurrence.cons,
    `CertiLeanTest.Before70.CertiLean.EmitC.PartialApplicationCallableReadiness.checkSurfaceOccurrence,
    `CertiLeanTest.Before71.CertiLean.EmitC.Clight.build,
    `CertiLeanTest.Before71.CertiLean.EmitC.Direct.isTailCall,
    `CertiLeanTest.Before71.CertiLean.EmitC.Direct.requireFunction,
    `CertiLeanTest.Before71.CertiLean.EmitC.Envelope.fileHeaderText,
    `CertiLeanTest.Before71.CertiLean.EmitC.Envelope.renderImports,
    `CertiLeanTest.Before71.CertiLean.EmitC.Initialization.declarationInitializationText,
    `CertiLeanTest.Before71.CertiLean.EmitC.Initialization.markPersistentText,
    `CertiLeanTest.Before71.CertiLean.EmitC.Initialization.optionalMainText,
    `CertiLeanTest.Before71.CertiLean.EmitC.InitializationClight.declarationStatements,
    `CertiLeanTest.Before71.CertiLean.EmitC.Resolve.FunctionTable.lookup,
    `CertiLeanTest.Before71.CertiLean.EmitC.Resolve.cName,
    `CertiLeanTest.Before71.CertiLean.EmitC.Resolve.functionInfo,
    `CertiLeanTest.Before71.CertiLean.EndToEnd.Closing.Input.externNameCheck,
    `CertiLeanTest.Before71.CertiLean.EndToEnd.Closing.lineGlobals,
    `CertiLeanTest.Before71.CertiLean.EndToEnd.Closing.lineValueCheck,
    `CertiLeanTest.Before71.CertiLean.EndToEnd.Closing.moduleFunctions,
    `CertiLeanTest.Before71.CertiLean.EndToEnd.Closing.signatureCheck,
    `CertiLeanTest.Before71.CertiLean.EndToEnd.EntryCheck.Calls.calleesCheck,
    `CertiLeanTest.Before71.CertiLean.EndToEnd.EntryCheck.moduleCheck,
    `CertiLeanTest.Before71.CertiLean.EndToEnd.EnvironmentRecord.toEmitEnvironment,
    `CertiLeanTest.Before71.CertiLean.EndToEnd.ScalarRow.ofTypeName,
    `CertiLeanTest.Before71.CertiLean.EndToEnd.constructorTags,
    `CertiLeanTest.Before71.CertiLean.EndToEnd.tagsLegalCheckWith,
    `CertiLeanTest.Before71.CertiLean.GlobalInfo.ofDecls,
    `CertiLeanTest.Before71.CertiLean.Source.Guard.altListScopedOk,
    `CertiLeanTest.Before71.CertiLean.Source.Guard.altScopedOk,
    `CertiLeanTest.Before71.CertiLean.Source.Guard.altsScopedOk,
    `CertiLeanTest.Before71.CertiLean.Source.Guard.scopedOk,
    `CertiLeanTest.Before71.CertiLean.Source.Readback.closedSummaries,
    `CertiLeanTest.Before71.CertiLean.Source.canonical,
    `CertiLeanTest.Before71.CertiLean.Source.rowOf?,
    `CertiLeanTest.Before72.CertiLean.CompCert.V318.Concrete.Runtime.BodyModule.checkCall,
    `CertiLeanTest.Before72.CertiLean.CompCert.V318.Concrete.Runtime.BodyModule.checkGroundRead,
    `CertiLeanTest.Before72.CertiLean.CompCert.V318.Concrete.Runtime.BodyModule.checkOnceRead,
    `CertiLeanTest.Before72.CertiLean.CompCert.V318.Concrete.Runtime.CallParameterTypes.checkModule,
    `CertiLeanTest.Before72.CertiLean.CompCert.V318.Concrete.Runtime.CallResultType.checkExtern,
    `CertiLeanTest.Before72.CertiLean.CompCert.V318.Concrete.Runtime.CallResultType.checkModule,
    `CertiLeanTest.Before72.CertiLean.CompCert.V318.Concrete.Runtime.CallResultType.externType?,
    `CertiLeanTest.Before72.CertiLean.CompCert.V318.Concrete.Runtime.CallResultType.ofNatKind?,
    `CertiLeanTest.Before72.CertiLean.CompCert.V318.Concrete.Runtime.CallTarget.checkExtern,
    `CertiLeanTest.Before72.CertiLean.CompCert.V318.Concrete.Runtime.Header.rowBodyOf?,
    `CertiLeanTest.Before72.CertiLean.CompCert.V318.Concrete.Runtime.ScalarSetChain.strip,
    `CertiLeanTest.Before72.CertiLean.CompCert.V318.Concrete.Runtime.isConstType,
    `CertiLeanTest.Before72.CertiLean.EmitC.Direct.FunctionInfo.argumentTypes,
    `CertiLeanTest.Before72.CertiLean.EmitC.Direct.boxedArgumentDeclarations,
    `CertiLeanTest.Before72.CertiLean.EmitC.Direct.declarationParameters,
    `CertiLeanTest.Before72.CertiLean.EmitC.Direct.emitFullApplication,
    `CertiLeanTest.Before72.CertiLean.EmitC.Direct.emitFunctionDefinition,
    `CertiLeanTest.Before72.CertiLean.EmitC.Direct.emitTailCall,
    `CertiLeanTest.Before72.CertiLean.EmitC.Direct.parameterEqualsArgument,
    `CertiLeanTest.Before72.CertiLean.EmitC.Initialization.mainHasExitCode,
    `CertiLeanTest.Before72.CertiLean.EmitC.Initialization.runtimeInitializationFunction,
    `CertiLeanTest.Before72.CertiLean.EmitC.Resolve.callMode,
    `CertiLeanTest.Before72.CertiLean.EmitC.Resolve.joinDeclaration?,
    `CertiLeanTest.Before72.CertiLean.EmitC.Resolve.localBinderName?,
    `CertiLeanTest.Before72.CertiLean.EmitC.Resolve.localType?,
    `CertiLeanTest.Before72.CertiLean.EndToEnd.Closing.lineCheck,
    `CertiLeanTest.Before72.CertiLean.EndToEnd.Closing.lineCheckAlternative,
    `CertiLeanTest.Before72.CertiLean.EndToEnd.Closing.lineCheckAlternativeList,
    `CertiLeanTest.Before72.CertiLean.EndToEnd.Closing.lineCheckAlternatives,
    `CertiLeanTest.Before72.CertiLean.EndToEnd.Closing.lineValueCheck,
    `CertiLeanTest.Before72.CertiLean.EndToEnd.Closing.moduleLinkedFunctions,
    `CertiLeanTest.Before72.CertiLean.EndToEnd.EntryCheck.Calls.calleesCheck,
    `CertiLeanTest.Before72.CertiLean.EndToEnd.EntryCheck.Calls.callees_of_calleesCheck,
    `CertiLeanTest.Before72.CertiLean.EndToEnd.EntryCheck.Calls.nodup_of_calleesCheck,
    `CertiLeanTest.Before72.CertiLean.EndToEnd.EntryCheck.Calls.readyCallee_of_readyCheck,
    `CertiLeanTest.Before72.CertiLean.EndToEnd.EntryCheck.Calls.readyCheck,
    `CertiLeanTest.Before72.CertiLean.EndToEnd.EntryCheck.Calls.returns_of_calleesCheck,
    `CertiLeanTest.Before72.CertiLean.EndToEnd.EntryCheck.Calls.returns_of_moduleReadback,
    `CertiLeanTest.Before72.CertiLean.EndToEnd.EntryCheck.Calls.runs_of_calleesCheck,
    `CertiLeanTest.Before72.CertiLean.EndToEnd.EntryCheck.Calls.runs_of_moduleReadback,
    `CertiLeanTest.Before72.CertiLean.EndToEnd.EntryCheck.ModuleCertificate,
    `CertiLeanTest.Before72.CertiLean.EndToEnd.EntryCheck.ModuleCertificate.embed,
    `CertiLeanTest.Before72.CertiLean.EndToEnd.EntryCheck.moduleTarget,
    `CertiLeanTest.Before72.CertiLean.EndToEnd.EntryCheck.moduleTargets,
    `CertiLeanTest.Before72.CertiLean.Runtime.State.write,
    `CertiLeanTest.Before72.CertiLean.Source.Readback.JoinDen.insert,
    `CertiLeanTest.Before72.CertiLeanTest.EndToEnd.EntryCheck.ModuleReturns.nextTwiceTargets,
    `CertiLeanTest.Before72.CertiLeanTest.EndToEnd.EntryCheck.ModuleReturns.nextTwice_calleesCheck,
    `CertiLeanTest.Before73.CertiLean.CompCert.V318.Concrete.Runtime.CallTarget.checkOrdinary,
    `CertiLeanTest.Before73.CertiLean.CompCert.V318.Concrete.Runtime.ScalarSetRuntimeLayer.storeAlignment,
    `CertiLeanTest.Before73.CertiLean.Source.Claim.boxSmall?,
    `CertiLeanTest.Before73.CertiLean.Source.Model.primBase?,
    `CertiLeanTest.Before73.CertiLean.boxingScalarType?,
    `CertiLeanTest.Before73.CertiLean.scalarByteWidth?,
    `CertiLeanTest.Before75.CertiLean.EmitC.Direct.isObjectType_eq,
    `CertiLeanTest.Before75.CertiLean.EmitC.Direct.ofImpureType?_eq,
    `CertiLeanTest.Before75.CertiLean.Source.Claim.boxSmall?_eq,
    `CertiLeanTest.Before75.CertiLean.boxingScalarType?_eq,
    `CertiLeanTest.Before77.CertiLean.CompCert.V318.ClightSemantics.CallsState.step,
    `CertiLeanTest.Before77.CertiLean.Source.Claim.clightSystem_deterministic_of_callsClosed,
    `CertiLeanTest.Before77.CertiLean.Source.Claim.clightSystem_ends_of_callsSteps,
    `CertiLeanTest.Before77.CertiLean.Source.Claim.totalCorrect_of_callsClosed,
    `CertiLeanTest.Before77.CertiLean.Source.Claim.totalCorrect_of_callsClosed_values,
    `CertiLeanTest.Before89.CertiLean.CompCert.V318.Concrete.Runtime.ClosureObject.countAt,
    `CertiLeanTest.Before89.CertiLean.CompCert.V318.Concrete.Runtime.StringDataRuntimeLayer.eq_of_externalCall,
    `CertiLeanTest.Before89.CertiLean.CompCert.V318.Concrete.Runtime.StringDataRuntimeLayer.eq_of_externalCall_persistent,
    `CertiLeanTest.Before89.CertiLean.CompCert.V318.Concrete.Runtime.StringDataRuntimeLayer.fresh_of_externalCall_persistent,
    `CertiLeanTest.Before89.CertiLean.CompCert.V318.Concrete.Runtime.StringDataRuntimeLayer.holds_of_externalCall,
    `CertiLeanTest.Before89.CertiLean.CompCert.V318.Concrete.Runtime.StringDataRuntimeLayer.holds_of_externalCall_markPersistentMemoryRun,
    `CertiLeanTest.Before89.CertiLean.Runtime.Header.Inline.CallsReturnOwned.stringData,
    `CertiLeanTest.Before89.CertiLeanTest.Source.StringData.persistentString_result_marked,
    `CertiLeanTest.EndToEnd.ByteComparisonsBefore61.GroundObject.ofInitializer?_eq,
    `CertiLeanTest.EndToEnd.ByteComparisonsBefore61.InlineRuntimeHeaderClight.externalSpecsWithInitializers_eq,
    `CertiLeanTest.EndToEnd.ByteComparisonsBefore61.LiteralInlineClight.identifiers_eq,
    `CertiLeanTest.EndToEnd.ByteComparisonsBefore61.ObjectHeader.ofInitializer?_eq,
    `CertiLeanTest.EndToEnd.ByteComparisonsBefore61.OnceCellClight.identifiers_eq,
    `CertiLeanTest.EndToEnd.ByteComparisonsBefore61.RuntimeHeaderClight.externalSpecsWithInitializers_eq,
    `CertiLeanTest.EndToEnd.ByteComparisonsBefore61.RuntimeHeaderClight.identifiers_eq,
    `CertiLeanTest.EndToEnd.ByteComparisonsBefore61.StringObject.ofInitializer?_eq,
    `CertiLeanTest.EndToEnd.ByteComparisonsBefore61.constantWord_eq,
    `CertiLeanTest.EndToEnd.ByteComparisonsBefore61.context_eq,
    `CertiLeanTest.EndToEnd.ByteComparisonsBefore61.expressionNumber?_eq,
    `CertiLeanTest.EndToEnd.ByteComparisonsBefore61.expressionWord?_eq,
    `CertiLeanTest.EndToEnd.ByteComparisonsBefore61.externalFunction_eq,
    `CertiLeanTest.EndToEnd.ByteComparisonsBefore61.foldNumbers_eq,
    `CertiLeanTest.EndToEnd.ByteComparisonsBefore61.instDecidableEqCType_eq,
    `CertiLeanTest.EndToEnd.ByteComparisonsBefore61.isTransparentName_eq,
    `CertiLeanTest.EndToEnd.ByteComparisonsBefore61.listItems?_eq,
    `CertiLeanTest.EndToEnd.ByteComparisonsBefore61.lowerExternal_eq,
    `CertiLeanTest.EndToEnd.ByteComparisonsBefore61.lowerGlobalInitializer_eq,
    `CertiLeanTest.EndToEnd.ByteComparisonsBefore61.lowerHelper_eq,
    `CertiLeanTest.EndToEnd.ByteComparisonsBefore61.objectInitializer?_eq,
    `CertiLeanTest.EndToEnd.ByteComparisonsBefore61.rankOfType_eq,
    `CertiLeanTest.EndToEnd.ByteComparisonsBefore61.resolveFreshIdentifier_eq,
    `CertiLeanTest.EndToEnd.ByteComparisonsBefore61.resolveIdentifier_eq,
    `CertiLeanTest.EndToEnd.ByteComparisonsBefore61.sourceIdentifier_eq,
    `CertiLeanTest.EndToEnd.ByteComparisonsBefore61.surfaceSizeOf_eq,
    `CertiLeanTest.EndToEnd.ByteComparisonsBefore62.externalFunction_eq,
    `CertiLeanTest.EndToEnd.ByteComparisonsBefore62.startsWith_eq,
    `CertiLeanTest.EndToEnd.ByteComparisonsBefore64.headerBodies_eq_items,
    `CertiLeanTest.EndToEnd.ByteComparisonsBefore64.instDecidableEqExternalFunction.decEq_eq,
    `CertiLeanTest.EndToEnd.CallableBefore70.checkSurfaceOccurrence_eq,
    `CertiLeanTest.EndToEnd.DeclarationBytesBefore68.instDecidableEqFunctionDeclaration.decEq_eq,
    `CertiLeanTest.EndToEnd.DeclarationBytesBefore68.instDecidableEqParameter.decEq_eq,
    `CertiLeanTest.EndToEnd.EntryCheck.NoIntBodies.definedFunctionNames_eq_of_inputNoIntBodies,
    `CertiLeanTest.EndToEnd.EntryCheck.NoIntBodies.definedFunctionNames_eq_of_noIntBodies,
    `CertiLeanTest.EndToEnd.EntryCheck.answer_check,
    `CertiLeanTest.EndToEnd.EntryCheck.answer_checkAt,
    `CertiLeanTest.EndToEnd.EntryCheck.answer_definedGlobals,
    `CertiLeanTest.EndToEnd.EntryCheck.answer_globals,
    `CertiLeanTest.EndToEnd.EntryCheck.answer_inputCheck,
    `CertiLeanTest.EndToEnd.EntryCheck.answer_runs,
    `CertiLeanTest.EndToEnd.EntryCheck.answer_target,
    `CertiLeanTest.EndToEnd.EntryCheck.classify_check,
    `CertiLeanTest.EndToEnd.EntryCheck.classify_checkAt,
    `CertiLeanTest.EndToEnd.EntryCheck.classify_globals,
    `CertiLeanTest.EndToEnd.EntryCheck.classify_target,
    `CertiLeanTest.EndToEnd.EntryCheck.identity_check,
    `CertiLeanTest.EndToEnd.EntryCheck.identity_checkAt,
    `CertiLeanTest.EndToEnd.EntryCheck.identity_globals,
    `CertiLeanTest.EndToEnd.EntryCheck.identity_target,
    `CertiLeanTest.EndToEnd.EntryCheck.mask_check,
    `CertiLeanTest.EndToEnd.EntryCheck.second_check,
    `CertiLeanTest.EndToEnd.EntryCheck.second_runs,
    `CertiLeanTest.EndToEnd.EntryCheckBefore69.checkAt_eq,
    `CertiLeanTest.EndToEnd.EntryCheckBefore69.check_eq,
    `CertiLeanTest.EndToEnd.EntryCheckBefore69.input?_eq,
    `CertiLeanTest.EndToEnd.EntryCheckBefore69.target?_eq,
    `CertiLeanTest.EndToEnd.ErasedInitializer.base_erased_excluded,
    `CertiLeanTest.EndToEnd.ErasedInitializer.base_erased_statements,
    `CertiLeanTest.EndToEnd.ErasedInitializer.before60_erased_excluded,
    `CertiLeanTest.EndToEnd.ErasedInitializer.before60_erased_statements,
    `CertiLeanTest.EndToEnd.ErasedInitializer.build_base,
    `CertiLeanTest.EndToEnd.ErasedInitializer.build_before60,
    `CertiLeanTest.EndToEnd.ErasedInitializer.clightBuild_base,
    `CertiLeanTest.EndToEnd.ErasedInitializer.clightBuild_before60,
    `CertiLeanTest.EndToEnd.ErasedInitializer.declarationStatements_base,
    `CertiLeanTest.EndToEnd.ErasedInitializer.declarationStatements_before60,
    `CertiLeanTest.EndToEnd.ErasedInitializer.erased_statements,
    `CertiLeanTest.EndToEnd.ErasedInitializer.erased_text,
    `CertiLeanTest.EndToEnd.ErasedInitializer.isObj_eq_false_of_isScalar,
    `CertiLeanTest.EndToEnd.ErasedInitializer.localStatements_base,
    `CertiLeanTest.EndToEnd.ErasedInitializer.localStatements_before60,
    `CertiLeanTest.EndToEnd.ErasedInitializer.mapM_agree,
    `CertiLeanTest.EndToEnd.ErasedInitializer.mapM_base,
    `CertiLeanTest.EndToEnd.ErasedInitializer.mapM_before60,
    `CertiLeanTest.EndToEnd.ErasedInitializer.object_statements,
    `CertiLeanTest.EndToEnd.ErasedInitializer.phaseSection_base,
    `CertiLeanTest.EndToEnd.ErasedInitializer.phaseSection_before60,
    `CertiLeanTest.EndToEnd.ErasedInitializer.valid_base,
    `CertiLeanTest.EndToEnd.ErasedInitializer.valid_before60,
    `CertiLeanTest.EndToEnd.FunctionTableBefore185.resolveFunctionTable_eq,
    `CertiLeanTest.EndToEnd.ItemBytesBefore68.isOnceCellDefinition_eq,
    `CertiLeanTest.EndToEnd.ItemBytesBefore68.isOnceCellNamed_eq,
    `CertiLeanTest.EndToEnd.ItemBytesBefore68.lowerItems_eq,
    `CertiLeanTest.EndToEnd.ItemBytesBefore68.redeclares_eq,
    `CertiLeanTest.EndToEnd.LineRouteBefore175.Closing.Input.lineCalleeReady_imp,
    `CertiLeanTest.EndToEnd.LineRouteBefore175.Closing.Input.papLineCalleeReady_imp,
    `CertiLeanTest.EndToEnd.LineRouteBefore175.Closing.lineReady_imp,
    `CertiLeanTest.EndToEnd.LineRouteBefore175.Closing.lineValueCheck_imp,
    `CertiLeanTest.EndToEnd.LineRouteBefore175.Closing.papCasesReady_imp,
    `CertiLeanTest.EndToEnd.LineRouteBefore175.Closing.papLineReady_imp,
    `CertiLeanTest.EndToEnd.LineRouteBefore175.selfCallBody_ready,
    `CertiLeanTest.EndToEnd.LookupBytesBefore68.findLocal?_eq,
    `CertiLeanTest.EndToEnd.LookupBytesBefore68.registerString_eq,
    `CertiLeanTest.EndToEnd.ModuleLinksBefore72.calleesCheck_moduleTargets_nil,
    `CertiLeanTest.EndToEnd.ModuleLinksBefore72.moduleLinkedFunctions_eq,
    `CertiLeanTest.EndToEnd.ModuleLinksBefore72.rowBodyOf?_eq,
    `CertiLeanTest.EndToEnd.NameBytesBefore62.argumentsCheck_eq,
    `CertiLeanTest.EndToEnd.NameBytesBefore62.lexicalCheckBodyAlternativeList_eq,
    `CertiLeanTest.EndToEnd.NameBytesBefore62.lexicalCheckBodyAlternative_eq,
    `CertiLeanTest.EndToEnd.NameBytesBefore62.lexicalCheckBodyAlternatives_eq,
    `CertiLeanTest.EndToEnd.NameBytesBefore62.lexicalCheckBody_eq,
    `CertiLeanTest.EndToEnd.NameBytesBefore62.typeCheck_eq,
    `CertiLeanTest.EndToEnd.NameBytesBefore62.valueBound_eq,
    `CertiLeanTest.EndToEnd.NameBytesBefore67.checkWithoutNumbers_eq,
    `CertiLeanTest.EndToEnd.NameBytesBefore67.externalDeclarationBEq_eq,
    `CertiLeanTest.EndToEnd.NameBytesBefore67.isUInt8_eq,
    `CertiLeanTest.EndToEnd.NameBytesBefore71.altListScopedOk_eq,
    `CertiLeanTest.EndToEnd.NameBytesBefore71.altScopedOk_eq,
    `CertiLeanTest.EndToEnd.NameBytesBefore71.altsScopedOk_eq,
    `CertiLeanTest.EndToEnd.NameBytesBefore71.build_eq,
    `CertiLeanTest.EndToEnd.NameBytesBefore71.cName_eq,
    `CertiLeanTest.EndToEnd.NameBytesBefore71.calleesCheck_eq,
    `CertiLeanTest.EndToEnd.NameBytesBefore71.canonical_eq,
    `CertiLeanTest.EndToEnd.NameBytesBefore71.closedSummaries_eq,
    `CertiLeanTest.EndToEnd.NameBytesBefore71.constructorTags_eq,
    `CertiLeanTest.EndToEnd.NameBytesBefore71.constructorTypeKey_eq_getPrefix,
    `CertiLeanTest.EndToEnd.NameBytesBefore71.externNameCheck_eq,
    `CertiLeanTest.EndToEnd.NameBytesBefore71.isTailCall_eq,
    `CertiLeanTest.EndToEnd.NameBytesBefore71.lineGlobals_eq,
    `CertiLeanTest.EndToEnd.NameBytesBefore71.lineValueCheck_eq,
    `CertiLeanTest.EndToEnd.NameBytesBefore71.lineValueCheck_fvar,
    `CertiLeanTest.EndToEnd.NameBytesBefore71.lineValueCheck_self,
    `CertiLeanTest.EndToEnd.NameBytesBefore71.lookup_eq,
    `CertiLeanTest.EndToEnd.NameBytesBefore71.moduleCheck_eq,
    `CertiLeanTest.EndToEnd.NameBytesBefore71.moduleFunctions_eq,
    `CertiLeanTest.EndToEnd.NameBytesBefore71.ofDecls_eq,
    `CertiLeanTest.EndToEnd.NameBytesBefore71.ofTypeName_eq,
    `CertiLeanTest.EndToEnd.NameBytesBefore71.optionalMainText_eq,
    `CertiLeanTest.EndToEnd.NameBytesBefore71.requireFunction_eq,
    `CertiLeanTest.EndToEnd.NameBytesBefore71.rowOf?_eq,
    `CertiLeanTest.EndToEnd.NameBytesBefore71.scopedOk_eq,
    `CertiLeanTest.EndToEnd.NameBytesBefore71.signatureCheck_eq,
    `CertiLeanTest.EndToEnd.NameBytesBefore71.tagsLegalCheckWith_eq,
    `CertiLeanTest.EndToEnd.NameBytesBefore71.tagsLegalCheckWith_impl,
    `CertiLeanTest.EndToEnd.NameBytesBefore71.toEmitEnvironment_eq,
    `CertiLeanTest.EndToEnd.NameBytesBefore72.BodyModule.checkCall_eq,
    `CertiLeanTest.EndToEnd.NameBytesBefore72.BodyModule.checkGroundRead_imp,
    `CertiLeanTest.EndToEnd.NameBytesBefore72.BodyModule.checkOnceRead_eq,
    `CertiLeanTest.EndToEnd.NameBytesBefore72.CallParameterTypes.checkModule_eq,
    `CertiLeanTest.EndToEnd.NameBytesBefore72.CallResultType.checkExtern_eq,
    `CertiLeanTest.EndToEnd.NameBytesBefore72.CallResultType.checkModule_eq,
    `CertiLeanTest.EndToEnd.NameBytesBefore72.CallResultType.externType?_eq,
    `CertiLeanTest.EndToEnd.NameBytesBefore72.CallResultType.ofNatKind?_eq,
    `CertiLeanTest.EndToEnd.NameBytesBefore72.CallTarget.checkExtern_eq,
    `CertiLeanTest.EndToEnd.NameBytesBefore72.Closing.lineCheckAlternativeList_imp,
    `CertiLeanTest.EndToEnd.NameBytesBefore72.Closing.lineCheckAlternative_imp,
    `CertiLeanTest.EndToEnd.NameBytesBefore72.Closing.lineCheckAlternatives_imp,
    `CertiLeanTest.EndToEnd.NameBytesBefore72.Closing.lineCheck_imp,
    `CertiLeanTest.EndToEnd.NameBytesBefore72.Closing.lineValueCheck_imp,
    `CertiLeanTest.EndToEnd.NameBytesBefore72.Direct.FunctionInfo.argumentTypes_eq,
    `CertiLeanTest.EndToEnd.NameBytesBefore72.Direct.boxedArgumentDeclarations_eq,
    `CertiLeanTest.EndToEnd.NameBytesBefore72.Direct.declarationParameters_eq,
    `CertiLeanTest.EndToEnd.NameBytesBefore72.Direct.emitFullApplication_eq,
    `CertiLeanTest.EndToEnd.NameBytesBefore72.Direct.emitFunctionDefinition_eq,
    `CertiLeanTest.EndToEnd.NameBytesBefore72.Direct.emitTailCall_eq,
    `CertiLeanTest.EndToEnd.NameBytesBefore72.Direct.parameterEqualsArgument_eq,
    `CertiLeanTest.EndToEnd.NameBytesBefore72.Initialization.mainHasExitCode_eq,
    `CertiLeanTest.EndToEnd.NameBytesBefore72.Initialization.runtimeInitializationFunction_eq,
    `CertiLeanTest.EndToEnd.NameBytesBefore72.Readback.JoinDen.insert_eq,
    `CertiLeanTest.EndToEnd.NameBytesBefore72.Resolve.callMode_eq,
    `CertiLeanTest.EndToEnd.NameBytesBefore72.Resolve.joinDeclaration?_eq,
    `CertiLeanTest.EndToEnd.NameBytesBefore72.Resolve.localBinderName?_eq,
    `CertiLeanTest.EndToEnd.NameBytesBefore72.Resolve.localType?_eq,
    `CertiLeanTest.EndToEnd.NameBytesBefore72.ScalarSetChain.strip_eq,
    `CertiLeanTest.EndToEnd.NameBytesBefore72.State.write_eq,
    `CertiLeanTest.EndToEnd.NameBytesBefore72.isConstType_eq,
    `CertiLeanTest.EndToEnd.NameBytesBefore73.CallTarget.checkOrdinary_eq,
    `CertiLeanTest.EndToEnd.NameBytesBefore73.boxSmall?_eq,
    `CertiLeanTest.EndToEnd.NameBytesBefore73.boxingScalarType?_eq,
    `CertiLeanTest.EndToEnd.NameBytesBefore73.primBase?_eq,
    `CertiLeanTest.EndToEnd.NameBytesBefore73.scalarByteWidth?_eq,
    `CertiLeanTest.EndToEnd.NameBytesBefore73.storeAlignment_eq,
    `CertiLeanTest.EndToEnd.ReadyBytesBefore68.certifyJumpCNamesStable_eq,
    `CertiLeanTest.EndToEnd.ReadyBytesBefore68.checkDecl_eq,
    `CertiLeanTest.EndToEnd.ReadyBytesBefore68.checkDeclaration_eq,
    `CertiLeanTest.EndToEnd.ReadyBytesBefore68.checkSurfaceOccurrence_eq,
    `CertiLeanTest.EndToEnd.ReadyBytesBefore68.joins_checkCodeWithFuel_eq,
    `CertiLeanTest.EndToEnd.ReadyBytesBefore68.names_checkCodeWithFuel_eq,
    `CertiLeanTest.EndToEnd.ReservedNumbersBefore62.reservedNumbers_eq,
    `CertiLeanTest.EndToEnd.SelectionBytesBefore68.decBody_eq,
    `CertiLeanTest.EndToEnd.SelectionBytesBefore68.intOfNatBodies_eq,
    `CertiLeanTest.EndToEnd.SelectionBytesBefore68.natToIntBody_eq,
    `CertiLeanTest.EndToEnd.SelectionBytesBefore68.ofBitVecBodies_eq,
    `CertiLeanTest.EndToEnd.SelectionBytesBefore68.ofIntBodies_eq,
    `CertiLeanTest.EndToEnd.SelectionBytesBefore68.ofNatBodies_eq,
    `CertiLeanTest.EndToEnd.SelectionBytesBefore68.scalarToInt64Bodies_eq,
    `CertiLeanTest.EndToEnd.SurfaceBefore60.instDecidableEqCType_eq,
    `CertiLeanTest.EndToEnd.TypeNameBytesBefore68.boxOperationName_eq,
    `CertiLeanTest.EndToEnd.TypeNameBytesBefore68.closedTermReadName_eq,
    `CertiLeanTest.EndToEnd.TypeNameBytesBefore68.isObjectType_eq,
    `CertiLeanTest.EndToEnd.TypeNameBytesBefore68.ofImpureType?_eq,
    `CertiLeanTest.EndToEnd.TypeNameBytesBefore68.scalarProjectionName?_eq,
    `CertiLeanTest.EndToEnd.TypeNameBytesBefore68.unboxOpName_eq,
    `CertiLeanTest.EndToEnd.TypeNameBytesBefore70.boxOperationParameterTypes_eq,
    `CertiLeanTest.EndToEnd.TypeNameBytesBefore70.scalarUpdateName?_eq,
    `CertiLeanTest.EndToEnd.TypeNameBytesBefore70.scalarUpdateParameterTypes_eq,
    `CertiLeanTest.EndToEnd.TypeNameBytesBefore70.unboxOpName_eq,
    `CertiLeanTest.EndToEnd.TypeNameBytesBefore70.unboxOperationName_eq,
    `CertiLeanTest.EndToEnd.TypeNameBytesBefore70.unboxOperationResultType_eq,
    `CertiLeanTest.EndToEnd.TypeNameBytesBefore71.declarationInitializationText_eq,
    `CertiLeanTest.EndToEnd.TypeNameBytesBefore71.declarationStatements_eq,
    `CertiLeanTest.EndToEnd.TypeNameBytesBefore71.fileHeaderText_eq,
    `CertiLeanTest.EndToEnd.TypeNameBytesBefore71.functionInfo_eq,
    `CertiLeanTest.EndToEnd.TypeNameBytesBefore71.markPersistentText_eq,
    `CertiLeanTest.EndToEnd.TypeNameBytesBefore71.renderImports_eq,
    `CertiLeanTest.Header.FrameOwnedBefore93.callReturnsFrom_of_callsReturnOwned_at_parameters,
    `CertiLeanTest.Header.FrameOwnedBefore93.callReturnsFrom_of_callsReturnOwned_parameters,
    `CertiLeanTest.Header.FrameOwnedBefore93.computes_of_callsReturnOwned_parameters,
    `CertiLeanTest.Header.FrameOwnedBefore93.globalRead_first,
    `CertiLeanTest.Header.FrameOwnedBefore93.ownedFrameMemory_of_before93,
    `CertiLeanTest.Header.LoweringBefore55.definedFunctionNames_eq_append,
    `CertiLeanTest.Header.LoweringBefore55.definedFunctionNames_eq_append_before84,
    `CertiLeanTest.Header.LoweringBefore55.definedFunctionNames_eq_iff,
    `CertiLeanTest.Header.LoweringBefore55.definedFunctionNames_eq_iff_before81,
    `CertiLeanTest.Header.LoweringBefore55.definedFunctionNames_eq_iff_before84,
    `CertiLeanTest.Header.LoweringBefore55.definedFunctionNames_ne_before81,
    `CertiLeanTest.Header.LoweringBefore55.definedFunctionNames_ne_before84,
    `CertiLeanTest.Header.LoweringBefore55.headerDefinitions_eq_bind,
    `CertiLeanTest.Header.LoweringBefore55.headerDefinitions_eq_bind_before84,
    `CertiLeanTest.Header.LoweringBefore55.headerDefinitions_eq_iff,
    `CertiLeanTest.Header.LoweringBefore55.headerDefinitions_eq_iff_before81,
    `CertiLeanTest.Header.LoweringBefore55.headerDefinitions_eq_iff_before84,
    `CertiLeanTest.Header.LoweringBefore55.headerDefinitions_ne_before81,
    `CertiLeanTest.Header.LoweringBefore55.headerDefinitions_ne_before84,
    `CertiLeanTest.Header.LoweringBefore81.definedFunctionNames_eq,
    `CertiLeanTest.Header.LoweringBefore81.definedFunctionNames_eq_append,
    `CertiLeanTest.Header.LoweringBefore81.definedFunctionNames_eq_append_before84,
    `CertiLeanTest.Header.LoweringBefore81.definedFunctionNames_eq_before84,
    `CertiLeanTest.Header.LoweringBefore81.headerDefinitions_eq,
    `CertiLeanTest.Header.LoweringBefore81.headerDefinitions_eq_before84,
    `CertiLeanTest.Header.LoweringBefore81.headerDefinitions_eq_bind,
    `CertiLeanTest.Header.LoweringBefore81.headerDefinitions_eq_bind_before84,
    `CertiLeanTest.Header.LoweringBefore84.definedFunctionNames_eq,
    `CertiLeanTest.Header.LoweringBefore84.definedFunctionNames_eq_append,
    `CertiLeanTest.Header.LoweringBefore84.headerDefinitions_eq,
    `CertiLeanTest.Header.LoweringBefore84.headerDefinitions_eq_bind,
    `CertiLeanTest.Header.UIntDefinitionsBefore64.addedSymbols,
    `CertiLeanTest.Header.UIntDefinitionsBefore64.definitions_eq_filter,
    `CertiLeanTest.InitializerBase.CertiLean.EndToEnd.EntryCheck.Render.declarationStatements_render,
    `CertiLeanTest.InitializerBase.CertiLean.EndToEnd.EntryCheck.Render.initialization_render,
    `CertiLeanTest.InitializerBase.CertiLean.EndToEnd.EntryCheck.Render.localStatements_render,
    `CertiLeanTest.InitializerBase.CertiLean.EndToEnd.EntryCheck.Render.mapM_render,
    `CertiLeanTest.InitializerBase.CertiLean.EndToEnd.EntryCheck.Render.of_initializersCheck,
    `CertiLeanTest.InitializerBase.CertiLean.EndToEnd.EntryCheck.Render.phaseSection_render,
    `CertiLeanTest.InitializerBase.CertiLean.EndToEnd.EntryCheck.Render.render_eq_of_valid,
    `CertiLeanTest.InitializerBase.CertiLean.EndToEnd.EntryCheck.Render.sections_render,
    `CertiLeanTest.Source.StringDataBefore89.externalCall_iff,
    `CertiLeanTest.Source.StringDataBefore89.hi_eq,
    `CertiLeanTest.Source.StringDataBefore89.stringDataMemory_eq,
    `CertiLeanTest.Source.StringDataBefore89.stringDataValue_eq
  ]
  let present := excluded.filter env.contains
  unless present.isEmpty do
    throwError "public audit exclusions still declared: {present.toList}"
