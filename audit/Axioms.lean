/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen
import LeanCodegen.Tactic.Axioms
import LeanCodegenTest.EmitC
import LeanCodegenTest.Codegen.LinkCaller
import LeanCodegenTest.Codegen.ObjectCasesModuleRun
import LeanCodegenTest.Codegen.ModuleWrapperRun
import LeanCodegenTest.Codegen.LinkImport
import LeanCodegenTest.Codegen.LinkImportCall
import LeanCodegenTest.Codegen.CountedPap
import LeanCodegenTest.Codegen.OnceRead
import LeanCodegenTest.Codegen.OnceCells
import LeanCodegenTest.EndToEnd.EntryCheck
import LeanCodegenTest.EndToEnd.EntryCheck.Calls
import LeanCodegenTest.EndToEnd.EntryCheck.CallsFragment
import LeanCodegenTest.EndToEnd.EntryCheck.NoIntBodies
import LeanCodegenTest.EndToEnd.ErasedInitializer
import LeanCodegenTest.EndToEnd.IncludesFor
import LeanCodegenTest.Header.OfBitVecRoundTrip
import LeanCodegenTest.Tactic.Kernel
import LeanCodegenTest.EndToEnd.EntryCheck.ModuleReturns
import LeanCodegenTest.EndToEnd.EntryCheck.Module
import LeanCodegenTest.Source.ClaimCalls
import LeanCodegenTest.Header.ApplicationTotal
import LeanCodegenTest.Header.OwnedApplication
import LeanCodegenTest.Header.SharedApplication
import LeanCodegenTest.Header.StringLiteralCall
import LeanCodegenTest.Source.ImageList
import LeanCodegenTest.Source.StringData
import LeanCodegenTest.Header.StringDataCall
import LeanCodegenTest.Header.PapInitialization
import LeanCodegenTest.Header.GlobalCodeClosure

/-!
# Axiom audit

Run from the repository root:

```bash
lake build LeanCodegen LeanCodegenTest
lake env lean audit/Axioms.lean
```

The command checks 6554 declarations: each must exist
and depend on no axiom other than `propext`, `Classical.choice` and
`Quot.sound`. It fails with every deviation (through
`LeanCodegen.Tactic.Axioms.assertAxioms`) and otherwise reports the number of
declarations checked. A final `#assert_axioms prefix LeanCodegen` checks the
same for every constant under the `LeanCodegen` namespace that this file
imports, so a declaration missing from the list is still audited.

The instrumented-emitter theorems now live in the test library, which is why
`LeanCodegenTest.EmitC` is imported.
-/

namespace LeanCodegen.Audit.Axioms

open Lean Elab Command

set_option maxRecDepth 32768 in
/-- The declarations whose axioms are checked. The literal has more than 2500 entries, beyond the default
recursion depth of the array-literal elaborator (hence the `maxRecDepth` above). -/
def targets : Array Name := #[
  `LeanCodegen.CheckScope.denote_addParams,
  `LeanCodegen.validateDecl_sound,
  `LeanCodegen.Runtime.HeapObject.Valid.tag_le_byte,
  `LeanCodegen.Runtime.State.WellFormed.heap_caseTag_le_byte,
  `LeanCodegen.Runtime.State.WellFormed.heap_caseTag_lt_uint32,
  `LeanCodegen.Runtime.Value.ObjectCaseTagBounded.caseTag_lt_uint32,
  `LeanCodegen.Runtime.State.allocateConstructor_wellFormed,
  `String.toList,
  `String.length,
  `String.length_utf8EncodeChar,
  `LeanCodegen.Runtime.Char.one_le_utf8Size,
  `LeanCodegen.Runtime.List.length_le_utf8Encode_size,
  `LeanCodegen.Runtime.String.length_le_utf8ByteSize,
  `LeanCodegen.Runtime.HeapObject.initialString_valid,
  `LeanCodegen.Runtime.LiteralEvaluation.deterministic,
  `LeanCodegen.Runtime.withConcreteLiteral_refines,
  `LeanCodegen.Runtime.HeapObject.initialBoxedScalar_valid,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.NaturalLetEdge.ofLocatedEntry,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ErasedLetProgramEnvironment.naturalLetEdge,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.FramedLocatedEntryRelation.afterNaturalLet,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.JumpStructuralEnvironment.toJumpEdgeLaw,
  `LeanCodegen.Runtime.BoxEvaluation.total,
  `LeanCodegen.Runtime.BoxEvaluation.preserves_wellFormed,
  `LeanCodegen.Runtime.BoxEvaluation.unbox,
  `LeanCodegen.Runtime.withConcreteBoxing_refines,
  `LeanCodegen.Exec.adjacentIncrements_iff,
  `LeanCodegen.Exec.incrementsAcrossContextAt_iff,
  `LeanCodegen.Runtime.model_incrementAdditive,
  `LeanCodegen.Runtime.RefCount.sharedFlag_increment_eq_of_live,
  `LeanCodegen.Runtime.Increment.preserves_isShared_of_stable,
  `LeanCodegen.Runtime.Increment.isShared_iff,
  `LeanCodegen.Runtime.Increment.after_write_iff,
  `LeanCodegen.BlockContext.letIsShared_commutesIncrementAt,
  `LeanCodegen.Exec.incrementsAcrossIsSharedLet_iff,
  `LeanCodegen.Runtime.USizeSet.preserves_wellFormed,
  `LeanCodegen.Runtime.HeapObject.withScalarBytes_valid,
  `LeanCodegen.Runtime.ScalarSet.preserves_wellFormed,
  `LeanCodegen.Runtime.ScalarSet.project,
  `LeanCodegen.LetReady.box_type,
  `LeanCodegen.Runtime.Increment.preserves_wellFormed,
  `LeanCodegen.Runtime.DecrementNonfinal.preserves_wellFormed,
  `LeanCodegen.Runtime.State.replaceObject_heapOwnedCount,
  `LeanCodegen.Runtime.State.eraseObject_heapOwnedCount,
  `LeanCodegen.Runtime.SynchronousReleaseStep.final_has_no_other_owners,
  `LeanCodegen.Runtime.SynchronousReleaseStep.preserves_synchronousHeap,
  `LeanCodegen.Runtime.ExplicitObjectValuesRelation.simulateReleaseStep,
  `LeanCodegen.Runtime.ExplicitObjectValuesRelation.simulateRelease,
  `LeanCodegen.Runtime.ExplicitHeapCorrespondence.simulateSharedReset,
  `LeanCodegen.Runtime.withConcreteReset_explicitResetRefinement,
  `LeanCodegen.Runtime.ReuseEvaluation.preserves_wellFormed,
  `LeanCodegen.Runtime.ReuseEvaluation.preserves_heapClosed,
  `LeanCodegen.Runtime.concreteReuse_simulation,
  `LeanCodegen.Runtime.withConcreteReuse_explicitReuseRefinement,
  `LeanCodegen.validateCoalesceInput_sound,
  `LeanCodegen.Runtime.ExplicitCastPlan.Evaluation.toExec,
  `LeanCodegen.Runtime.ExplicitCastPlan.Evaluation.toReturnExec,
  `LeanCodegen.Runtime.ExplicitCastPlan.Evaluation.toUSizeSetExec,
  `LeanCodegen.Runtime.ExplicitCastPlan.Evaluation.toScalarSetExec,
  `LeanCodegen.Runtime.ExplicitArgsPlan.Evaluation.toExec,
  `LeanCodegen.Runtime.ExplicitArgsPlan.Evaluation.toFullApplyExec,
  `LeanCodegen.Runtime.ExplicitArgsPlan.Evaluation.toJumpExec,
  `LeanCodegen.Runtime.BoxedWrapperPlan.exec,
  `LeanCodegen.Runtime.BoxEvaluation.preserves_heap,
  `LeanCodegen.Runtime.UnboxEvaluation.transport_heap,
  `LeanCodegen.Runtime.ScalarRepresentation.transport_heap,
  `LeanCodegen.Runtime.ExplicitCastPlan.scalar_evaluation_exists,
  `LeanCodegen.Runtime.ExplicitCastPlan.Evaluation.preserves_scalarRepresentation,
  `LeanCodegen.Runtime.ExplicitCastPlan.Evaluation.preserves_wellFormed,
  `LeanCodegen.Runtime.ExplicitResultCastPlan.Evaluation.toExec,
  `LeanCodegen.Runtime.ExplicitResultPlan.Evaluation.toExec,
  `LeanCodegen.Runtime.ExplicitLetPlan.Evaluation.toExec,
  `LeanCodegen.Runtime.ExplicitAltsPlan.selectAlt?_some,
  `LeanCodegen.Runtime.ExplicitValueRelation.unbox_of_tobject,
  `LeanCodegen.Runtime.ExplicitArgsPlan.ConstructorReady.closureApplyScalarSimulation_exists,
  `LeanCodegen.Runtime.usizeProjectionSimulation_exists,
  `LeanCodegen.Runtime.scalarProjectionSimulation_exists,
  `LeanCodegen.Runtime.ExplicitHeapCorrespondence.allocateObjects,
  `LeanCodegen.Runtime.State.RelatedValues.allocateBoth,
  `LeanCodegen.Runtime.ExplicitValueContext.SourceBelow.allocate,
  `LeanCodegen.Runtime.ExplicitValueContext.SourceBelow.write,
  `LeanCodegen.Runtime.ExplicitLiteralSourceReady.target_ready,
  `LeanCodegen.Runtime.explicitLiteralSimulation_exists,
  `LeanCodegen.Runtime.ExplicitLiteralSourceReady.simulation_exists,
  `LeanCodegen.Runtime.concreteUSizeSet_simulation,
  `LeanCodegen.Runtime.concreteScalarSet_simulation,
  `LeanCodegen.Runtime.ExplicitCodePlan.Simulation.toSourceExec,
  `LeanCodegen.Runtime.ExplicitCodePlan.Simulation.toTargetExec,
  `LeanCodegen.Runtime.ExplicitCodePlan.Simulation.resultsRelated,
  `LeanCodegen.Runtime.ExplicitValueRelation.caseTag?_some_of_isObject,
  `LeanCodegen.Runtime.ExplicitParamBindPlan.bindParams_exists,
  `LeanCodegen.Runtime.ExplicitCastPlan.Simulation.toCasesSimulation_nonempty,
  `LeanCodegen.Runtime.ExplicitArgsPlan.CallReady.toJumpSimulationFromEnv_nonempty,
  `LeanCodegen.Runtime.ExplicitCodePlan.Composition.toSimulation_nonempty,
  `LeanCodegen.Runtime.ExplicitCodePlan.Composition.semanticPreservation,
  `LeanCodegen.Runtime.ExplicitCodePlan.Preserves.semanticPreservation,
  `LeanCodegen.Runtime.ExplicitCodePlan.PreservationResources.toPreserves,
  `LeanCodegen.Runtime.ExplicitCodePlan.PreservationResources.semanticPreservation,
  `LeanCodegen.Runtime.ExplicitBoxingPassRun,
  `LeanCodegen.Runtime.ExplicitBoxingAuxiliaryDecl.exec,
  `LeanCodegen.Runtime.ExplicitBoxingWrapperDecl.exec,
  `LeanCodegen.Runtime.ExplicitBoxingCodeTranslation.semanticPreservation,
  `LeanCodegen.Runtime.ExplicitBoxingOutputCodeMember.semanticPreservation,
  `LeanCodegen.Runtime.ExplicitBoxingOutputAuxiliaryMember.exec,
  `LeanCodegen.Runtime.ExplicitBoxingOutputWrapperMember.exec,
  `LeanCodegen.Runtime.ExplicitBoxingValidatedDecl.semanticPreservation,
  `LeanCodegen.Runtime.DeadCodeTrace.ProtectedCertificate.observation,
  `LeanCodegen.Runtime.UsedLocalDecls.Live,
  `Lean.FVarIdSet,
  `Std.TreeSet,
  `Std.TreeSet.contains,
  `Std.TreeMap,
  `Std.TreeMap.contains,
  `Lean.Name.quickCmp,
  `LeanCodegen.Runtime.JoinEnv.AgreesOnUsed,
  `LeanCodegen.Runtime.JoinEnv.AgreesOnUsed.refl,
  `LeanCodegen.Runtime.JoinEnv.RelatedOnUsed,
  `LeanCodegen.Runtime.JoinEnv.RelatedOnUsed.of_agrees,
  `LeanCodegen.Runtime.DeadJoinDeclCompatible,
  `LeanCodegen.Runtime.DeadJoinDeclCompatible.refl,
  `LeanCodegen.Runtime.ExecResult.AgreesOnUsedOr.forgetProtected,
  `LeanCodegen.Runtime.ExecResult.AgreesOnUsedOr,
  `LeanCodegen.Runtime.ExecResult.AgreesOnUsed,
  `LeanCodegen.Runtime.State.AgreesOnUsedOr,
  `LeanCodegen.Runtime.JoinEnv.DeadCompatibleOnUsed.refl,
  `LeanCodegen.Runtime.State.AgreesOn.refl,
  `LeanCodegen.Runtime.ExplicitValueRelation.transportTargetHeap,
  `LeanCodegen.Runtime.ExplicitValueRelation.transportEmbedding,
  `LeanCodegen.Runtime.ExplicitValueRelation.transport,
  `LeanCodegen.Runtime.ExplicitStateRelation.forgetTargetLocals,
  `LeanCodegen.Runtime.ExplicitStateRelation.forgetTargetLocals_extends,
  `LeanCodegen.Runtime.ExplicitExecResultRelation,
  `LeanCodegen.Runtime.ExplicitExecResultsRelated,
  `LeanCodegen.Runtime.ExplicitExecResultsRelated.transportTargetAgrees,
  `LeanCodegen.Runtime.DeadCodeTrace.ProtectedObservation.refinement,
  `LeanCodegen.Runtime.ExplicitDeadEliminationEvidence.refinement,
  `LeanCodegen.Runtime.ExplicitDeadEliminationCertificate.simulate,
  `LeanCodegen.CompCert.V318.Clight.Positive.toNat_pos,
  `LeanCodegen.EmitC.Resolve.FunctionSection.context_localName,
  `LeanCodegen.EmitC.Resolve.FunctionSection.context_localType,
  `LeanCodegen.EmitC.Resolve.FunctionSection.context_joinInfo,
  `LeanCodegen.EmitC.UpstreamBridge.reconstructedFileHeader_eq_upstream,
  `LeanCodegen.EmitC.UpstreamBridge.reconstructedFileFooter_eq_upstream,
  `LeanCodegen.EmitC.UpstreamBridge.reconstructedWithErrRet_eq_upstream,
  `LeanCodegen.EmitC.UpstreamBridge.reconstructedEmitMarkPersistent_eq_upstream,
  `LeanCodegen.EmitC.UpstreamBridge.reconstructedEmitDeclInit_eq_upstream,
  `LeanCodegen.EmitC.UpstreamBridge.reconstructedEmitInitFn_eq_upstream,
  `LeanCodegen.EmitC.UpstreamBridge.reconstructedEmitLegacyInitFn_eq_upstream,
  `LeanCodegen.EmitC.UpstreamBridge.reconstructedEmitMainFnIfNeeded_eq_upstream,
  `LeanCodegen.EmitC.UpstreamBridge.reconstructedMain_eq_upstream,
  `LeanCodegen.EmitC.OutputComposition.emitCForDeclsViaBridge_eq,
  `LeanCodegen.EmitC.Public.FunctionSectionSlice.sound,
  `LeanCodegen.EmitC.Pipeline.FunctionSectionCertificate.sound,
  `LeanCodegen.EmitC.Pipeline.FunctionSectionCertificate.directTarget_eq,
  `LeanCodegen.EmitC.Direct.emitDefinitionList_functionDefinition_mem,
  `LeanCodegen.EmitC.Direct.emitFunctionSection_functionDefinition_mem,
  `LeanCodegen.EmitC.ToClight.lowerItems_functionDefinition_mem,
  `LeanCodegen.EmitC.ToClight.lowerTranslationUnit_functionDefinition_mem,
  `LeanCodegen.EmitC.Pipeline.FunctionSectionCertificate.emittedFunctionDefinition_mem,
  `LeanCodegen.EmitC.Pipeline.FunctionSectionCertificate.emittedLoweredFunction_mem,
  `LeanCodegen.EmitC.Pipeline.FunctionSectionCertificate.output_contains_text,
  `LeanCodegen.EmitC.Pipeline.FileEnvelopeCertificate.output_eq,
  `LeanCodegen.EmitC.Pipeline.GeneratedCTranslationUnitCertificate.output_eq,
  `LeanCodegen.EmitC.Pipeline.GeneratedCTranslationUnitCertificate.sound,
  `LeanCodegen.EmitC.Pipeline.validateGeneratedCTranslationUnit,
  `LeanCodegen.EmitC.Program.assemble_definitionNamesNodup,
  `LeanCodegen.EmitC.Program.assemble_main_eq,
  `LeanCodegen.EmitC.Program.assemble_loweredDefinition_mem,
  `LeanCodegen.EmitC.StageTrace.VerifiedStageTrace.output_eq_append,
  `LeanCodegen.EmitC.StageTrace.certify,
  `LeanCodegen.EmitC.StageTrace.VerifiedStageTrace.toGeneratedCTranslationUnitCertificate,
  `LeanCodegen.EmitC.StageTrace.VerifiedStageTrace.sound,
  `LeanCodegen.EmitC.StageTrace.HasVerifiedStageTrace.sound,
  `LeanCodegen.EmitC.StageTrace.Pipeline.GeneratedCTranslationUnitCertificate.hasVerifiedStageTrace,
  `LeanCodegen.EmitC.Instrumented.CheckedStageBuffers.output_eq,
  `LeanCodegen.EmitC.Instrumented.StateSnapshots.certify,
  `LeanCodegen.EmitC.Instrumented.CheckedExecution.output_eq,
  `LeanCodegen.EmitC.Instrumented.certifyExecution,
  `LeanCodegen.EmitC.InitializationClight.Certificate.sound,
  `LeanCodegen.EmitC.InitializationClight.certify,
  `LeanCodegen.EmitC.EntryPointClight.Certificate.sound,
  `LeanCodegen.EmitC.EntryPointClight.certify,
  `LeanCodegen.EmitC.Clight.Certificate.initializationAndMain_eq,
  `LeanCodegen.EmitC.Clight.Certificate.output_eq,
  `LeanCodegen.EmitC.Clight.Certificate.sound,
  `LeanCodegen.EmitC.Program.Certificate.definitionNamesNodup,
  `LeanCodegen.EmitC.Program.Certificate.programMain_eq,
  `LeanCodegen.EmitC.Program.lowerFunction_parameterCount,
  `LeanCodegen.EmitC.Program.Certificate.surfaceLoweredFunction_mem,
  `LeanCodegen.EmitC.Program.Certificate.surfaceAssembledFunction_mem,
  `LeanCodegen.EmitC.Program.Certificate.emittedFunctionDefinition_mem,
  `LeanCodegen.EmitC.Program.Certificate.emittedLoweredFunction_mem,
  `LeanCodegen.EmitC.Program.Certificate.emittedAssembledFunction_mem,
  `LeanCodegen.EmitC.Program.Certificate.functionResolutionOfMember,
  `LeanCodegen.EmitC.Program.Certificate.emittedFunctionResolution,
  `LeanCodegen.EmitC.Program.Certificate.sound,
  `LeanCodegen.EmitC.Program.ExecutableCertificate.mainFunctionDefinition_mem,
  `LeanCodegen.EmitC.Program.ExecutableCertificate.mainAssembledFunction_mem,
  `LeanCodegen.EmitC.Program.ExecutableCertificate.mainFunctionResolution,
  `LeanCodegen.EmitC.Program.ExecutableCertificate.mainResolutionIdentifier_eq,
  `LeanCodegen.EmitC.Program.ExecutableCertificate.mainParameterCount,
  `LeanCodegen.EmitC.Program.ExecutableCertificate.mainFunctionType_ne_standardInitial,
  `LeanCodegen.EmitC.Program.ExecutableCertificate.not_standardInitialState,
  `LeanCodegen.CompCert.V318.Clight.Statement.sourceSeq_append_label_ne_skip,
  `LeanCodegen.CompCert.V318.ClightSemantics.Steps.trans,
  `LeanCodegen.CompCert.V318.ClightSemantics.AllocateVariables,
  `LeanCodegen.CompCert.V318.ClightSemantics.AllocateVariables.preservesLookup,
  `LeanCodegen.CompCert.V318.ClightSemantics.AllocateVariables.lookupOfMember,
  `LeanCodegen.CompCert.V318.ClightSemantics.AssignmentReadback,
  `LeanCodegen.CompCert.V318.ClightSemantics.PointerMemoryLaws,
  `LeanCodegen.CompCert.V318.ClightSemantics.BindParameters,
  `LeanCodegen.CompCert.V318.ClightSemantics.ParameterValueMember,
  `LeanCodegen.CompCert.V318.ClightSemantics.BindParameters.preservesDereference,
  `LeanCodegen.CompCert.V318.ClightSemantics.BindParameters.dereferenceOfMember,
  `LeanCodegen.CompCert.V318.ClightSemantics.createUndefinedTemps,
  `LeanCodegen.CompCert.V318.ClightSemantics.bindParameterTemps,
  `LeanCodegen.CompCert.V318.ClightSemantics.FunctionEntry1,
  `LeanCodegen.CompCert.V318.ClightSemantics.FunctionEntry1.localLookup,
  `LeanCodegen.CompCert.V318.ClightSemantics.FunctionEntry1.parameterDereference,
  `LeanCodegen.CompCert.V318.ClightSemantics.FunctionEntry1.singletonParameterDereference,
  `LeanCodegen.CompCert.V318.ClightSemantics.FunctionEntry1LocalBlocksInjective,
  `LeanCodegen.CompCert.V318.ClightSemantics.FunctionEntry1PreexistingBlockDistinctFromLocals,
  `LeanCodegen.CompCert.V318.ClightSemantics.FunctionEntry1PointerLocalStoresAvailable,
  `LeanCodegen.CompCert.V318.ClightSemantics.FunctionEntry2,
  `LeanCodegen.CompCert.V318.ClightSemantics.functionEntry1,
  `LeanCodegen.CompCert.V318.ClightSemantics.DereferencePreservation.refl,
  `LeanCodegen.CompCert.V318.ClightSemantics.DereferencePreservation.trans,
  `LeanCodegen.CompCert.V318.ClightSemantics.AssignmentSeparation.dereferencePreservation,
  `LeanCodegen.CompCert.V318.ClightSemantics.Steps.sourceSeq_label_head,
  `LeanCodegen.CompCert.V318.ClightSemantics.Steps.sequence_then,
  `LeanCodegen.CompCert.V318.ClightSemantics.Steps.sequence_skip_external_call_result_then,
  `LeanCodegen.CompCert.V318.ClightSemantics.Steps.sequence_skip_external_call_result_assign,
  `LeanCodegen.CompCert.V318.ClightSemantics.Steps.sequence_skip_return_some,
  `LeanCodegen.CompCert.V318.ClightSemantics.Steps.goto,
  `LeanCodegen.EmitC.Direct.natLiteral_shape,
  `LeanCodegen.EmitC.Direct.ofImpureType_of_isObjectType,
  `LeanCodegen.EmitC.Direct.Context.local_type_of_isObjectType,
  `LeanCodegen.EmitC.ToClight.ofTypes_eq_mapM,
  `LeanCodegen.EmitC.ToClight.freshTemporary_preserves_locals,
  `LeanCodegen.EmitC.ToClight.lower_global_expression,
  `LeanCodegen.EmitC.ToClight.lower_global_expression_preserves_state,
  `LeanCodegen.EmitC.ToClight.lower_single_local_expression_list,
  `LeanCodegen.EmitC.ToClight.lowerExpr_preservesLocals,
  `LeanCodegen.EmitC.ToClight.lowerExprList_preservesLocals,
  `LeanCodegen.EmitC.ToClight.lowerLValue_preservesLocals,
  `LeanCodegen.EmitC.ToClight.lowerEffect_preservesLocals,
  `LeanCodegen.EmitC.ToClight.lowerArrayInitializers_preservesLocals,
  `LeanCodegen.EmitC.ToClight.lowerInitializer_preservesLocals,
  `LeanCodegen.EmitC.ToClight.lowerExpr_preservesVariables,
  `LeanCodegen.EmitC.ToClight.lowerExprList_preservesVariables,
  `LeanCodegen.EmitC.ToClight.lowerLValue_preservesVariables,
  `LeanCodegen.EmitC.ToClight.lowerEffect_preservesVariables,
  `LeanCodegen.EmitC.ToClight.lowerArrayInitializers_preservesVariables,
  `LeanCodegen.EmitC.ToClight.lowerInitializer_preservesVariables,
  `LeanCodegen.EmitC.ToClight.addDeclaredLocal_preservesVariable,
  `LeanCodegen.EmitC.ToClight.scoped_preservesVariable,
  `LeanCodegen.EmitC.ToClight.lowerStatement_preservesVariable,
  `LeanCodegen.EmitC.ToClight.lowerStatements_preservesVariable,
  `LeanCodegen.EmitC.ToClight.lowerStatement_preservesLocal,
  `LeanCodegen.EmitC.ToClight.lowerStatements_preservesLocal,
  `LeanCodegen.EmitC.ToClight.lower_single_integer_expression_list_preserves_state,
  `LeanCodegen.EmitC.ToClight.lowerStatements_append,
  `LeanCodegen.EmitC.ToClight.lowerStatements_cons,
  `LeanCodegen.EmitC.ToClight.lower_assignment_no_setup,
  `LeanCodegen.EmitC.ToClight.lower_call_no_setup,
  `LeanCodegen.EmitC.ToClight.lower_assignment_call_no_setup,
  `LeanCodegen.EmitC.ToClight.lower_declaration_without_initializer_output,
  `LeanCodegen.EmitC.ToClight.lower_declaration_without_initializer_resolves_eq,
  `LeanCodegen.EmitC.ToClight.lower_declaration_resolves_eq,
  `LeanCodegen.EmitC.ToClight.ExpressionLowersWithoutSetup.local,
  `LeanCodegen.EmitC.ToClight.ExpressionLowersWithoutSetup.integer,
  `LeanCodegen.EmitC.ToClight.ExpressionLowersWithoutSetup.subscript,
  `LeanCodegen.EmitC.ToClight.lower_declaration_expression_decompose,
  `LeanCodegen.EmitC.ToClight.lower_declaration_expression_no_setup_output,
  `LeanCodegen.EmitC.ToClight.lower_declaration_without_initializer_preserves_local,
  `LeanCodegen.EmitC.ToClight.lower_codeDeclarations_erased,
  `LeanCodegen.EmitC.ToClight.lowerStatements_declaration_member_resolves_eq,
  `LeanCodegen.EmitC.ToClight.addParameter_resolves_eq,
  `LeanCodegen.EmitC.ToClight.lowerParameters_member_resolves_eq,
  `LeanCodegen.EmitC.SemanticBridge.emit_return,
  `LeanCodegen.EmitC.SemanticBridge.emitLet_oproj_assignment,
  `LeanCodegen.EmitC.SemanticBridge.emitLet_box_assignment,
  `LeanCodegen.EmitC.SemanticBridge.emitLet_unbox_assignment,
  `LeanCodegen.EmitC.SemanticBridge.emitLet_erased_assignment,
  `LeanCodegen.EmitC.SemanticBridge.emitLet_scalarCtor_assignment,
  `LeanCodegen.EmitC.SemanticBridge.ctorAllocation_call,
  `LeanCodegen.EmitC.SemanticBridge.emitLet_referenceCtor_statements,
  `LeanCodegen.EmitC.SemanticBridge.emit_jump,
  `LeanCodegen.EmitC.SemanticBridge.lower_local_return,
  `LeanCodegen.EmitC.SemanticBridge.lower_single_local_return,
  `LeanCodegen.EmitC.SemanticBridge.lower_void_call,
  `LeanCodegen.EmitC.SemanticBridge.lower_single_void_call,
  `LeanCodegen.EmitC.SemanticBridge.lower_goto,
  `LeanCodegen.EmitC.SemanticBridge.lowerStatements_goto,
  `LeanCodegen.EmitC.SemanticBridge.emitBoxedArgumentEntry_noSetup,
  `LeanCodegen.EmitC.SemanticBridge.lower_emitBoxedArgumentEntry_scalarStore,
  `LeanCodegen.EmitC.SemanticBridge.lower_emitBoxedArgumentEntry_storeShape,
  `LeanCodegen.EmitC.SemanticBridge.lower_emitBoxedArgumentEntry_storeShape_fromArgument,
  `LeanCodegen.EmitC.SemanticBridge.BoxedArgumentEntryLowering.ofSuccess,
  `LeanCodegen.EmitC.SemanticBridge.BoxedArgumentEntryStoreLowering.ofLowering,
  `LeanCodegen.EmitC.SemanticBridge.BoxedArgumentListStoreLowering.ofLowering,
  `LeanCodegen.EmitC.SemanticBridge.BoxedArgumentListStoreLowering.destinationMembers,
  `LeanCodegen.EmitC.SemanticBridge.BoxedArgumentDestinationMembers.mono,
  `LeanCodegen.EmitC.SemanticBridge.boxedArgumentListLowering_of_success,
  `LeanCodegen.EmitC.SemanticBridge.boxedArgumentDeclarations_lowering,
  `LeanCodegen.EmitC.SemanticBridge.emitFunctionDefinition_boxed_body,
  `LeanCodegen.EmitC.SemanticBridge.emitFunctionDefinition_boxed_parameters,
  `LeanCodegen.EmitC.SemanticBridge.StatementPrefixExecution.nil,
  `LeanCodegen.EmitC.SemanticBridge.StatementPrefixExecution.cons,
  `LeanCodegen.EmitC.SemanticBridge.StatementPrefixExecution.prependScalarStore,
  `LeanCodegen.EmitC.SemanticBridge.StatementPrefixExecution.prependAssignment,
  `LeanCodegen.EmitC.SemanticBridge.StatementPrefixExecution.prependVoidExternalCall,
  `LeanCodegen.EmitC.SemanticBridge.StatementPrefixExecution.prependConstructorSetter,
  `LeanCodegen.EmitC.SemanticBridge.BoxedArgumentListExecution.nil,
  `LeanCodegen.EmitC.SemanticBridge.BoxedArgumentListExecution.cons,
  `LeanCodegen.EmitC.SemanticBridge.BoxedArgumentListExecution.ofBoxedArgumentDeclarations,
  `LeanCodegen.EmitC.SemanticBridge.ctorSetStatements_eq_mapM,
  `LeanCodegen.EmitC.SemanticBridge.ConstructorSetterExecution.nil,
  `LeanCodegen.EmitC.SemanticBridge.ConstructorSetterExecution.cons,
  `LeanCodegen.EmitC.SemanticBridge.ConstructorSetterExecution.ctorSetStatements,
  `LeanCodegen.EmitC.SemanticBridge.StatementPrefixExecution.prependExternalCallAssignment,
  `LeanCodegen.EmitC.SemanticBridge.JumpTargetExecution.lowering,
  `LeanCodegen.EmitC.SemanticBridge.JumpTargetExecution.targetExecution,
  `LeanCodegen.EmitC.SemanticBridge.lower_declareVariables_erased,
  `LeanCodegen.EmitC.SemanticBridge.lower_emitCode_body_components,
  `LeanCodegen.EmitC.SemanticBridge.lower_emitCode_body_shape,
  `LeanCodegen.EmitC.SemanticBridge.GeneratedCodeBodySimulation.bodyShape,
  `LeanCodegen.EmitC.ToClight.addParameter_result,
  `LeanCodegen.EmitC.ToClight.lowerParameters_member_result,
  `LeanCodegen.EmitC.ToClight.lowerParameters_singleton_result,
  `LeanCodegen.EmitC.SemanticBridge.lowerFunction_parameters,
  `LeanCodegen.EmitC.SemanticBridge.lowerFunction_variables,
  `LeanCodegen.EmitC.SemanticBridge.GeneratedFunctionJoinPlacement.functionParameters,
  `LeanCodegen.EmitC.SemanticBridge.GeneratedFunctionJoinPlacement.parameterMemberInFunction,
  `LeanCodegen.EmitC.SemanticBridge.GeneratedFunctionJoinPlacement.parameterMemberResolves_eq,
  `LeanCodegen.EmitC.SemanticBridge.GeneratedFunctionJoinPlacement.boxedParameter,
  `LeanCodegen.EmitC.SemanticBridge.GeneratedFunctionJoinPlacement.boxedFunctionParameters,
  `LeanCodegen.EmitC.SemanticBridge.GeneratedFunctionJoinPlacement.parameterMemberResolvesAtBasicBlock_eq,
  `LeanCodegen.EmitC.SemanticBridge.GeneratedFunctionJoinPlacement.parameterLocalBindingCertificate,
  `LeanCodegen.EmitC.SemanticBridge.GeneratedFunctionJoinPlacement.boxedParameterLocalBindingCertificate,
  `LeanCodegen.EmitC.SemanticBridge.GeneratedFunctionJoinPlacement.boxedParameterValueCertificate,
  `LeanCodegen.EmitC.SemanticBridge.GeneratedFunctionJoinPlacement.boxedOuterEmission,
  `LeanCodegen.EmitC.SemanticBridge.GeneratedFunctionPrefixExecution.ofBoxedOuter,
  `LeanCodegen.EmitC.SemanticBridge.GeneratedFunctionPrefixExecution.ofBoxedArgumentDeclarations,
  `LeanCodegen.EmitC.SemanticBridge.GeneratedFunctionPrefixExecution.ofEmittedBoxedFunction,
  `LeanCodegen.EmitC.SemanticBridge.GeneratedFunctionPrefixExecution.targetExecution,
  `LeanCodegen.EmitC.SemanticBridge.GeneratedFunctionPrefixExecution.bodyExecution,
  `LeanCodegen.EmitC.SemanticBridge.GeneratedFunctionPrefixExecution.internalFunctionExecution,
  `LeanCodegen.EmitC.SemanticBridge.GeneratedLocalValueCertificate.transport,
  `LeanCodegen.EmitC.SemanticBridge.GeneratedLocalValueCertificate.preservedByOtherAssignment,
  `LeanCodegen.EmitC.SemanticBridge.GeneratedLocalValueCertificate.ofAssignment,
  `LeanCodegen.EmitC.SemanticBridge.GeneratedLocalValueCertificate.evalBoxedArgumentRight,
  `LeanCodegen.EmitC.SemanticBridge.GeneratedLocalBindingCertificate.parameterValueCertificate,
  `LeanCodegen.EmitC.SemanticBridge.BoxedArgumentEntryLowering.statementLowering,
  `LeanCodegen.EmitC.SemanticBridge.BoxedArgumentListExecution.consParameterStore,
  `LeanCodegen.EmitC.Direct.binderName_ne_boxedArguments,
  `LeanCodegen.CompCert.V318.ClightSemantics.CastedValue.cast,
  `LeanCodegen.EmitC.RuntimeRefinement.loweredEmittedNatLiteral_eq,
  `LeanCodegen.EmitC.RuntimeRefinement.boxedArgumentEntry_natLiteralSupported,
  `LeanCodegen.EmitC.RuntimeRefinement.boxedArgumentEntry_indexExpression_eq,
  `LeanCodegen.EmitC.RuntimeRefinement.boxedArgumentEntry_elementType,
  `LeanCodegen.EmitC.RuntimeRefinement.boxedArgumentsBindingType,
  `LeanCodegen.EmitC.RuntimeRefinement.boxedArgumentBindingType,
  `LeanCodegen.EmitC.RuntimeRefinement.boxedArgumentEntry_destinationIdentifier_ne,
  `LeanCodegen.EmitC.RuntimeRefinement.evalBoxedArgumentEntryIndex,
  `LeanCodegen.EmitC.RuntimeRefinement.CompCertLp64GeneratedPointerAdditionLaws.toGeneratedPointerAdditionLaws,
  `LeanCodegen.EmitC.RuntimeRefinement.CompCertGeneratedPointerAdditionLaws.boxedArgumentEntry,
  `LeanCodegen.EmitC.RuntimeRefinement.CompCertV318BoxedEntryLaws,
  `LeanCodegen.EmitC.RuntimeRefinement.consParameterStoreWithEmittedIndex,
  `LeanCodegen.EmitC.RuntimeRefinement.consParameterStoreWithCompCertPointerAddition,
  `LeanCodegen.EmitC.RuntimeRefinement.consParameterStoreWithCompCertCastedValue,
  `LeanCodegen.EmitC.RuntimeRefinement.consGeneratedParameterStore,
  `LeanCodegen.EmitC.RuntimeRefinement.InitializedBoxedArgumentArray.preservedByPointerAssignment,
  `LeanCodegen.EmitC.RuntimeRefinement.GeneratedBoxedArgumentDestinationLocals.ofDestinationMembers,
  `LeanCodegen.EmitC.RuntimeRefinement.GeneratedBoxedArgumentDestinationLocals.existsStoreResources,
  `LeanCodegen.EmitC.RuntimeRefinement.GeneratedBoxedArgumentDestinationLocals.existsExecutionResourcesOfSingletonFunctionEntry,
  `LeanCodegen.EmitC.RuntimeRefinement.GeneratedBoxedArgumentStoreResources.memoryResources,
  `LeanCodegen.EmitC.RuntimeRefinement.GeneratedBoxedArgumentStoreResources.memoryResourcesWithPointerLaws,
  `LeanCodegen.EmitC.RuntimeRefinement.GeneratedBoxedArgumentStoreResources.memoryResourcesOfSingletonFunctionEntry,
  `LeanCodegen.EmitC.RuntimeRefinement.GeneratedBoxedArgumentStoreResources.memoryResourcesOfFunctionEntry1,
  `LeanCodegen.EmitC.RuntimeRefinement.GeneratedBoxedArgumentMemoryResources.executionResources,
  `LeanCodegen.EmitC.RuntimeRefinement.GeneratedBoxedArgumentMemoryResources.emittedExecutionResources,
  `LeanCodegen.EmitC.RuntimeRefinement.GeneratedBoxedArgumentExecutionResources.execution,
  `LeanCodegen.EmitC.RuntimeRefinement.GeneratedBoxedArgumentExecutionResources.emittedFunctionPrefix,
  `LeanCodegen.EmitC.RuntimeRefinement.GeneratedBoxedArgumentExecutionResources.emittedInternalFunctionExecution,
  `LeanCodegen.EmitC.RuntimeRefinement.GeneratedBoxedArgumentStoreResources.emittedExecutionResources,
  `LeanCodegen.EmitC.RuntimeRefinement.GeneratedBoxedArgumentStoreResources.emittedInternalFunctionExecution,
  `LeanCodegen.EmitC.SemanticBridge.emitSwitchArms_selectAlt?_some,
  `LeanCodegen.EmitC.SemanticBridge.SwitchArmsLowering.of_lowerArms,
  `LeanCodegen.EmitC.SemanticBridge.SwitchArmsLowering.selectSwitch,
  `LeanCodegen.EmitC.SemanticBridge.SwitchArmsLowering.cons_head,
  `LeanCodegen.EmitC.SemanticBridge.selectedSwitchArmLowering,
  `LeanCodegen.EmitC.SemanticBridge.caseAlternativesUseSwitch,
  `LeanCodegen.EmitC.SemanticBridge.emitCaseAlternatives_switch,
  `LeanCodegen.EmitC.SemanticBridge.emitCases_switch,
  `LeanCodegen.EmitC.SemanticBridge.selectAlt?_twoConstructors,
  `LeanCodegen.EmitC.SemanticBridge.selectAlt?_constructorDefault,
  `LeanCodegen.EmitC.SemanticBridge.emitCaseAlternatives_twoConstructors,
  `LeanCodegen.EmitC.SemanticBridge.emitCaseAlternatives_constructorDefault,
  `LeanCodegen.EmitC.SemanticBridge.emitCases_twoConstructors,
  `LeanCodegen.EmitC.SemanticBridge.emitCases_constructorDefault,
  `LeanCodegen.EmitC.SemanticBridge.emitCode_codeBlock,
  `LeanCodegen.EmitC.SemanticBridge.OptimizedIfLowering.of_lowerStatement,
  `LeanCodegen.EmitC.SemanticBridge.lower_optimizedIf_codeBlocks,
  `LeanCodegen.EmitC.SemanticBridge.lower_switch,
  `LeanCodegen.EmitC.SemanticBridge.lowerStatements_singleton,
  `LeanCodegen.EmitC.SemanticBridge.GeneratedCodeBodySimulation.loweredBody_eq,
  `LeanCodegen.EmitC.SemanticBridge.optimizedIfExecution,
  `LeanCodegen.EmitC.SemanticBridge.switchExecution,
  `LeanCodegen.EmitC.SemanticBridge.emitTag_object,
  `LeanCodegen.EmitC.SemanticBridge.emitTag_scalar,
  `LeanCodegen.EmitC.SemanticBridge.BasicBlockSimulation.optimizedCases,
  `LeanCodegen.EmitC.SemanticBridge.BasicBlockSimulation.switchCases,
  `LeanCodegen.EmitC.SemanticBridge.BasicBlockSimulation.emittedSwitchCases,
  `LeanCodegen.EmitC.SemanticBridge.BasicBlockSimulation.optimizedTwoConstructorCases,
  `LeanCodegen.EmitC.SemanticBridge.BasicBlockSimulation.optimizedConstructorDefaultCases,
  `LeanCodegen.EmitC.SemanticBridge.JumpLabelPlacement.ofLoweredGeneratedFunction,
  `LeanCodegen.EmitC.SemanticBridge.GeneratedFunctionJoinPlacement.toJumpLabelPlacement,
  `LeanCodegen.EmitC.SemanticBridge.BasicBlockSimulation.joinPoint,
  `LeanCodegen.EmitC.SemanticBridge.BasicBlockSimulation.prependStatements,
  `LeanCodegen.EmitC.SemanticBridge.BasicBlockSimulation.prependStatement,
  `LeanCodegen.EmitC.SemanticBridge.BasicBlockSimulation.ordinaryLet,
  `LeanCodegen.EmitC.SemanticBridge.BasicBlockSimulation.ordinaryLetExternalCallVariableAssignment,
  `LeanCodegen.EmitC.SemanticBridge.BasicBlockSimulation.erasedExternalCall,
  `LeanCodegen.EmitC.SemanticBridge.BasicBlockSimulation.scalarConstructorExternalCall,
  `LeanCodegen.EmitC.SemanticBridge.BasicBlockSimulation.referenceConstructor,
  `LeanCodegen.EmitC.SemanticBridge.BasicBlockSimulation.referenceConstructorFromPrefix,
  `LeanCodegen.EmitC.SemanticBridge.BasicBlockSimulation.referenceConstructorExternalAllocation,
  `LeanCodegen.EmitC.SemanticBridge.BasicBlockSimulation.referenceConstructorExternalCalls,
  `LeanCodegen.EmitC.SemanticBridge.BasicBlockSimulation.unreachableExternalCall,
  `LeanCodegen.EmitC.SemanticBridge.BasicBlockSimulation.jump,
  `LeanCodegen.EmitC.SemanticBridge.BasicBlockSimulation.jumpResolved,
  `LeanCodegen.EmitC.SemanticBridge.returnSimulation,
  `LeanCodegen.EmitC.RuntimeRefinement.ofType_unsignedInt,
  `LeanCodegen.EmitC.RuntimeRefinement.ConcreteScalarCaseValueRelation.tagRelation,
  `LeanCodegen.EmitC.RuntimeRefinement.ConcreteCaseTagRelation.ofObjectTagValue,
  `LeanCodegen.EmitC.RuntimeRefinement.concreteCaseValueRefinement,
  `LeanCodegen.EmitC.RuntimeRefinement.ConcreteObjectCaseRelations.caseValueRefinement,
  `LeanCodegen.EmitC.RuntimeRefinement.LeanObjectTagExternalLaws.toExternalContract,
  `LeanCodegen.EmitC.RuntimeRefinement.uint64_toUInt32_toNat_eq,
  `LeanCodegen.EmitC.RuntimeRefinement.CompCertUnsignedCaseOperatorLaws.toOperatorContract,
  `LeanCodegen.EmitC.RuntimeRefinement.CaseRuntimeRefinement.ofComponents_roundtrip,
  `LeanCodegen.EmitC.RuntimeRefinement.concreteCaseRuntimeRefinement,
  `LeanCodegen.EmitC.RuntimeRefinement.concreteExternalCaseRuntimeRefinementOfObjectLaws,
  `LeanCodegen.EmitC.RuntimeRefinement.NatLiteralTargetSupport.lp64,
  `LeanCodegen.EmitC.RuntimeRefinement.NatLiteralTargetSupport.llp64,
  `LeanCodegen.EmitC.RuntimeRefinement.NatLiteralTargetSupport.ilp32,
  `LeanCodegen.EmitC.RuntimeRefinement.emittedNatLiteralSupported_of_emission,
  `LeanCodegen.EmitC.RuntimeRefinement.emittedNatLiteralSupported_lp64_lt,
  `LeanCodegen.EmitC.RuntimeRefinement.emittedNatLiteralClightExpr_lp64,
  `LeanCodegen.EmitC.RuntimeRefinement.emittedNatLiteralValue_lp64,
  `LeanCodegen.EmitC.RuntimeRefinement.CompCertLp64CaseOperatorLaws.toUnsignedCaseOperatorLaws,
  `LeanCodegen.EmitC.RuntimeRefinement.evalEmittedNatLiteral,
  `LeanCodegen.EmitC.RuntimeRefinement.lowerEmittedNatLiteral,
  `LeanCodegen.EmitC.RuntimeRefinement.lowerTagEquality,
  `LeanCodegen.EmitC.RuntimeRefinement.natBEq_eq_decide,
  `LeanCodegen.EmitC.RuntimeRefinement.lowerObjectTagCall,
  `LeanCodegen.EmitC.RuntimeRefinement.InternalCalleeExecution,
  `LeanCodegen.EmitC.ToClight.FreshTemporaryCertificate.lower,
  `LeanCodegen.EmitC.ToClight.declarationType_kind_variable,
  `LeanCodegen.EmitC.LeanObjectTagClight.unboxFunction_type,
  `LeanCodegen.EmitC.LeanObjectTagClight.pointerTagFunction_type,
  `LeanCodegen.EmitC.LeanObjectTagClight.UnaryReturnExecution.steps,
  `LeanCodegen.EmitC.LeanObjectTagClight.UnboxBodyExecution.evaluation,
  `LeanCodegen.EmitC.LeanObjectTagClight.PointerTagBodyExecution.evaluation,
  `LeanCodegen.EmitC.LeanObjectTagClight.TaggedScalarOperatorExecution.unboxBody,
  `LeanCodegen.EmitC.LeanObjectTagClight.ConcreteScalarHelperExecutions.toScalarHelperExecutions,
  `LeanCodegen.EmitC.LeanObjectTagClight.ConcreteHeapHelperExecutions.toHeapHelperExecutions,
  `LeanCodegen.EmitC.LeanObjectTagClight.TaggedScalarExecutionFrames.toConcreteHelpers,
  `LeanCodegen.EmitC.LeanObjectTagClight.scalarExecution,
  `LeanCodegen.EmitC.LeanObjectTagClight.heapExecution,
  `LeanCodegen.EmitC.LeanObjectTagClight.ConcreteScalarHelperExecutions.callee,
  `LeanCodegen.EmitC.LeanObjectTagClight.ConcreteHeapHelperExecutions.callee,
  `LeanCodegen.EmitC.LeanObjectTagClight.TaggedScalarExecutionFrames.callee,
  `LeanCodegen.EmitC.InternalFunctionExecution.Resolution.evaluation,
  `LeanCodegen.EmitC.LeanObjectTagClight.GlobalFundefResolution.evaluation,
  `LeanCodegen.EmitC.LeanObjectTagClight.ProgramGlobalEnvironmentLaws.internalDefinitionResolution,
  `LeanCodegen.EmitC.LeanObjectTagClight.ProgramGlobalEnvironmentLaws.functionDereference,
  `LeanCodegen.EmitC.LeanObjectTagClight.ProgramGlobalEnvironmentLaws.resolveFunctionMember,
  `LeanCodegen.EmitC.LeanObjectTagClight.ProgramGlobalEnvironmentLaws.toProgramGlobalEnvironment,
  `LeanCodegen.EmitC.LeanObjectTagClight.ProgramGlobalEnvironmentLaws.toProgramGlobalEnvironmentOfAssembly,
  `LeanCodegen.EmitC.LeanObjectTagClight.ProgramGlobalEnvironment.resolveInternalMember,
  `LeanCodegen.EmitC.LeanObjectTagClight.ProgramGlobalEnvironment.isScalarResolution,
  `LeanCodegen.EmitC.LeanObjectTagClight.ProgramGlobalEnvironment.unboxResolution,
  `LeanCodegen.EmitC.LeanObjectTagClight.ProgramGlobalEnvironment.pointerTagResolution,
  `LeanCodegen.EmitC.LeanObjectTagClight.lowerLeanObjectPointer,
  `LeanCodegen.EmitC.LeanObjectTagClight.lowerObjectTagFunction,
  `LeanCodegen.EmitC.AdaptedHeader.isScalarFundef_type,
  `LeanCodegen.EmitC.AdaptedHeader.isScalar_steps,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer.call_deterministic,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer.spec,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer.boolValue_zero,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer.objectTagHeapCallee,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer.taggedOperators,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer.objectTagTaggedCallee,
  `LeanCodegen.EmitC.RuntimeRefinement.RefinedConstructorSetterExecution.targetExecution,
  `LeanCodegen.EmitC.RuntimeRefinement.RefinedConstructorSetterExecution.runtimeSteps,
  `LeanCodegen.EmitC.RuntimeRefinement.ConstructorSetterSteps.stateRelation_and_valueRelation,
  `LeanCodegen.EmitC.RuntimeRefinement.RefinedReferenceConstructorCallExecution.stateRelation_and_valueRelation,
  `LeanCodegen.EmitC.RuntimeRefinement.referenceConstructorRefinedExternalCalls,
  `LeanCodegen.EmitC.RuntimeRefinement.RefinedJumpAssignmentExecution.targetExecution,
  `LeanCodegen.EmitC.RuntimeRefinement.RefinedJumpAssignmentExecution.emission,
  `LeanCodegen.EmitC.RuntimeRefinement.RefinedJumpAssignmentExecution.sourceBinding,
  `LeanCodegen.EmitC.RuntimeRefinement.RefinedJumpAssignmentExecution.stateRelation,
  `LeanCodegen.EmitC.RuntimeRefinement.evalArgsRemainingFVarReadsNonempty,
  `LeanCodegen.EmitC.RuntimeRefinement.evalArgsRemainingFVarReads,
  `LeanCodegen.EmitC.RuntimeRefinement.erasedArgumentLowering_preserves_locals,
  `LeanCodegen.EmitC.RuntimeRefinement.RefinedJumpExecution.targetExecution,
  `LeanCodegen.EmitC.RuntimeRefinement.jumpRefinedAssignments,
  `LeanCodegen.EmitC.Correspondence.SupportedType.surface_ne_void,
  `LeanCodegen.EmitC.Correspondence.SupportedType.render_eq_cType,
  `LeanCodegen.EmitC.Correspondence.integerLiteral_render,
  `LeanCodegen.EmitC.Correspondence.scalarSizeExpression_render,
  `LeanCodegen.EmitC.Correspondence.offsetExpression_render,
  `LeanCodegen.EmitC.Readiness.ContextCoversGlobals.requireFunction_exists,
  `LeanCodegen.EmitC.Readiness.LetValueSelfCallReady.ofFap,
  `LeanCodegen.EmitC.Readiness.CodeSelfCallsReady.letValue,
  `LeanCodegen.Passes.ToImpureReadiness.checkDeclaration_sound,
  `LeanCodegen.Passes.ToImpureReadiness.DeclarationCertificate.codeSelfCallsReady,
  `LeanCodegen.Passes.ToImpureReadiness.certifyLetValue,
  `LeanCodegen.Passes.ToImpureReadiness.certifyAlternatives,
  `LeanCodegen.Passes.ToImpureReadiness.certifyAlternative,
  `LeanCodegen.Passes.ToImpureReadiness.certifyCases,
  `LeanCodegen.Passes.ToImpureReadiness.certifyCode,
  `LeanCodegen.Passes.ToImpureReadiness.certifyDeclaration,
  `LeanCodegen.EmitC.RuntimeRefinement.TailCallReadinessCertificate.ofCodeSelfCallsReady,
  `LeanCodegen.EmitC.RuntimeRefinement.TailCallReadinessCertificate.ofDeclarationCertificate,
  `LeanCodegen.EmitC.RuntimeRefinement.TailCallReadinessCertificate.triplesReady,
  `LeanCodegen.EmitC.RuntimeRefinement.BufferedTailDeclarationHeadResources.erased,
  `LeanCodegen.EmitC.RuntimeRefinement.BufferedTailDeclarationStatementResources.toExecution,
  `LeanCodegen.EmitC.RuntimeRefinement.BufferedTailDeclarationStatementResources.preserveEarlier,
  `LeanCodegen.EmitC.RuntimeRefinement.BufferedTailDeclarationStatementResources.reads,
  `LeanCodegen.EmitC.RuntimeRefinement.selfTailCallBufferedFromValidatedImpureDeclaration,
  `LeanCodegen.EmitC.RecursiveSimulation.BasicBlockSuccessor.Resources.ordinaryLet,
  `LeanCodegen.EmitC.RecursiveSimulation.BasicBlockSuccessor.Resources.externalCall,
  `LeanCodegen.EmitC.RecursiveSimulation.BasicBlockSuccessor.Resources.nonpersistentIncrement,
  `LeanCodegen.EmitC.RecursiveSimulation.BasicBlockSuccessor.Resources.usizeSet,
  `LeanCodegen.EmitC.RecursiveSimulation.BasicBlockSuccessor.Resources.scalarSet,
  `LeanCodegen.EmitC.RecursiveSimulation.BasicBlockSuccessor.Resources.persistentIncrement,
  `LeanCodegen.EmitC.RecursiveSimulation.BasicBlockSuccessor.Resources.persistentDecrement,
  `LeanCodegen.EmitC.RecursiveSimulation.BasicBlockSuccessor.Resources.toSimulation,
  `LeanCodegen.EmitC.RecursiveSimulation.BasicBlockJump.Resources.toSimulation,
  `LeanCodegen.EmitC.RecursiveSimulation.BasicBlockDerivation.selfTail,
  `LeanCodegen.EmitC.RecursiveSimulation.BasicBlockDerivation.jump,
  `LeanCodegen.EmitC.RecursiveSimulation.BasicBlockDerivation.cases,
  `LeanCodegen.EmitC.RecursiveSimulation.BasicBlockDerivation.return,
  `LeanCodegen.EmitC.RecursiveSimulation.BasicBlockDerivation.unreachable,
  `LeanCodegen.EmitC.RecursiveSimulation.BasicBlockDerivation.joinPoint,
  `LeanCodegen.EmitC.RecursiveSimulation.BasicBlockDerivation.successor,
  `LeanCodegen.EmitC.AssembledSimulation.selectedGlobalFunctionResolution,
  `LeanCodegen.EmitC.SemanticBridge.GeneratedLocalBindingCertificate.ofResolution,
  `LeanCodegen.EmitC.DeclarationSimulation.GeneratedFunctionStartPrefixExecution.targetExecution,
  `LeanCodegen.EmitC.DeclarationSimulation.GeneratedFunctionStartPrefixExecution.bodyExecution,
  `LeanCodegen.EmitC.DeclarationSimulation.GeneratedFunctionStartPrefixExecution.internalFunctionExecution,
  `LeanCodegen.EmitC.DeclarationSimulation.EmittedFunctionStartPlacement.existsBoxedExecutionResourcesWithCompCertMemoryLaws,
  `LeanCodegen.EmitC.DeclarationSimulation.GeneratedCodeBodySimulation.alignsWithEmittedFunctionStart,
  `LeanCodegen.EmitC.DeclarationSimulation.GeneratedFunctionStartPlacement.ofEmittedFunctionStart,
  `LeanCodegen.EmitC.DeclarationSimulation.EmittedFunctionStartPlacement.internalExecutionConstructedWithCompCertMemoryLaws,
  `LeanCodegen.EmitC.DeclarationAssembledSimulation.AssembledDeclarationExecution.sourceExecution,
  `LeanCodegen.EmitC.DeclarationAssembledSimulation.AssembledDeclarationExecution.resultRelated,
  `LeanCodegen.EmitC.DeclarationAssembledSimulation.EmittedFunctionStartPlacement.emittedAssembledDeclarationExecution,
  `LeanCodegen.EmitC.ProgramSimulation.EmittedDeclarationOccurrence.selection,
  `LeanCodegen.EmitC.ProgramSimulation.EmittedFunctionStartPlacement.emittedProgramDeclarationExecution,
  `LeanCodegen.EmitC.EntryAdapter.MainOccurrence.select,
  `LeanCodegen.EmitC.EntryAdapter.MainOccurrence.parameterCount,
  `LeanCodegen.EmitC.EntryAdapter.Certificate.wrapperFunctionType,
  `LeanCodegen.EmitC.EntryAdapter.Certificate.definitionNamesNodup,
  `LeanCodegen.EmitC.EntryAdapter.Certificate.wrapperResolution,
  `LeanCodegen.EmitC.EntryAdapter.Certificate.mainResolution,
  `LeanCodegen.EmitC.EntryAdapter.Certificate.wrapperFunctionEntry,
  `LeanCodegen.EmitC.EntryAdapter.Certificate.standardWholeProgramExecution,
  `LeanCodegen.EmitC.GeneratedMain.sourceBody_eq_mainDefinition,
  `LeanCodegen.EmitC.GeneratedMain.StatementChain.ofLowering,
  `LeanCodegen.EmitC.GeneratedMain.StatementChain.lowering,
  `LeanCodegen.EmitC.GeneratedMain.BodyLowering.ofChain,
  `LeanCodegen.EmitC.GeneratedMain.addParameter_decompose,
  `LeanCodegen.EmitC.GeneratedMain.lowerParameters_two_decompose,
  `LeanCodegen.EmitC.GeneratedMain.lowerFunction_decompose,
  `LeanCodegen.EmitC.GeneratedMain.Certificate.nonempty,
  `LeanCodegen.EmitC.GeneratedMain.Certificate.bodyLowering,
  `LeanCodegen.EmitC.GeneratedMain.Certificate.parametersLowering,
  `LeanCodegen.EmitC.GeneratedMain.Certificate.functionParameters,
  `LeanCodegen.EmitC.GeneratedMain.Certificate.functionBody,
  `LeanCodegen.EmitC.GeneratedMain.Certificate.callingConvention,
  `LeanCodegen.EmitC.GeneratedMain.Certificate.returnType,
  `LeanCodegen.EmitC.GeneratedMain.Certificate.evaluateWrapperArguments,
  `LeanCodegen.EmitC.GeneratedMainSimulation.InitializationPrefixLoweringData.nonempty,
  `LeanCodegen.EmitC.GeneratedMainSimulation.InitializationPrefixLoweringData.suffix_ne_skip,
  `LeanCodegen.EmitC.GeneratedMainSimulation.ResolvedVoidCallResources.steps,
  `LeanCodegen.EmitC.GeneratedMainSimulation.ResolvedCallAssignmentResources.steps,
  `LeanCodegen.EmitC.GeneratedMainSimulation.ResolvedSequentialCallAssignmentResources.steps,
  `LeanCodegen.EmitC.GeneratedMainSimulation.ReturnResultExitCodeLoweringData.thenStatement_eq_named,
  `LeanCodegen.EmitC.GeneratedMainSimulation.ReturnResultExitCodeExecutionResources.steps,
  `LeanCodegen.EmitC.GeneratedMainSimulation.RunAfterInitializationPathResources.steps,
  `LeanCodegen.EmitC.GeneratedMainSimulation.ReturnResultPathResources.steps,
  `LeanCodegen.EmitC.GeneratedMainSimulation.InitializationPrefixExecutionResources.statementPrefix,
  `LeanCodegen.EmitC.GeneratedMainSimulation.InitializationPrefixExecutionResources.functionBody_eq,
  `LeanCodegen.EmitC.GeneratedMainSimulation.InitializationPrefixExecutionResources.generatedMainExecution,
  `LeanCodegen.EmitC.GeneratedMainSimulation.GeneratedMainSuffixExecutionResources.steps,
  `LeanCodegen.EmitC.GeneratedMainSimulation.GeneratedMainBodyExecutionResources.steps,
  `LeanCodegen.EmitC.GeneratedMainSimulation.GeneratedMainInternalExecutionResources.steps,
  `LeanCodegen.EmitC.GeneratedMainSimulation.AdaptedProgramExecutionResources.executeMain,
  `LeanCodegen.EmitC.GeneratedMainSimulation.AdaptedProgramExecutionResources.standardWholeProgramExecution,
  `LeanCodegen.CompCert.V318.BackendBridge.Star.ofClightSteps,
  `LeanCodegen.CompCert.V318.BackendBridge.Terminates.ofClightSteps,
  `LeanCodegen.EmitC.BackendComposition.adaptedProgramClightTerminates,
  `LeanCodegen.CompCert.V318.ClightSemantics.LocalAllocator.Total,
  `LeanCodegen.CompCert.V318.ClightSemantics.ByValueType,
  `LeanCodegen.CompCert.V318.ClightSemantics.ByValueAssignmentLaws,
  `LeanCodegen.CompCert.V318.ClightSemantics.ByValueLocalStoreAvailable,
  `LeanCodegen.CompCert.V318.ClightSemantics.AllocateVariables.nonempty,
  `LeanCodegen.CompCert.V318.ClightSemantics.FunctionEntry1MemoryLaws,
  `LeanCodegen.EmitC.ToClight.scoped_preservesVariables,
  `LeanCodegen.EmitC.ToClight.DeclarationFreeStatement.lowering_preservesVariables,
  `LeanCodegen.EmitC.ToClight.addParameter_preservesVariables,
  `LeanCodegen.EmitC.ToClight.lower_declaration_without_initializer_variables_eq,
  `LeanCodegen.EmitC.ToClight.lower_declaration_expression_variables_eq,
  `LeanCodegen.EmitC.GeneratedMainSimulation.certificate_parameterState_variables_eq,
  `LeanCodegen.EmitC.GeneratedMainSimulation.InitializationPrefixLoweringData.afterFinalizeTaskManager_variables_eq,
  `LeanCodegen.EmitC.GeneratedMainSimulation.GeneratedMainVariableLoweringData.nonempty,
  `LeanCodegen.EmitC.GeneratedMainSimulation.GeneratedMainVariableLoweringData.allocationNamesNodup,
  `LeanCodegen.EmitC.GeneratedMainSimulation.GeneratedMainAllocationResources.namesNodup,
  `LeanCodegen.EmitC.GeneratedMainSimulation.GeneratedMainAllocationResources.nonempty,
  `LeanCodegen.EmitC.GeneratedMainSimulation.GeneratedMainFunctionEntryResources.nonempty,
  `LeanCodegen.EmitC.GeneratedMainSimulation.GeneratedMainFunctionEntryResources.entry,
  `LeanCodegen.EmitC.GeneratedMainSimulation.CompCertV318ProcessEntryLaws,
  `LeanCodegen.EmitC.GeneratedMainSimulation.CompCertV318ProcessEntryLaws.invocation,
  `LeanCodegen.EmitC.GeneratedMainSimulation.AdaptedProgramExecutionResources.invocationLaws,
  `LeanCodegen.EmitC.Simulation.PinnedResultRelation,
  `LeanCodegen.EmitC.Simulation.PinnedResultRelation.resultRelated,
  `LeanCodegen.EmitC.Simulation.UniversalBodyCorrespondence,
  `LeanCodegen.EmitC.Simulation.BodyCertificate.resultRelated,
  `LeanCodegen.EmitC.Simulation.GeneratedCodeBodySimulation.ofNoDeclarationsOrJoins,
  `LeanCodegen.EmitC.Simulation.ReturnLeafResources.simulation,
  `LeanCodegen.EmitC.Simulation.ReturnLeafResources.recursive,
  `LeanCodegen.EmitC.Simulation.ReturnBodyResources.toBodyCertificate,
  `LeanCodegen.EmitC.Simulation.ReturnResourceProvider.toUniversalBodyProvider,
  `LeanCodegen.EmitC.Simulation.UnreachableLeafResources.simulation,
  `LeanCodegen.EmitC.Simulation.UnreachableLeafResources.recursive,
  `LeanCodegen.EmitC.Simulation.UnreachableBodyResources.toBodyCertificate,
  `LeanCodegen.EmitC.Simulation.UnreachableResourceProvider.toUniversalBodyProvider,
  `LeanCodegen.EmitC.Simulation.emittedProgramDeclarationExecutionOfSourceExecution,
  `LeanCodegen.EmitC.Simulation.RecursiveSimulationExistence.successor,
  `LeanCodegen.Runtime.model_persistent_increment_state_eq,
  `LeanCodegen.EmitC.Simulation.parameterExpression_type,
  `LeanCodegen.EmitC.Simulation.generatedLocal_byValue_of_impureType,
  `LeanCodegen.EmitC.Simulation.JumpParameterAssignment.ofScalarStore,
  `LeanCodegen.EmitC.Simulation.JumpScalarStore.toParameterAssignment,
  `LeanCodegen.EmitC.Simulation.JumpScalarStore.castLocal,
  `LeanCodegen.EmitC.Simulation.EmittedProgressiveJumpArgumentsExecution.sourceBinding,
  `LeanCodegen.EmitC.Simulation.EmittedProgressiveJumpArgumentsExecution.finalStateRelation,
  `LeanCodegen.EmitC.Readiness.JumpArgumentTypesReady.fvarHead,
  `LeanCodegen.EmitC.Readiness.JumpArgumentTypesReady.erasedHeadEmission,
  `LeanCodegen.EmitC.Readiness.sameImpureSurfaceType_eq,
  `LeanCodegen.EmitC.Readiness.sameImpureSurfaceType_self_of_emission,
  `LeanCodegen.EmitC.Readiness.validateFunctionSection_sound,
  `LeanCodegen.EmitC.Simulation.JumpArgumentResourceLaws.execute,
  `LeanCodegen.EmitC.Simulation.arguments_size_eq_of_bindParams,
  `LeanCodegen.EmitC.Simulation.JumpEdgeSetup.ofArgumentResources,
  `LeanCodegen.EmitC.Simulation.JumpEdgeSetup.bodyEntry,
  `LeanCodegen.EmitC.Simulation.JumpBodyPlacement.toTargetExecution,
  `LeanCodegen.EmitC.Simulation.JumpEdgeSetup.toJumpEdgeResources,
  `LeanCodegen.EmitC.Simulation.JumpEdgeProvider.toJumpEdgeLaw,
  `LeanCodegen.EmitC.Direct.Context.objectLocal_certificate,
  `LeanCodegen.EmitC.OwnershipIncrement.emissionCertificate_of_emission,
  `LeanCodegen.EmitC.OwnershipIncrement.loweringCertificate_of_emission,
  `LeanCodegen.EmitC.UnreachableExecution.resolvedTarget_of_function_entry,
  `LeanCodegen.EmitC.SetTag.loweringCertificate_of_emission,
  `LeanCodegen.EmitC.USizeSet.loweringCertificate_of_emission,
  `LeanCodegen.EmitC.USizeSetExecution.resolvedTarget_of_function_entry,
  `LeanCodegen.EmitC.ScalarSet.loweringCertificate_of_emission,
  `LeanCodegen.EmitC.ScalarSetExecution.resolvedTarget_of_function_entry,
  `LeanCodegen.EmitC.Delete.loweringCertificate_of_emission,
  `LeanCodegen.EndToEnd.NameText.toString_eq,
  `LeanCodegen.EmitC.Mangle.name_eq,
  `LeanCodegen.EmitC.Mangle.moduleInitializationFunctionName_eq,
  `LeanCodegen.EmitC.Simulation.BodyCertificate.internalExecution,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.AllocationRootRuntimeInvariant.ofFunctionEntry,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.SourceStateTyped.afterLet,
  -- Scalar switches on a byte, `colorCode` and `pick`.
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.scalarSwitchSimulation,
  -- Optimized ifs on a byte, bodies of lets and ifs, `choose`.
  `LeanCodegen.CompCert.V318.Concrete.Runtime.AllocationLexicalEntry.casesSelected,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.AllocationEntryRelation.selectedCase,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.selectedCase,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.uint8Condition,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.lowerExpr_uint8Condition,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.uint8Tag,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CasesLineReady.emitJoinPoints_eq,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CasesLineReady.ofStraightLine,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.casesLineRecursive,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedRoot.body_of_casesLine,
  -- Object-tag ifs through `lean_obj_tag` under `IsScalarRuntimeLayer.extend`, `isSome'`.
  -- These declarations take `IsScalarRuntimeLayer.Call` as a
  -- hypothesis or structure field; it is not an axiom.
  `LeanCodegen.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer.tagFieldOffset_of_layout,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer.ObjectTagSlice.tagFieldOffset,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer.tagRead_lt,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer.cast_tag_uint8,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer.cast_uint8_uint32,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer.ObjectTagSlice.objectTagEntry,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer.objectTagEntryTemps_parameter,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer.pointerTagBody,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer.taggedFrames,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer.clight1ObjectTagFunction_body,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer.clight1_objectTag_heap_steps,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer.clight1_objectTag_scalar_steps,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer.tagRead_preserved,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer.exists_clight1PointerTagExecution,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer.exists_clight1UnboxExecution,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer.taggedWord_readback,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer.exists_clight1ObjectTagHeapCallee,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer.exists_clight1ObjectTagTaggedCallee,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.preserveTarget,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.exists_equal_uint32_literal,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.exists_clight1ObjectTagCallee,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.exists_objectTagCondition,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.objectTagIfSimulation,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.objectSource,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.objectArgument,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.exists_objectArgument_allocation,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.AllocationStateRelation.ofSameHeap,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.AllocationStateRelation.reserveFrontier,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.functionEntry1_frame,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedFunctionStateRelation.ofSingleObject,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer.compositeEnvironment_objectComposite,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer.clight1ObjectTagSlice_of_certificate,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer.objectTag_identifier,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer.leanObjectType_eq_objectType,
  `LeanCodegen.EmitC.GeneratedMain.InlineRuntimeHeaderClight.buildWitness_nonempty,
  `LeanCodegen.EmitC.GeneratedMain.InlineRuntimeHeaderClight.initializationBoundaryCertificate_of_build,
  `LeanCodegen.EmitC.GeneratedMain.InlineRuntimeHeaderClight.boxCertificate_of_build,
  `LeanCodegen.EmitC.GeneratedMain.InlineRuntimeHeaderClight.externalBoundaryCertificate_of_build,
  `LeanCodegen.EmitC.GeneratedMain.InlineRuntimeHeaderClight.literalCertificate_of_build,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.objectTagIfStraightLineRecursive,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedRoot.body_of_objectTagStraightLine,
  `LeanCodegen.EndToEnd.IsSome.execution,
  -- Switch bodies: switches on bytes in cases-line bodies, `classify`.
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CasesLineReady.scalarSwitch,
  -- lean.h constructor headers and blocks, the explicit-boxing and layout checkers.
  `LeanCodegen.CompCert.V318.Concrete.Runtime.extractBitfield_setHeaderTagOther,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.extractBitfield_packedConstructorHeader,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.le_alignObjectSize,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.alignObjectSize_emod,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.constructorAllocationBytes_le_blockBytes,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.eight_le_constructorAllocationBytes,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.exists_constructorBlockMemory,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.constructorBlockMemory_nextBlock,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.constructorBlockMemory_preservesExistingBlocks,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.constructorBlockMemory_validAccess,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.constructorBlockMemory_currentPermission,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.constructorBlockMemory_sizeFieldRead,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.constructorBlockMemory_lastWordRead,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.constructorBlockMemory_of_aligned,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ConstructorAllocationMemoryCore.exists_blockMemory,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ConstructorAllocationMemory.exists_stores,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ConstructorAllocationMemory.exists_transition,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ConstructorAllocationMemory.preservesExistingBlocks,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ConstructorAllocationMemory.validAccess_nextBlock,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ConstructorAllocationMemory.currentPermission_nextBlock,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ConstructorAllocationMemory.objectFieldWritable,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ConstructorAllocationMemory.scalarSuffixWritable,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ConstructorAllocationMemory.referenceCountRead,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ConstructorAllocationMemory.headerRead,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ConstructorAllocationMemory.lastWordRead,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ConstructorAllocationMemory.tagRead,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.AllocatingBoxedScalar.blockBytes_eq,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.AllocatingBoxedScalar.header_eq,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.BoxedScalarAllocationMemory.exists_transition,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.BoxedScalarAllocationMemory.headerRead,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.BoxedScalarAllocationMemory.currentPermission_nextBlock,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.BoxedScalarAllocationMemory.tagRead,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.optionSome_allocationBytes,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.optionSome_blockBytes,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.optionSome_sizeField,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.optionSome_header,
  `LeanCodegen.checkExplicitBoxingDecl,
  `LeanCodegen.validateExplicitBoxingInput_sound,
  `LeanCodegen.checkCtorLayout,
  `LeanCodegen.validateCtorLayout_sound,
  -- cases tags from the alternatives' constructors, `mixed`.
  `LeanCodegen.CasesReady.selectAlt?_ctorAlt,
  -- runtime layers included in a generic runtime, the data runtime,
  -- and exact bodies from a recursive simulation of the root code.
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ConstructorRuntimeLayer.includes_extend,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ConstructorRuntimeLayer.Includes.lift,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ConstructorRuntimeLayer.extend_eq_of_includes,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ScalarBoxingRuntimeLayer.includes_extend,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ScalarBoxingRuntimeLayer.Includes.lift,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ScalarBoxingRuntimeLayer.extend_eq_of_includes,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer.includes_extend,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer.Includes.lift,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer.extend_eq_of_includes,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ScalarSetRuntimeLayer.includes_extend,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ScalarSetRuntimeLayer.Includes.lift,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ScalarSetRuntimeLayer.extend_eq_of_includes,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.includes_extend,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.Includes.lift,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.extend_eq_of_includes,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.externalUnion_eq_of_included,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.DataRuntimeIncludes.lift,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.DataRuntimeIncludes.dataRuntime,
  -- decrement refinement
  `LeanCodegen.Runtime.withConcreteReferenceEffects_refines,
  `LeanCodegen.Runtime.DecrementRefinement.decrement_preserves_read,
  `LeanCodegen.Runtime.DecrementRefinement.persistent_state_eq,
  -- reference-count runtime layer transitions
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.exists_incrementMemory,
  -- keepOpt certificates
  `LeanCodegen.EndToEnd.KeepOpt.programCertificate,
  `LeanCodegen.EndToEnd.KeepOpt.header_eq,
  `LeanCodegen.EndToEnd.KeepOpt.checked_input,
  `LeanCodegen.EndToEnd.KeepOpt.ownershipHeader,
  `LeanCodegen.EndToEnd.KeepOpt.lowered_body,
  `LeanCodegen.EndToEnd.KeepOpt.function_mem,
  -- data runtime header
  `LeanCodegen.EmitC.GeneratedMain.DataRuntimeHeaderClight.boxCertificate_of_build,
  `LeanCodegen.EmitC.GeneratedMain.DataRuntimeHeaderClight.literalCertificate_of_build,
  `LeanCodegen.EmitC.GeneratedMain.DataRuntimeHeaderClight.inlineBoundaryCertificate_of_build,
  `LeanCodegen.EmitC.GeneratedMain.DataRuntimeHeaderClight.ownershipCertificate_of_build,
  `LeanCodegen.EmitC.GeneratedMain.DataRuntimeHeaderClight.releaseBoundaryCertificate_of_build,
  `LeanCodegen.EmitC.GeneratedMain.DataRuntimeHeaderClight.buildWitness_nonempty,
  `LeanCodegen.EmitC.GeneratedMain.DataRuntimeHeaderClight.lp64Header_eq,
  -- reference-count increment step
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ConstructorRelation.store_int32_zero,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.AllocationStateRelation.increment,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedFunctionStateRelation.increment,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.afterIncrement,
  -- keepOpt end to end
  `LeanCodegen.EndToEnd.KeepOpt.entryCounts,
  `LeanCodegen.EndToEnd.KeepOpt.rootInvariant,
  `LeanCodegen.EndToEnd.KeepOpt.locatedRoot,
  `LeanCodegen.EndToEnd.KeepOpt.bodyCertificate,
  `LeanCodegen.EndToEnd.KeepOpt.execution,
  `LeanCodegen.EndToEnd.KeepOpt.exists_sourceExecution,
  `LeanCodegen.EndToEnd.KeepOpt.returns,
  -- dropExport certificate
  `LeanCodegen.EndToEnd.DropExport.programCertificate,
  `LeanCodegen.EndToEnd.DropExport.header_eq,
  `LeanCodegen.EndToEnd.DropExport.checked_input,
  `LeanCodegen.EndToEnd.DropExport.headerCertificates,
  `LeanCodegen.EndToEnd.DropExport.releaseHeader,
  `LeanCodegen.EndToEnd.DropExport.lowered_body,
  `LeanCodegen.EndToEnd.DropExport.function_mem,
  -- heap images at a function entry.
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ConstructorAllocationMemory.unique,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ConstructorImage.allocate,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ConstructorImage.allocate_transition,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.storeObjectFields,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.HeapImage.source,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.HeapImage.target,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.HeapImage.WellFormed,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.HeapImage.length_targetFrom,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.HeapImage.length_target,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.PendingConstructorRelationCore.advanceObjectFields,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.HeapImage.exists_stateRelation_targetFrom,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.HeapImage.exists_stateRelation,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedFunctionStateRelation.ofHeapImage,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.objectImage,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.objectImage_wellFormed,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.objectSource_eq,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.objectArgument_eq,
  -- constructor field projection and tagged UInt32 unbox callees.
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedFunctionStateRelation.objectProjection,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedFunctionStateRelation.objectProjectionAssignment,
  `LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Layout.objectPointerIndex,
  `LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Represented.Projection.objectGetField,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedFunctionStateRelation.objectProjection_objectGet,
  `LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Scalar.taggedPointerCast,
  `LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Scalar.taggedShift,
  `LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Scalar.untaggedLongCast,
  `LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Scalar.untaggedUInt32ResultCast,
  `LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Represented.ObjectTag.unboxTagged,
  `LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Represented.Inline.unboxUInt32Tagged,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.BlockAllocation.ValueRelation.unboxUInt32,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedFunctionStateRelation.unboxUInt32Assignment,
  -- located entries after a helper-call let.
  `LeanCodegen.Runtime.ObjectProjection.isObject_of_wellFormed,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LetCallOutcome.decayArray_localExpr,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LetCallOutcome.capturedRead,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LetCallOutcome.afterCapturedReads,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.afterLetCall,
  -- object projection lets in recursive simulations.
  `LeanCodegen.CompCert.V318.Concrete.Runtime.isTailCall_let_oproj,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ofType_objectPointer_generatedMain,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.lowerObjectFunction_generatedMain,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.objectProjectionLowering,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.objectProjectionArguments,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedValueType.of_isObject,
  -- runtime layers included in a generic runtime, the data runtime,
  -- exact bodies from a recursive simulation of the root code, and the
  -- reference-constructor and scalar-boxing let steps of recursive simulations.
  `LeanCodegen.CompCert.V318.Concrete.Runtime.isTailCall_let_constructor,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.referenceConstructorLetRecursive,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.isTailCall_let_box,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.SourceStateTyped.afterBox,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ScalarBoxingAssignmentExecution.targetStepsAt,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.boxLetRecursive,
  -- the reference count and header word of represented constructor blocks.
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ConstructorHeaderRelation.ofAgreesAt,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ConstructorHeaderRelation.transport,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ConstructorHeaderRelation.assignOther,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ConstructorHeaderRelation.objectFieldAssignment,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.EmbeddedConstructorBlockRelation.objectField,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.EmbeddedConstructorBlockRelation.assignOther,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.EmbeddedConstructorBlockRelation.ofAgreesAt,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.EmbeddedConstructorBlockRelation.transport,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.BoxedScalarAllocationMemory.referenceCountRead,
  -- bodies with constructors and scalar boxing.
  `LeanCodegen.CompCert.V318.Concrete.Runtime.DataLineReady.emitJoinPoints_eq,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.dataLineRecursive,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedRoot.body_of_dataLine,
  -- `m_other` from the header word, and the data relation of object-only blocks.
  `LeanCodegen.CompCert.V318.Concrete.Runtime.extractBitfield_otherByte_setHeaderTagOther,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.extractBitfield_otherByte_packedConstructorHeader,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ConstructorHeaderRelation.otherRead,
  -- source typing after constructor, projection and `isShared` lets.
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedValueType.ofEvalLet,
  -- scalar and `size_t` setter stores keep a represented constructor block.
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ScalarSetRuntimeLayer.scalarOffset_intOfNat,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ScalarSetRuntimeLayer.usizeOffset_intOfNat,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ScalarSetRuntimeLayer.scalarAssignment_store,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ScalarSetRuntimeLayer.usizeAssignment_store,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ConstructorRelation.storeBeyondObjectFields,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ConstructorHeaderRelation.storeBeyondHeader,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.EmbeddedConstructorBlockRelation.storeBeyondObjectFields,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.EmbeddedConstructorBlockRelation.scalarAssignment,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.EmbeddedConstructorBlockRelation.usizeAssignment,
  -- counted reference-count increment and decrement, and Clight1 lean_dec_ref
  `LeanCodegen.Runtime.RefCount.IncrementFits.mono,
  `LeanCodegen.Runtime.RefCount.IncrementFits.increment,
  `LeanCodegen.Runtime.RefCount.Encodes.incRefN_of_incrementFits,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.DecRef.CountAt.unique,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.EmbeddedConstructorBlockRelation.store_int32_zero_of_ne,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.EmbeddedConstructorBlockRelation.withReferences,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.EmbeddedConstructorBlockRelation.storeCount,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.EmbeddedConstructorHeapRelation.increment,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.IncrementMemory.nextBlock_eq,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.IncrementMemory.validAccess_eq,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountsReady.increment,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountedLocatedRecursive.of_locatedRecursive,
  `LeanCodegen.EndToEnd.KeepOpt.returns_count,
  -- byte readback, constructor scalar area, setter bodies and locations
  `LeanCodegen.CompCert.V318.Concrete.Memory.setCells_inside,
  `LeanCodegen.CompCert.V318.Concrete.Memory.decode_byte,
  `LeanCodegen.CompCert.V318.Concrete.Memory.State.load_int8Unsigned_store,
  `LeanCodegen.CompCert.V318.Concrete.Memory.bytesOfNat_uint32,
  `LeanCodegen.CompCert.V318.Concrete.Memory.bytesOfNat_uint64,
  `LeanCodegen.CompCert.V318.Concrete.Memory.bytesOfNat_uint16,
  `LeanCodegen.CompCert.V318.Concrete.Memory.bytesOfNat_uint8,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ConstructorScalarRelation.toDataRelation,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.BytesRead.none,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.WordsRead.none,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.BytesRead.store,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.WordsRead.store,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.WordsRead.storeWord,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ScalarInitRun.read,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ScalarInitRun.blockRelation,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ScalarInitRun.scalarRelation,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ScalarInitRun.dataRelation,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.writeBytes,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ConstructorScalarRelation.scalarAssignment,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ConstructorScalarRelation.usizeAssignment,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.dataOffset_add_scaledOffset,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.scalarLocation_evalLValue,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.usizeLocation_evalLValue,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.scalarLocation_evalLValue_scalarOffset,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.usizeLocation_evalLValue_fieldOffset,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.scalarSetter_steps,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.usizeSetter_steps,
  -- the UInt32 unbox step of recursive generated-body simulations, object `cases` with
  -- recursively simulated arms, and the closed example `getOr0` (object entry, oproj, unbox).
  `LeanCodegen.CompCert.V318.Concrete.Runtime.isTailCall_let_unbox,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.UnboxEvaluation.tagged_of_uint32,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.SourceStateTyped.surfaceType_of_tagged,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ofType_uint32_generatedMain,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.lowerUnboxUInt32Function_generatedMain,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.unboxUInt32Lowering,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.unboxUInt32Argument,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.objectTagIfLocatedRecursive,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedRoot.body_of_objectTagRecursive,
  `LeanCodegen.EndToEnd.GetOr0.execution,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.writeBytes_eq_replaceRange,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.withScalarBytes_payload,
  -- Boolean equality of free-variable identifiers is lawful.
  `LeanCodegen.instLawfulBEqFVarId,
  -- the top half (LeanCodegen.Source): adequacy, guard soundness, checks, the pinned
  -- model and its extern contracts, the negative results, answer_clight and the isEven checks.
  `LeanCodegen.Source.closedCall_prim,
  `LeanCodegen.Source.closedCall_body,
  `LeanCodegen.Source.exec_mono,
  `LeanCodegen.Source.adequacy,
  `LeanCodegen.Source.adequacy_body,
  `LeanCodegen.Source.adequacy_at,
  `LeanCodegen.Source.Guard.check_sound,
  `LeanCodegen.Source.Check.wf,
  `LeanCodegen.Source.Check.root_returns,
  `LeanCodegen.Source.verifiedDecide,
  `LeanCodegen.Source.wp_let_lit,
  `LeanCodegen.Source.wp_let_fap,
  `LeanCodegen.Source.wp_cases,
  `LeanCodegen.Source.wp_return,
  `LeanCodegen.Source.wp_jp,
  `LeanCodegen.Source.wp_jmp,
  `LeanCodegen.Source.Model.natLiteral_contract,
  `LeanCodegen.Source.Model.Prim.frame,
  `LeanCodegen.Source.Model.Prim.mem_primNames,
  `LeanCodegen.Source.Model.natAdd_contract,
  `LeanCodegen.Source.Model.natSub_contract,
  `LeanCodegen.Source.Model.natMul_contract,
  `LeanCodegen.Source.Model.natDecEq_contract,
  `LeanCodegen.Source.Model.natDecLt_contract,
  `LeanCodegen.Source.Model.natDecLe_contract,
  `LeanCodegen.Source.Model.Certificate.topHalf,
  `LeanCodegen.Source.Negative.dup_not_det,
  `LeanCodegen.Source.Negative.v1_unsound,
  `LeanCodegen.Source.Negative.v2_rejects,
  `LeanCodegen.Source.Negative.negAbi_check,
  `LeanCodegen.Source.Negative.v2_rejects_check,
  `LeanCodegen.Source.Answer.answer_source,
  `LeanCodegen.Source.Answer.answer_clight,
  `LeanCodegen.Source.Corpus.IsEvenCheck.program10_guard,
  `LeanCodegen.Source.Corpus.IsEvenCheck.program7_guard,
  `LeanCodegen.Source.Corpus.IsEvenCheck.step_isEven,
  `LeanCodegen.Source.Corpus.ArithCheck.step_count,
  `LeanCodegen.Source.Corpus.ArithCheck.step_sumTo,
  `LeanCodegen.Source.Corpus.ArithCheck.programCount10_guard,
  `LeanCodegen.Source.Corpus.ArithCheck.programCount0_guard,
  `LeanCodegen.Source.Corpus.ArithCheck.programSumTo100_guard,
  -- Clight1 lean_internal_get_rc, lean_internal_sub_rc and lean_dec_ref executions, and
  -- the source non-final decrement paired with its count write and with the lean_dec_ref call.
  `LeanCodegen.EmitC.GeneratedMain.Clight1Execution.RefCount.getRcFunction_body,
  `LeanCodegen.EmitC.GeneratedMain.Clight1Execution.RefCount.subRcFunction_body,
  `LeanCodegen.EmitC.GeneratedMain.Clight1Execution.RefCount.decRefFunction_body,
  `LeanCodegen.EmitC.GeneratedMain.Clight1Execution.RefCount.getRcFunction_type,
  `LeanCodegen.EmitC.GeneratedMain.Clight1Execution.RefCount.subRcFunction_type,
  `LeanCodegen.EmitC.GeneratedMain.Clight1Execution.RefCount.externalUnaryVoid_type,
  `LeanCodegen.EmitC.GeneratedMain.Clight1Execution.RefCount.objectArgumentList,
  `LeanCodegen.EmitC.GeneratedMain.Clight1Execution.RefCount.ReferenceCountRead.objectDereference,
  `LeanCodegen.EmitC.GeneratedMain.Clight1Execution.RefCount.ReferenceCountRead.lvalue,
  `LeanCodegen.EmitC.GeneratedMain.Clight1Execution.RefCount.ReferenceCountRead.evaluation,
  `LeanCodegen.EmitC.GeneratedMain.Clight1Execution.RefCount.GetRcExecution.callee,
  `LeanCodegen.EmitC.GeneratedMain.Clight1Execution.RefCount.SubRcExecution.step,
  `LeanCodegen.EmitC.GeneratedMain.Clight1Execution.RefCount.SubRcExecution.steps,
  `LeanCodegen.EmitC.GeneratedMain.Clight1Execution.RefCount.SubRcExecution.callee,
  `LeanCodegen.EmitC.GeneratedMain.Clight1Execution.RefCount.DecRefPrefixExecution.conditionEvaluation,
  `LeanCodegen.EmitC.GeneratedMain.Clight1Execution.RefCount.DecRefPrefixExecution.callSteps,
  `LeanCodegen.EmitC.GeneratedMain.Clight1Execution.RefCount.DecRefDecrementExecution.steps,
  `LeanCodegen.EmitC.GeneratedMain.Clight1Execution.RefCount.DecRefDecrementExecution.callee,
  `LeanCodegen.EmitC.GeneratedMain.Clight1Execution.RefCount.InnerTestExecution.conditionEvaluation,
  `LeanCodegen.EmitC.GeneratedMain.Clight1Execution.RefCount.InnerTestExecution.callSteps,
  `LeanCodegen.EmitC.GeneratedMain.Clight1Execution.RefCount.DecRefZeroExecution.steps,
  `LeanCodegen.EmitC.GeneratedMain.Clight1Execution.RefCount.DecRefZeroExecution.callee,
  `LeanCodegen.EmitC.GeneratedMain.Clight1Execution.RefCount.DecRefColdExecution.steps,
  `LeanCodegen.EmitC.GeneratedMain.Clight1Execution.RefCount.DecRefColdExecution.callee,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.DecRef.referenceCountFieldOffset,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.DecRef.CountAt.of_preservesExistingBlocks,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.DecRef.exists_getRcExecution,
  `LeanCodegen.Runtime.RefCount.IncrementFits.decrementNonfinal,
  `LeanCodegen.Runtime.RefCount.Encodes.decrementNonfinal_of_decRef,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.EmbeddedConstructorHeapRelation.decrement,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.AllocationStateRelation.decrement,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountsReady.decrement,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedFunctionStateRelation.decrement,
  `LeanCodegen.CompCert.V318.Concrete.Memory.State.PreservesExistingBlocks.storeExisting,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.DecRef.signedIntReadback,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.DecRef.exists_subRcExecution,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.DecRef.exists_decRefDecrementExecution,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountsReady.preserveTarget,
  -- duplicates merged into their home modules
  `LeanCodegen.bindParams_length_eq_of_some,
  -- sset and uset across the source heap
  `LeanCodegen.CompCert.V318.Concrete.Runtime.length_writeBytes,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.withUSizeField_payload,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.withScalarBytes_header,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.withUSizeField_header,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.EmbeddedConstructorBlockRelation.ofLengths,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ConstructorScalarRelation.ofAgreesAt,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.EmbeddedConstructorScalarHeapRelation,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.BlockEmbedding.ne_of_heapBelow,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.EmbeddedConstructorHeapRelation.scalarSet,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.EmbeddedConstructorHeapRelation.usizeSet,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.EmbeddedConstructorScalarHeapRelation.scalarSet,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.EmbeddedConstructorScalarHeapRelation.usizeSet,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ValueRelation.encode_storedBytes,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.EmbeddedConstructorScalarHeapRelation.ofScalarSet,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.EmbeddedConstructorScalarHeapRelation.ofUSizeSet,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.AllocationStateRelation.scalarSet,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.AllocationStateRelation.usizeSet,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedFunctionStateRelation.scalarSet,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedFunctionStateRelation.usizeSet,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.AllocationLexicalEntry.decrementNext,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.afterDecrement,
  `LeanCodegen.EmitC.GeneratedMain.Clight1Execution.RefCount.decRefFunction_type,
  `LeanCodegen.EmitC.GeneratedMain.Clight1Execution.RefCount.decFunction_body,
  `LeanCodegen.EmitC.GeneratedMain.Clight1Execution.RefCount.DecHeapExecution.steps,
  `LeanCodegen.EmitC.GeneratedMain.Clight1Execution.RefCount.DecHeapExecution.callee,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.DecRef.exists_decHeapExecution,
  -- the certificate constructors from the emitter's checks (translation unit,
  -- complete Clight unit, complete program).
  `LeanCodegen.EmitC.Pipeline.GeneratedCTranslationUnitCertificate.ofChecks,
  `LeanCodegen.EmitC.Clight.Certificate.ofChecks,
  `LeanCodegen.EmitC.Program.Certificate.ofChecks,
  -- declarations named like a modeled extern are rejected.
  `LeanCodegen.Source.Negative.clashProgram_check,
  `LeanCodegen.Source.Negative.clash_not_det,
  -- determinism of the closed relation of guard-accepted programs on the concrete model
  -- (`Program.det`), and the observation step `Model.Certificate.sound` that replaces
  -- `Check.sound`.
  `LeanCodegen.Source.closedCall_cases,
  `LeanCodegen.selectAlt?_mem,
  `LeanCodegen.Source.eq_of_mem_of_name_eq,
  `LeanCodegen.Source.evalLet_fap_inv,
  `LeanCodegen.Source.evalLet_agree,
  `LeanCodegen.Source.exec_agree,
  `LeanCodegen.Source.closedCall_det,
  `LeanCodegen.Source.Program.closedCall_det,
  `LeanCodegen.Source.Model.NatRep.unique,
  `LeanCodegen.Source.Model.Prim.det,
  `LeanCodegen.Source.Model.literal_det,
  `LeanCodegen.Source.Program.det,
  `LeanCodegen.Source.Model.Certificate.sound,
  -- corpus checks on recorded Lean 4.35 output (RC-off configuration): `pow3 5 = 243`,
  -- `2 ≤ count 3 ∧ count 3 < 5`, `subOne (addOne (2 ^ 64)) = 2 ^ 64` and `evenM 7 = false`.
  `LeanCodegen.Source.Corpus.Pow3Check.step_pow3,
  `LeanCodegen.Source.Corpus.Pow3Check.programPow3_guard,
  `LeanCodegen.Source.Corpus.ArithCheck.step_addOne,
  `LeanCodegen.Source.Corpus.ArithCheck.step_subOne,
  `LeanCodegen.Source.Corpus.ArithCheck.programCountBounds_guard,
  `LeanCodegen.Source.Corpus.ArithCheck.programSubOneAddOne_guard,
  `LeanCodegen.Source.Corpus.EvenMCheck.step_evenM,
  `LeanCodegen.Source.Corpus.EvenMCheck.step_oddM,
  `LeanCodegen.Source.Corpus.EvenMCheck.programEvenM7_guard,
  -- `identity` from its definition to Clight through the top half, and the shared
  -- closed run of a one-declaration `UInt32 → UInt32` program.
  `LeanCodegen.Source.Model.uint32_source,
  `LeanCodegen.Source.Identity.identity_source,
  `LeanCodegen.Source.Identity.identity_clight,
  -- Clight1 setter bodies (parameters in blocks, nested lean_ctor_obj_cptr, cleanup) and
  -- complete concrete calls of lean_ctor_set_<T> and lean_ctor_set_usize.
  `LeanCodegen.EmitC.GeneratedMain.Clight1Execution.Setter.objectPointerDataFunction_type,
  `LeanCodegen.EmitC.GeneratedMain.Clight1Execution.Setter.scalarSetFunction_type,
  `LeanCodegen.EmitC.GeneratedMain.Clight1Execution.Setter.usizeSetFunction_type,
  `LeanCodegen.EmitC.GeneratedMain.Clight1Execution.Setter.scalarSetFunction_body,
  `LeanCodegen.EmitC.GeneratedMain.Clight1Execution.Setter.usizeSetFunction_body,
  `LeanCodegen.EmitC.GeneratedMain.Clight1Execution.Setter.SetterExecution.steps,
  `LeanCodegen.EmitC.GeneratedMain.Clight1Execution.Setter.SetterExecution.callee,
  `LeanCodegen.CompCert.V318.Concrete.Memory.assign_full_iff_store,
  `LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Entry.ternary_nonempty,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ConstructorSetter.objectParameter_ne_temporary,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ConstructorSetter.scalarSetFunction_body,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ConstructorSetter.usizeSetFunction_body,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ConstructorSetter.valueType_byValue,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ConstructorSetter.valueType_accessMode,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ConstructorSetter.canonicalReadback,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ConstructorSetter.exists_scalarSetExecution,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ConstructorSetter.exists_usizeSetExecution,
  -- generated sset/uset calls (offset evaluation, setter externals, call with the
  -- generated-function state and scalar-area relations).
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ScalarSetRuntimeLayer.scalarAssignment_of_store,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ScalarSetRuntimeLayer.usizeAssignment_of_store,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.evalVoidPointerSizeOf,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.evalScalarSetOffset,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ScalarSetRuntimeLayer.scalarExternal_eq,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ScalarSetRuntimeLayer.usizeExternal_eq,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedFunctionStateRelation.exists_scalarSetCall,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedFunctionStateRelation.exists_usizeSetCall,
  -- captured reads across a non-local store; lexical entries across sset/uset.
  `LeanCodegen.CompCert.V318.Concrete.Runtime.AllocationCapturedLocalRead.afterStore,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ScopedCapturedReadBoundary.afterStore,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.AllocationLexicalEntry.scalarSetNext,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.AllocationLexicalEntry.usizeSetNext,
  -- argument evaluation of generated sset/uset calls.
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ValueRelation.canonical_clightValueType,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.scalarSetArguments_evaluate,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.usizeSetArguments_evaluate,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.SourceStateTyped.localType_of_scalar,
  `LeanCodegen.EmitC.RuntimeRefinement.CapturedLocalRead.scalarFieldType_typeOf,
  `LeanCodegen.EmitC.RuntimeRefinement.CapturedLocalRead.usizeType_typeOf,
  -- scalar setters after a constructor (scalar-area writability, sset and uset steps, chains).
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ScalarSetRuntimeLayer.storeAlignment_supported,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ScalarAreaWritable.replaceObject_withScalarBytes,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ScalarAreaWritable.replaceObject_withUSizeField,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ScalarSetChain.emitJoinPoints_eq,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.scalarSetRecursive,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.usizeSetRecursive,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ScalarSetChain.writableRecursive,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.DataRuntimeIncludes.dataLine,
  -- the closed `mkPair32` example (a constructor, then an sset on its scalar area).
  `LeanCodegen.EndToEnd.MkPair32.emit_eq,
  `LeanCodegen.EndToEnd.MkPair32.build_eq,
  `LeanCodegen.EndToEnd.MkPair32.render_eq,
  `LeanCodegen.EndToEnd.MkPair32.header_eq,
  `LeanCodegen.EndToEnd.MkPair32.checked_input,
  `LeanCodegen.EndToEnd.MkPair32.lowered_eq,
  `LeanCodegen.EndToEnd.MkPair32.function_mem,
  `LeanCodegen.EndToEnd.MkPair32.codeReady,
  `LeanCodegen.EndToEnd.MkPair32.rootInvariant,
  `LeanCodegen.EndToEnd.MkPair32.locatedRoot,
  `LeanCodegen.EndToEnd.MkPair32.dataLineReady,
  `LeanCodegen.EndToEnd.MkPair32.bodyCertificate,
  `LeanCodegen.EndToEnd.MkPair32.execution,
  `LeanCodegen.EndToEnd.MkPair32.finalState_heap,
  `LeanCodegen.EndToEnd.MkPair32.pair_header,
  `LeanCodegen.EndToEnd.MkPair32.literalPrimitives_dataLaws,
  `LeanCodegen.EndToEnd.MkPair32.returns,
  -- CountsAbove floor premise and the non-final dec step through lean_dec_ref
  -- and lean_dec
  `LeanCodegen.Exec.decrement_iff,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountsAbove.zero,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountsAbove.mono,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountsAbove.replaceObject,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountsAbove.increment,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountsAbove.decrementNonfinal,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.DecRef.freshIdentifier_ne_identifier,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.DecRef.objectPointerType_eq,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.DecRef.decrementCall_lowering,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.SourceStateTyped.surfaceType_of_object,
  `LeanCodegen.EmitC.GeneratedMain.Clight1Execution.RefCount.decFunction_type,
  `LeanCodegen.EmitC.GeneratedMain.Clight1Execution.RefCount.unaryVoidCall_steps,
  `LeanCodegen.EmitC.GeneratedMain.Clight1Execution.RefCount.DecScalarExecution.steps,
  `LeanCodegen.EmitC.GeneratedMain.Clight1Execution.RefCount.DecScalarExecution.callee,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.DecRef.unaryVoidCall_steps_of_member,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.DecRef.exists_decScalarExecution,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.exists_nonfinalDecrementStep,
  -- the lean_dec_ref_cold deletion loop of Lean 4.35 object.cpp
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.FieldDrop.decRef,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.FieldDrops.of_tagged,
  -- the join-point stretch of the fragment (`jp`, `jmp`) and the corpus check
  -- `jpEx 7 = 3`, one join point jumped to from both alternatives.
  `LeanCodegen.Source.JoinsInFragment.insert,
  `LeanCodegen.Source.Corpus.JpExCheck.step_jpEx,
  `LeanCodegen.Source.Corpus.JpExCheck.programJpEx7_guard,
  -- the pipeline evaluation `EndToEnd.evaluate`, its stage facts, the certificates
  -- built from them, the facts of the two LP64 configurations, the certificates of
  -- `answer` and `getOr0` over them, and the straight-line shape check.
  `LeanCodegen.EndToEnd.evaluateFunctions_valid,
  `LeanCodegen.EndToEnd.evaluateSection_stages,
  `LeanCodegen.EndToEnd.evaluate_valid,
  `LeanCodegen.EndToEnd.Evaluation.Valid.render_eq_of_build,
  `LeanCodegen.EndToEnd.Evaluation.Valid.translationUnit,
  `LeanCodegen.EndToEnd.Evaluation.Valid.clightFile,
  `LeanCodegen.EndToEnd.Evaluation.Valid.programCertificate,
  `LeanCodegen.EndToEnd.Evaluation.Valid.program,
  `LeanCodegen.EndToEnd.Evaluation.Valid.program_input,
  `LeanCodegen.EndToEnd.Evaluation.Valid.mem_program,
  `LeanCodegen.EndToEnd.lp64Header_eq,
  `LeanCodegen.EndToEnd.lp64Helpers_eq,
  `LeanCodegen.EndToEnd.lp64Prelude_nodup,
  `LeanCodegen.EndToEnd.Config.lp64Facts,
  `LeanCodegen.EmitC.Program.assemble_eq_ok,
  `LeanCodegen.EmitC.Program.mem_assembled_of_mem_lowered,
  `LeanCodegen.EmitC.Program.nodup_of_prelude,
  `LeanCodegen.EndToEnd.lp64InlineClosureHeader_eq,
  `LeanCodegen.EndToEnd.lp64InlineClosurePrelude_nodup,
  `LeanCodegen.EndToEnd.Config.lp64InlineClosureFacts,
  `LeanCodegen.EmitC.LiteralLowering.isScalarLiteral_iff,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.StraightLineReady.of_check,
  -- the final dec of a constructor with tagged fields (source erasure, target free,
  -- cold-release lean_dec_ref), captured reads across frame-agreeing memory changes, and the
  -- freeable range of fresh constructor blocks
  `LeanCodegen.CompCert.V318.Concrete.Memory.State.PreservesExistingBlocks.freeExisting,
  `LeanCodegen.CompCert.V318.Concrete.Memory.LocalAllocationInvariant.free_of_ne,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.AllocationStateRelation.release,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedFunctionStateRelation.release,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountsReady.release,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountsAbove.eraseObject,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.constructorBlockBytes_toNat_lt,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountWrite.agreesAt,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.AllocationCapturedLocalRead.frameAgrees,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ScopedCapturedReadBoundary.frameAgrees,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ConstructorAllocationMemory.rangePermission_nextBlock,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.BoxedScalarAllocationMemory.rangePermission_nextBlock,
  -- the closed scalar examples from their definitions to Clight: the composition of a
  -- top-half run with an `EndToEnd` execution, the `Step` of a call-free `UInt32` body, and per
  -- example the Clight call (for the `casesLine` bodies, from the generated `returns`).
  -- example the body's `Step`, its closed run and the Clight call.
  `LeanCodegen.Source.returning_of_resultRelation,
  `LeanCodegen.Source.returns_of_source,
  `LeanCodegen.Source.Model.uint32_step,
  `LeanCodegen.Source.Choose.choose_clight,
  `LeanCodegen.Source.ColorCode.colorCode_clight,
  `LeanCodegen.Source.Pick.pick_clight,
  `LeanCodegen.Source.Classify.classify_clight,
  `LeanCodegen.Source.Mixed.mixed_clight,
  -- `isSome'` and `getOr0` from their definitions to Clight, with the argument object in
  -- the caller's heap (`OptionHeld`); the composition for a simulation at one choice of the
  -- projection-helper identifiers; the general `let` rule.
  `LeanCodegen.Source.inv_objectSource,
  `LeanCodegen.Source.returns_of_execution,
  `LeanCodegen.Source.wp_let,
  `LeanCodegen.Source.IsSome.step_isSome,
  `LeanCodegen.Source.IsSome.isSome_source,
  `LeanCodegen.Source.IsSome.isSome_clight,
  `LeanCodegen.Source.GetOr0.step_getOr0,
  `LeanCodegen.Source.GetOr0.getOr0_source,
  `LeanCodegen.Source.GetOr0.getOr0_clight,
  -- the guard's lexical join-point scoping (`Program.JoinScoped`, a field of
  -- `Program.WF`): every jump names an enclosing join point, and no join-point body jumps to
  -- itself.
  `LeanCodegen.Source.Guard.scopedOk_sound,
  `LeanCodegen.Source.Guard.altsScopedOk_sound,
  `LeanCodegen.Source.Guard.altListScopedOk_sound,
  `LeanCodegen.Source.Guard.altScopedOk_sound,
  -- the fixed runtime `dispatcher` of the closed theorems (the data runtime layers over
  -- the empty interface), its call characterization, its exclusion of
  -- `lean_internal_panic_unreachable`, and the closed theorems stated over it.
  `LeanCodegen.EndToEnd.dataRuntimeIncludes_dispatcher,
  `LeanCodegen.EndToEnd.externalCall_dispatcher_iff,
  `LeanCodegen.EndToEnd.not_externalCall_dispatcher_unreachable,
  `LeanCodegen.EndToEnd.MkPair32.returns_dispatcher,
  -- the checked final dec through the heap path of lean_dec and the cold release
  -- the scalar area of a fresh constructor without `size_t` fields and with fewer than 8
  -- scalar bytes reads back the source zeros right after `lean_alloc_ctor`, across the
  -- `lean_ctor_set` object-field stores, and over the whole heap in the extended world
  `LeanCodegen.CompCert.V318.Concrete.Runtime.constructorBlockBytes_of_scalarBytes_lt,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.encode_int64_zero,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ConstructorScalarRelation.ofConstructorAllocation,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ConstructorScalarRelation.objectFieldAssignment,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.EmbeddedConstructorScalarHeapRelation.ofConstructorAllocation,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.EmbeddedConstructorScalarHeapRelation.objectFieldAssignment,
  -- the scalar readback relation carried through the recursive simulation: transports across calls, local stores and the frame free, and the return, let and two-way cases steps under ScalarResultRelation
  `LeanCodegen.CompCert.V318.Concrete.Runtime.EmbeddedConstructorScalarHeapRelation.transport,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.EmbeddedConstructorScalarHeapRelation.assignOther,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.EmbeddedConstructorScalarHeapRelation.callAssignLocal,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.EmbeddedConstructorScalarHeapRelation.freeLocals,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.AllocationEntryRelation.scalarReturnLeafResources,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.returnScalarRecursive,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.naturalLetScalarRecursive,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.scalarLetScalarRecursive,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.scalarIfScalarRecursive,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.EmbeddedConstructorScalarHeapRelation.transportFrontier,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.EmbeddedConstructorScalarHeapRelation.empty,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.PendingConstructorRelationCore.sourceHeapBelow,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.PendingConstructorRelationCore.scalarHeap_ofAllocation,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.PendingConstructorRelationCore.scalarHeap_transport,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.PendingConstructorRelationCore.scalarHeap_fieldAssignment,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.PendingConstructorRelationCore.scalarHeap_assignLocal,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.state_eq_of_taggedBoxType,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedRoot.body_of_located,
  -- the runtime header with the integer and size_t setter bodies (float setters stay external) and its LP64 setter certificate
  `LeanCodegen.EmitC.GeneratedMain.DataSetterRuntimeHeaderClight.mem_externalSpecs,
  `LeanCodegen.EmitC.GeneratedMain.DataSetterRuntimeHeaderClight.mem_externalSpecs_of_mem_runtime,
  `LeanCodegen.EmitC.GeneratedMain.DataSetterRuntimeHeaderClight.floatSetSpec_mem_externalSpecs,
  `LeanCodegen.EmitC.GeneratedMain.DataSetterRuntimeHeaderClight.buildWitness_nonempty,
  `LeanCodegen.EmitC.GeneratedMain.DataSetterRuntimeHeaderClight.build_compositeTypes_eq,
  `LeanCodegen.EmitC.GeneratedMain.DataSetterRuntimeHeaderClight.initializationBoundaryCertificate_of_build,
  `LeanCodegen.EmitC.GeneratedMain.DataSetterRuntimeHeaderClight.boxCertificate_of_build,
  `LeanCodegen.EmitC.GeneratedMain.DataSetterRuntimeHeaderClight.externalBoundaryCertificate_of_build,
  `LeanCodegen.EmitC.GeneratedMain.DataSetterRuntimeHeaderClight.literalCertificate_of_build,
  `LeanCodegen.EmitC.GeneratedMain.DataSetterRuntimeHeaderClight.inlineBoundaryCertificate_of_build,
  `LeanCodegen.EmitC.GeneratedMain.DataSetterRuntimeHeaderClight.SetterBoundaryCertificate.scalarSetIdentifier_eq,
  `LeanCodegen.EmitC.GeneratedMain.DataSetterRuntimeHeaderClight.SetterBoundaryCertificate.scalarSetMember,
  `LeanCodegen.EmitC.GeneratedMain.DataSetterRuntimeHeaderClight.SetterBoundaryCertificate.usizeSetMember,
  `LeanCodegen.EmitC.GeneratedMain.DataSetterRuntimeHeaderClight.setterBoundaryCertificate_of_build,
  `LeanCodegen.EmitC.GeneratedMain.DataSetterRuntimeHeaderClight.lp64Header_eq,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ConstructorSetter.identifiers_eq,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ConstructorSetter.setterBoundaryCertificate,
  -- the call of the integer and size_t setter bodies from a caller statement
  `LeanCodegen.CompCert.V318.Concrete.Runtime.scalarSetCall_steps,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.usizeSetCall_steps,
  -- mkPair32 on the setter header: its exact-program certificate, setter bodies and setter calls
  `LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate.ofHeaderBoundary,
  `LeanCodegen.EndToEnd.MkPair32.Setters.emittedProgram,
  `LeanCodegen.EndToEnd.MkPair32.Setters.scalarSetMember,
  `LeanCodegen.EndToEnd.MkPair32.Setters.usizeSetMember,
  `LeanCodegen.EndToEnd.MkPair32.Setters.scalarSetCall_steps,
  `LeanCodegen.EndToEnd.MkPair32.Setters.usizeSetCall_steps,
  -- the sset and uset store without the runtime layer, as the assignment of the setter body
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedFunctionStateRelation.exists_scalarSetStore,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedFunctionStateRelation.exists_usizeSetStore,
  -- the executable cold release that the dec-ref-cold harness evaluates is sound for
  -- `ColdRelease`
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.countAt?_sound,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.fieldDrop?_sound,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.fieldDrops?_sound,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.headerField?_sound,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.constructorRelease?_sound,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.cascade?_sound,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.coldRelease?_sound,
  -- and the final `dec` of a constructor whose object fields stay alive
  `LeanCodegen.Runtime.heapCount_eq_zero_of_tagged,
  `LeanCodegen.Runtime.KeptFields.of_tagged,
  `LeanCodegen.Runtime.KeptFields.tail,
  `LeanCodegen.Runtime.KeptFields.decrementNonfinal,
  `LeanCodegen.Runtime.State.eraseObject_heap_some,
  `LeanCodegen.Runtime.State.replaceObject_withReferences_self,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.AllocationStateRelation.objectFieldLoad,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedFunctionStateRelation.exists_fieldDrops,
  `LeanCodegen.CompCert.V318.Concrete.Memory.LocalAllocationInvariant.ofAgreesAt,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.DecRef.exists_decRefColdExecution_of_coldRelease,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.exists_finalReleaseStep_of_keptFields,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.decReleaseSimulation_of_keptFields,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.DecRef.coldRelease_of_preservesExistingBlocks,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.DecRef.exists_decHeapColdExecution_of_coldRelease,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.checkedDecReleaseSimulation_of_keptFields,
  -- and the checked program generated for `firstExport`, whose final `dec` keeps a field
  `LeanCodegen.EndToEnd.FirstExport.programCertificate,
  `LeanCodegen.EndToEnd.FirstExport.checked_input,
  `LeanCodegen.EndToEnd.FirstExport.ownershipHeader,
  `LeanCodegen.EndToEnd.FirstExport.lowered_body,
  `LeanCodegen.EndToEnd.FirstExport.function_mem,
  -- and a source-state fact carried through `inc` to the final `dec` of a pair: the pair
  -- cell, `FactLocatedRecursive` and its concrete instance on the tail of `firstExport`
  `LeanCodegen.Runtime.PairObject.objectProjection,
  `LeanCodegen.Runtime.PairObject.write,
  `LeanCodegen.Runtime.PairCell.increment,
  `LeanCodegen.Runtime.PairCell.keptFields,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.decReleasePairRecursive,
  `LeanCodegen.EndToEnd.FirstExport.directContext_target,
  `LeanCodegen.EndToEnd.FirstExport.namesNodup,
  `LeanCodegen.EndToEnd.FirstExport.objectLayout_eq,
  `LeanCodegen.EndToEnd.FirstExport.tailRecursive,
  -- the counted `oproj` step and the pair argument image of `firstExport`
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LetCallOutcome.countsReady,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.projectionLetFactRecursive,
  `LeanCodegen.EndToEnd.FirstExport.argumentImage_wellFormed,
  `LeanCodegen.EndToEnd.FirstExport.directContext_localType,
  `LeanCodegen.EndToEnd.FirstExport.obj_emission,
  `LeanCodegen.EndToEnd.FirstExport.argumentImage_source_locals,
  `LeanCodegen.EndToEnd.FirstExport.entryState_read,
  `LeanCodegen.EndToEnd.FirstExport.entryState_typed,
  -- and `CountsReady 1` at the heap-image entry: every stored image pointer is writable at its
  -- `int32` header
  `LeanCodegen.CompCert.V318.Concrete.Runtime.validAccess_storeObjectFields,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.nextBlock_storeObjectFields,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.preservesExistingBlocks_storeObjectFields,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.HeapImage.writable_targetFrom,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.HeapImage.writable_target,
  `LeanCodegen.EndToEnd.FirstExport.argumentImage_source_heap,
  `LeanCodegen.EndToEnd.FirstExport.entryCounts,
  `LeanCodegen.EndToEnd.FirstExport.exists_entryRelation,
  `LeanCodegen.EndToEnd.FirstExport.entryState_pairObject,
  `LeanCodegen.EndToEnd.FirstExport.pairCell_of_projection,
  `LeanCodegen.EndToEnd.FirstExport.compatibility,
  `LeanCodegen.EndToEnd.FirstExport.emittedProgram,
  `LeanCodegen.EndToEnd.FirstExport.bodyRecursive,
  -- and the root and closed theorem of `firstExport`: the parameter reads, the located root,
  -- the fact-carrying exact body, and the refinement over `Concrete.clightModel`
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedRoot.body_of_factRecursive,
  `LeanCodegen.EndToEnd.FirstExport.argumentImage_target_pointer,
  `LeanCodegen.EndToEnd.FirstExport.lowered_parameters,
  `LeanCodegen.EndToEnd.FirstExport.directContext_local,
  `LeanCodegen.EndToEnd.FirstExport.parameterLowering_locals,
  `LeanCodegen.EndToEnd.FunctionEntry1.singleParameter_readback,
  `LeanCodegen.EndToEnd.AllocationRootRuntimeInvariant.ofSingleParameterEntry,
  `LeanCodegen.EndToEnd.BodyCertificate.exists_steps_of_singleParameter,
  `LeanCodegen.EndToEnd.FirstExport.parameterTypeTranslation,
  `LeanCodegen.EndToEnd.FirstExport.parameterOrigin,
  `LeanCodegen.EndToEnd.FirstExport.parameterReads,
  `LeanCodegen.EndToEnd.FirstExport.codeReady,
  `LeanCodegen.EndToEnd.FirstExport.rootInvariant,
  `LeanCodegen.EndToEnd.FirstExport.declaration_mem,
  `LeanCodegen.EndToEnd.FirstExport.selfCallsReady,
  `LeanCodegen.EndToEnd.FirstExport.programPartialApplicationsReady,
  `LeanCodegen.EndToEnd.FirstExport.partialApplicationsReady,
  `LeanCodegen.EndToEnd.FirstExport.locatedRoot,
  `LeanCodegen.EndToEnd.FirstExport.emitJoinPoints_eq,
  `LeanCodegen.EndToEnd.FirstExport.lowered_variables,
  `LeanCodegen.EndToEnd.FirstExport.bodyCertificate,
  `LeanCodegen.EndToEnd.FirstExport.execution,
  -- the unreachable terminal reaches the Clight call of the noreturn
  -- `lean_internal_panic_unreachable` on the concrete model; nothing is assumed about its return
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ResultRelation.unreachable,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.AllocationEntryRelation.unreachableLeafResources,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.AllocationEntryRelation.unreachableSimulation,
  -- `emptyByte : Empty → UInt8`, whose impure LCNF body is `⊥`; its generated C call
  -- reaches the call of `lean_internal_panic_unreachable`
  `LeanCodegen.EndToEnd.EmptyByte.execution,
  `LeanCodegen.EndToEnd.EmptyByte.reachesPanic,
  `LeanCodegen.EndToEnd.EmptyByte.programCertificate,
  `LeanCodegen.EndToEnd.EmptyByte.checked_input,
  `LeanCodegen.EndToEnd.EmptyByte.evaluation_eq,
  `LeanCodegen.EndToEnd.EmptyByte.valid,
  `LeanCodegen.EndToEnd.EmptyByte.sections_eq,
  `LeanCodegen.EndToEnd.EmptyByte.render_eq,
  `LeanCodegen.EndToEnd.EmptyByte.checks,
  `LeanCodegen.EndToEnd.EmptyByte.functionEvaluation_valid,
  `LeanCodegen.EndToEnd.EmptyByte.unreachableHeader,
  -- induction over closed calls, the call knot from body simulations to Clight runs
  -- of the lowered functions, and the target outcome of `let x := g args` from one callee run
  `LeanCodegen.Source.closedCall_induction,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.moduleCallRun_of_closedCall,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.callsRefine_closeCalls,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.evalExprList_casted,
  -- the recorded module `tone`/`toneOf`, its checked program and the Clight body of
  -- `toneOf`, which calls `tone`'s lowered function
  `LeanCodegen.EndToEnd.ToneOf.render_eq,
  `LeanCodegen.EndToEnd.ToneOf.toneFunction_mem,
  `LeanCodegen.EndToEnd.ToneOf.toneOfFunction_mem,
  -- the compiler side of `let x := g args` for a module function `g`, its emitted and
  -- lowered statement and arguments, the recursive body step of the call, and its instance for
  -- the call of `tone` in `toneOf`
  `LeanCodegen.CompCert.V318.Concrete.Runtime.filterArguments_of_present,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.AllocationRemainingFVarReads.callArguments,
  `LeanCodegen.EndToEnd.ToneOf.toneLowered_parameterTypes,
  `LeanCodegen.EndToEnd.ToneOf.toneCall,
  -- a join declaration in the located recursion: the relations move to the
  -- continuation under the extended join environment, and `LocatedRecursive` of the
  -- continuation gives `LocatedRecursive` of the declaration
  `LeanCodegen.CompCert.V318.Concrete.Runtime.AllocationEntryRelation.joinPoint,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.joinPoint,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.joinPointRecursive,
  -- `joinLit`, whose impure LCNF keeps a join point reached by two jumps and whose join
  -- body calls the extern `lean_uint8_dec_eq`: the recorded data, the complete-program
  -- certificate, the lowered C function, the placement of the join label in it, the
  -- emitted origins of the lexical history at the join declaration and of the join
  -- parameter, and the structural setup of a jump to the join point at every lowering state
  `LeanCodegen.EndToEnd.JoinLit.programCertificate,
  `LeanCodegen.EndToEnd.JoinLit.checked_input,
  `LeanCodegen.EndToEnd.JoinLit.function_mem,
  `LeanCodegen.EndToEnd.JoinLit.lookup_identifier,
  `LeanCodegen.EndToEnd.JoinLit.definition_eq,
  `LeanCodegen.EndToEnd.JoinLit.lowered_eq,
  `LeanCodegen.EndToEnd.JoinLit.placement,
  `LeanCodegen.EndToEnd.JoinLit.joinCore,
  `LeanCodegen.EndToEnd.JoinLit.declareVariables_eq,
  `LeanCodegen.EndToEnd.JoinLit.b_local,
  `LeanCodegen.EndToEnd.JoinLit.x_local,
  `LeanCodegen.EndToEnd.JoinLit.y_local,
  `LeanCodegen.EndToEnd.JoinLit.captureHistory,
  `LeanCodegen.EndToEnd.JoinLit.captureOrigins,
  `LeanCodegen.EndToEnd.JoinLit.captureJoinOrigins,
  `LeanCodegen.EndToEnd.JoinLit.sectionMember,
  `LeanCodegen.EndToEnd.JoinLit.jumpSetup,
  -- the structural setup of a jump from a certified function section, for the
  -- selected join's lexical history at its declaration
  `LeanCodegen.EmitC.Simulation.LocalOriginHistoryBoundary.relocateBindingsAtDeclaredJoin,
  `LeanCodegen.EmitC.Simulation.LexicalJoinParameterLocals.relocateAtDeclaredJoin,
  `LeanCodegen.EmitC.Simulation.EmittedFunctionDeclaredJoinCorePlacement.currentFunctionParameterLocals,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.AllocationJumpStructuralSetup.ofSectionMember,
  -- the generated function of `toneOf` runs the internal call of `tone`'s generated
  -- function, for primitives whose calls refine
  `LeanCodegen.EndToEnd.ToneOf.recursive,
  `LeanCodegen.EndToEnd.ToneOf.bodyCertificate,
  `LeanCodegen.EndToEnd.ToneOf.execution,
  -- the source runs of `tone`'s body and the generated function of `toneOf` with
  -- `tone` running its own body, with its returned word
  -- the source runs of `tone`'s body, its call runs and body simulation, and the
  -- generated function of `toneOf` with `tone` running its own body, with its returned word
  `LeanCodegen.EndToEnd.ToneOf.toneBody_run,
  `LeanCodegen.EndToEnd.ToneOf.closedPrimitives_callsRefine,
  `LeanCodegen.EndToEnd.ToneOf.execution_closed,
  `LeanCodegen.EndToEnd.ToneOf.closedSourceExecution,
  `LeanCodegen.EndToEnd.ToneOf.returns,
  `LeanCodegen.EndToEnd.ToneOf.returns_dispatcher,
  -- the short path (EndToEnd/ToneOf/Entry.lean): the int (void) entry appended to the
  -- program of `tone` and `toneOf` and the run from every initial state to the final state with
  -- result 20, at every runtime interface (one application of
  -- `EndToEnd.entryProgram_runs`)
  `LeanCodegen.EndToEnd.ToneOf.entryIdentifier_fresh,
  `LeanCodegen.EndToEnd.ToneOf.assembled_namesNodup,
  `LeanCodegen.EndToEnd.ToneOf.entry_runs,
  -- the recorded module with `main : IO UInt32 := pure 7`, its checked complete
  -- program and its executable certificate with the generated process entry
  `LeanCodegen.EndToEnd.ExitSeven.evaluation_eq,
  `LeanCodegen.EndToEnd.ExitSeven.valid,
  `LeanCodegen.EndToEnd.ExitSeven.sections_eq,
  `LeanCodegen.EndToEnd.ExitSeven.render_eq,
  `LeanCodegen.EndToEnd.ExitSeven.checks,
  `LeanCodegen.EndToEnd.ExitSeven.programCertificate,
  `LeanCodegen.EndToEnd.ExitSeven.checked_input,
  `LeanCodegen.EndToEnd.ExitSeven.entryPoint_isSome,
  `LeanCodegen.EndToEnd.ExitSeven.entryPoint_hasExitCode,
  `LeanCodegen.EndToEnd.ExitSeven.entryPoint_eq,
  `LeanCodegen.EndToEnd.ExitSeven.mainIdentifier_eq,
  `LeanCodegen.EndToEnd.ExitSeven.executable,
  -- the recorded module with a partial application and a closure application,
  -- its translation unit, complete Clight, complete program and the lowered `pairWith`
  `LeanCodegen.EndToEnd.PairWith.translationUnit,
  `LeanCodegen.EndToEnd.PairWith.clight,
  `LeanCodegen.EndToEnd.PairWith.programCertificate,
  `LeanCodegen.EndToEnd.PairWith.checked_input,
  `LeanCodegen.EndToEnd.PairWith.partialApplicationHeader,
  `LeanCodegen.EndToEnd.PairWith.applicationHeader,
  -- the closure-helper declarations of the source-stage header and their call targets
  -- in the concrete Clight model
  `LeanCodegen.EmitC.Clight1.RuntimeHeader.partialApplicationCertificate_of_build,
  `LeanCodegen.EmitC.Clight1.RuntimeHeader.closureApplicationCertificate_of_build,
  `LeanCodegen.CompCert.V318.Concrete.Closure.allocationTarget_of_function_entry,
  `LeanCodegen.CompCert.V318.Concrete.Closure.setterTarget_of_function_entry,
  `LeanCodegen.CompCert.V318.Concrete.Closure.applicationTarget_of_function_entry,
  -- the frame of an internal call is the caller's reserved blocks: the
  -- local-allocation invariant and the captured local reads survive a memory that preserves the
  -- local blocks, and the block-world relation passes to `leave state bodyState`
  `LeanCodegen.CompCert.V318.Concrete.Memory.State.PreservesExistingBlocks.preservesReservedBlocks,
  `LeanCodegen.CompCert.V318.Concrete.Memory.State.PreservesReservedBlocks.validBlock,
  `LeanCodegen.CompCert.V318.Concrete.Memory.LocalAllocationInvariant.ofPreservesReservedBlocks,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.AllocationCapturedLocalRead.transportReserved,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ScopedCapturedReadBoundary.transportReserved,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.AllocationStateRelation.leave,
  `LeanCodegen.EndToEnd.ExitSeven.header_eq,
  `LeanCodegen.EndToEnd.ExitSeven.runtimeDeclarationSeparation,
  `LeanCodegen.EndToEnd.ExitSeven.checkedExecutable,
  `LeanCodegen.EndToEnd.ExitSeven.wrapperFresh,
  `LeanCodegen.EndToEnd.ExitSeven.adapter,
  `LeanCodegen.EndToEnd.ExitSeven.adaptedProgram,
  -- the partial-application helpers of `pairWith` resolved in its concrete program
  `LeanCodegen.EndToEnd.PairWith.allocationIdentifier_not_mem,
  `LeanCodegen.EndToEnd.PairWith.setterIdentifier_not_mem,
  `LeanCodegen.EndToEnd.ExitSeven.generatedMain,
  `LeanCodegen.EndToEnd.ExitSeven.loweringData,
  -- the runtime layer of `lean_alloc_closure` and `lean_closure_set` and its inclusion
  -- in the dispatcher
  `LeanCodegen.CompCert.V318.Concrete.Runtime.closureAllocationMemory_stores,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.exists_closureAllocationMemory,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.closureAllocationMemory_nextBlock,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.closureAllocationMemory_validBlock,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.closureAllocationMemory_preservesExistingBlocks,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.closureAllocationMemory_validAccess,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.closureAllocationMemory_argumentWritable,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.closureAllocationMemory_referenceCountRead,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.closureAllocationMemory_headerRead,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.extractBitfield_closureHeaderWord,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.closureAllocationMemory_functionRead,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.closureAllocationMemory_arityRead,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.closureAllocationMemory_fixedCountRead,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClosureRuntimeLayer.Call.transport,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClosureRuntimeLayer.includes_extend,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClosureRuntimeLayer.Includes.lift,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClosureRuntimeLayer.Includes.allocation,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.stringHeaderWord_eq,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.stringAllocationMemory_headerReads,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.stringAllocationMemory_terminatorRead,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.exists_stringAllocationMemory_of_literal,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.StringRuntimeLayer.string_external_of_stringAllocationMemory,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClosureRuntimeLayer.Includes.setter,
  `LeanCodegen.EndToEnd.closureRuntimeIncludes_dispatcher,
  -- the concrete partial application `closurePartialApply` and the `pap` rule
  `LeanCodegen.Runtime.closurePartialApply_iff,
  `LeanCodegen.Runtime.closurePartialApply_of_ready,
  `LeanCodegen.EvalLet.partialApply_iff,
  `LeanCodegen.Runtime.evalLet_pap_of_ready,
  -- the call continuation of a Clight continuation drops its sequence, loop and switch
  -- frames
  `LeanCodegen.CompCert.V318.ClightSemantics.Continuation.callContinuation_sequence,
  `LeanCodegen.CompCert.V318.ClightSemantics.Continuation.callContinuation_loopBody,
  `LeanCodegen.CompCert.V318.ClightSemantics.Continuation.callContinuation_loopIncrement,
  `LeanCodegen.CompCert.V318.ClightSemantics.Continuation.callContinuation_switch,
  `LeanCodegen.CompCert.V318.ClightSemantics.Continuation.callContinuation_callContinuation,
  -- and one proof of the data-line bodies, with or without the scalar readback
  `LeanCodegen.CompCert.V318.Concrete.Runtime.DataResultRelation,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.DataLocatedRecursive,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.DataLocatedRecursive.toScalarLocatedRecursive,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.DataLocatedRecursive.toLocatedRecursive,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.WritableLocatedRecursive.of_dataLocatedRecursive,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedRoot.scalarBody_of_dataLine,
  -- and the source execution and return of `firstExport`, through the release of a pair whose
  -- fields are kept
  `LeanCodegen.Runtime.KeptFields.eraseObject,
  `LeanCodegen.Runtime.KeptFields.exists_release,
  `LeanCodegen.Runtime.SynchronousRelease.exists_of_keptFields,
  `LeanCodegen.Runtime.PairCell.exists_increment,
  `LeanCodegen.Runtime.PairCell.exists_release,
  `LeanCodegen.EndToEnd.FirstExport.argumentImage_field_wellFormed,
  `LeanCodegen.EndToEnd.FirstExport.exists_sourceExecution,
  `LeanCodegen.EndToEnd.FirstExport.returns,
  -- and the integer and `size_t` setter calls of a data line run on their Clight1 bodies when the
  -- header defines them; `mkPair32` runs on that header
  `LeanCodegen.CompCert.V318.Concrete.Runtime.scalarSetFunctionType_lp64,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.usizeSetFunctionType_lp64,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ScalarAreaWritable.transport,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.scalarSetInternalRecursive,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.usizeSetInternalRecursive,
  `LeanCodegen.EmitC.Correspondence.ScalarFieldType.supported_expr_injective,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ScalarSetters,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ScalarSetters.ofBuild,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ScalarSetters.ofSetterBuild,
  `LeanCodegen.EmitC.GeneratedMain.DataSetterRuntimeHeaderClight.scalarBoxCertificate_of_build,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.DataLineHeader,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.DataLineHeader.ofBuild,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.DataLineHeader.ofSetterBuild,
  -- a generated prototype of `lean_uint8_dec_eq`, which `lean.h` defines `static inline`,
  -- lowers to no external; the lowered unit defines it by its table body, and the
  -- program of `joinLit` has that definition and no other of the name
  `LeanCodegen.EmitC.ToClight.headerFunctionNames,
  `LeanCodegen.EmitC.ToClight.definedFunctionNames,
  `LeanCodegen.EmitC.Program.ExecutableCertificate.definedFunctionNames,
  `LeanCodegen.EndToEnd.JoinLit.uint8DecEq_mem,
  `LeanCodegen.EndToEnd.JoinLit.uint8DecEq_count,
  -- the global information of a module that calls no function, with given constructor
  -- tags, is covered by every compiler context
  `LeanCodegen.EmitC.Readiness.ContextCoversGlobals.ofConstructorTags,
  -- Clight runs rebased onto a caller frame, functions that write only their
  -- locals, and the generic internal call of a generated function
  `LeanCodegen.CompCert.V318.ClightSemantics.Continuation.callContinuation_rebase,
  `LeanCodegen.CompCert.V318.ClightSemantics.findLabel_rebase,
  `LeanCodegen.CompCert.V318.ClightSemantics.Step.rebase,
  `LeanCodegen.CompCert.V318.ClightSemantics.Steps.rebase,
  `LeanCodegen.CompCert.V318.ClightSemantics.Steps.callReturn,
  `LeanCodegen.CompCert.V318.ClightSemantics.findLabel_writesOnlyLocals,
  `LeanCodegen.CompCert.V318.ClightSemantics.selectSwitch_writesOnlyLocals,
  `LeanCodegen.CompCert.V318.Concrete.LocalRun.steps,
  `LeanCodegen.CompCert.V318.Concrete.returnsPreservingBlocks_of_writesOnlyLocals,
  `LeanCodegen.Runtime.State.heap_next_of_bindParams,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ArgumentsCasted.length_eq,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.BlockAllocation.ArgumentsRelation.transport,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.capturedRead_of_bindParams,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ScopedCapturedReadBoundary.nonempty_of_bindParams,
  -- the closure block relation, the fixed-argument stores and the initialization of a
  -- closure through the closure layer
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClosureBlockRelation.ofAgreesAt,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClosureBlockRelation.transport,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.closureSetMemory_cons,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.closureSetMemory_nextBlock,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.closureSetMemory_validAccess,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.closureSetMemory_rangePermission,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.closureSetMemory_load_below,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.closureSetMemory_load_argument,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.closureSetMemory_preservesExistingBlocks,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.exists_closureSetMemory,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.EmbeddedValueRelation.canonical_of_isObject,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.closureAllocationMemory_freeable,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.closureBlockRelation_of_initialization,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.EmbeddedClosureHeapRelation.transport,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.EmbeddedClosureHeapRelation.allocate,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClosureRuntimeLayer.Includes.setterCalls,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClosureRuntimeLayer.Includes.initialization,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClosureRuntimeLayer.Includes.stateRelation_of_initialization,
  -- the call and the release of the exclusive saturating case of `lean_apply_1`
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClosureBlockRelation.exists_closureArgumentLoads,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClosureBlockRelation.exists_applyExclusiveCall,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClosureBlockRelation.exists_applyOneExclusiveRelease,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.decode_exclusiveApplyClosure,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ApplyOneExclusiveRelease.agreesAt_of_ne,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ApplyOneExclusiveRelease.nextBlock_eq,
  -- the closure of `pairWith` in the dispatcher runtime
  -- the static inline `lean_uint8_dec_eq` of `UInt8.decEq` runs in the concrete model
  `LeanCodegen.CompCert.V318.Concrete.Runtime.UInt8DecEq.exists_of_prim,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.UInt8DecEq.clightCallRun,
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
  `LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Caller.GeneratedMain.Body.Setting,
  `LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Caller.GeneratedMain.Body.headerBoundary_nonempty,
  `LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Caller.GeneratedMain.Body.Setting.ofHeaderBuild,
  `LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Caller.GeneratedMain.Body.InitializedRun,
  `LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Caller.GeneratedMain.Body.exists_execution_returns,
  `LeanCodegen.EmitC.EntryAdapter.Certificate.lp64_functionEntryResources,
  `LeanCodegen.EmitC.EntryAdapter.Certificate.lp64_generatedMainBodyExecution_exists,
  `LeanCodegen.EmitC.GeneratedMain.InlineRuntimeHeaderClight.build_initializersReady,
  `LeanCodegen.EmitC.Program.Certificate.initialMemoryReady_of_runtimeHeader,
  `LeanCodegen.EmitC.Program.Certificate.lp64_initialMemory_exists,
  `LeanCodegen.EmitC.EntryAdapter.Certificate.lp64_initialMemoryReady,
  `LeanCodegen.EmitC.EntryAdapter.Certificate.lp64_initialMemory_exists,
  `LeanCodegen.EndToEnd.ExitSeven.bodySetting,
  `LeanCodegen.EndToEnd.ExitSeven.initialMemory,
  `LeanCodegen.EndToEnd.ExitSeven.initialMemory_eq,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedMain.setupArgumentsExternal,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedMain.runtimeInitializationExternal,
  `LeanCodegen.EmitC.Program.AssembledFunctionDeclarationResolution.function_eq_external,
  `LeanCodegen.EmitC.InitializationSimulation.RuntimeInitializationLoweringData.targetInAdapter_calledFunction,
  `LeanCodegen.EmitC.GeneratedMainSimulation.GeneratedMainAllocationResources.setupArgumentsTargetInAdapter_calledFunction,
  `LeanCodegen.EmitC.GeneratedMainSimulation.GeneratedMainFunctionEntryResources.markEndInitializationTargetInAdapter_calledFunction,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedMain.Configuration.call_runtimeInitialization,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedMain.Configuration.Config.runtimeInitialization,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedMain.Configuration.Config.initializationPrefix,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedMain.Configuration.Config.lp64_initializerEntry,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedMain.Configuration.Config.lp64_flagResolution,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedMain.Configuration.Config.lp64_initializerBody,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedMain.Configuration.Config.lp64_initializerEntry_agreesAt,
  `LeanCodegen.EmitC.InitializationSimulation.InitializationFlagFalseReadResources.ofLoad,
  `LeanCodegen.EmitC.InitializationSimulation.InitializationFlagWriteResources.ofStore,
  `LeanCodegen.EndToEnd.ExitSeven.runtimeConfiguration,
  `LeanCodegen.EndToEnd.ExitSeven.runtimeInterface,
  `LeanCodegen.EndToEnd.ExitSeven.runtimeContract,
  `LeanCodegen.EndToEnd.ExitSeven.showError,
  `LeanCodegen.EndToEnd.ExitSeven.initializerOccurrence,
  `LeanCodegen.EndToEnd.ExitSeven.initializerData,
  `LeanCodegen.EndToEnd.ExitSeven.initializerShape,
  `LeanCodegen.EndToEnd.ExitSeven.initializer,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedCallee.functionNames,
  -- `tone` as a generated callee and the C local names of the module `ToneOf`
  -- `tone` as a generated callee, the typed entry state of its body, and the
  -- C local names of the module `ToneOf`
  `LeanCodegen.EndToEnd.ToneOf.toneCallee,
  -- a captured read transported to a later memory that agrees on its local blocks
  `LeanCodegen.CompCert.V318.Concrete.Runtime.AllocationCapturedLocalRead.transportOfAgreesAt,
  -- the recorded module `WrapOf` (`wrapOf x := wrap x`, `wrap` allocates `some x`)
  `LeanCodegen.EndToEnd.WrapOf.evaluation_eq,
  `LeanCodegen.EndToEnd.WrapOf.valid,
  `LeanCodegen.EndToEnd.WrapOf.sections_eq,
  `LeanCodegen.EndToEnd.WrapOf.checks,
  `LeanCodegen.EndToEnd.WrapOf.programCertificate,
  `LeanCodegen.EndToEnd.WrapOf.checked_input,
  `LeanCodegen.EndToEnd.WrapOf.definitions_length,
  `LeanCodegen.EndToEnd.WrapOf.lookup_wrap,
  `LeanCodegen.EndToEnd.WrapOf.wrap_mem,
  -- the LP64 header helpers and the empty global information
  `LeanCodegen.EndToEnd.lp64BoxHeader,
  `LeanCodegen.EndToEnd.lp64LiteralHeader,
  `LeanCodegen.EmitC.Readiness.ContextCoversGlobals.empty,
  -- the closing theorem for return and straight-line bodies, the theorems
  -- `certify_codegen` adds for the examples, and the C file of `identity`
  `LeanCodegen.EndToEnd.Closing.Input.of_check,
  `LeanCodegen.EndToEnd.Closing.Input.refines,
  `LeanCodegen.EndToEnd.Closing.Input.returns,
  `LeanCodegen.EndToEnd.Closing.Input.function_mem,
  `LeanCodegen.EndToEnd.Closing.bodyCertificate,
  `LeanCodegen.EndToEnd.Refines.returns,
  `LeanCodegen.EndToEnd.Fragment.contract_literalPrimitives,
  `LeanCodegen.EndToEnd.run_sound,
  `LeanCodegen.EndToEnd.Examples.identity.codegen.refines,
  `LeanCodegen.EndToEnd.Examples.identity.codegen.returns,
  `LeanCodegen.EndToEnd.Examples.answer.codegen.refines,
  `LeanCodegen.EndToEnd.Examples.answer.codegen.returns,
  `LeanCodegen.EndToEnd.Examples.second.codegen.refines,
  `LeanCodegen.EndToEnd.Examples.second.codegen.returns,
  `LeanCodegen.EndToEnd.Examples.mask.codegen.refines,
  `LeanCodegen.EndToEnd.Examples.mask.codegen.returns,
  `LeanCodegen.EndToEnd.Examples.identity.codegen.total,
  `LeanCodegen.EndToEnd.Examples.answer.codegen.total,
  `LeanCodegen.EndToEnd.Examples.second.codegen.total,
  `LeanCodegen.EndToEnd.Examples.mask.codegen.total,
  `LeanCodegen.EndToEnd.Examples.identity.codegen.returnsValue,
  `LeanCodegen.EndToEnd.Examples.answer.codegen.returnsValue,
  `LeanCodegen.EndToEnd.Examples.second.codegen.returnsValue,
  `LeanCodegen.EndToEnd.Examples.mask.codegen.returnsValue,
  `LeanCodegen.EndToEnd.Examples.identity.codegen.output_eq,
  `LeanCodegen.EndToEnd.Examples.identity.codegen.file_certificate,
  `LeanCodegen.EndToEnd.PairWith.closure_applyOneCall,
  `LeanCodegen.EndToEnd.PairWith.closure_stateRelation,
  -- the scalar-field relation of the constructors survives a closure allocation
  `LeanCodegen.CompCert.V318.Concrete.Runtime.EmbeddedConstructorScalarHeapRelation.allocateClosure,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedMain.importedInitializerExternal,
  `LeanCodegen.EmitC.GeneratedMain.InlineRuntimeHeaderClight.importedInitializerMember_of_build,
  `LeanCodegen.EmitC.InitializationSimulation.ne_initializerLocals_of_startsWith,
  `LeanCodegen.EmitC.InitializationSimulation.ImportedAssignmentLoweringData.targetInAdapter,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedMain.Configuration.exists_importedInitializerMemory,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedMain.Configuration.Config.importedAssignment,
  `LeanCodegen.EndToEnd.ExitSeven.importedInitializers,
  `LeanCodegen.EndToEnd.ExitSeven.config,
  `LeanCodegen.EndToEnd.ExitSeven.configHeader,
  `LeanCodegen.EndToEnd.ExitSeven.configPrelude_nodup,
  `LeanCodegen.EndToEnd.ExitSeven.configComposites,
  `LeanCodegen.EndToEnd.ExitSeven.configFacts,
  `LeanCodegen.EndToEnd.ExitSeven.importedInitializers_eq,
  `LeanCodegen.EndToEnd.ExitSeven.importedInitializers_startsWith,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedMain.resultIsErrorExternal,
  `LeanCodegen.EmitC.GeneratedMain.InlineRuntimeHeaderClight.externalSpecMember_of_build,
  `LeanCodegen.EmitC.GeneratedMain.InlineRuntimeHeaderClight.resultIsErrorMember_of_build,
  `LeanCodegen.EmitC.InitializationSimulation.ImportedGuardLoweringData.targetInAdapter,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedMain.Configuration.Config.importedGuard,
  -- callee bodies that keep the caller's reserved blocks, and the call run from them
  `LeanCodegen.CompCert.V318.Concrete.Memory.State.PreservesReservedBlocks.trans,
  `LeanCodegen.CompCert.V318.Concrete.Memory.State.PreservesReservedBlocks.assignLocation,
  `LeanCodegen.CompCert.V318.Concrete.Memory.State.PreservesReservedBlocks.freeList,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.boxLetFramedRecursive,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClightCallRun.of_framedLocatedRecursive,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.BlockAllocation.Extends.avoids,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LetCallOutcome.nonempty_of_callRun_of_avoids,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.framedScalarSwitchRecursive,
  `LeanCodegen.CompCert.V318.Concrete.Memory.State.PreservesReservedBlocks.refl,
  `LeanCodegen.CompCert.V318.Concrete.Memory.State.PreservesReservedBlocks.mono,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.referenceConstructorLetFramedRecursive,
  -- the body of `wrap` (box, then `Option.some`, then return) as a framed callee body
  `LeanCodegen.EndToEnd.WrapOf.wrapValue_eq,
  `LeanCodegen.EndToEnd.WrapOf.wrapRequireFunction_eq,
  `LeanCodegen.EndToEnd.WrapOf.wrapDefinition_eq,
  `LeanCodegen.EndToEnd.WrapOf.wrapLowered_eq,
  -- `wrap` as a generated callee and the C local names of the module `WrapOf`
  `LeanCodegen.EndToEnd.WrapOf.wrapDeclaration_mem,
  `LeanCodegen.EndToEnd.WrapOf.wrapCodeReady,
  `LeanCodegen.EndToEnd.WrapOf.wrapCallee,
  -- the source runs of `wrap`'s body
  `LeanCodegen.EndToEnd.WrapOf.wrapBody_run,
  -- the call knot for `wrap`
  `LeanCodegen.EndToEnd.WrapOf.wrapDeclaration_name,
  `LeanCodegen.EndToEnd.WrapOf.prims_withPartialApply_boxingRefinement,
  `LeanCodegen.EndToEnd.WrapOf.closedPrimitives_callsRefine,
  -- the root of `wrapOf`
  `LeanCodegen.EndToEnd.WrapOf.wrapOfStartState_locals,
  `LeanCodegen.EndToEnd.WrapOf.wrapOfEntryState_read,
  `LeanCodegen.EndToEnd.WrapOf.wrapOfRootEntryState_typed,
  `LeanCodegen.EndToEnd.WrapOf.wrapOfGlobalsCovered,
  `LeanCodegen.EndToEnd.WrapOf.wrapOfParameterLookup,
  `LeanCodegen.EndToEnd.WrapOf.wrapOfParameterTypeTranslation,
  `LeanCodegen.EndToEnd.WrapOf.wrapOfParameterOrigin,
  `LeanCodegen.EndToEnd.WrapOf.wrapOfParameterReads,
  `LeanCodegen.EndToEnd.WrapOf.wrapOfCodeReady,
  `LeanCodegen.EndToEnd.WrapOf.wrapOfLoweringIdentifiers,
  `LeanCodegen.EndToEnd.WrapOf.wrapOfRootInvariant,
  `LeanCodegen.EndToEnd.WrapOf.wrapOfRootEnvironment,
  `LeanCodegen.EndToEnd.WrapOf.wrapOfSelfCallsReady,
  `LeanCodegen.EndToEnd.WrapOf.wrapOfPartialApplicationsReady,
  `LeanCodegen.EndToEnd.WrapOf.wrapOfPartialApplicationLocalsReady,
  `LeanCodegen.EndToEnd.WrapOf.wrapOfLocatedRoot,
  -- the execution of `wrapOf`
  `LeanCodegen.EndToEnd.WrapOf.wrapOfRecursive,
  `LeanCodegen.EndToEnd.WrapOf.wrapOfBodyCertificate,
  `LeanCodegen.EndToEnd.WrapOf.wrapOfExecution,
  `LeanCodegen.EndToEnd.WrapOf.wrapOfExecution_closed,
  `LeanCodegen.EndToEnd.WrapOf.wrap_closedCall,
  `LeanCodegen.EndToEnd.WrapOf.wrapOfFinalState_heap,
  `LeanCodegen.EndToEnd.WrapOf.wrapOfClosedSourceRun,
  `LeanCodegen.EndToEnd.WrapOf.wrapOfReturns_some,
  `LeanCodegen.EndToEnd.WrapOf.wrapOfReturns_some_dispatcher,
  -- the generated function of `wrapOf`, the caller of `wrap`
  `LeanCodegen.EndToEnd.WrapOf.wrapOfValue_eq,
  `LeanCodegen.EndToEnd.WrapOf.wrapOfDeclaration_mem,
  `LeanCodegen.EndToEnd.WrapOf.wrapOfRequireFunction_eq,
  `LeanCodegen.EndToEnd.WrapOf.wrapOfDefinition_eq,
  `LeanCodegen.EndToEnd.WrapOf.wrapOfLowered_eq,
  `LeanCodegen.EndToEnd.WrapOf.wrapOfFunctionNames,
  `LeanCodegen.EndToEnd.WrapOf.wrapOfLowered_parameters,
  `LeanCodegen.EndToEnd.WrapOf.wrapOfLowered_variables,
  `LeanCodegen.EndToEnd.WrapOf.wrapOfEmitJoinPoints_eq,
  `LeanCodegen.EndToEnd.WrapOf.wrapLowered_parameterTypes,
  `LeanCodegen.EndToEnd.WrapOf.wrapCall,
  -- the closed module models answer `pap` with the closure allocation
  `LeanCodegen.evalLet_withPartialApply,
  `LeanCodegen.exec_withPartialApply,
  -- the emitted statements of a partial-application let and the lowering of its
  -- allocation statement
  `LeanCodegen.EmitC.Simulation.PapLetLowering.ofEmission,
  `LeanCodegen.EmitC.Simulation.PartialApplicationSourceFunction.lowerPointer,
  `LeanCodegen.EmitC.Simulation.PartialApplicationSourceFunction.functionGlobal,
  `LeanCodegen.EmitC.PartialApplicationHeaderClight.ofType_allocation,
  `LeanCodegen.EmitC.PartialApplicationHeaderClight.lowerAllocationFunction,
  -- the lexical spine from a root body to every lexical entry, the joins it declares,
  -- joinLit's jump environment and jump edge law under entries anchored at its body, the
  -- `jmp` step of the located recursion, and the lift of unanchored recursions to every root
  -- `jmp` step of the located recursion, the lift of unanchored recursions to every root, and
  -- the call refinement of `UInt8.decEq` by the header's `lean_uint8_dec_eq`
  `LeanCodegen.EmitC.Simulation.JoinHistory.Declares,
  `LeanCodegen.EmitC.Simulation.JoinHistory.declares_addParams,
  `LeanCodegen.EmitC.Simulation.JoinHistory.not_declares_empty_addParams,
  `LeanCodegen.EmitC.Simulation.LexicalRoot,
  `LeanCodegen.EmitC.Simulation.LexicalSpine,
  `LeanCodegen.EmitC.Simulation.LexicalSpine.declares,
  `LeanCodegen.EmitC.Simulation.LexicalSpine.joinBody,
  `LeanCodegen.EmitC.Simulation.CodeJoinFree,
  `LeanCodegen.EmitC.Simulation.CodeJoinFree.selected,
  `LeanCodegen.EmitC.Simulation.LexicalSpine.declares_eq_of_singleJoin,
  `LeanCodegen.EndToEnd.JoinLit.lexicalRoot,
  `LeanCodegen.EndToEnd.JoinLit.lexicalRoot_body,
  `LeanCodegen.EndToEnd.JoinLit.joinFree_continuation,
  `LeanCodegen.EndToEnd.JoinLit.joinFree_joinTarget_value,
  `LeanCodegen.EndToEnd.JoinLit.jumpEnvironment,
  `LeanCodegen.EndToEnd.JoinLit.functionNames,
  `LeanCodegen.EndToEnd.JoinLit.programEnvironment,
  `LeanCodegen.EndToEnd.JoinLit.jumpEdgeLaw,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.JumpStructuralEnvironment.jumpRecursive,
  `LeanCodegen.EndToEnd.JoinLit.jumpRecursive,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.AllocationLexicalEntry.unanchored,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.AllocationEntryInvariant.unanchored,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.AllocationEntryRelation.unanchored,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.unanchored,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedRecursive.anchor,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.UInt8DecEq.functions,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.UInt8DecEq.eq_of_functions_eq_some,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.UInt8DecEq.callsRefine,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.UInt8DecEq.callsRefine_prim,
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
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.exists_letCall,
  `LeanCodegen.EndToEnd.JoinLit.decEqCall,
  `LeanCodegen.EndToEnd.JoinLit.decEqLetRecursive,
  `LeanCodegen.EndToEnd.JoinLit.primitives,
  `LeanCodegen.EndToEnd.JoinLit.primitives_call,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedMain.Representation.Result.ofAgreesAt,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedMain.Representation.Result.ofImportedInitializer,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedMain.Configuration.Config.importedGuardAfterAssignment,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.DecRefRuntimeLayer.external,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.DecRefRuntimeLayer.Release,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.DecRefRuntimeLayer.exists_release_ofImportedInitializer,
  `LeanCodegen.EmitC.GeneratedMain.InlineRuntimeHeaderClight.decRefMember_of_build,
  `LeanCodegen.EmitC.InitializationSimulation.ImportedDecrementLoweringData.targetInAdapter,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedMain.Configuration.Config.decRef_externalCall,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedMain.Configuration.Config.importedDecrement,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedMain.Configuration.Config.importedGroup,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.DecRefRuntimeLayer.exists_importedInitializerStep,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedMain.Configuration.Config.importedInitialization_nonempty,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedMain.Configuration.Config.lp64_importedInitialization_nonempty,
  `LeanCodegen.EndToEnd.ExitSeven.initializerImportedFunctions_mem,
  `LeanCodegen.EndToEnd.ExitSeven.importedInitialization_nonempty,
  `LeanCodegen.CompCert.V318.Concrete.Global.allocateGlobal_load_bool_zero,
  `LeanCodegen.CompCert.V318.Concrete.Global.allocateGlobals_mem_allocateGlobal,
  `LeanCodegen.CompCert.V318.Concrete.Global.initialMemory_load_bool_zero,
  `LeanCodegen.CompCert.V318.Concrete.Global.ProgramMemoryBaseline.load_bool_zero,
  `LeanCodegen.CompCert.V318.Concrete.Global.allocateGlobal_validAccess_writable,
  `LeanCodegen.CompCert.V318.Concrete.Global.initialMemory_validAccess_writable,
  `LeanCodegen.CompCert.V318.Concrete.Global.ProgramMemoryBaseline.validAccess_writable,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedMain.Configuration.Config.lp64_flagResolution_of_programMemoryBaseline,
  `LeanCodegen.EndToEnd.ExitSeven.importedInitialization_of_programMemoryBaseline,
  `LeanCodegen.EmitC.GeneratedMainSimulation.GeneratedMainFunctionEntryResources.programMemoryBaseline,
  `LeanCodegen.EndToEnd.ExitSeven.setupAssignmentBaseline,
  `LeanCodegen.EmitC.InitializationTerminalExecution.lp64_finalReturnBoxCall_nonempty,
  `LeanCodegen.EmitC.Clight1.MkOkExecution.mkOkFunction_body,
  `LeanCodegen.EmitC.Clight1.MkOkExecution.BodyExecution.steps,
  `LeanCodegen.EmitC.InitializationTerminalExecution.allocationTargetInAdapter,
  `LeanCodegen.EmitC.InitializationTerminalExecution.setterTargetInAdapter,
  `LeanCodegen.EndToEnd.ExitSeven.runMainDecRefIncludes,
  `LeanCodegen.EndToEnd.ExitSeven.dataRuntimeIncludes,
  `LeanCodegen.EndToEnd.ExitSeven.constructorRuntimeIncludes,
  `LeanCodegen.EndToEnd.ExitSeven.globalEnvironmentLaws,
  `LeanCodegen.EndToEnd.ExitSeven.mkOkAllocationTarget,
  `LeanCodegen.EndToEnd.ExitSeven.mkOkSetterTarget,
  `LeanCodegen.EmitC.InitializationTerminalExecution.lp64_mkOkAllocation_steps,
  `LeanCodegen.EmitC.InitializationTerminalExecution.lp64_mkOkSetter_steps,
  `LeanCodegen.EmitC.InitializationTerminalExecution.exists_mkOkSetterAssignment,
  `LeanCodegen.EmitC.InitializationTerminalExecution.lp64_mkOkIntegerCasts,
  `LeanCodegen.EmitC.InitializationTerminalExecution.lp64_objectPointerCast_pointer,
  `LeanCodegen.EmitC.InitializationTerminalExecution.lp64_objectPointerCast_long,
  `LeanCodegen.EmitC.InitializationTerminalExecution.lp64_mkOkSave,
  `LeanCodegen.EmitC.InitializationTerminalExecution.lp64_objectLocalReadOfAssign,
  `LeanCodegen.EmitC.InitializationTerminalExecution.localReadOfOtherAssign,
  `LeanCodegen.EmitC.InitializationTerminalExecution.lp64_mkOkParameter_ne_result,
  `LeanCodegen.EmitC.InitializationTerminalExecution.lp64_mkOkEntry_locals,
  `LeanCodegen.EmitC.InitializationTerminalExecution.lp64_mkOkArgumentRead_nonempty,
  `LeanCodegen.EmitC.InitializationTerminalExecution.localReadOfAllocationAndOtherAssign,
  -- the lowering of the lean_closure_set statements of a partial-application let
  `LeanCodegen.EmitC.PartialApplicationHeaderClight.ofType_setter,
  `LeanCodegen.EmitC.PartialApplicationHeaderClight.lowerSetterFunction,
  `LeanCodegen.EmitC.Simulation.lowerClosureSetEntry,
  `LeanCodegen.EmitC.Simulation.lowerClosureSetEntries,
  -- the setter arguments of a pap let lowering without setup
  `LeanCodegen.EmitC.Simulation.ClosureSetArgumentsLowering.of_forall,
  -- the run of one lowered lean_closure_set statement in a generic Clight model
  `LeanCodegen.EmitC.Simulation.PapSetterExecution.steps,
  -- the run of one lean_closure_set statement in the concrete Clight model
  `LeanCodegen.CompCert.V318.Concrete.Closure.exists_papSetterExecution,
  -- the setter calls of a closure block after the assignment of the allocator result
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClosureRuntimeLayer.Includes.setterCalls_of_assign,
  -- the destination local of a partial-application let after its assignment
  `LeanCodegen.CompCert.V318.Concrete.Closure.evalLocal_of_assign,
  -- the destination local of a partial-application let across its setter stores
  `LeanCodegen.CompCert.V318.Concrete.Closure.closureSetMemory_agreesAt_of_ne,
  `LeanCodegen.CompCert.V318.Concrete.Closure.evalLocal_of_assign_of_closureSetMemory,
  -- the lean_object * variable arguments of the setter statements of a pap let
  `LeanCodegen.CompCert.V318.Concrete.Closure.cast_objectPointer_self,
  -- the run of the source sequence of the setter statements of a pap let
  `LeanCodegen.CompCert.V318.Concrete.Closure.exists_papSetterRuns,
  -- temporary arguments and the zipIdx positions of the setter statements of a pap let
  `LeanCodegen.EmitC.Simulation.zipIdx_zip_indices,
  `LeanCodegen.EmitC.Simulation.lowerClosureSetEntries_zipIdx,
  `LeanCodegen.CompCert.V318.Concrete.Closure.exists_papSetterRuns_zipIdx,
  -- the setter runs of a pap let from the memory after its allocation statement
  `LeanCodegen.CompCert.V318.Concrete.Closure.exists_papSetterRuns_of_assign,
  `LeanCodegen.CompCert.V318.Concrete.Closure.exists_papSetterRuns_of_papAllocationExecution,
  -- the run of the allocation statement of a partial-application let, generic and in
  -- the concrete Clight model
  `LeanCodegen.EmitC.Simulation.PapAllocationExecution.steps,
  `LeanCodegen.CompCert.V318.Concrete.Closure.evalFunctionPointer,
  `LeanCodegen.CompCert.V318.Concrete.Closure.exists_papAllocationExecution,
  -- the anchored root invariant at a function entry and the exact body from a located
  -- simulation at any root and join tail
  `LeanCodegen.CompCert.V318.Concrete.Runtime.AllocationRootRuntimeInvariant.ofFunctionEntryAt,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedRoot.body_of_locatedJoins,
  -- the module theorem: typed entry states from typed arguments, the parameter types of
  -- a call let, and the body simulations of a module from its declarations as module callees
  `LeanCodegen.CompCert.V318.Concrete.Runtime.SourceStateTyped.enter,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.SourceStateTyped.of_bindParams,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CallParameterTypes.parametersTyped,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.bodiesRefine_of_moduleCallees,
  -- `tone` and `wrap` as module callees and the parameter types of their call lets
  `LeanCodegen.EndToEnd.ToneOf.toneModuleCallee,
  `LeanCodegen.EndToEnd.ToneOf.toneCall_parameterTypes,
  `LeanCodegen.EndToEnd.WrapOf.wrapContext_localType,
  `LeanCodegen.EndToEnd.WrapOf.wrapModuleCallee,
  `LeanCodegen.EndToEnd.WrapOf.wrapCall_parameterTypes,
  -- the recorded module `CallChain` (`top x := mid x`, `mid x := leaf x`, `leaf`
  -- allocates `some x`): its certificate, `leaf` and `mid` as module callees, and `top`'s closed
  -- execution and return through both calls
  `LeanCodegen.EndToEnd.lp64ObjectSetHeader,
  `LeanCodegen.EndToEnd.CallChain.valid,
  `LeanCodegen.EndToEnd.CallChain.checks,
  `LeanCodegen.EndToEnd.CallChain.programCertificate,
  `LeanCodegen.EndToEnd.CallChain.checked_input,
  `LeanCodegen.EndToEnd.CallChain.definitions_length,
  `LeanCodegen.EndToEnd.CallChain.lookup_leaf,
  `LeanCodegen.EndToEnd.CallChain.leafValue_eq,
  `LeanCodegen.EndToEnd.CallChain.leafRequireFunction_eq,
  `LeanCodegen.EndToEnd.CallChain.leafDefinition_eq,
  `LeanCodegen.EndToEnd.CallChain.leafLowered_eq,
  `LeanCodegen.EndToEnd.CallChain.leafDeclaration_mem,
  `LeanCodegen.EndToEnd.CallChain.leafCodeReady,
  `LeanCodegen.EndToEnd.CallChain.leafCallee,
  `LeanCodegen.EndToEnd.CallChain.midValue_eq,
  `LeanCodegen.EndToEnd.CallChain.midRequireFunction_eq,
  `LeanCodegen.EndToEnd.CallChain.midDefinition_eq,
  `LeanCodegen.EndToEnd.CallChain.midLowered_eq,
  `LeanCodegen.EndToEnd.CallChain.midDeclaration_mem,
  `LeanCodegen.EndToEnd.CallChain.midCodeReady,
  `LeanCodegen.EndToEnd.CallChain.midCallee,
  -- erased call arguments: statement runs, the lowering of an argument list and of
  -- the `lean_box(0)` call, its execution, and the setup run of erased and variable arguments
  `LeanCodegen.CompCert.V318.Concrete.Runtime.StatementRuns,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.StatementRuns.skip,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.StatementRuns.sequence,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.lowerExprList_cons_run,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.lowerExpr_boxCall_zero,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.clight1BoxErasedCallRuns,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CallArgumentsSetup,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CallArgumentsSetup.setup_runs,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.AllocationRemainingFVarReads.callArgumentsSetup,
  -- the lowering of a call let after the setup of its arguments and its run after
  -- any setup statement that runs
  `LeanCodegen.CompCert.V318.Concrete.Runtime.makeSeqFrom_append,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.makeSeq_append_pair,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.lowerExpr_call_of_argumentSetup,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.lowerStatement_assign_call_of_argumentSetup,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CallLet.lowering_setup,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedFunctionStateRelation.moduleCallAssignment_after_of_avoids,
  -- call lets after the setup of their arguments: the advance of the entries of the
  -- `let` from the temporaries, world and memory after the setup, the destination local after the
  -- setup, the argument setups of a call with their box-target and variable-argument instances,
  -- and the extern call lowering after the setup
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LetCallOutcome.afterSetupLexicalEntry,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.AllocationEntryInvariant.afterSetupLetCall,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.AllocationEntryRelation.afterSetupLetCall,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.afterSetupLetCall,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CallArgumentsSetup.rebaseDestination,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CallArgumentsSetups,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.AllocationRemainingFVarReads.callArgumentsSetups,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.AllocationRemainingFVarReads.callArgumentsSetups_of_variables,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ExternCallLet.lowering_setup,
  -- the owned-object lean_dec_ref decrement of the generated-main result in the
  -- concrete model, its execution and caller frame, its shared and leaf instances, the
  -- generated-main runtime's inclusion of the lean_dec_ref rule, and ExitSeven's instance
  `LeanCodegen.CompCert.V318.Concrete.Memory.State.AgreesAt.dereferencePreservation,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.DecRefRuntimeLayer.tagRead_of_headerLoad,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.DecRefRuntimeLayer.Includes,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.DecRefRuntimeLayer.OwnedDecrement,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.DecRefRuntimeLayer.OwnedDecrement.owned_of_preservesExistingBlocks,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.DecRefRuntimeLayer.OwnedDecrement.exists_execution,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.DecRefRuntimeLayer.OwnedDecrement.ofShared,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.DecRefRuntimeLayer.OwnedDecrement.ofLeaf,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedMain.Configuration.Config.decRefIncludes,
  `LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Caller.GeneratedMain.SuccessfulTail.Finalized.finalMemory_eq,
  `LeanCodegen.EndToEnd.ExitSeven.resultDecrement,
  -- the execution of the source-stage lean_io_result_mk_ok and of the successful initializer
  -- terminal in the concrete model, and ExitSeven's header slice, callees and terminal
  `LeanCodegen.EmitC.InitializationTerminalExecution.lp64_mkOkTemporary_ne,
  `LeanCodegen.EmitC.InitializationTerminalExecution.lp64_mkOkEntry_nonempty,
  `LeanCodegen.EmitC.InitializationTerminalExecution.lp64_objectPointerCast_of_canonical,
  `LeanCodegen.EmitC.InitializationTerminalExecution.MkOkCalls,
  `LeanCodegen.EmitC.InitializationTerminalExecution.lp64_mkOkBodyExecution_nonempty,
  `LeanCodegen.EmitC.InitializationTerminalExecution.lp64_finalReturnExecution_nonempty,
  `LeanCodegen.EndToEnd.ExitSeven.initializationIds,
  `LeanCodegen.EndToEnd.ExitSeven.initializationIdentifiers_eq,
  `LeanCodegen.EndToEnd.ExitSeven.initializationBoundary,
  `LeanCodegen.EndToEnd.ExitSeven.mkOkCalls,
  `LeanCodegen.EndToEnd.ExitSeven.initializerTerminal_nonempty,
  -- the local-allocation invariant of a frame kept by a later memory that agrees off one block
  `LeanCodegen.CompCert.V318.Concrete.Memory.LocalAllocationInvariant.ofAgreesExcept,
  -- the argc/argv/res cells of generated main kept across a framed call, and the success branch
  -- before lean_run_main (result test, lean_dec_ref, lean_init_task_manager) in the concrete model
  `LeanCodegen.EmitC.GeneratedMainArgumentPreservation.CellPreservation,
  `LeanCodegen.EmitC.GeneratedMainArgumentPreservation.CellPreservation.ofMemoryPreservesDereferences,
  `LeanCodegen.EmitC.GeneratedMainArgumentPreservation.CellPreservation.ofLocalFrame,
  `LeanCodegen.EmitC.GeneratedMainArgumentPreservation.CellPreservation.ofPreservesExistingBlocks,
  `LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Caller.GeneratedMain.Condition.ofRepresentation,
  `LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Caller.GeneratedMain.Body.Setting.beforeRunMain_exists,
  -- the trace algebra of a Clight model with at most one trace, and ExitSeven's
  `LeanCodegen.CompCert.V318.BackendBridge.ClightTraceAlgebra.ofSubsingleton,
  `LeanCodegen.EndToEnd.ExitSeven.traceSubsingleton,
  `LeanCodegen.EndToEnd.ExitSeven.traceAlgebra,
  -- the result cell of lean_io_result_mk_ok after the initializer's return, and ExitSeven's
  -- success branch before lean_run_main on that cell
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ConstructorAllocationMemory.constructorHeaderRelation,
  `LeanCodegen.CompCert.V318.Concrete.Memory.LocalAllocationInvariant.ne_of_mem_blocksOfLocals,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedMain.Representation.Result.ok_of_constructorCell,
  `LeanCodegen.EndToEnd.ExitSeven.beforeRunMain_exists,
  -- the initializer's imported calls prepended to its local declaration actions, which run
  -- under the run's function-entry relation
  `LeanCodegen.EmitC.SemanticBridge.StatementPrefixExecution.prependGenerated,
  -- the local declaration actions of ExitSeven's module initializer
  `LeanCodegen.EndToEnd.ExitSeven.initializerLocalStatements_eq,
  -- the representation of the result of `main : IO α` on the concrete source model, read by the
  -- exit status of Lean 4.35's generated `main`
  `LeanCodegen.Source.Model.mainAbi,
  -- the closed source run of ExitSeven's `main` with exit status 7, and the Clight termination
  -- with result 7 from that program's `MainReturns`
  `LeanCodegen.EndToEnd.ExitSeven.withCall_read_write,
  `LeanCodegen.EndToEnd.ExitSeven.boxedConstant_closedCall,
  `LeanCodegen.EndToEnd.ExitSeven.main_exitStatus,
  `LeanCodegen.EndToEnd.ExitSeven.clightBehaves,
  `LeanCodegen.EndToEnd.ExitSeven.main_terminates_seven,
  -- the scalar rule of `lean_mark_persistent`, and the runtime calls of ExitSeven's boxed
  -- constant in its module initializer
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedMain.markPersistentExternal,
  `LeanCodegen.EndToEnd.ExitSeven.boxUInt32_external,
  `LeanCodegen.EndToEnd.ExitSeven.markPersistent_external,
  `LeanCodegen.EndToEnd.ExitSeven.boxedConstantIdentifier,
  `LeanCodegen.EndToEnd.ExitSeven.boxedConstantIdentifier_eq,
  `LeanCodegen.EndToEnd.ExitSeven.boxedConstantVariable,
  `LeanCodegen.EndToEnd.ExitSeven.boxedConstant_mem,
  `LeanCodegen.EndToEnd.ExitSeven.boxedConstantResolution,
  -- assembly rejects a call of a function whose prototype the lowering drops when no
  -- definition of the program names it
  `LeanCodegen.EmitC.Program.exists_mem_of_unresolvedHeaderCallees_eq_nil,
  `LeanCodegen.EmitC.Program.assemble_exists_callee_mem,
  -- the casesLine fragment: the kernel check of `CasesLineReady`, the readiness facts
  -- of cases bodies that the closing theorem uses, the lexical check, the theorems
  -- of cases bodies that the closing theorem uses, the lexical check, the entry state that
  -- `bindParams` builds, and the theorems
  -- `certify_codegen` adds for the cases examples of `EndToEnd.Examples.Cases`, and
  -- `choose_clight` over the fixed runtime `EndToEnd.dispatcher`
  -- `certify_codegen` adds for the cases examples of `EndToEnd.Examples.Cases`
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CasesLineReady.of_check,
  `LeanCodegen.EndToEnd.Fragment.casesLine_of_accepts,
  `LeanCodegen.EndToEnd.CasesLineReady.selfCallsReady,
  `LeanCodegen.EndToEnd.CasesLineReady.partialApplicationsReady,
  `LeanCodegen.EndToEnd.CasesLineReady.localPartialApplicationsReady,
  `LeanCodegen.EndToEnd.casesReady_of_casesCheck,
  `LeanCodegen.EndToEnd.codeReady_of_lexicalCheck,
  `LeanCodegen.EndToEnd.codeReady_of_lexicalCheck_parameters,
  `LeanCodegen.EndToEnd.Examples.choose.codegen.refines,
  `LeanCodegen.EndToEnd.Examples.colorCode.codegen.refines,
  `LeanCodegen.EndToEnd.Examples.pick.codegen.refines,
  `LeanCodegen.EndToEnd.Examples.classify.codegen.refines,
  `LeanCodegen.EndToEnd.Examples.mixed.codegen.refines,
  `LeanCodegen.EndToEnd.Examples.choose.codegen.returns,
  `LeanCodegen.EndToEnd.Examples.colorCode.codegen.returns,
  `LeanCodegen.EndToEnd.Examples.pick.codegen.returns,
  `LeanCodegen.EndToEnd.Examples.classify.codegen.returns,
  `LeanCodegen.EndToEnd.Examples.mixed.codegen.returns,
  `LeanCodegen.EndToEnd.Examples.choose.codegen.total,
  `LeanCodegen.EndToEnd.Examples.colorCode.codegen.total,
  `LeanCodegen.EndToEnd.Examples.pick.codegen.total,
  `LeanCodegen.EndToEnd.Examples.classify.codegen.total,
  `LeanCodegen.EndToEnd.Examples.mixed.codegen.total,
  `LeanCodegen.EndToEnd.Examples.choose.codegen.returnsValue,
  `LeanCodegen.EndToEnd.Examples.colorCode.codegen.returnsValue,
  `LeanCodegen.EndToEnd.Examples.pick.codegen.returnsValue,
  `LeanCodegen.EndToEnd.Examples.classify.codegen.returnsValue,
  `LeanCodegen.EndToEnd.Examples.mixed.codegen.returnsValue,
  -- the let step of a partial application with variable arguments (setter target,
  -- argument reads, memory run, state relation after the setters)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.EmbeddedClosureHeapRelation.ofAgreesAt,
  `LeanCodegen.CompCert.V318.Concrete.Memory.State.AgreesAt.store,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.closureSetMemory_agreesAt,
  `LeanCodegen.EmitC.Simulation.LetLocal.lowerPapSetterTarget,
  `LeanCodegen.EmitC.Simulation.PapLetLowering.setterLowering,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.getElem?_of_mem_zipIdx_zip_zip,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.EmbeddedValueRelation.pointer_or_long_of_isObject,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedFunctionStateRelation.ofAgreesAtOutside,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.PapLetMemoryRun,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.stateRelation_of_papLetMemoryRun,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.PapLetMemoryRun.ofPapAllocationExecution,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.AllocationCapturedLocalRead.objectPointerVariable,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.AllocationRemainingFVarReads.papSetterArguments,
  -- the worklist condition of the cold release, and the loop with its worklist links
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.fieldFresh_pointer,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.LinkAgree.load,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.LinkAgree.store,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.LinkAgree.free,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.LinkAgree.link,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.LinkAgree.storeCount,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.HeaderFreed.of_free,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.HeaderFreed.not_countAt,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.LinkedFieldDrop.simulate,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.LinkedFieldDrops.simulate,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.LinkedConstructorRelease.simulate,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.LinkedCascade.simulate,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.LinkedColdRelease.coldRelease,
  -- the generated function of joinLit runs its join point and the call of
  -- lean_uint8_dec_eq: the anchored root at its entry, the located recursive simulations of the
  -- join body and of the whole body, the exact body certificate, the closed theorem, the source run
  -- of the body and the returned byte, with their dispatcher forms
  `LeanCodegen.EndToEnd.JoinLit.codeReady,
  `LeanCodegen.EndToEnd.JoinLit.parameterReads,
  `LeanCodegen.EndToEnd.JoinLit.rootInvariant,
  `LeanCodegen.EndToEnd.JoinLit.rootEnvironment,
  `LeanCodegen.EndToEnd.JoinLit.locatedRoot,
  `LeanCodegen.EndToEnd.JoinLit.literalLetRecursive,
  `LeanCodegen.EndToEnd.JoinLit.joinBodyRecursive,
  `LeanCodegen.EndToEnd.JoinLit.jumpJoinRecursive,
  `LeanCodegen.EndToEnd.JoinLit.recursive,
  `LeanCodegen.EndToEnd.JoinLit.bodyCertificate,
  `LeanCodegen.EndToEnd.JoinLit.execution,
  `LeanCodegen.EndToEnd.JoinLit.joinBody_exec,
  `LeanCodegen.EndToEnd.JoinLit.sourceExecution,
  `LeanCodegen.EndToEnd.JoinLit.returns,
  -- the self tail call flipLoop recorded from Lean's compiler, and its checked complete
  -- program
  `LeanCodegen.EndToEnd.FlipLoop.evaluation_eq,
  `LeanCodegen.EndToEnd.FlipLoop.valid,
  `LeanCodegen.EndToEnd.FlipLoop.sections_eq,
  `LeanCodegen.EndToEnd.FlipLoop.checks,
  `LeanCodegen.EndToEnd.FlipLoop.programCertificate,
  `LeanCodegen.EndToEnd.FlipLoop.checked_input,
  `LeanCodegen.EndToEnd.FlipLoop.definitions_length,
  `LeanCodegen.EndToEnd.FlipLoop.function_name,
  `LeanCodegen.EndToEnd.FlipLoop.lookup_identifier,
  `LeanCodegen.EndToEnd.FlipLoop.function_mem,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.getElem?_of_mem_zipIdx_zip,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.PapLetSetting,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.PapLetCallee,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.PapLetRun,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.exists_papLetRun,
  `LeanCodegen.EndToEnd.PairWith.pairWithContext,
  `LeanCodegen.EndToEnd.PairWith.pairInfo,
  `LeanCodegen.EndToEnd.PairWith.requireFunction_pair,
  `LeanCodegen.EndToEnd.PairWith.pairResultType,
  `LeanCodegen.EndToEnd.PairWith.pairArgumentTypes,
  `LeanCodegen.EndToEnd.PairWith.pairIdentifier,
  `LeanCodegen.EndToEnd.PairWith.pairFunctionType,
  `LeanCodegen.EndToEnd.PairWith.pairSource,
  `LeanCodegen.EndToEnd.PairWith.pairCode,
  `LeanCodegen.EndToEnd.PairWith.pairCallee,
  `LeanCodegen.EndToEnd.PairWith.papLetSetting,
  `LeanCodegen.EndToEnd.PairWith.pairWith_papLetRun,
  -- the located step of a self tail call, through the jump arguments to the parameters of
  -- the current function
  `LeanCodegen.CompCert.V318.Concrete.Runtime.AllocationJumpDestination.ofFunctionParameter,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.evalArgs_filter_map_snd,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.every_filter_map_snd,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.selfTailNonvoidPairs_evalArgs,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.selfTailAssignedPairs_fst_mem,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.mapM_emitArg_cons,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.filterMapM_emitTailAssignment_eq,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.every_of_forall_mem,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.selfTailAssignedPairs_snd_mem,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.bindParams_exists_of_length_eq,
  -- the placement of flipLoop's body, its self tail call site, and its located body
  -- through the self tail step
  `LeanCodegen.EndToEnd.FlipLoop.value_eq,
  `LeanCodegen.EndToEnd.FlipLoop.requireFunction_eq,
  `LeanCodegen.EndToEnd.FlipLoop.definition_eq,
  `LeanCodegen.EndToEnd.FlipLoop.declaration_mem,
  `LeanCodegen.EndToEnd.FlipLoop.lowered_eq,
  `LeanCodegen.EndToEnd.FlipLoop.placement,
  `LeanCodegen.EndToEnd.FlipLoop.functionNames,
  `LeanCodegen.EndToEnd.FlipLoop.programEnvironment,
  `LeanCodegen.EndToEnd.FlipLoop.selfTailAssignedPairs_eq,
  `LeanCodegen.EndToEnd.FlipLoop.site,
  `LeanCodegen.EndToEnd.FlipLoop.compatibility,
  `LeanCodegen.EndToEnd.FlipLoop.b_localType,
  `LeanCodegen.EndToEnd.FlipLoop.bodyRecursive,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ScopedCapturedReadBoundary.transportOfAgreesAt,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ScopedCapturedReadBoundary.afterPapLetMemoryRun,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.PapLetRun.capturedRead,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.PapLetRun.afterCapturedReads,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.PapLetRun.afterLexicalEntry,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.PapLetRun.prefixLowering,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.AllocationEntryInvariant.afterPapLet,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.AllocationEntryRelation.afterPapLet,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.afterPapLet,
  `LeanCodegen.EmitC.Simulation.PapSetterRuns.steps_append,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.PapLetRun.targetSteps,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.PapLetRun.nonempty_resources,
  `LeanCodegen.EndToEnd.PairWith.pairWith_papLetLocated,
  -- the restart of a self tail call at _start, and the closed execution of flipLoop
  -- through its self tail call (startRuns by Source.closedCall_induction)
  `LeanCodegen.EmitC.Simulation.BodyCertificate.bodyExecution,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ResultRelation.exists_returning,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedFunctionStateRelation.ofSameHeap,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.AllocationCapturedLocalRead.relocateLoweringState,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.AllocationCapturedLocalRead.sourceBinding_eq,
  `LeanCodegen.EndToEnd.FlipLoop.execution_closed,
  `LeanCodegen.EndToEnd.LoopParameters.falseExecution,
  `LeanCodegen.EndToEnd.FlipLoop.sourceExecution,
  `LeanCodegen.EndToEnd.FlipLoop.returns,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClosureLocatedRecursive,
  `LeanCodegen.Runtime.PartialApplication.of_closurePartialApply,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.papLetRecursive,
  `LeanCodegen.EndToEnd.PairWith.pairWithGlobals,
  `LeanCodegen.EndToEnd.PairWith.pairWithGlobals_pair,
  `LeanCodegen.EndToEnd.PairWith.pairWith_papLetRecursive,
  -- the closed self tail recursion of any single declaration whose self calls jump to
  -- _start (SelfTailFunction), and flipLoop as its instance
  `LeanCodegen.CompCert.V318.Concrete.Runtime.SelfTailFunction,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.SelfTailFunction.StartRuns,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.SelfTailFunction.RecursiveUnder,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.SelfTailFunction.startRuns,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.SelfTailFunction.closedRecursive,
  `LeanCodegen.EndToEnd.FlipLoop.selfTailFunction,
  -- the frame after the assignments of a self tail call agrees on every non-void parameter
  -- with the callee frame of the call (selfTailAssignedPairs_bindParams_read)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.bindParams_read_of_forall_ne,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.bindParams_read_of_mem_zip,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.mem_of_mem_filter_zip_fst,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.bindParams_filter_read,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.selfTailAssignedPairs_bindParams_read,
  -- binding parameters keeps the variables outside them, the heap and the allocation
  -- frontier
  `LeanCodegen.CompCert.V318.Concrete.Runtime.bindParams_read_of_read_eq_some,
  -- the bundled records of the setter statements of a partial-application let
  `LeanCodegen.CompCert.V318.Concrete.Closure.PapSetterSetting,
  `LeanCodegen.CompCert.V318.Concrete.Closure.ClosureHeaderRead,
  `LeanCodegen.CompCert.V318.Concrete.Closure.ClosureHeaderRead.of_load_eq,
  `LeanCodegen.CompCert.V318.Concrete.Closure.ClosureHeaderRead.of_closureAllocationMemory,
  `LeanCodegen.CompCert.V318.Concrete.Closure.PapAllocationFresh,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.PapLetSetting.setterSetting,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.PapLetState,
  -- the calls of a module whose arguments have the callee's parameter types, the
  -- boundary that derives that typing from a call let, and its Boolean check
  `LeanCodegen.CompCert.V318.Concrete.Runtime.typedCalls,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CallParameterTypes.typedCall,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CallParameterTypes.check,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CallParameterTypes.of_check,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CallParameterTypes.checkModule,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CallParameterTypes.of_checkModule,
  -- the certified bodies of a module callee, their framed simulation by induction on the
  -- certificate, the module callee they give, the framed call steps of module and extern calls,
  -- and the certificates of the bodies of leaf, mid, tone and wrap
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CalleeBodyReady,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CalleeBodyReady.emitJoinPoints_eq,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CalleeBodyReady.framedLocatedRecursive,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ModuleCallee.ofReady,
  `LeanCodegen.EndToEnd.CallChain.leafReady,
  `LeanCodegen.EndToEnd.CallChain.midReady,
  `LeanCodegen.EndToEnd.ToneOf.toneReady,
  `LeanCodegen.EndToEnd.WrapOf.wrapReady,
  -- duplicate-free identifier lists decided on natural numbers, the DropExport prelude and
  -- the FirstExport string order; the unprototyped calling convention of declarations without a
  -- prototype and of the call of the runtime initializer
  -- the FirstExport string order
  `LeanCodegen.CompCert.V318.Clight.Positive.nodup_of_map_toNat,
  `LeanCodegen.EndToEnd.DropExport.prelude_nodup,
  `LeanCodegen.EndToEnd.FirstExport.strings,
  `LeanCodegen.EmitC.Surface.FunctionDeclaration.prototyped,
  `LeanCodegen.EmitC.ToClight.unprototypedCallingConvention,
  `LeanCodegen.EmitC.ToClight.declarationCallingConvention,
  `LeanCodegen.EmitC.InitializationClight.unprototypedCall,
  `LeanCodegen.EmitC.GeneratedMain.UnprototypedVoidCallLowering.ofLowering,
  -- the site record of a closure-located recursive simulation
  `LeanCodegen.CompCert.V318.Concrete.Runtime.BodySite,
  -- the exclusive closure application and its runtime layer
  `LeanCodegen.Runtime.exclusiveApplyClosure,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClosureApplicationRuntimeLayer.applyOneArity,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClosureApplicationRuntimeLayer.applyExternal,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClosureApplicationRuntimeLayer.applyOneExternal,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClosureApplicationRuntimeLayer.ApplyPayload,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClosureApplicationRuntimeLayer.arity_cases,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClosureApplicationRuntimeLayer.calleeFunctionType,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClosureApplicationRuntimeLayer.Call,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClosureApplicationRuntimeLayer.extend,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClosureApplicationRuntimeLayer.call_external,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClosureApplicationRuntimeLayer.Call.payload,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClosureApplicationRuntimeLayer.exclusive_external,
  `LeanCodegen.EmitC.Simulation.closureApplicationClightStatement,
  `LeanCodegen.EmitC.Simulation.ClosureApplicationLetExecution,
  `LeanCodegen.EmitC.Simulation.ClosureApplicationLetExecution.steps,
  -- the function of an emitted declaration without the string table, and applyTo's
  `LeanCodegen.EmitC.Program.Certificate.function_mem,
  `LeanCodegen.EndToEnd.PairWith.applyToDefinition,
  `LeanCodegen.EndToEnd.PairWith.applyToDefinition_eq,
  `LeanCodegen.EndToEnd.PairWith.applyToLowered,
  `LeanCodegen.EndToEnd.PairWith.applyToLowering_function,
  `LeanCodegen.EndToEnd.PairWith.applyToIdentifier,
  `LeanCodegen.EndToEnd.PairWith.applyToFunction_mem,
  -- lean_apply_1 on the closure of pairWith
  `LeanCodegen.EndToEnd.PairWith.applyDispatcher,
  `LeanCodegen.EndToEnd.PairWith.closureRuntimeIncludes_applyDispatcher,
  `LeanCodegen.EndToEnd.PairWith.pairDefinition,
  `LeanCodegen.EndToEnd.PairWith.pairDefinition_eq,
  `LeanCodegen.EndToEnd.PairWith.pairLowered,
  `LeanCodegen.EndToEnd.PairWith.pairLowering_function,
  `LeanCodegen.EndToEnd.PairWith.pairFunction_mem,
  `LeanCodegen.EndToEnd.PairWith.pairLowered_functionType,
  `LeanCodegen.EndToEnd.PairWith.pair_symbol,
  `LeanCodegen.EndToEnd.PairWith.pair_findFunction,
  `LeanCodegen.EndToEnd.PairWith.pairCode_pair,
  `LeanCodegen.EndToEnd.PairWith.closure_applyOne,
  -- the closed run of applyTo
  `LeanCodegen.CompCert.V318.Concrete.Memory.LocalAllocationInvariant.ofAgreesAt_of_le,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.closureArgumentLoads_congr,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ApplyExclusiveCall.of_agreesAt,
  `LeanCodegen.EndToEnd.PairWith.applyToClosureParameter,
  `LeanCodegen.EndToEnd.PairWith.applyToArgumentParameter,
  `LeanCodegen.EndToEnd.PairWith.applyToResultLocal,
  `LeanCodegen.EndToEnd.PairWith.applyToTemporary,
  `LeanCodegen.EndToEnd.PairWith.applyToLabel,
  `LeanCodegen.EndToEnd.PairWith.applyOneIdentifier,
  `LeanCodegen.EndToEnd.PairWith.applyToFunction,
  `LeanCodegen.EndToEnd.PairWith.applyToLowered_function,
  `LeanCodegen.EndToEnd.PairWith.applyToFunction_namesNodup,
  `LeanCodegen.EndToEnd.PairWith.applyOneIdentifier_not_mem,
  `LeanCodegen.EndToEnd.PairWith.applyOneIdentifier_eq,
  `LeanCodegen.EndToEnd.PairWith.applyTo_steps,
  `LeanCodegen.EndToEnd.PairWith.closure_applyTo,
  -- the generic restart and entry of a self tail recursive declaration
  -- (SelfTailFunction.recursiveUnder, SelfTailFunction.execution_closed), the parameter origins and
  -- scalar arguments of a generated function from the parameter check
  -- (SelfTailFunction.execution_closed_scalars), and flipLoop through them
  -- (SelfTailFunction.recursiveUnder, SelfTailFunction.execution_closed), and flipLoop through them
  `LeanCodegen.Scope.addParams_used,
  `LeanCodegen.Scope.addParams_variables,
  `LeanCodegen.Scope.of_addParams_variables,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.exists_mem_zip_of_length_eq,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.SelfTailRestart,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.AllocationCapturedLocalRead.relocateToOrigin,
  `LeanCodegen.EmitC.Simulation.ParameterVariableData.nonempty_of_mem,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.SelfTailFunction.rootAt,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.SelfTailFunction.currentParameters_eq,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.SelfTailFunction.currentFunction_eq,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.SelfTailFunction.bound_read_of_entry_read,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.SelfTailFunction.addParams_variables_of_mem,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.SelfTailFunction.restart,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.SelfTailFunction.recursiveUnder,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.AllocationStateRelation.ofEmptyHeap,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.SelfTailFunction.execution_closed,
  `LeanCodegen.EndToEnd.clightParameters_eq_of_ready,
  `LeanCodegen.EndToEnd.parameterOrigins,
  `LeanCodegen.EndToEnd.clightParameters_parameterOrigins,
  `LeanCodegen.EndToEnd.localType_of_parametersReady,
  `LeanCodegen.EndToEnd.argumentsCasted_of_ready,
  `LeanCodegen.EndToEnd.argumentsCasted_of_parametersReady,
  `LeanCodegen.EndToEnd.parametersTyped_of_scalars,
  `LeanCodegen.EndToEnd.argumentsRelation_scalars,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.SelfTailFunction.execution_closed_scalars,
  `LeanCodegen.EndToEnd.FlipLoop.parametersChecked,
  `LeanCodegen.EndToEnd.FlipLoop.identifiersChecked,
  `LeanCodegen.EndToEnd.FlipLoop.callee,
  -- the object-tag fragment (EndToEnd.Closing.Object): bodies on one Option UInt32 object parameter that branch on its tag with straight-line arms; the kernel check ObjectTagReady.check and Closing.Input.objectCheck, the closing theorems objectRefines and objectReturns, and isSome' certified by certify_codegen
  `LeanCodegen.EndToEnd.objectEntryState_read,
  `LeanCodegen.EndToEnd.generatedValueType_objectSource,
  `LeanCodegen.EndToEnd.objectEntryState_discriminant,
  `LeanCodegen.EndToEnd.objectArgument_casted,
  `LeanCodegen.EndToEnd.ObjectRefines.returns,
  `LeanCodegen.EndToEnd.mem_pair,
  `LeanCodegen.EndToEnd.ObjectTagReady.of_check,
  `LeanCodegen.EndToEnd.ObjectTagReady.armsReady,
  `LeanCodegen.EndToEnd.ObjectTagReady.selfCallsReady,
  `LeanCodegen.EndToEnd.ObjectTagReady.partialApplicationsReady,
  `LeanCodegen.EndToEnd.ObjectTagReady.localPartialApplicationsReady,
  `LeanCodegen.EndToEnd.ObjectTagReady.codeReady,
  `LeanCodegen.EndToEnd.eq_of_isObjectCType,
  `LeanCodegen.EndToEnd.ofType_leanObjectPointer,
  `LeanCodegen.EndToEnd.of_objectParameterReady,
  `LeanCodegen.EndToEnd.of_objectParametersReady,
  `LeanCodegen.EndToEnd.objectReads,
  `LeanCodegen.EndToEnd.CheckedProgram.eq_of_input,
  `LeanCodegen.EndToEnd.inlineHeader_eq,
  `LeanCodegen.EndToEnd.objectBodyCertificate,
  `LeanCodegen.EndToEnd.Closing.Input.of_objectEntryCheck,
  `LeanCodegen.EndToEnd.Closing.Input.of_objectCheck,
  `LeanCodegen.EndToEnd.Closing.Input.objectRefines,
  `LeanCodegen.EndToEnd.Closing.Input.objectReturns,
  `LeanCodegen.EndToEnd.Closing.Input.objectReturns_uint32,
  `LeanCodegen.EndToEnd.Config.lp64WithFacts,
  `LeanCodegen.EndToEnd.Closing.headerCertificates,
  `LeanCodegen.EndToEnd.IsSome.value_eq,
  `LeanCodegen.EndToEnd.IsSome.code_eq,
  `LeanCodegen.EndToEnd.IsSome.parameter_eq,
  `LeanCodegen.EndToEnd.IsSome.isSome'.codegen.refines,
  `LeanCodegen.EndToEnd.IsSome.isSome'.codegen.returns,
  -- the object-field fragment (EndToEnd.Closing.Object): object-tag arms with field projections and UInt32 unboxes before straight-line code (ObjectArmReady), simulated by the recursive arm theorems under ObjectFieldContract; getOr0 certified by certify_codegen, with its returns
  `LeanCodegen.EndToEnd.ObjectArmReady.of_check,
  `LeanCodegen.EndToEnd.ObjectArmReady.toProjectedLineReady,
  `LeanCodegen.EndToEnd.ObjectArmReady.emitJoinPoints_eq,
  `LeanCodegen.EndToEnd.ObjectArmReady.selfCallsReady,
  `LeanCodegen.EndToEnd.ObjectArmReady.partialApplicationsReady,
  `LeanCodegen.EndToEnd.ObjectArmReady.localPartialApplicationsReady,
  `LeanCodegen.EndToEnd.ObjectArmReady.codeReady_of_lexicalCheck,
  `LeanCodegen.EndToEnd.ObjectArmReady.armRecursive,
  `LeanCodegen.EndToEnd.ObjectFragment.arm_of_armCheck,
  `LeanCodegen.EndToEnd.ObjectFragment.objectArmReady,
  `LeanCodegen.EndToEnd.ObjectFragment.contract_literalPrimitives,
  `LeanCodegen.EndToEnd.GetOr0.value_eq,
  `LeanCodegen.EndToEnd.GetOr0.code_eq,
  `LeanCodegen.EndToEnd.GetOr0.parameter_eq,
  `LeanCodegen.EndToEnd.GetOr0.getOr0.codegen.refines,
  `LeanCodegen.EndToEnd.GetOr0.getOr0.codegen.returns,
  -- the framed steps of erased and small-natural lets and of the optimized if on a byte
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.framedErasedLetRecursive,
  -- the framed steps of object projections and UInt32 unboxes, and the module of field
  -- and fieldOf closed by the module theorem
  `LeanCodegen.EndToEnd.FieldOf.fieldReady,
  `LeanCodegen.EndToEnd.FieldOf.fieldOfReady,
  `LeanCodegen.EndToEnd.FieldOf.closedPrimitives_callsRefine,
  -- shiftLoop, a self tail call assigning two of its three parameters (one from another
  -- parameter), recorded from Lean's compiler and closed through SelfTailFunction
  `LeanCodegen.EndToEnd.ShiftLoop.evaluation_eq,
  `LeanCodegen.EndToEnd.ShiftLoop.valid,
  `LeanCodegen.EndToEnd.ShiftLoop.sections_eq,
  `LeanCodegen.EndToEnd.ShiftLoop.checks,
  `LeanCodegen.EndToEnd.ShiftLoop.programCertificate,
  `LeanCodegen.EndToEnd.ShiftLoop.checked_input,
  `LeanCodegen.EndToEnd.ShiftLoop.definitions_length,
  `LeanCodegen.EndToEnd.ShiftLoop.lookup_identifier,
  `LeanCodegen.EndToEnd.ShiftLoop.function_mem,
  `LeanCodegen.EndToEnd.ShiftLoop.value_eq,
  `LeanCodegen.EndToEnd.ShiftLoop.requireFunction_eq,
  `LeanCodegen.EndToEnd.ShiftLoop.definition_eq,
  `LeanCodegen.EndToEnd.ShiftLoop.declaration_mem,
  `LeanCodegen.EndToEnd.ShiftLoop.lowered_eq,
  `LeanCodegen.EndToEnd.ShiftLoop.placement,
  `LeanCodegen.EndToEnd.ShiftLoop.functionNames,
  `LeanCodegen.EndToEnd.ShiftLoop.programEnvironment,
  `LeanCodegen.EndToEnd.ShiftLoop.selfTailAssignedPairs_eq,
  `LeanCodegen.EndToEnd.ShiftLoop.site,
  `LeanCodegen.EndToEnd.ShiftLoop.compatibility,
  `LeanCodegen.EndToEnd.ShiftLoop.b_localType,
  `LeanCodegen.EndToEnd.ShiftLoop.bodyRecursive,
  `LeanCodegen.EndToEnd.ShiftLoop.parametersChecked,
  `LeanCodegen.EndToEnd.ShiftLoop.identifiersChecked,
  `LeanCodegen.EndToEnd.ShiftLoop.callee,
  `LeanCodegen.EndToEnd.ShiftLoop.selfTailFunction,
  `LeanCodegen.EndToEnd.ShiftLoop.execution_closed,
  `LeanCodegen.EndToEnd.ShiftLoop.sourceExecution,
  `LeanCodegen.EndToEnd.ShiftLoop.returns,
  -- the module initializer's local statements of ExitSeven (the boxed constant's call,
  -- store and `lean_mark_persistent`) and the initializer body built from them
  `LeanCodegen.EndToEnd.ExitSeven.boxedConstant_lookup,
  `LeanCodegen.EndToEnd.ExitSeven.boxedConstant_writable_of_programMemoryBaseline,
  `LeanCodegen.EndToEnd.ExitSeven.boxedInitFunction,
  `LeanCodegen.EndToEnd.ExitSeven.boxedInit_lookup,
  `LeanCodegen.EndToEnd.ExitSeven.boxUInt32_lookup,
  `LeanCodegen.EndToEnd.ExitSeven.markPersistent_lookup,
  `LeanCodegen.EndToEnd.ExitSeven.boxedConstantAssignment,
  `LeanCodegen.EndToEnd.ExitSeven.boxedConstantPersist,
  `LeanCodegen.EndToEnd.ExitSeven.boxedConstantAssignment_lowering,
  `LeanCodegen.EndToEnd.ExitSeven.boxedConstantPersist_lowering,
  `LeanCodegen.EndToEnd.ExitSeven.boxedInit_run,
  `LeanCodegen.EndToEnd.ExitSeven.boxedInitIdentifier_eq,
  `LeanCodegen.EndToEnd.ExitSeven.markPersistentIdentifier_eq,
  `LeanCodegen.EndToEnd.ExitSeven.initializerLocalStatements_steps,
  `LeanCodegen.EndToEnd.ExitSeven.initializerLocalChain_eq,
  `LeanCodegen.EndToEnd.ExitSeven.initializerLocalSequence_eq,
  `LeanCodegen.EndToEnd.ExitSeven.initializerBody_nonempty,
  -- the emitter facts of a function entry and of a boxed entry, the entry of a boxed
  -- function, their concrete instances on the real emitter, its LP64 lowering and the concrete
  -- CompCert 3.18 model, and the resolved callee of the Clight call steps
  -- the emitter facts of a function entry and of a boxed entry, their concrete instance
  -- on the real emitter, and the resolved callee of the Clight call steps
  `LeanCodegen.EmitC.RuntimeRefinement.FunctionEmission,
  `LeanCodegen.EmitC.RuntimeRefinement.BoxedEntryEmission,
  `LeanCodegen.EmitC.RuntimeRefinement.BoxedArgumentEntry,
  `LeanCodegen.CompCert.V318.Concrete.Laws.SeventeenArguments.emitFunctionDefinition_eq,
  `LeanCodegen.CompCert.V318.Concrete.Laws.SeventeenArguments.boxedEntryEmission,
  `LeanCodegen.CompCert.V318.Concrete.Laws.SeventeenArguments.lowerFunction_eq,
  `LeanCodegen.CompCert.V318.Concrete.Laws.SeventeenArguments.lowered_parameters,
  `LeanCodegen.CompCert.V318.Concrete.Laws.SeventeenArguments.lowered_namesNodup,
  `LeanCodegen.CompCert.V318.Concrete.Laws.SeventeenArguments.exists_functionEntry1,
  `LeanCodegen.CompCert.V318.Concrete.Laws.SeventeenArguments.exists_boxedArgumentEntry,
  `LeanCodegen.CompCert.V318.ClightSemantics.CallResolution,
  -- Clight executions under a runtime with more external calls, the `lean_run_main`
  -- runtime layer, and ExitSeven's runtime over it
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Interface.withExternalCall,
  `LeanCodegen.CompCert.V318.Concrete.Steps.ofRuntimeExtension,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RunMainRuntimeLayer.Call,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RunMainRuntimeLayer.extend,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RunMainRuntimeLayer.postCallbackEq,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RunMainRuntimeLayer.postCallbackEq_preservesExistingBlocks,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RunMainRuntimeLayer.callbackExecution,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RunMainRuntimeLayer.externalExecution,
  `LeanCodegen.EndToEnd.ExitSeven.runMainRuntime,
  -- ExitSeven's generated main up to `lean_run_main`
  `LeanCodegen.CompCert.V318.Concrete.Memory.LocalAllocationInvariant.ofAgreesAtValid,
  `LeanCodegen.EndToEnd.ExitSeven.markEndIdentifier,
  `LeanCodegen.EndToEnd.ExitSeven.markEndIdentifier_eq,
  `LeanCodegen.EndToEnd.ExitSeven.markEnd_lookup,
  `LeanCodegen.EndToEnd.ExitSeven.markEndHeaderLaws,
  `LeanCodegen.EndToEnd.ExitSeven.initializationPrefix_nonempty,
  `LeanCodegen.EndToEnd.ExitSeven.beforeRunMain_nonempty,
  -- worklist links that store the address of the worklist head and pops that decode
  -- the next block, and a linked run for every cold release from a memory that satisfies LinkReady
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.LinkEncoding,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.LinkEncoding.headAddress,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.LinkEncoding.headAddress_injective,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.LinkEncoding.spaced,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.LinkStore,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.LinkLoad,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.LinkLoad.unique,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.LinkPop,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.LinkChain,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.LinkReady,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.LinkReady.store,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.LinkReady.free,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.LinkAgree.symm,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.ColdRelease.linked,
  -- the closed run of pair, the callee of applyTo on pairWith's closure
  `LeanCodegen.EndToEnd.PairWith.pairFirstParameter,
  `LeanCodegen.EndToEnd.PairWith.pairSecondParameter,
  `LeanCodegen.EndToEnd.PairWith.pairResultLocal,
  `LeanCodegen.EndToEnd.PairWith.pairTemporary,
  `LeanCodegen.EndToEnd.PairWith.pairLabel,
  `LeanCodegen.EndToEnd.PairWith.allocCtorIdentifier,
  `LeanCodegen.EndToEnd.PairWith.ctorSetIdentifier,
  `LeanCodegen.EndToEnd.PairWith.pairSetter,
  `LeanCodegen.EndToEnd.PairWith.pairFunction,
  `LeanCodegen.EndToEnd.PairWith.pairLowered_function,
  `LeanCodegen.EndToEnd.PairWith.pairFunction_namesNodup,
  `LeanCodegen.EndToEnd.PairWith.allocCtorIdentifier_not_mem,
  `LeanCodegen.EndToEnd.PairWith.ctorSetIdentifier_not_mem,
  `LeanCodegen.EndToEnd.PairWith.allocCtorIdentifier_eq,
  `LeanCodegen.EndToEnd.PairWith.ctorSetIdentifier_eq,
  `LeanCodegen.EndToEnd.PairWith.pairFirstParameter_ne,
  `LeanCodegen.EndToEnd.PairWith.pairSecondParameter_ne,
  `LeanCodegen.EndToEnd.PairWith.pair_steps,
  -- ExitSeven's `run_main` callback over `runtimeInterface`
  `LeanCodegen.EndToEnd.ExitSeven.leanMainFunction,
  `LeanCodegen.EndToEnd.ExitSeven.leanMain_lookup,
  `LeanCodegen.EndToEnd.ExitSeven.runMainFunction,
  `LeanCodegen.EndToEnd.ExitSeven.runMain_lookup,
  `LeanCodegen.EndToEnd.ExitSeven.leanMain_run,
  `LeanCodegen.EndToEnd.ExitSeven.runMain_run,
  `LeanCodegen.EndToEnd.ExitSeven.runMainOccurrence_identifier,
  `LeanCodegen.EndToEnd.ExitSeven.runMainOccurrence_function,
  `LeanCodegen.EndToEnd.ExitSeven.runMain_callback,
  `LeanCodegen.EndToEnd.ExitSeven.runMainPrefix_nonempty,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.DecRefRuntimeLayer.OwnedDecrement.exists_execution_outside,
  `LeanCodegen.EndToEnd.ExitSeven.resultObject,
  `LeanCodegen.EndToEnd.ExitSeven.resultState,
  `LeanCodegen.EndToEnd.ExitSeven.resultState_wellFormed,
  `LeanCodegen.EndToEnd.ExitSeven.resultBlocks,
  -- framed self tail recursion (a self tail recursive declaration as a ModuleCallee) and
  -- flipLoop as a declaration of its one-declaration module
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.selfTailSimulation,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.SelfTailFunction.FramedBody,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.SelfTailFunction.moduleCallee,
  `LeanCodegen.EndToEnd.FlipLoop.functions,
  `LeanCodegen.EndToEnd.FlipLoop.framedBody,
  `LeanCodegen.EndToEnd.FlipLoop.moduleCallee,
  `LeanCodegen.EndToEnd.FlipLoop.closedPrimitives_callsRefine,
  `LeanCodegen.EndToEnd.FlipLoop.closedCall_run,
  -- the closed run of pairWith
  `LeanCodegen.EndToEnd.PairWith.pairWithFirstParameter,
  `LeanCodegen.EndToEnd.PairWith.pairWithSecondParameter,
  `LeanCodegen.EndToEnd.PairWith.pairWithClosureLocal,
  `LeanCodegen.EndToEnd.PairWith.pairWithResultLocal,
  `LeanCodegen.EndToEnd.PairWith.pairWithAllocationTemporary,
  `LeanCodegen.EndToEnd.PairWith.pairWithCallTemporary,
  `LeanCodegen.EndToEnd.PairWith.pairWithLabel,
  `LeanCodegen.EndToEnd.PairWith.allocClosureIdentifier,
  `LeanCodegen.EndToEnd.PairWith.closureSetIdentifier,
  `LeanCodegen.EndToEnd.PairWith.pairWithFunction,
  `LeanCodegen.EndToEnd.PairWith.pairWithLowered_function,
  `LeanCodegen.EndToEnd.PairWith.pairWithFunction_namesNodup,
  `LeanCodegen.EndToEnd.PairWith.allocClosureIdentifier_not_mem,
  `LeanCodegen.EndToEnd.PairWith.closureSetIdentifier_not_mem,
  `LeanCodegen.EndToEnd.PairWith.pairIdentifier_not_mem,
  `LeanCodegen.EndToEnd.PairWith.applyToIdentifier_not_mem,
  `LeanCodegen.EndToEnd.PairWith.allocClosureIdentifier_eq,
  `LeanCodegen.EndToEnd.PairWith.closureSetIdentifier_eq,
  `LeanCodegen.EndToEnd.PairWith.pairWithFirstParameter_ne,
  `LeanCodegen.EndToEnd.PairWith.pairWithSecondParameter_ne,
  `LeanCodegen.EndToEnd.PairWith.pairWithFunctionType_eq,
  `LeanCodegen.EndToEnd.PairWith.applyToFunctionType_eq,
  `LeanCodegen.EndToEnd.PairWith.steps_closed,
  `LeanCodegen.EndToEnd.ExitSeven.initializedRun_exists,
  -- the value generated `main` returns, and ExitSeven's process termination
  `LeanCodegen.CompCert.V318.Concrete.Runtime.MainResult.Shape.Returns,
  -- ExitSeven's `MainReturns`, from the inversion of every closed run of `main`
  `LeanCodegen.EndToEnd.ExitSeven.withCall_read_write_inv,
  `LeanCodegen.EndToEnd.ExitSeven.boxEvaluation_uint32_inv,
  `LeanCodegen.EndToEnd.ExitSeven.localDeclarations_nodup,
  `LeanCodegen.EndToEnd.ExitSeven.boxedConstant_closedCall_inv,
  `LeanCodegen.EndToEnd.ExitSeven.main_closedCall_ok,
  `LeanCodegen.EndToEnd.ExitSeven.main_returns,
  -- general call-result typing: the result type of a module call from the callee's
  -- typed return, of an extern call from its specification, and the result predicate of a run
  -- (and the return readiness of FlipLoop's framed body at its result type)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CallResultType.checkModule,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CallResultType.of_checkModule,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CallResultType.externType?,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CallResultType.checkExtern,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CallResultType.of_prim,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CallResultType.of_checkExtern,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClightCallRun.mono,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClightCallRun.resultTyped_of_relation,
  `LeanCodegen.EmitC.ReturnTypeReadiness.CodeReady.alternative,
  `LeanCodegen.EndToEnd.FlipLoop.x_returnReady,
  -- the lean_obj_tag condition with the memory frame kept, and the framed steps of
  -- an object cases emitted as an if, with the constructor shape of the discriminant a premise
  `LeanCodegen.CompCert.V318.Concrete.Runtime.exists_framedObjectTagCondition,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.framedObjectTagTwoConstructorRecursive,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.framedObjectTagConstructorDefaultRecursive,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.framedObjectTagIfRecursive,
  -- the heap-shape field group of the shared heap invariant `HeapInvariant`, kept by
  -- every run of a checked module, at entry and across the call knot; the object-cases
  -- discriminant premise `discriminantShape` from it
  `LeanCodegen.Simulation.Concrete.Heap.ObjectShape.Holds.mono,
  `LeanCodegen.Simulation.Concrete.Heap.ObjectShape.Holds.objectTagDiscriminant,
  `LeanCodegen.Simulation.Concrete.Heap.ShapesKept.insert_replace,
  `LeanCodegen.Simulation.Concrete.Heap.ShapeStep.allocate,
  `LeanCodegen.Simulation.Concrete.Heap.ShapeStep.objectSet,
  `LeanCodegen.Simulation.Concrete.Heap.ShapeStep.usizeSet,
  `LeanCodegen.Simulation.Concrete.Heap.ShapeStep.scalarSet,
  `LeanCodegen.Simulation.Concrete.Heap.ShapeStep.increment,
  `LeanCodegen.Simulation.Concrete.Heap.CallsShaped.mono,
  `LeanCodegen.Simulation.Concrete.Heap.CallsShaped.prim,
  `LeanCodegen.Simulation.Concrete.Heap.checkModule_sound,
  `LeanCodegen.Simulation.Concrete.Heap.letStep_shaped,
  `LeanCodegen.Simulation.Concrete.Heap.HeapInvariant.evalLet,
  `LeanCodegen.Simulation.Concrete.Heap.HeapInvariant.exec,
  `LeanCodegen.Simulation.Concrete.Heap.HeapInvariant.bindParams_enter,
  `LeanCodegen.Simulation.Concrete.Heap.HeapInvariant.objectTagDiscriminant,
  `LeanCodegen.Simulation.Concrete.Heap.HeapInvariant.discriminantShape,
  `LeanCodegen.Simulation.Concrete.Heap.closedCall_callsShaped,
  -- the three claim levels, their links, and the source and Clight instances
  `LeanCodegen.Source.Claim.TotalCorrect.partialCorrect,
  `LeanCodegen.Source.Claim.PartialCorrect.totalCorrect,
  `LeanCodegen.Source.Claim.TotalCorrect.unique,
  `LeanCodegen.Source.Claim.uint32Spec_covers,
  `LeanCodegen.Source.Claim.uint32Spec_distinguishes,
  `LeanCodegen.Source.Claim.natSpec_covers,
  `LeanCodegen.Source.Claim.natSpec_distinguishes,
  `LeanCodegen.Source.Claim.natBoolSpec_covers,
  `LeanCodegen.Source.Claim.natBoolSpec_distinguishes,
  `LeanCodegen.Source.Claim.rootSpec_covers,
  `LeanCodegen.Source.Claim.rootSpec_distinguishes,
  `LeanCodegen.Source.Claim.uint32Value_injective,
  `LeanCodegen.Source.Claim.boolValue_injective,
  -- the readback denotation, its soundness and completeness, the closed adequacy theorem and the source-model summaries
  `LeanCodegen.Source.Readback.denote_let,
  `LeanCodegen.Source.Readback.denote_jp,
  `LeanCodegen.Source.Readback.denote_jmp,
  `LeanCodegen.Source.Readback.denote_return,
  `LeanCodegen.Source.Readback.denoteAltList_eq,
  `LeanCodegen.Source.Readback.denote_cases,
  `LeanCodegen.Source.Readback.evalArgs?_sound,
  `LeanCodegen.Source.Readback.evalArgs?_of_evalArgs,
  `LeanCodegen.Source.Readback.evalArgs?_complete,
  `LeanCodegen.Source.Readback.evalLet?_sound,
  `LeanCodegen.Source.Readback.evalLet?_complete,
  `LeanCodegen.Source.Readback.JoinsRealize.nil,
  `LeanCodegen.Source.Readback.JoinsRealize.agree,
  `LeanCodegen.Source.Readback.insert_of_not_mem,
  `LeanCodegen.Source.Readback.denote_sound,
  `LeanCodegen.Source.Readback.Joins.nil,
  `LeanCodegen.Source.Readback.Joins.agree,
  `LeanCodegen.Source.Readback.denote_complete,
  `LeanCodegen.Source.Readback.closedSummaries_literal,
  `LeanCodegen.Source.Readback.closedSummaries_call_succ,
  `LeanCodegen.Source.Readback.declDenote_code,
  `LeanCodegen.Source.Readback.closedSummaries_sound,
  `LeanCodegen.Source.Readback.find?_name_of_mem,
  `LeanCodegen.Source.Readback.closedSummaries_complete,
  `LeanCodegen.Source.Readback.closedCall_iff,
  `LeanCodegen.Source.Model.natOf?_iff,
  `LeanCodegen.Source.Model.natResult?_iff,
  `LeanCodegen.Source.Model.literal?_iff,
  `LeanCodegen.Source.Model.prim?_iff,
  `LeanCodegen.Source.Program.closedCall_iff_readback,
  -- the body validator `BodyModule.validate` with its soundness theorems, the concrete
  -- profiles and the lemmas of `body_ready`
  `LeanCodegen.CompCert.V318.Concrete.Runtime.eq_of_clightTypeBEq,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.eq_of_clightTypeListBEq,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.eq_of_isConstType,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.isScalarLiteral_sound,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CallArgumentTypes.of_check,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CallTarget.ofLookup,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.definitionNamesNodup_of,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.BodyModule.validate,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.BodyProfile.checkValue_sound,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.BodyModule.checkCall_sound,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.checkCases_sound,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.BodyModule.check_sound,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.BodyModule.validate_sound,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.BodyModule.check_sound_of_holes,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.prims_withPartialApply_literalRefinement,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.prims_withPartialApply_boxingRefinement,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.BodyProfile.withLP64Header,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.BodyProfile.dispatcher,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.BodyProfile.header,
  `LeanCodegen.Tactic.Body.forall_mem_nil_of,
  `LeanCodegen.Tactic.Body.forall_mem_cons_of,
  -- the framed simulation on the states of an invariant, the bodies with object `cases`
  -- on the states of the heap-shape invariant (`ShapedBodyReady`), its validator and the concrete
  -- object-tag layer
  `LeanCodegen.CompCert.V318.Concrete.Runtime.FramedLocatedRecursive.on,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClightCallRun.of_framedLocatedRecursiveOn,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ObjectTagLayer.header,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ShapedBodyReady.emitJoinPoints_eq,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ShapedBodyReady.framedLocatedRecursiveOn,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ShapedBodyReady.clightCallRun,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.claimsConstructor_sound,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.checkObjectCases_sound,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.BodyModule.validateShaped,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.BodyModule.validateShaped_sound,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.BodyModule.validateShapedArms_sound,
  -- the `let` steps on the states of an invariant that they preserve (`LetPreserves`),
  -- the `let`s before an object `cases` (`ShapedBodyReady`) and their shape check
  `LeanCodegen.CompCert.V318.Concrete.Runtime.letPreserves_true,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.FramedLocatedRecursive.of_onTrue,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.heapInvariant_letPreserves_erased,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.heapInvariant_letPreserves_literal,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.heapInvariant_letPreserves_constructor,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.heapInvariant_letPreserves_projection,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.heapInvariant_letPreserves_unbox,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.checkLetShape_sound,
  -- the semantic summary, the readback fixed-point equation and the frame of closed calls
  `LeanCodegen.Source.Readback.semCall_sound,
  `LeanCodegen.Source.Readback.semCall_eq_some,
  `LeanCodegen.Source.Readback.semCall_eq_some_iff,
  `LeanCodegen.Source.Readback.denote_semCall_iff,
  `LeanCodegen.Source.Readback.semCall_closedCall,
  `LeanCodegen.Source.Model.semSummaries_call,
  `LeanCodegen.Source.Program.semCall_eq,
  `LeanCodegen.Source.Program.semCall_prim,
  `LeanCodegen.Source.Program.semCall_decl,
  `LeanCodegen.Source.Model.natResult?_locals,
  `LeanCodegen.Source.Model.prim?_locals,
  `LeanCodegen.Source.Model.closedCall_locals,
  `LeanCodegen.Source.Model.semCall_locals,
  -- the checks of an evaluation from one kernel test of its global names;
  -- distinctness of names by their numbers, with the numbers of the prelude's names computed
  -- once; the ready test on the evaluation with folded identifiers
  `LeanCodegen.EndToEnd.Evaluation.checks_of_globalsCheck,
  `LeanCodegen.EndToEnd.Evaluation.checks_of_globalsCheck_of_eq,
  `LeanCodegen.EndToEnd.nodup_of_natNodupCheck_map,
  `LeanCodegen.EndToEnd.not_mem_of_natDisjointCheck_map,
  `LeanCodegen.EndToEnd.preludeNumbers,
  `LeanCodegen.EndToEnd.lp64Facts_reservedNumbers,
  `LeanCodegen.EndToEnd.lp64InlineClosureFacts_reservedNumbers,
  `LeanCodegen.EndToEnd.Closing.Input.withEvaluation_eq,
  `LeanCodegen.EndToEnd.Closing.Input.of_check_of_evaluation_eq,
  `LeanCodegen.EndToEnd.Closing.Input.of_objectCheck_of_evaluation_eq,
  -- `LinkReady` over a set of object blocks closed under the release's field
  -- pointers; the old readable-block form as an instance
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.LinkReady.ofReadable,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.ColdRelease.count_readable,
  -- `codegen_eq` (the body equation of a call, its frame and primitive equations), the
  -- level 3 claim from the semantic summaries, and the soundness of the validator `validate`
  `LeanCodegen.Source.Program.semCall_of_find?,
  `LeanCodegen.Source.Program.semCall_body,
  `LeanCodegen.Source.Model.semSummaries_literal,
  `LeanCodegen.Source.Model.read_write,
  `LeanCodegen.Source.Model.read_write_state,
  `LeanCodegen.Source.Model.read_write_value,
  `LeanCodegen.Source.Model.read_write_state_value,
  `LeanCodegen.Source.Model.read_enter,
  `LeanCodegen.Source.Model.read_enter_state,
  `LeanCodegen.Source.Model.leave_write,
  `LeanCodegen.Source.Model.leave_write_state,
  `LeanCodegen.Source.Model.leave_write_value,
  `LeanCodegen.Source.Model.leave_write_state_value,
  `LeanCodegen.Source.Model.leave_enter,
  `LeanCodegen.Source.Model.tag_scalar,
  `LeanCodegen.Source.Model.tag_tagged,
  `LeanCodegen.Source.Model.heap_write,
  `LeanCodegen.Source.Model.heap_write_state,
  `LeanCodegen.Source.Model.heap_write_value,
  `LeanCodegen.Source.Model.heap_write_state_value,
  `LeanCodegen.Source.Model.heap_enter,
  `LeanCodegen.Source.Model.heap_enter_state,
  `LeanCodegen.Source.Model.tag_heap,
  `LeanCodegen.Source.Model.prim?_nat_add,
  `LeanCodegen.Source.Model.prim?_nat_add',
  `LeanCodegen.Source.Model.prim?_nat_sub,
  `LeanCodegen.Source.Model.prim?_nat_sub',
  `LeanCodegen.Source.Model.prim?_nat_mul,
  `LeanCodegen.Source.Model.prim?_nat_mul',
  `LeanCodegen.Source.Model.prim?_nat_decEq,
  `LeanCodegen.Source.Model.prim?_nat_decEq',
  `LeanCodegen.Source.Model.prim?_nat_decLt,
  `LeanCodegen.Source.Model.prim?_nat_decLt',
  `LeanCodegen.Source.Model.prim?_nat_decLe,
  `LeanCodegen.Source.Model.prim?_nat_decLe',
  `LeanCodegen.Source.Model.prim?_uint8_decEq,
  `LeanCodegen.Source.Model.prim?_uint32_add,
  `LeanCodegen.Source.Model.prim?_uint32_mul,
  `LeanCodegen.Source.Model.prim?_uint32_decEq,
  `LeanCodegen.Source.Model.prim?_uint32_decLt,
  `LeanCodegen.Source.Model.bind_some_value,
  `LeanCodegen.Source.Model.map_some_value,
  `LeanCodegen.Source.Model.prod_mk_eq_value,
  `LeanCodegen.Source.Model.scalar_eq_scalar,
  `LeanCodegen.Source.Model.validate_sound,
  `LeanCodegen.Source.Model.validate_sound_all,
  `LeanCodegen.Source.Model.validate_root,
  -- the specification of an injective result encoding and its level 3 claim
  `LeanCodegen.Source.Claim.valueSpec_covers,
  `LeanCodegen.Source.Claim.valueSpec_distinguishes,
  -- framed counted increments by any count up to `LEAN_RC_INC_MAX`
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountedFramedLocatedRecursive.of_framed,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.toNat_toUSize_ofNat,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.incrementArguments_evaluate,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.IncrementTarget.preservesReservedBlocks,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.exists_incrementCount_externalCall,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.exists_incrementStep,
  -- the non-final `lean_dec_ref` and `lean_dec` steps for every result relation, and
  -- their framed forms
  `LeanCodegen.CompCert.V318.Concrete.Memory.State.PreservesReservedBlocks.store,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.exists_nonfinalDecRefStep,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.exists_nonfinalDecStep,
  -- persistent `inc` and `dec`, which emit nothing, for every count, and their framed
  -- and counted framed forms
  `LeanCodegen.EmitC.RecursiveSimulation.RecursiveBasicBlockSimulation.persistentIncrement,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.afterPersistent,
  `LeanCodegen.EmitC.RecursiveSimulation.RecursiveBasicBlockSimulation.persistentDecrement,
  -- monotonicity of the count premise in the headroom
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountsReady.mono,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountedFramedLocatedRecursive.mono,
  -- the LP64 instance of `IsExclusive.refinesRefCount` (the concrete `Slice`)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.IsExclusive.lp64_refinesRefCount,
  -- the `sset`, `uset` and reference-constructor steps for every result relation, and
  -- their framed forms with a writable scalar area
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.exists_scalarSetStep,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.exists_usizeSetStep,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.exists_referenceConstructorStep,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.WritableFramedLocatedRecursive.of_framed,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.referenceConstructorLetWritableFramedRecursive,
  -- the tail of the front chain of scalar setters, computed
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ScalarSetChain.strip,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ScalarSetChain.strip_chain,
  -- the `sset` and `uset` steps on the Clight1 setter bodies for every result
  -- relation, and their framed forms with a writable scalar area
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.exists_scalarSetInternalStep,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.exists_usizeSetInternalStep,
  -- a constructor `let` and its front setter chain from a framed simulation of the rest
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.referenceConstructorLetStripFramedRecursive,
  -- `CountsReady` on heaps of every object kind, from the frozen relation
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountsReady.of_constructors,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.DecRef.CountAt.of_store_ne,
  -- nonpersistent nonfinal decrements keep the shapes and the count floor
  `LeanCodegen.Simulation.Concrete.Heap.ShapeStep.decrementNonfinal,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountsAbove.decrementNonfinal_of_referenceDecrement,
  -- target permissions from the frozen `freeable` field, and counted allocations
  `LeanCodegen.CompCert.V318.Concrete.Memory.State.hasPermission_of_freeable,
  `LeanCodegen.CompCert.V318.Concrete.Memory.State.rangePermission_of_freeable,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ConstructorHeaderRelation.validAccess,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ConstructorHeaderRelation.scalarSuffixWritable,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ConstructorHeaderRelation.countWritable,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.AllocationStateRelation.scalarAreaWritable,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.AllocationStateRelation.countWritable,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountsReady.allocate,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ObjectAllocationMemory.exists_counted,
  -- the heap boundary, its derived premises and its preservation lemmas
  `LeanCodegen.Simulation.Concrete.Heap.HeapBoundary.exists_incrementMemory,
  `LeanCodegen.Simulation.Concrete.Heap.HeapBoundary.exists_incrementTarget,
  `LeanCodegen.Simulation.Concrete.Heap.HeapBoundary.exists_decrementMemory,
  `LeanCodegen.Simulation.Concrete.Heap.HeapBoundary.incrementTarget_agreesAt,
  `LeanCodegen.Simulation.Concrete.Heap.HeapBoundary.increment,
  `LeanCodegen.Simulation.Concrete.Heap.HeapBoundary.decrement,
  `LeanCodegen.Simulation.Concrete.Heap.HeapBoundary.allocate,
  `LeanCodegen.Simulation.Concrete.Heap.HeapBoundary.enter,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.framedIncHeapRecursive,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.framedDecHeapRecursive,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.framedCheckedDecHeapRecursive,
  -- counted framed bodies at the root from the heap boundary
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountedFramedLocatedRecursive.of_framedOn,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedRoot.body_of_heapBoundary,
  -- the call of a certified body from conditions on its arguments, and the generated
  -- callee of a recorded object-tag declaration
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ParametersTyped.bindParams_exists,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ShapedBodyReady.clightCallRun_of_arguments,
  `LeanCodegen.EndToEnd.Closing.Input.ObjectReady.parameters_eq,
  `LeanCodegen.EndToEnd.Closing.Input.ObjectReady.generatedCallee,
  -- box and call lets in the bodies with object `cases`
  `LeanCodegen.CompCert.V318.Concrete.Runtime.heapInvariant_letPreserves_box,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.heapInvariant_letPreserves_call,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.BodyModule.checkCall_elim,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.checkCallShape_sound,
  -- the lowering theorem of a module whose callees are ready
  `LeanCodegen.CompCert.V318.Concrete.Runtime.lower_refines,
  -- a constructor `let` followed by its scalar setters in the certified bodies
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ScalarSetChain.codeReady_tail,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.BodyProfile.checkSetters_sound,
  -- certified bodies that begin with counted reference-count instructions
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountedBodyReady,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountedBodyReady.countedFramedLocatedRecursive,
  -- counted call runs of counted bodies over a module whose callees are ready
  `LeanCodegen.CompCert.V318.Concrete.Runtime.EntryCountedCallRun,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClightCallRun.entryCountedCallRun,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.EntryCountedCallRun.of_countedFramedLocatedRecursive,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.lower_entryCountedCallRun,
  -- the run check of bodies that release their owned parameters, and the call of such a body
  `LeanCodegen.Runtime.ArgumentsReady,
  `LeanCodegen.Runtime.OwnedLocalsReady.of_arguments,
  `LeanCodegen.Runtime.OwnedLocalsReady.of_bindParams,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.HeapImage.argumentsReady,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocalsRunReady.countedClightCallReturn,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.BodyProfile.checkRun,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.BodyProfile.checkRun_sound,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ArgumentsCountedRefines,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.BodyProfile.checkRun_argumentsCountedRefines,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ReleaseFacts.of_inlineBuild,
  `LeanCodegen.EndToEnd.inlineDecrementHeader,
  -- counted call runs from the caller's side (argument shapes and count floors)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ParametersAbove,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ParametersAbove.zero,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountsAbove.write,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountsAbove.bindParams,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountsAbove.bindParams_enter,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.lower_entryCountedCallRun_of_arguments,
  -- counted bodies over a ready module with the counts after the return
  `LeanCodegen.CompCert.V318.Concrete.Runtime.EntryCountedCallRun.counted_of_constructors,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.lower_countedCallRun,
  -- level 3 is level 2 and termination; the existential form `ReturnsCorrectly`, its links to the levels and its source and Clight instances
  `LeanCodegen.Source.Claim.TotalCorrect.terminates,
  `LeanCodegen.Source.Claim.TotalCorrect.returnsCorrectly,
  `LeanCodegen.Source.Claim.ReturnsCorrectly.partialCorrect,
  `LeanCodegen.Source.Claim.ReturnsCorrectly.totalCorrect,
  `LeanCodegen.Source.Claim.ReturnsCorrectly.unique,
  `LeanCodegen.Source.Claim.returnsCorrectly_of_adequacy,
  `LeanCodegen.Source.Claim.returnsCorrectly_of_clight,
  `LeanCodegen.Source.Claim.returnsCorrectly_of_clight_setup,
  `LeanCodegen.Source.Claim.returnsCorrectly_of_returns,
  `LeanCodegen.Source.Claim.returnsCorrectly_of_refines,
  `LeanCodegen.Source.Model.returnsCorrectly_of_semCall,
  `LeanCodegen.Source.Model.value_returnsCorrectly_of_semCall,
  `LeanCodegen.Source.Model.uint32_returnsCorrectly_of_semCall,
  -- RC erasure: `eraseRC` drops `inc`/`dec`/`del`; runs on `ghostRC rt` (no-op reference counting) and runs of the erasure correspond (both directions, the converse for `rcScoped` code and `LocalsGrow` models); level 2, termination, the existential form and level 3 move from `sourceRun P.eraseRC` to `sourceRunRC P`
  `LeanCodegen.Source.eraseRCFunDecl_fvarId,
  `LeanCodegen.Source.eraseRCFunDecl_params,
  `LeanCodegen.Source.eraseRCFunDecl_value,
  `LeanCodegen.Source.eraseRCCases_discr,
  `LeanCodegen.Source.eraseRCJoins_insert,
  `LeanCodegen.Source.eraseRCJoins_empty,
  `LeanCodegen.Source.findCtorBody?_eraseRC,
  `LeanCodegen.Source.findDefaultBody?_eraseRC,
  `LeanCodegen.Source.selectAlt?_eraseRC,
  `LeanCodegen.Source.evalArg_ofGhost,
  `LeanCodegen.Source.evalArg_toGhost,
  `LeanCodegen.Source.evalArgs_ofGhost,
  `LeanCodegen.Source.evalArgs_toGhost,
  `LeanCodegen.Source.evalLet_ofGhost,
  `LeanCodegen.Source.evalLet_toGhost,
  `LeanCodegen.Source.bindParams_ghostRC,
  `LeanCodegen.Source.exec_eraseRC_of_ghost,
  `LeanCodegen.Source.closedCall_eraseRC_of_ghost,
  `LeanCodegen.Source.Program.rcScopedDecls_sound,
  `LeanCodegen.Source.rcScoped_of_findCtorBody?,
  `LeanCodegen.Source.rcScoped_of_findDefaultBody?,
  `LeanCodegen.Source.rcScoped_of_selectAlt?,
  `LeanCodegen.Source.ReadsKept.refl,
  `LeanCodegen.Source.ReadsKept.trans,
  `LeanCodegen.Source.Readable.mono,
  `LeanCodegen.Source.ScopedJoins.mono,
  `LeanCodegen.Source.bindParams_readable,
  `LeanCodegen.Source.evalLet_readsKept,
  `LeanCodegen.Source.ghost_prefix,
  `LeanCodegen.Source.exec_ghost_of_eraseRC,
  `LeanCodegen.Source.Model.literal_locals,
  `LeanCodegen.Source.Model.localsGrow,
  `LeanCodegen.Source.Model.closedCall_ghost_of_eraseRC,
  `LeanCodegen.Source.Claim.sourceRunRC_imp,
  `LeanCodegen.Source.Claim.sourceRun_eraseRC_imp,
  `LeanCodegen.Source.Claim.PartialCorrect.ofEraseRC,
  `LeanCodegen.Source.Claim.ReturnsCorrectly.ofEraseRC,
  -- the existential form at Clight from level 1 and a readback equation of the body
  `LeanCodegen.Source.Claim.returnsCorrectly_of_refines_denote,
  -- the existential form at Clight for an `Option UInt32` argument, from `ObjectReturns` and from level 1 and a readback equation
  `LeanCodegen.Source.Claim.returnsCorrectly_of_objectReturns,
  `LeanCodegen.Source.Claim.returnsCorrectly_of_objectRefines_denote,
  -- the concrete instance of the bundled boxed-declaration entry
  `LeanCodegen.CompCert.V318.Concrete.Laws.SeventeenArguments.exists_boxedDeclarationEntry,
  -- the header checker `execStmt?` is sound at every model and, at the concrete model, a body it runs to `.returned v` computes `v`; the `uint32_t` functions of `lean.h` compute their Lean definitions
  `LeanCodegen.Runtime.Header.Inline.evalExpr?_sound,
  `LeanCodegen.Runtime.Header.Inline.execStmt?_sound,
  `LeanCodegen.Runtime.Header.Inline.steps_of_execStmt?,
  `LeanCodegen.Runtime.Header.Inline.computes_of_execStmt?,
  `LeanCodegen.Tactic.Header.UInt32.computes_add,
  `LeanCodegen.Tactic.Header.UInt32.computes_sub,
  `LeanCodegen.Tactic.Header.UInt32.computes_mul,
  `LeanCodegen.Tactic.Header.UInt32.computes_div,
  `LeanCodegen.Tactic.Header.UInt32.computes_mod,
  `LeanCodegen.Tactic.Header.UInt32.computes_land,
  `LeanCodegen.Tactic.Header.UInt32.computes_lor,
  `LeanCodegen.Tactic.Header.UInt32.computes_xor,
  `LeanCodegen.Tactic.Header.UInt32.computes_shiftLeft,
  `LeanCodegen.Tactic.Header.UInt32.computes_shiftRight,
  `LeanCodegen.Tactic.Header.UInt32.computes_complement,
  `LeanCodegen.Tactic.Header.UInt32.computes_neg,
  `LeanCodegen.Tactic.Header.UInt32.computes_decEq,
  `LeanCodegen.Tactic.Header.UInt32.computes_decLt,
  `LeanCodegen.Tactic.Header.UInt32.computes_decLe,
  `LeanCodegen.Tactic.Header.UInt32.computes_toUInt8,
  `LeanCodegen.Tactic.Header.UInt32.computes_toUInt16,
  `LeanCodegen.Tactic.Header.UInt32.computes_toUInt64,
  `LeanCodegen.Tactic.Header.UInt32.computes_toUSize,
  -- the `double` functions of `lean.h` return the binary64 operations of the concrete model
  `LeanCodegen.Tactic.Header.Float.computes_add,
  `LeanCodegen.Tactic.Header.Float.computes_sub,
  `LeanCodegen.Tactic.Header.Float.computes_mul,
  `LeanCodegen.Tactic.Header.Float.computes_div,
  `LeanCodegen.Tactic.Header.Float.computes_negate,
  `LeanCodegen.Tactic.Header.Float.computes_beq,
  `LeanCodegen.Tactic.Header.Float.computes_decLe,
  `LeanCodegen.Tactic.Header.Float.computes_decLt,
  `LeanCodegen.Tactic.Header.Float.computes_ofUInt8,
  `LeanCodegen.Tactic.Header.Float.computes_ofUInt16,
  `LeanCodegen.Tactic.Header.Float.computes_ofUInt32,
  `LeanCodegen.Tactic.Header.Float.computes_ofUInt64,
  `LeanCodegen.Tactic.Header.Float.computes_ofUSize,
  `LeanCodegen.Tactic.Header.Float.computes_toFloat32,
  `LeanCodegen.Tactic.Header.Float.computes_ofFloat32,
  -- the `uint64_t` functions of `lean.h` compute their Lean definitions
  `LeanCodegen.Tactic.Header.UInt64.computes_add,
  `LeanCodegen.Tactic.Header.UInt64.computes_sub,
  `LeanCodegen.Tactic.Header.UInt64.computes_mul,
  `LeanCodegen.Tactic.Header.UInt64.computes_div,
  `LeanCodegen.Tactic.Header.UInt64.computes_mod,
  `LeanCodegen.Tactic.Header.UInt64.computes_land,
  `LeanCodegen.Tactic.Header.UInt64.computes_lor,
  `LeanCodegen.Tactic.Header.UInt64.computes_xor,
  `LeanCodegen.Tactic.Header.UInt64.computes_shiftLeft,
  `LeanCodegen.Tactic.Header.UInt64.computes_shiftRight,
  `LeanCodegen.Tactic.Header.UInt64.computes_complement,
  `LeanCodegen.Tactic.Header.UInt64.computes_neg,
  `LeanCodegen.Tactic.Header.UInt64.computes_decEq,
  `LeanCodegen.Tactic.Header.UInt64.computes_decLt,
  `LeanCodegen.Tactic.Header.UInt64.computes_decLe,
  `LeanCodegen.Tactic.Header.UInt64.computes_toUInt8,
  `LeanCodegen.Tactic.Header.UInt64.computes_toUInt16,
  `LeanCodegen.Tactic.Header.UInt64.computes_toUInt32,
  `LeanCodegen.Tactic.Header.UInt64.computes_toUSize,
  -- the validator route of the closing theorem: object and erased parameters, the
  -- generated callee of a ready declaration, and its refinement with its calls closed
  `LeanCodegen.EndToEnd.Closing.eq_of_sameConstType,
  `LeanCodegen.EndToEnd.Closing.of_objectParameterEntry,
  `LeanCodegen.EndToEnd.Closing.of_calleeParametersReady,
  `LeanCodegen.EndToEnd.Closing.localType_of_calleeParametersReady,
  `LeanCodegen.EndToEnd.Closing.byValueType_of_calleeParametersReady,
  `LeanCodegen.EndToEnd.Closing.calleeOrigins,
  `LeanCodegen.EndToEnd.Closing.Input.of_calleeCheck,
  `LeanCodegen.EndToEnd.Closing.Input.of_calleeCheck_of_evaluation_eq,
  `LeanCodegen.EndToEnd.Closing.Input.CalleeReady.callee,
  `LeanCodegen.EndToEnd.Closing.Input.CalleeReady.bodiesRefine,
  `LeanCodegen.EndToEnd.Closing.Input.CalleeReady.callRefines,
  -- `CountsReady` through `sset`, `uset` and constructor allocation, the local count
  -- `LocalCount`, and the counted framed setters and constructor lets
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountsReady.replaceObject_store,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountsReady.of_agreesAt,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountsReady.allocate_of_relation,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocalCount.constructorLet,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocalCount.replaceObject,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocalCount.scalarSet,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocalCount.usizeSet,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountsAbove.increment_raise,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocalCount.countsAbove_increment,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedFramedScalarSetRecursive,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedFramedUSizeSetRecursive,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedFramedScalarSetInternalRecursive,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedFramedUSizeSetInternalRecursive,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedReferenceConstructorLetRecursive,
  -- the counted call `CountedClightCallRun` (`CountsReady` at the call and after the
  -- return), its weakening, its constructor-heap instance and the `HeapBoundary` through a call
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountedClightCallRun.mono,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClightCallRun.counted_of_constructors,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountedClightCallRun.heapBoundary,
  -- the bodies of the validator route (field projections and UInt32 unboxes before a
  -- casesLine body) and the readiness facts of their generated callee
  `LeanCodegen.EndToEnd.Closing.ProjectedLineReady.of_check,
  `LeanCodegen.EndToEnd.Closing.ProjectedLineReady.emitJoinPoints_eq,
  `LeanCodegen.EndToEnd.Closing.ProjectedLineReady.selfCallsReady,
  `LeanCodegen.EndToEnd.Closing.ProjectedLineReady.localPartialApplicationsReady,
  `LeanCodegen.EndToEnd.Closing.ProjectedLineReady.codeReady_of_lexicalCheck,
  `LeanCodegen.EndToEnd.Closing.ProjectedLineReady.codeReady_of_lexicalCheck_parameters,
  -- the `uint8_t` and `uint16_t` functions of `lean.h` compute their Lean definitions
  `LeanCodegen.Tactic.Header.UInt8.computes_add,
  `LeanCodegen.Tactic.Header.UInt8.computes_sub,
  `LeanCodegen.Tactic.Header.UInt8.computes_mul,
  `LeanCodegen.Tactic.Header.UInt8.computes_div,
  `LeanCodegen.Tactic.Header.UInt8.computes_mod,
  `LeanCodegen.Tactic.Header.UInt8.computes_land,
  `LeanCodegen.Tactic.Header.UInt8.computes_lor,
  `LeanCodegen.Tactic.Header.UInt8.computes_xor,
  `LeanCodegen.Tactic.Header.UInt8.computes_shiftLeft,
  `LeanCodegen.Tactic.Header.UInt8.computes_shiftRight,
  `LeanCodegen.Tactic.Header.UInt8.computes_complement,
  `LeanCodegen.Tactic.Header.UInt8.computes_neg,
  `LeanCodegen.Tactic.Header.UInt8.computes_decEq,
  `LeanCodegen.Tactic.Header.UInt8.computes_decLt,
  `LeanCodegen.Tactic.Header.UInt8.computes_decLe,
  `LeanCodegen.Tactic.Header.UInt8.computes_toUInt16,
  `LeanCodegen.Tactic.Header.UInt8.computes_toUInt32,
  `LeanCodegen.Tactic.Header.UInt8.computes_toUInt64,
  `LeanCodegen.Tactic.Header.UInt8.computes_toUSize,
  `LeanCodegen.Tactic.Header.UInt16.computes_add,
  `LeanCodegen.Tactic.Header.UInt16.computes_sub,
  `LeanCodegen.Tactic.Header.UInt16.computes_mul,
  `LeanCodegen.Tactic.Header.UInt16.computes_div,
  `LeanCodegen.Tactic.Header.UInt16.computes_mod,
  `LeanCodegen.Tactic.Header.UInt16.computes_land,
  `LeanCodegen.Tactic.Header.UInt16.computes_lor,
  `LeanCodegen.Tactic.Header.UInt16.computes_xor,
  `LeanCodegen.Tactic.Header.UInt16.computes_shiftLeft,
  `LeanCodegen.Tactic.Header.UInt16.computes_shiftRight,
  `LeanCodegen.Tactic.Header.UInt16.computes_complement,
  `LeanCodegen.Tactic.Header.UInt16.computes_neg,
  `LeanCodegen.Tactic.Header.UInt16.computes_decEq,
  `LeanCodegen.Tactic.Header.UInt16.computes_decLt,
  `LeanCodegen.Tactic.Header.UInt16.computes_decLe,
  `LeanCodegen.Tactic.Header.UInt16.computes_toUInt8,
  `LeanCodegen.Tactic.Header.UInt16.computes_toUInt32,
  `LeanCodegen.Tactic.Header.UInt16.computes_toUInt64,
  `LeanCodegen.Tactic.Header.UInt16.computes_toUSize,
  -- 16 `size_t` functions of `lean.h` compute their Lean definitions
  `LeanCodegen.Tactic.Header.USize.computes_add,
  `LeanCodegen.Tactic.Header.USize.computes_sub,
  `LeanCodegen.Tactic.Header.USize.computes_div,
  `LeanCodegen.Tactic.Header.USize.computes_mod,
  `LeanCodegen.Tactic.Header.USize.computes_land,
  `LeanCodegen.Tactic.Header.USize.computes_lor,
  `LeanCodegen.Tactic.Header.USize.computes_xor,
  `LeanCodegen.Tactic.Header.USize.computes_complement,
  `LeanCodegen.Tactic.Header.USize.computes_neg,
  `LeanCodegen.Tactic.Header.USize.computes_decEq,
  `LeanCodegen.Tactic.Header.USize.computes_decLt,
  `LeanCodegen.Tactic.Header.USize.computes_decLe,
  `LeanCodegen.Tactic.Header.USize.computes_toUInt8,
  `LeanCodegen.Tactic.Header.USize.computes_toUInt16,
  `LeanCodegen.Tactic.Header.USize.computes_toUInt32,
  `LeanCodegen.Tactic.Header.USize.computes_toUInt64,
  -- the `Bool` conversions of `lean.h` compute their Lean definitions
  `LeanCodegen.Tactic.Header.Bool.computes_toUInt16,
  `LeanCodegen.Tactic.Header.Bool.computes_toUInt32,
  `LeanCodegen.Tactic.Header.Bool.computes_toUInt64,
  `LeanCodegen.Tactic.Header.Bool.computes_toUSize,
  -- the lexical check of a whole body (the tags of one constructor per `cases` block)
  -- implies the lexical check with the constructor tags of the body
  `LeanCodegen.EndToEnd.constructorTags_eq_of_getPrefix_eq,
  `LeanCodegen.EndToEnd.casesCheck_of_casesCheckBody,
  `LeanCodegen.EndToEnd.lexicalCheck_of_lexicalCheckBody,
  `LeanCodegen.EndToEnd.lexicalCheckAlternativeList_of_lexicalCheckBodyAlternativeList,
  `LeanCodegen.EndToEnd.lexicalCheckAlternative_of_lexicalCheckBodyAlternative,
  -- initialized flexible array members: the static `lean_string_object` values of ground
  -- strings lower to the bytes their C initializer denotes under GNU C
  `LeanCodegen.EmitC.ToClight.groundInitializer?_eq_some,
  `LeanCodegen.CompCert.V318.Concrete.Global.byteInitializers_aligned,
  `LeanCodegen.CompCert.V318.Concrete.Global.groundInitializer_eq_byteInitializers,
  `LeanCodegen.CompCert.V318.Concrete.Global.groundInitializer_ready,
  `LeanCodegen.CompCert.V318.Concrete.Global.lp64ClightContext_groundStringObject,
  -- `LinkReady` (the premise of `ColdRelease.linked`) over the blocks of the source
  -- objects from the heap relation, and the field count of a release below `UInt32.size`
  `LeanCodegen.CompCert.V318.Concrete.Runtime.AllocationStateRelation.linkReady,
  `LeanCodegen.Simulation.Concrete.Heap.HeapBoundary.linkReady,
  `LeanCodegen.Simulation.Concrete.Heap.HeapBoundary.coldRelease_linked,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.headerField?_lt,
  -- the shape step of a returned call, and the heap boundary through a returned
  -- counted call
  `LeanCodegen.Simulation.Concrete.Heap.ShapeStep.leave,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountedClightCallRun.heapBoundary_of_returned,
  -- determinism of the Clight steps that call no external function (evaluation, function entry, one step), the states of a call of a function with a call-free body and their deterministic steps; the concrete model satisfies the hypotheses; the call site of a header function
  `LeanCodegen.CompCert.V318.ClightSemantics.EvalExpr.unique,
  `LeanCodegen.CompCert.V318.ClightSemantics.EvalLValue.unique,
  `LeanCodegen.CompCert.V318.ClightSemantics.EvalExprList.unique,
  `LeanCodegen.CompCert.V318.ClightSemantics.AllocateVariables.unique,
  `LeanCodegen.CompCert.V318.ClightSemantics.BindParameters.unique,
  `LeanCodegen.CompCert.V318.ClightSemantics.FunctionEntry1.unique,
  `LeanCodegen.CompCert.V318.ClightSemantics.Step.unique,
  `LeanCodegen.CompCert.V318.ClightSemantics.sequenceOfLabeledStatements_callFree,
  `LeanCodegen.CompCert.V318.ClightSemantics.selectSwitchCase_callFree,
  `LeanCodegen.CompCert.V318.ClightSemantics.selectSwitchDefault_callFree,
  `LeanCodegen.CompCert.V318.ClightSemantics.selectSwitch_callFree,
  `LeanCodegen.CompCert.V318.ClightSemantics.callContinuation_of_callFreeTo,
  `LeanCodegen.CompCert.V318.ClightSemantics.findLabel_callFree,
  `LeanCodegen.CompCert.V318.ClightSemantics.findLabelInLabeled_callFree,
  `LeanCodegen.CompCert.V318.ClightSemantics.Continuation.IsCall.callFreeTo_self,
  `LeanCodegen.CompCert.V318.ClightSemantics.Continuation.IsCall.eq_of_callFreeTo,
  `LeanCodegen.CompCert.V318.ClightSemantics.CallFreeState.not_callsExternal,
  `LeanCodegen.CompCert.V318.ClightSemantics.CallFreeState.ne_returning,
  `LeanCodegen.CompCert.V318.ClightSemantics.CallFreeState.step,
  `LeanCodegen.CompCert.V318.ClightSemantics.CallFreeState.step_unique,
  `LeanCodegen.CompCert.V318.ClightSemantics.Step.not_returning_stop,
  `LeanCodegen.CompCert.V318.Concrete.Laws.stepFunctional,
  `LeanCodegen.Runtime.Header.Inline.Computes.callReturn,
  -- level 3 over a transition system; the source at level 2; level 3 at Clight for call-free bodies
  `LeanCodegen.Source.Claim.StepSystem.Halts.not_diverges,
  `LeanCodegen.Source.Claim.StepSystem.Halts.reaches,
  `LeanCodegen.Source.Claim.StepSystem.Halts.final_of_stuck,
  `LeanCodegen.Source.Claim.StepSystem.Halts.ends,
  `LeanCodegen.Source.Claim.StepSystem.Ends.halts,
  `LeanCodegen.Source.Claim.StepSystem.Ends.unique,
  `LeanCodegen.Source.Claim.StepSystem.Run.unique,
  `LeanCodegen.Source.Claim.sourceRun_outcomeUnique,
  `LeanCodegen.Source.Claim.partialCorrect_of_adequacy,
  `LeanCodegen.Source.Model.Certificate.partialCorrect,
  `LeanCodegen.Source.Model.Certificate.returnsCorrectly,
  `LeanCodegen.Source.Claim.clightSystem_ends_of_steps,
  `LeanCodegen.Source.Claim.clightSystem_deterministic,
  `LeanCodegen.Source.Claim.totalCorrect_of_callFree,
  `LeanCodegen.Source.Model.partialCorrect_of_semCall,
  `LeanCodegen.Source.Model.uint32_partialCorrect_of_semCall,
  `LeanCodegen.Source.Model.value_partialCorrect_of_semCall,
  -- the header-table externs are steps of the source model (`Source.Model.Prim.row`)
  -- the header-table externs are steps of the source model (`Source.Model.Prim.header`)
  -- and run on Clight (`Header.callsRefine_prim`); the extern check needs a header-table row
  `LeanCodegen.Source.Model.prims_call,
  `LeanCodegen.Source.Model.Prim.not_of_not_mem,
  `LeanCodegen.Source.Model.Prim.eq_none,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CallsRefine.of_eq_none,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CallTarget.checkExtern_eq_false,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Header.ClightCallRun.of_computes,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Header.callsRefine_prim,
  -- the exact-header profile is cumulative (boxing certificates and setters of the
  -- exact runtime header)
  `LeanCodegen.EmitC.GeneratedMain.InlineRuntimeHeaderClight.scalarBoxCertificate_of_build,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ScalarSetters.ofInlineBuild,
  -- level 3 at Clight for the certified call-free scalar bodies (`f.codegen.total`)
  `LeanCodegen.Source.Claim.totalCorrect_of_refines_denote,
  `LeanCodegen.Source.Claim.uint8Value_injective,
  `LeanCodegen.Source.Claim.uint16Value_injective,
  `LeanCodegen.Source.Claim.usizeValue_injective,
  `LeanCodegen.Source.Claim.enumValue_injective,
  -- `Char` results as the `int` word of the code point (`LeanScalar.char`)
  `LeanCodegen.Source.Claim.charValue_injective,
  -- the `lean.h` symbol of a header-table row (checked against the header_row attribute)
  -- level 3 for the header functions by one lemma from `Computes`
  `LeanCodegen.Tactic.Header.totalCorrect_of_computes,
  `LeanCodegen.Tactic.Header.longValue_injective,
  -- the binary64 operations at Lean's `Float` (level 3 of the `double` functions); inputs and results represented by relations; the level-3 statement of a header row
  `LeanCodegen.Tactic.Header.Row.totalCorrect,
  `LeanCodegen.Source.Claim.clightValueInputs,
  `LeanCodegen.Source.Claim.clightValueOutputs,
  `LeanCodegen.Source.Claim.totalCorrect_of_callFree_values,
  `LeanCodegen.Tactic.Header.totalCorrect_of_computes_values,
  `LeanCodegen.Tactic.Header.LeanFloat.pack_unpack,
  `LeanCodegen.Tactic.Header.LeanFloat.model_ofBits_toBits,
  `LeanCodegen.Tactic.Header.LeanFloat.ofBits_toBits,
  `LeanCodegen.Tactic.Header.LeanFloat.model_eq_nan_of_isNaN,
  `LeanCodegen.CompCert.V318.Concrete.Binary64.model_binary,
  `LeanCodegen.CompCert.V318.Concrete.Binary64.model_add,
  `LeanCodegen.CompCert.V318.Concrete.Binary64.model_sub,
  `LeanCodegen.CompCert.V318.Concrete.Binary64.model_mul,
  `LeanCodegen.CompCert.V318.Concrete.Binary64.model_div,
  `LeanCodegen.CompCert.V318.Concrete.Binary64.ofBits_add,
  `LeanCodegen.CompCert.V318.Concrete.Binary64.ofBits_sub,
  `LeanCodegen.CompCert.V318.Concrete.Binary64.ofBits_mul,
  `LeanCodegen.CompCert.V318.Concrete.Binary64.ofBits_div,
  `LeanCodegen.Tactic.Header.LeanFloat.FloatRep,
  `LeanCodegen.Tactic.Header.LeanFloat.floatRep_distinguishes,
  `LeanCodegen.Tactic.Header.LeanFloat.FloatPairRep,
  `LeanCodegen.Tactic.Header.LeanFloat.floatPairRep_covers,
  `LeanCodegen.Tactic.Header.LeanFloat.totalCorrect_add,
  `LeanCodegen.Tactic.Header.LeanFloat.totalCorrect_sub,
  `LeanCodegen.Tactic.Header.LeanFloat.totalCorrect_mul,
  `LeanCodegen.Tactic.Header.LeanFloat.totalCorrect_div,
  -- the counted call of a generated callee whose body is projections, counted and
  -- persistent inc/dec and checked dec in any order, then a return, on heaps of every object kind
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountedClightCallRun.of_countedReturnRecursive,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountedRunReady.countedReturnRecursive,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountedRunReady.returnShaped,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.lower_countedClightCallRun,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.lower_countedClightCallRun_heapBoundary,
  -- the `double` comparisons, unsigned conversions and negation at Lean's `Float` (level 3 of the comparisons and the negation; header rows of the comparisons and conversions)
  `LeanCodegen.Tactic.Header.LeanFloat.decide_lt,
  `LeanCodegen.Tactic.Header.LeanFloat.decide_le,
  `LeanCodegen.CompCert.V318.Concrete.Binary64.equal_eq_beq,
  `LeanCodegen.CompCert.V318.Concrete.Binary64.less_eq_lt,
  `LeanCodegen.CompCert.V318.Concrete.Binary64.lessEqual_eq_le,
  `LeanCodegen.CompCert.V318.Concrete.Binary64.ofWord32_unsigned,
  `LeanCodegen.CompCert.V318.Concrete.Binary64.ofWord32_unsigned_uint8,
  `LeanCodegen.CompCert.V318.Concrete.Binary64.ofWord32_unsigned_uint16,
  `LeanCodegen.CompCert.V318.Concrete.Binary64.ofWord64_unsigned,
  `LeanCodegen.CompCert.V318.Concrete.Binary64.ofWord64_unsigned_usize,
  `LeanCodegen.Tactic.Header.Float.computes_beq_toBits,
  `LeanCodegen.Tactic.Header.Float.computes_lt_toBits,
  `LeanCodegen.Tactic.Header.Float.computes_decLt_toBits,
  `LeanCodegen.Tactic.Header.Float.computes_le_toBits,
  `LeanCodegen.Tactic.Header.Float.computes_decLe_toBits,
  `LeanCodegen.Tactic.Header.UInt8.computes_toFloat,
  `LeanCodegen.Tactic.Header.UInt16.computes_toFloat,
  `LeanCodegen.Tactic.Header.UInt32.computes_toFloat,
  `LeanCodegen.Tactic.Header.UInt64.computes_toFloat,
  `LeanCodegen.Tactic.Header.USize.computes_toFloat,
  `LeanCodegen.Tactic.Header.LeanFloat.totalCorrect_beq,
  `LeanCodegen.Tactic.Header.LeanFloat.totalCorrect_lt,
  `LeanCodegen.Tactic.Header.LeanFloat.totalCorrect_le,
  `LeanCodegen.Tactic.Header.LeanFloat.unpack_of_neg_sign,
  `LeanCodegen.Tactic.Header.LeanFloat.valid_of_unpack_ne,
  `LeanCodegen.CompCert.V318.Concrete.Binary64.mantissa_neg,
  `LeanCodegen.CompCert.V318.Concrete.Binary64.exponent_neg,
  `LeanCodegen.CompCert.V318.Concrete.Binary64.sign_neg,
  `LeanCodegen.CompCert.V318.Concrete.Binary64.unpack_neg,
  `LeanCodegen.CompCert.V318.Concrete.Binary64.model_neg,
  `LeanCodegen.CompCert.V318.Concrete.Binary64.ofBits_neg,
  `LeanCodegen.Tactic.Header.LeanFloat.FloatArgRep,
  `LeanCodegen.Tactic.Header.LeanFloat.floatArgRep_covers,
  `LeanCodegen.Tactic.Header.LeanFloat.totalCorrect_neg,
  -- level 3 at Clight across internal calls (a set of internal functions closed under calls: determinism and the bridge from the existential form)
  `LeanCodegen.CompCert.V318.Clight.Statement.callsWithin,
  `LeanCodegen.CompCert.V318.Clight.LabeledStatements.callsWithin,
  `LeanCodegen.CompCert.V318.Clight.Statement.callsWithin_of_callFree,
  `LeanCodegen.CompCert.V318.ClightSemantics.sequenceOfLabeledStatements_callsWithin,
  `LeanCodegen.CompCert.V318.ClightSemantics.selectSwitchCase_callsWithin,
  `LeanCodegen.CompCert.V318.ClightSemantics.selectSwitchDefault_callsWithin,
  `LeanCodegen.CompCert.V318.ClightSemantics.selectSwitch_callsWithin,
  `LeanCodegen.CompCert.V318.ClightSemantics.Continuation.CallsWithinTo,
  `LeanCodegen.CompCert.V318.ClightSemantics.Continuation.CallsWithinTo.callContinuation,
  `LeanCodegen.CompCert.V318.ClightSemantics.Continuation.isCall_callContinuation,
  `LeanCodegen.CompCert.V318.ClightSemantics.Continuation.IsCall.callsWithinTo_self,
  `LeanCodegen.CompCert.V318.ClightSemantics.Continuation.CallsWithinTo.eq_or_call,
  `LeanCodegen.CompCert.V318.ClightSemantics.findLabel_callsWithin,
  `LeanCodegen.CompCert.V318.ClightSemantics.findLabelInLabeled_callsWithin,
  `LeanCodegen.CompCert.V318.ClightSemantics.EntryLocals,
  `LeanCodegen.CompCert.V318.ClightSemantics.SetFrame,
  `LeanCodegen.CompCert.V318.ClightSemantics.CallsClosed,
  `LeanCodegen.CompCert.V318.ClightSemantics.CallsClosed.of_callFree,
  `LeanCodegen.CompCert.V318.ClightSemantics.CallsState,
  `LeanCodegen.CompCert.V318.ClightSemantics.CallsState.not_callsExternal,
  -- `CallsState.step`, restated in the tests (the instance with no external function
  -- of `ExternalCallsState.step`, `Semantics/DeterministicExternal.lean`)
  `LeanCodegenTest.InternalCalls.LeanCodegen.CompCert.V318.ClightSemantics.CallsState.step,
  `LeanCodegen.CompCert.V318.ClightSemantics.CallsState.step_unique,
  `LeanCodegen.CompCert.V318.ClightSemantics.Continuation.sizeOf_le_rebase,
  `LeanCodegen.CompCert.V318.ClightSemantics.Continuation.call_rebase_ne,
  -- the four theorems for a set closed under internal calls, restated in the tests
  -- (the instances with no external function of the forms of `Source/ClaimExternal.lean`)
  `LeanCodegenTest.InternalCalls.LeanCodegen.Source.Claim.clightSystem_deterministic_of_callsClosed,
  `LeanCodegenTest.InternalCalls.LeanCodegen.Source.Claim.clightSystem_ends_of_callsSteps,
  `LeanCodegenTest.InternalCalls.LeanCodegen.Source.Claim.totalCorrect_of_callsClosed_values,
  `LeanCodegenTest.InternalCalls.LeanCodegen.Source.Claim.totalCorrect_of_callsClosed,
  `LeanCodegen.Source.Claim.callsClosed_of_definitions,
  -- bodies that call internal functions (`evalArgs?`, `CallsReturn` and its soundness, `computes_of_callsReturn`); level 3 from `Computes` across calls
  `LeanCodegen.Runtime.Header.Inline.evalArgs?,
  `LeanCodegen.Runtime.Header.Inline.evalArgs?_sound,
  `LeanCodegen.Runtime.Header.Inline.CallTarget,
  `LeanCodegen.Runtime.Header.Inline.CallsReturn,
  `LeanCodegen.Runtime.Header.Inline.CallsReturn.steps,
  `LeanCodegen.Runtime.Header.Inline.computes_of_callsReturn,
  `LeanCodegen.Tactic.Header.totalCorrect_of_computes_callsClosed,
  -- ground statics (m_rc = 0), lean_mark_persistent and closed constants (lean_obj_once)
  -- on the source side
  `LeanCodegen.Runtime.HeapObject.groundString,
  `LeanCodegen.Runtime.HeapObject.groundString_references,
  `LeanCodegen.Runtime.HeapObject.groundString_valid,
  `LeanCodegen.Runtime.GroundStaticRead,
  `LeanCodegen.Runtime.GroundStaticRead.deterministic,
  `LeanCodegen.Runtime.GroundStaticRead.uncounted,
  `LeanCodegen.Runtime.Primitives.withGroundStatics,
  `LeanCodegen.Runtime.Primitives.withGroundStatics_call_other,
  `LeanCodegen.Runtime.Payload.persistentChildren?,
  `LeanCodegen.Runtime.MarkPersistentStep,
  `LeanCodegen.Runtime.MarkPersistentRun,
  `LeanCodegen.Runtime.MarkPersistent,
  `LeanCodegen.Runtime.MarkPersistentStep.preserves_wellFormed,
  `LeanCodegen.Runtime.MarkPersistentRun.preserves_wellFormed,
  `LeanCodegen.Runtime.LiteralEvaluation.markPersistent_string,
  `LeanCodegen.Runtime.State.Persistent,
  `LeanCodegen.Runtime.MarkPersistentStep.preserves_persistent,
  `LeanCodegen.Runtime.MarkPersistentRun.preserves_persistent,
  `LeanCodegen.Runtime.MarkPersistent.persistent,
  `LeanCodegen.Runtime.ClosedConstantRead,
  `LeanCodegen.Runtime.ClosedConstantRead.persistent,
  -- counted source runs of projections and reference-count instructions as ghost runs
  -- and as runs of the erasure (Simulation/Concrete/Heap/Ghost.lean)
  `LeanCodegen.Runtime.HeapObject.withReferences_eq_self,
  `LeanCodegen.Runtime.State.CountErasure,
  `LeanCodegen.Runtime.State.CountErasure.refl,
  `LeanCodegen.Runtime.State.CountErasure.trans,
  `LeanCodegen.Runtime.State.CountErasure.read,
  `LeanCodegen.Runtime.State.CountErasure.write,
  `LeanCodegen.Runtime.State.CountErasure.replaceReferences,
  `LeanCodegen.Runtime.State.CountErasure.eraseObject,
  `LeanCodegen.Runtime.Increment.countErasure,
  `LeanCodegen.Runtime.SynchronousReleaseStep.countErasure,
  `LeanCodegen.Runtime.SynchronousRelease.countErasure,
  `LeanCodegen.Runtime.ConstructorReleaseField.countErasure_away,
  `LeanCodegen.Runtime.ConstructorReleaseFields.countErasure_away,
  `LeanCodegen.Runtime.ConstructorReleaseFields.countErasure_eraseObject,
  `LeanCodegen.Runtime.ReferenceDecrement.countErasure,
  `LeanCodegen.Runtime.DeleteObject.countErasure,
  `LeanCodegen.Runtime.ObjectProjection.of_countErasure,
  `LeanCodegen.Simulation.Concrete.Heap.CountErasable,
  `LeanCodegen.Simulation.Concrete.Heap.CountErasable.ghost,
  `LeanCodegen.Simulation.Concrete.Heap.CountErasable.eraseRC,
  -- counted calls at the call sites of a module whose callees are counted runs
  -- (Simulation/Concrete/Heap/ModuleCall.lean)
  `LeanCodegen.Simulation.Concrete.Heap.CountErasable.of_withCall,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountedRunReady.countErasable,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountedCallee,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountedCallees,
  -- the `long` word of `USize` sums, products and differences below 2^32 (readback
  -- equations of `USize` results, Tactic/Codegen/Total.lean)
  `LeanCodegen.Source.Claim.usize_toUInt64_add_of_lt,
  `LeanCodegen.Source.Claim.usize_toUInt64_mul_of_lt,
  `LeanCodegen.Source.Claim.usize_toUInt64_sub_of_le,
  -- generated bodies that call internal functions: variables in memory across
  -- calls and assignments, pending statements (Runtime/Header/Inline/CallSite.lean)
  `LeanCodegen.Runtime.Header.Inline.setVariable,
  `LeanCodegen.Runtime.Header.Inline.FrameMemory,
  `LeanCodegen.Runtime.Header.Inline.FrameMemory.evalVar,
  `LeanCodegen.Runtime.Header.Inline.FrameMemory.preserved,
  `LeanCodegen.Runtime.Header.Inline.FrameMemory.assign,
  `LeanCodegen.Runtime.Header.Inline.pendingContinuation,
  `LeanCodegen.Runtime.Header.Inline.pendingContinuation_callContinuation,
  -- the call route of certify (`f.codegen.total` for bodies that call functions of
  -- the C file): the premises of a call and a return built node by node
  -- (Runtime/Header/Inline/CallSite.lean) and the closure of the calls over the certified
  -- targets (Tactic/Header/ClaimCalls.lean)
  `LeanCodegen.Runtime.Header.Inline.evalArgs?_cons_of,
  `LeanCodegen.Runtime.Header.Inline.execStmt?_return_of_cast,
  `LeanCodegen.Tactic.Header.callTargetsAccept,
  `LeanCodegen.Tactic.Header.TargetsMember,
  `LeanCodegen.Tactic.Header.TargetsMember.mem,
  `LeanCodegen.Tactic.Header.callsClosed_of_targets,
  -- the CompCert 3.18 memory-model port (64-bit chunk alignment, the
  -- `Mem.loadv`/`Mem.storev` `Ptrofs.modulus` bound; CompCert/V318/Concrete/Memory/Basic.lean)
  `LeanCodegen.CompCert.V318.Concrete.Memory.chunkAlignment_eq_chunkSize,
  `LeanCodegen.CompCert.V318.Concrete.Memory.State.loadPointer,
  `LeanCodegen.CompCert.V318.Concrete.Memory.State.storePointer,
  `LeanCodegen.CompCert.V318.Concrete.Memory.aligned_eq_false_of_modulus_lt,
  `LeanCodegen.CompCert.V318.Concrete.Memory.State.loadPointer_eq,
  `LeanCodegen.CompCert.V318.Concrete.Memory.State.storePointer_eq,
  -- join declarations and jumps in the framed recursion at a Clight tail and a lexical root
  -- (Simulation/Concrete/Jump/Framed.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.FramedLocatedRecursiveOn,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.FramedLocatedRecursiveOn.anchor,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.FramedLocatedRecursiveOn.joinPoint,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.JumpPreserves,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.jumpPreserves_true,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.JumpStructuralEnvironment.framedJumpRecursiveOnAt,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedRoot.body_of_framedLocatedRecursiveOnAt,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.EmittedFunctionSpineJoinOrigins.ofSingleJoin,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.JumpStructuralEnvironment.ofSpineJoinOrigins,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.mapM_ok_mem,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ParameterVariableData.nonempty,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.DeclaredJoinOnSpine.parametersResolverReady,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.DeclaredJoinOnSpine.declareVariables_mem,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.declareVariables_ok_of_emitCode,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.EmittedFunctionSectionMember.parameterOrigin,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.EmittedFunctionSectionMember.joinParameterOrigin,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.EmittedFunctionSpineJoinOrigins.ofCertifiedSingleJoin,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LexicalSpine.declaredJoinOnSpine_of_joinsOnSpine,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.JoinHistory.declares_of_lookup,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.EmittedFunctionSectionMember.joinParameterOrigins_of_joinsOnSpine,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.declareVariables_let_inversion,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.declareVariables_jp_inversion,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.EmittedFunctionSectionMember.variableOrigins_of_joinsOnSpine,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.EmittedFunctionSpineJoinOrigins.ofCertifiedJoinsOnSpine,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CodeJoinFree.check_sound,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CodeJoinFree.checkCases_sound,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CodeJoinFree.checkAlts_sound,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CodeJoinFree.checkAltList_sound,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CodeJoinFree.checkAlt_sound,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CodeJoinsOnSpine.check_sound,
  -- count floors that an increment raises (`CountsAtLeast`); counted runs whose
  -- `inc` raises the floor of its local (Simulation/Concrete/Heap/AtLeast.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountsAtLeast,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountsAtLeast.raiseFloor,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountsAtLeast.lowerFloor,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountsAtLeast.mono,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountsAtLeast.countsAbove,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountsAtLeast.write,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountsAtLeast.write_of_eq_zero,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountsAtLeast.replaceObject,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountsAtLeast.increment_keep,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountsAtLeast.increment,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountsAtLeast.lowerFloor_le,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountsAtLeast.decrementNonfinal,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ParametersAtLeast,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ParametersAtLeast.zero,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountsAtLeast.bindParams,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountsAtLeast.bindParams_enter,
  -- the call-site data of counted declarations, counted runs with calls of them
  -- and their transports (Simulation/Concrete/Heap/ModuleCallRec.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountedSignature,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountedSignature.releases,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountedSignature.functions,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountedCallRunReady,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountedCallRunReady.ofCountedRunReady,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.decrementRefinement_withCall,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountedCallRunReady.withCall,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountedModule,
  -- the counted call let, from the callee's counted run, and its instance for
  -- the counted callees of a module (Simulation/Concrete/Heap/CallLet.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LetCallOutcome.countsReady_of_callMemory,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedCallLetRecursive_of_lowering,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedCallLetRecursive,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ParametersAtLeast.of_evalArgs,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountedCallees.countedClightCallRun_of_closedCall,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedCalleeLetRecursive,
  -- the counts after a closed call of a counted callee (the drop bound
  -- `CountsDropWithin`) and the counted call let at count floors
  -- (Simulation/Concrete/Heap/CallFloor.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountsDropWithin,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountsDropWithin.mono,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountsDropWithin.write_of_eq_zero,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountsDropWithin.write_of_le,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountsDropWithin.bindParams,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountsDropWithin.bindParams_enter,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountsDropWithin.increment,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountsDropWithin.decrementNonfinal,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountedCallees.countsAtLeast_of_closedCall,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountedSignature.floor_le_releases,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountedCallees.countsAtLeast_after_callLet,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedCalleeLetRecursive_countsAtLeast,
  -- counted call runs (`CountedCallRuns`), their instance for the closed calls of
  -- call-free counted callees, and the counted simulation of bodies with counted calls
  -- (Simulation/Concrete/Heap/CallRun.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountedCallee.toSignature,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountedCallRuns,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountedCallRunReady.countedReturnRecursive,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.lower_countedCallClightCallRun,
  -- counted runs and closed calls of counted callees as runs and closed calls of
  -- the erasure `Source.eraseRC` (Simulation/Concrete/Heap/CountedErase.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountedRunReady.eraseRC,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountedCallees.eraseRC_of_closedCall,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountedCallees.countedClightCallRun_eraseRC_of_closedCall,
  -- the count drop bound per address (`CountsDropWithin`, `entryBound`), the calls
  -- that drop counts within it (`CallsDropWithin`), the counted runs with such calls that keep it,
  -- and the closed calls of counted callees (Simulation/Concrete/Heap/CallFloor.lean, CallRun.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountsDropWithin.call,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountsDropWithin.entryBound,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountsDropWithin.one_le_entryBound,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountsDropWithin.le_entryBound,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountsDropWithin.entryBound_cases,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountsDropWithin.entryBound_le,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountsAtLeast.call,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.EvalArgs.exists_read,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CallsDropWithin,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountedCallRunReady.countsDropWithin,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountedCallees.countsDropWithin_of_closedCall,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountedCallRuns.counts,
  -- the closed calls of a counted module drop counts within their entry bounds and
  -- are counted call runs (Simulation/Concrete/Heap/ModuleRun.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountedModule.callsDropWithin,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountedModule.countedCallRuns,
  -- calls that keep shapes (`CallsKeepShapes`), the counted runs with such calls that
  -- keep shapes, and the heap boundary through the closed calls of a counted module
  -- (Simulation/Concrete/Heap/ModuleBoundary.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CallsKeepShapes,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountedCallRunReady.returnShaped,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountedModule.callsKeepShapes,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountedModule.heapBoundary_of_closedCall,
  -- the counted `UInt32` unbox `let` (Simulation/Concrete/Heap/Unbox.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedUnboxUInt32LetRecursive,
  -- counted callees as a counted module (Simulation/Concrete/Heap/CalleesModule.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountedCallees.countedModule,
  -- the lean.h object structures as Clight composites with their CompCert layouts
  -- (ToClight/LP64.lean) and the projection header's layouts (Runtime/Concrete/Layout.lean); the
  -- initializers of ground static objects and pointers (ToClight/Ground.lean), aligned, with
  -- their addresses resolved by the lowered translation unit (ToClight/Function.lean,
  -- Program/InitMem.lean); a repeated function declaration lowered once (ToClight/Function.lean);
  -- the byte readback of byte globals in the initial memory (Program/InitMem.lean) and of the
  -- ground string objects of a certificate, and the pointer of an address global to its target
  -- (Program/GroundStatic.lean)
  -- Program/InitMem.lean)
  `LeanCodegen.EmitC.LP64ClightContext.objectCompositeSizes,
  `LeanCodegen.EmitC.LP64ClightContext.objectMemberOffsets,
  `LeanCodegen.EmitC.ConcreteTypeLayout.Projection.ctorComposite_eq_objects,
  `LeanCodegen.EmitC.ConcreteTypeLayout.Projection.lp64ObjectsEnvironment_ctor,
  `LeanCodegen.EmitC.ToClight.objectInitializer?_eq_some,
  `LeanCodegen.EmitC.ToClight.lowerTranslationUnit_addressesResolved,
  `LeanCodegen.CompCert.V318.Concrete.Global.translationUnitGlobalInitializersReady_of_aligned,
  `LeanCodegen.CompCert.V318.Concrete.Global.lp64ClightContext_initializersAligned,
  `LeanCodegen.CompCert.V318.Concrete.Global.assemble_findSymbol_of_mem_lowered,
  `LeanCodegen.EmitC.ToClight.mem_of_redeclares,
  `LeanCodegen.CompCert.V318.Concrete.Global.allocateGlobal_bytesReadback,
  `LeanCodegen.CompCert.V318.Concrete.Global.allocateGlobals_bytesReadback,
  `LeanCodegen.CompCert.V318.Concrete.Global.initialMemory_bytesReadback,
  `LeanCodegen.EmitC.Program.lp64ClightContext_lowerGlobalDefinition_byteGlobal,
  `LeanCodegen.EmitC.Program.Certificate.groundStringObject_bytesReadback,
  `LeanCodegen.CompCert.V318.Concrete.Global.allocateGlobal_load_addressOf,
  `LeanCodegen.CompCert.V318.Concrete.Global.initialMemory_load_addressOf,
  `LeanCodegen.EmitC.Program.lp64ClightContext_lowerGlobalDefinition_addressOf,
  `LeanCodegen.EmitC.Program.Certificate.addressGlobal_load,
  `LeanCodegen.EmitC.Program.Certificate.groundStringPointer_bytesReadback,
  -- the entry readiness and the body facts of a generated callee, apart
  -- (EndToEnd/Closing/Callee.lean)
  `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady,
  `LeanCodegen.EndToEnd.Closing.Input.of_calleeEntryChecks,
  `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.calleeEntry,
  `LeanCodegen.EndToEnd.Closing.Input.CalleeBody,
  `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.callee,
  `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.bodiesRefine,
  `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.callRefines,
  `LeanCodegen.EndToEnd.Closing.Input.CalleeReady.calleeBody,
  -- the bodies of the line route and its closing theorem
  -- (EndToEnd/Closing/Line.lean)
  `LeanCodegen.EndToEnd.Closing.typeReady_of_typeCheck,
  `LeanCodegen.EndToEnd.Closing.signatureTypesReady_of_signatureCheck,
  `LeanCodegen.EndToEnd.Closing.contextCoversGlobals_lineGlobals,
  `LeanCodegen.EndToEnd.argsReady_of_argumentsCheck,
  `LeanCodegen.EndToEnd.Closing.letReady_of_lineValueCheck,
  `LeanCodegen.EndToEnd.Closing.selfCallReady_of_lineValueCheck,
  `LeanCodegen.EndToEnd.Closing.localPartialApplicationReady_of_lineValueCheck,
  `LeanCodegen.EndToEnd.Closing.lineCheckAlternativeList_mem,
  `LeanCodegen.EndToEnd.Closing.LineReady,
  `LeanCodegen.EndToEnd.Closing.LineReady.constructorReady_of_lineCheckAlternative,
  `LeanCodegen.EndToEnd.Closing.LineReady.of_lineCheck,
  `LeanCodegen.EndToEnd.Closing.LineReady.of_lineCheckAlternativeList,
  `LeanCodegen.EndToEnd.Closing.LineReady.of_lineCheckAlternative,
  `LeanCodegen.EndToEnd.Closing.LineReady.emitJoinPoints_eq,
  `LeanCodegen.EndToEnd.Closing.LineReady.selfCallsReady,
  `LeanCodegen.EndToEnd.Closing.LineReady.localPartialApplicationsReady,
  `LeanCodegen.EndToEnd.Closing.LineReady.codeReady,
  `LeanCodegen.EndToEnd.Closing.LineReady.codeReady_parameters,
  `LeanCodegen.EndToEnd.Closing.Input.LineCalleeReady,
  `LeanCodegen.EndToEnd.Closing.Input.of_lineCalleeCheck,
  `LeanCodegen.EndToEnd.Closing.Input.of_lineCalleeCheck_of_evaluation_eq,
  `LeanCodegen.EndToEnd.Closing.Input.LineCalleeReady.calleeBody,
  `LeanCodegen.EndToEnd.Closing.Input.LineCalleeReady.callee,
  `LeanCodegen.EndToEnd.Closing.Input.LineCalleeReady.callRefines,
  -- the join-body invariant under every join environment that extends a
  -- syntactic one (Simulation/Concrete/Jump/Bodies.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.JoinEnv.Extends,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.JoinEnv.Extends.empty,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.JoinEnv.Extends.trans,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.JoinEnv.Extends.insert,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.JoinEnv.Extends.insert_of_fresh,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.JoinEnv.Extends.lookup,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.FramedLocatedRecursiveUnder,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.FramedJoinBodies,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.FramedLocatedRecursiveUnder.mono,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.FramedLocatedRecursiveUnder.of_forall,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.FramedLocatedRecursiveUnder.recursiveOnAt_of_empty,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.FramedJoinBodies.empty,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.FramedJoinBodies.of_callContinuation_eq,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.FramedJoinBodies.insert,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.FramedLocatedRecursiveUnder.joinPoint,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.FramedLocatedRecursiveUnder.joinPoint_of_body,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.FramedLocatedRecursiveUnder.jump,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.FramedLocatedRecursiveUnder.scalarIf,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.FramedLocatedRecursiveUnder.scalarLiteralLet,
  -- the count erasure across call frames, argument evaluation, parameter binding and
  -- the concrete unbox, call-erasable code (`CallErasable`) and the erasure of its runs and closed
  -- calls (Simulation/Concrete/Heap/Ghost.lean); counted runs as call-erasable code and the erasure
  -- of the closed calls of a counted module (Simulation/Concrete/Heap/CountedErase.lean)
  `LeanCodegen.Runtime.State.CountErasure.enter,
  `LeanCodegen.Runtime.State.CountErasure.leave,
  `LeanCodegen.Runtime.State.CountErasure.evalArg,
  `LeanCodegen.Runtime.State.CountErasure.evalArgs,
  `LeanCodegen.Runtime.State.CountErasure.bindParams,
  `LeanCodegen.Runtime.UnboxEvaluation.of_countErasure,
  `LeanCodegen.Simulation.Concrete.Heap.CallErasable,
  `LeanCodegen.Simulation.Concrete.Heap.CallErasable.eraseRC,
  `LeanCodegen.Simulation.Concrete.Heap.CallErasable.eraseRC_of_closedCall,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountedRunReady.callErasable,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountedCallRunReady.callErasable,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountedModule.eraseRC_of_closedCall,
  -- Clight determinism and level 3 across internal calls and functional external
  -- calls (CompCert/V318/Semantics/DeterministicExternal.lean, Source/ClaimExternal.lean), storing
  -- back a loaded integer (CompCert/V318/Concrete/Memory/StoreLoad.lean) and the functional
  -- reference-count increments (Simulation/Concrete/Layers/RefCountFunctional.lean)
  -- reference-count calls, the cold release included
  -- (Simulation/Concrete/Layers/RefCountFunctional.lean)
  `LeanCodegen.CompCert.V318.ClightSemantics.CallsClosed.externalCallsClosed,
  `LeanCodegen.CompCert.V318.ClightSemantics.ExternalCallsState.step,
  `LeanCodegen.CompCert.V318.ClightSemantics.ExternalCallsState.step_unique,
  `LeanCodegen.Source.Claim.clightSystem_deterministic_of_externalCallsClosed,
  `LeanCodegen.Source.Claim.clightSystem_ends_of_externalCallsSteps,
  `LeanCodegen.Source.Claim.totalCorrect_of_externalCallsClosed_values,
  `LeanCodegen.Source.Claim.totalCorrect_of_externalCallsClosed,
  `LeanCodegen.Source.Claim.externalCallsClosed_of_definitions,
  `LeanCodegen.CompCert.V318.Concrete.Memory.State.store_int32_of_load,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.IncrementMemory.functional,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.FieldDrop.functional,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.FieldDrops.functional,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.ConstructorRelease.functional,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.Cascade.functional,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.ColdRelease.functional,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.Call.functional,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.externalsFunctional_extend,
  -- (Simulation/Concrete/Heap/ModuleBoundary.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.HeapImage.sourceFrom_heap,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ImageArguments,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ImageArguments.sources,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ImageArguments.targets,
  `LeanCodegen.Simulation.Concrete.Heap.HeapBoundary.of_heapImage,
  `LeanCodegen.Simulation.Concrete.Heap.HeapBoundary.of_imageArguments,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountedModule.heapBoundary_of_imageArguments,
  -- the counted top-level call `CountedClightCallReturn`
  -- (Simulation/Concrete/Heap/Call.lean, Run.lean, CallRun.lean) and the top-level counted calls
  -- of a counted module (Simulation/Concrete/Heap/ModuleRun.lean, ModuleBoundary.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountedClightCallReturn,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountedClightCallReturn.callRun,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountedClightCallRun.callReturn,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountedClightCallReturn.returning,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountedClightCallReturn.of_countedReturnRecursive,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.lower_countedCallClightCallReturn,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountedModule.countedCallReturns,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountedModule.returning_of_imageArguments,
  -- counted modules with scalar results as claims
  -- (Simulation/Concrete/Heap/ModuleClaim.lean) and `ExternalCallsClosed` from named definitions
  -- (Source/ClaimExternal.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.BlockAllocation.ValueRelation.eq_scalarValue,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountedSignature.PlacedInputs,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountedSignature.PlacedInputs.inputs,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountedModule.returnsCorrectly_of_imageArguments,
  `LeanCodegen.Source.Claim.typeBeq,
  `LeanCodegen.Source.Claim.typesBeq,
  `LeanCodegen.Source.Claim.eq_of_typeBeq,
  `LeanCodegen.Source.Claim.namedFundef,
  `LeanCodegen.Source.Claim.lookup_of_namedFundef,
  `LeanCodegen.Source.Claim.namedCallee,
  `LeanCodegen.Source.Claim.NamedFunctions,
  `LeanCodegen.Source.Claim.namesClosedCheck,
  `LeanCodegen.Source.Claim.externalCallsClosed_of_names,
  -- the ownership checker of the final impure LCNF (Source/Ownership/Check.lean,
  -- Tactic/Ownership/Search.lean), `State.Covers` and its preservation by the synchronous
  -- release (Runtime/Ownership.lean), and the relation between logical and counted runs
  -- (Source/Ownership/Invariant.lean)
  -- Tactic/Ownership/Search.lean) and `State.Covers` (Runtime/Ownership.lean)
  `LeanCodegen.Runtime.State.Covers,
  `LeanCodegen.Runtime.State.OwnershipBalanced.covers,
  `LeanCodegen.Runtime.SynchronousReleaseStep.final_has_no_other_owners_of_covers,
  `LeanCodegen.Source.Ownership.checkCodeWithFuel,
  `LeanCodegen.Source.Ownership.checkCode,
  `LeanCodegen.Source.Ownership.checkDecl,
  `LeanCodegen.Source.Ownership.check,
  `LeanCodegen.Tactic.Ownership.search,
  `LeanCodegen.Runtime.ownedAddressCount_replicate_heap,
  `LeanCodegen.Runtime.ownedAddressCount_pos_of_mem,
  `LeanCodegen.Runtime.State.surplusCount,
  `LeanCodegen.Runtime.State.surplusCount_of_lookup,
  `LeanCodegen.Runtime.State.surplusUpTo,
  `LeanCodegen.Runtime.State.ownedAddressCount_surplusUpTo,
  `LeanCodegen.Runtime.State.Covers.ownershipBalanced_surplus,
  `LeanCodegen.Runtime.State.OwnershipBalanced.covers_of_append,
  `LeanCodegen.Runtime.SynchronousRelease.preserves_covers,
  `LeanCodegen.Runtime.SynchronousRelease.heap_isSome_of_ownershipBalanced,
  `LeanCodegen.Runtime.SynchronousRelease.heap_isSome_of_covers,
  `LeanCodegen.Runtime.ownedAddressCount_replicate,
  `LeanCodegen.Runtime.Increment.exists_of_heap_isSome,
  `LeanCodegen.Source.Ownership.Invariant.Rel,
  `LeanCodegen.Source.Ownership.Invariant.Entry,
  `LeanCodegen.Source.Ownership.Invariant.Rel.refl,
  `LeanCodegen.Source.Ownership.Invariant.Entry.refl,
  `LeanCodegen.Source.Ownership.Invariant.Rel.read,
  `LeanCodegen.Source.Ownership.Invariant.Rel.evalArgs,
  `LeanCodegen.Source.Ownership.Invariant.Entry.write,
  `LeanCodegen.Source.Ownership.Invariant.Entry.bindParams,
  `LeanCodegen.Source.Ownership.Invariant.Rel.objectProjection,
  `LeanCodegen.Source.Ownership.Invariant.Rel.caseTag?_eq,
  `LeanCodegen.Source.Ownership.Invariant.Rel.allocate,
  `LeanCodegen.Source.Ownership.Invariant.Entry.increment,
  `LeanCodegen.Source.Ownership.Invariant.Entry.release,
  `LeanCodegen.Source.Ownership.Invariant.Entry.decrement,
  `LeanCodegen.Source.Ownership.Invariant.Entry.exec_return,
  `LeanCodegen.Source.Ownership.Invariant.Entry.exec_objectProjection,
  `LeanCodegen.Source.Ownership.Invariant.Entry.exec_cases,
  `LeanCodegen.Source.Ownership.Invariant.Entry.exec_jump,
  `LeanCodegen.Source.Ownership.Invariant.Entry.exec_increment,
  `LeanCodegen.Source.Ownership.Invariant.Entry.exec_decrement,
  `LeanCodegen.Source.Ownership.Invariant.PresentValue,
  `LeanCodegen.Source.Ownership.Invariant.Present,
  `LeanCodegen.Source.Ownership.Invariant.Fragment,
  `LeanCodegen.Source.Ownership.Invariant.PresentValue.increment,
  `LeanCodegen.Source.Ownership.Invariant.Present.increment,
  `LeanCodegen.Source.Ownership.Invariant.Present.write,
  `LeanCodegen.Source.Ownership.Invariant.Present.bindParams,
  `LeanCodegen.Source.Ownership.Invariant.Present.evalArgs,
  `LeanCodegen.Source.Ownership.Invariant.Present.objectProjection,
  `LeanCodegen.Source.Ownership.Invariant.Lifted,
  `LeanCodegen.Source.Ownership.Invariant.Lifted.append,
  `LeanCodegen.Source.Ownership.Invariant.Entry.lift,
  `LeanCodegen.Source.Ownership.Invariant.presentCountUpTo,
  `LeanCodegen.Source.Ownership.Invariant.presentCountUpTo_insert,
  `LeanCodegen.Source.Ownership.Invariant.presentCountUpTo_erase_le,
  `LeanCodegen.Source.Ownership.Invariant.presentCountUpTo_erase_lt,
  `LeanCodegen.Source.Ownership.Invariant.heapOwnedCount_pos_of_mem,
  `LeanCodegen.Source.Ownership.Invariant.PresentValue.mono,
  `LeanCodegen.Source.Ownership.Invariant.PresentValue.eraseObject,
  `LeanCodegen.Source.Ownership.Invariant.Releasable,
  `LeanCodegen.Source.Ownership.Invariant.Releasable.step_of_heap,
  `LeanCodegen.Source.Ownership.Invariant.Releasable.exists_release,
  `LeanCodegen.Source.Ownership.Invariant.Entry.exists_decrement,
  `LeanCodegen.Runtime.ownedAddressCount_perm,
  `LeanCodegen.Source.Ownership.Invariant.Entry.perm,
  `LeanCodegen.Source.Ownership.Invariant.Final,
  `LeanCodegen.Source.Ownership.Invariant.Entry.lift_final,
  `LeanCodegen.Source.Ownership.Invariant.ChildrenPresent,
  `LeanCodegen.Source.Ownership.Invariant.ChildrenPresent.increment,
  `LeanCodegen.Source.Ownership.Invariant.ChildrenPresent.write,
  `LeanCodegen.Source.Ownership.Invariant.ChildrenPresent.bindParams,
  `LeanCodegen.Source.Ownership.Invariant.Lifted.perm,
  `LeanCodegen.Source.Ownership.Invariant.filterMap_read_write,
  `LeanCodegen.Source.Ownership.Invariant.FragmentFinal,
  `LeanCodegen.Source.Ownership.Invariant.Entry.lift_fragmentFinal,
  `LeanCodegen.Source.Ownership.Invariant.Entry.lift_fragmentFinal_closeCalls,
  `LeanCodegen.Runtime.RefCount.eq_uncounted_or_final_or_decrementNonfinal,
  -- one functional generated runtime (Simulation/Concrete/Data/GeneratedRuntime.lean),
  -- `lean_del_object` on constructors (Layers/RefCount.lean) and the dispatcher as its instance
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.ConstructorFree,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.ConstructorFree.functional,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.ofNat_inj_of_lt,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.Call.payload,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ConstructorAllocationMemory.functional,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ConstructorRuntimeLayer.Call.functional,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer.Call.functional,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedRuntime,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedRuntime.Payload,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedRuntime.ExcludesOn,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedRuntime.externalsFunctional,
  `LeanCodegen.EndToEnd.dispatcher_eq_generatedRuntime,
  `LeanCodegen.EndToEnd.excludesOn_empty,
  `LeanCodegen.EndToEnd.externalsFunctional_dispatcher,
  -- the counted calls without floors and their knot (Heap/CountedCalls.lean) and the counted
  -- switch (Heap/Run.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CallSignature,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.HeadroomFits,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountedCalls,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountedBody,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountedBody.of_countedReturnRecursive,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountedBodies,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountedBodies.empty,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedSignatureLetRecursive,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedScalarSwitchRecursive,
  -- the counted scalar literal let (Heap/Run.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountsReady.assignLocation,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedScalarLiteralLetRecursive,
  -- the counted box let (Heap/CountedSet.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountsReady.box,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedBoxLetRecursive,
  -- the final `lean_dec_ref` step at every result relation (Data/Release.lean) and the counted
  -- final release with no floor (Heap/CountedRelease.lean)
  -- the final `lean_dec_ref` and `lean_dec` steps at every result relation (Data/Release.lean)
  -- and their counted final releases with no floor (Heap/CountedRelease.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.exists_finalDecRefStep,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedDecReleaseRecursive,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.exists_finalDecStep,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedCheckedDecReleaseRecursive,
  -- the non-final `lean_dec_ref` and `lean_dec` steps with no floor (Heap/Run.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedDecSharedRecursive,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedCheckedDecSharedRecursive,
  -- the restated runtime constants equal those generated from lean.h
  -- (Runtime/Header/ConstantsAgree.lean)
  `LeanCodegen.LeanHeader.runtimeLimits_lean64,
  `LeanCodegen.LeanHeader.specialTag_encode,
  `LeanCodegen.LeanHeader.runtime_linearMarkMask,
  `LeanCodegen.LeanHeader.concrete_closureTag,
  `LeanCodegen.LeanHeader.closureMaxArgs_eq,
  `LeanCodegen.LeanHeader.rcModel_thresholds,
  `LeanCodegen.LeanHeader.smallNatLimitWord_toNat,
  `LeanCodegen.LeanHeader.layout_offsets,
  `LeanCodegen.LeanHeader.sizeFieldCarrier_eq,
  `LeanCodegen.LeanHeader.setHeaderTagOther_eq,
  `LeanCodegen.LeanHeader.objects_typeNames,
  `LeanCodegen.LeanHeader.objectCompositeSizes_eq,
  `LeanCodegen.LeanHeader.objectMemberOffsets_eq,
  -- Clight systems with the final memory (Source/Claim/Memory.lean,
  -- Source/ClaimExternal.lean)
  `LeanCodegen.Source.Claim.Outputs.comap,
  `LeanCodegen.Source.Claim.StepSystem.Projection,
  `LeanCodegen.Source.Claim.StepSystem.Projection.not_final_iff,
  `LeanCodegen.Source.Claim.StepSystem.Projection.ends,
  `LeanCodegen.Source.Claim.StepSystem.Projection.ends_inv,
  `LeanCodegen.Source.Claim.StepSystem.Projection.reaches,
  `LeanCodegen.Source.Claim.StepSystem.Projection.halts,
  `LeanCodegen.Source.Claim.StepSystem.Projection.deterministic,
  `LeanCodegen.Source.Claim.StepSystem.Projection.totalCorrect,
  `LeanCodegen.Source.Claim.clightMemorySystem,
  `LeanCodegen.Source.Claim.clightSystem_projection,
  `LeanCodegen.Source.Claim.clightMemoryRun,
  `LeanCodegen.Source.Claim.clightMemoryRun_of_clightRun,
  `LeanCodegen.Source.Claim.ReturnsCorrectly.memory,
  `LeanCodegen.Source.Claim.memoryOutputs,
  `LeanCodegen.Source.Claim.clightMemorySystem_deterministic_of_externalCallsClosed,
  `LeanCodegen.Source.Claim.clightMemorySystem_ends_of_externalCallsSteps,
  `LeanCodegen.Source.Claim.totalCorrect_of_externalCallsClosed_memory,
  -- Level 3 from a closed call's refinement (Semantics/Unrebase.lean,
  -- Source/Claim/ClosedCall.lean)
  `LeanCodegen.CompCert.V318.ClightSemantics.Continuation.isCall_of_rebase,
  `LeanCodegen.CompCert.V318.ClightSemantics.Step.unrebase,
  `LeanCodegen.CompCert.V318.ClightSemantics.Steps.unrebase,
  `LeanCodegen.CompCert.V318.ClightSemantics.Steps.returning_of_callReturn,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClightCallRun.returning,
  `LeanCodegen.Source.Claim.CallSource,
  `LeanCodegen.Source.Claim.CallSource.Enters,
  `LeanCodegen.Source.Claim.CallSource.ReadsBack,
  `LeanCodegen.Source.Claim.ClosedCallClaim,
  `LeanCodegen.Source.Claim.totalCorrect_of_callRuns,
  `LeanCodegen.Source.Claim.totalCorrect_of_closedCall,
  `LeanCodegen.Source.Claim.totalCorrect_of_closedCall_values,
  -- closed calls monotone in the effects of the model (Source/Closed/Effects.lean)
  `LeanCodegen.Source.Effects,
  `LeanCodegen.Source.Effects.Le,
  `LeanCodegen.RuntimeModel.effects,
  `LeanCodegen.RuntimeModel.withEffects,
  `LeanCodegen.Source.ExecResult.withEffects,
  `LeanCodegen.Source.evalArg_withEffects,
  `LeanCodegen.Source.evalArgs_withEffects,
  `LeanCodegen.Source.evalLet_mono_effects,
  `LeanCodegen.Source.bindParams_withEffects,
  `LeanCodegen.Source.exec_mono_effects,
  `LeanCodegen.Source.closedCall_mono_effects,
  -- representations of results at the source and in memory (Source/Claim/Represent.lean)
  `LeanCodegen.Source.Claim.Represent,
  `LeanCodegen.Source.Claim.MemRep,
  `LeanCodegen.Source.Claim.MemRep.outputs,
  `LeanCodegen.Source.Claim.Represent.Transports,
  `LeanCodegen.Source.Claim.CallSource.readsBack_of_transports,
  `LeanCodegen.Source.Claim.Represent.scalar,
  `LeanCodegen.Source.Claim.MemRep.scalar,
  `LeanCodegen.Source.Claim.scalar_transports,
  `LeanCodegen.Source.Claim.Represent.enum,
  `LeanCodegen.Source.Claim.MemRep.enum,
  `LeanCodegen.Source.Claim.enum_transports,
  `LeanCodegen.Source.Claim.taggedWord_injective,
  `LeanCodegen.Source.Claim.Represent.nat,
  `LeanCodegen.Source.Claim.MemRep.nat,
  `LeanCodegen.Source.Claim.nat_transports,
  `LeanCodegen.Source.Claim.FieldRep,
  `LeanCodegen.Source.Claim.Represent.ctor,
  `LeanCodegen.Source.Claim.MemRep.ctor,
  `LeanCodegen.Source.Claim.ctor_transports,
  -- level 3 for calls on scalar arguments (Source/Claim/ScalarCall.lean)
  `LeanCodegen.Source.Claim.totalCorrect_of_scalarCallRuns,
  `LeanCodegen.Source.Claim.closeCallsSummaries,
  `LeanCodegen.Source.Claim.closeCallsSummaries_sound,
  `LeanCodegen.Source.Claim.totalCorrect_of_closedSummaries,
  `LeanCodegen.Source.Claim.totalCorrect_of_closedBody,
  -- level 3 through the module route (Tactic/Codegen/Total.lean)
  `LeanCodegen.Source.Claim.bodiesScopedCheck,
  `LeanCodegen.Source.Claim.joinsScoped_of_bodiesScopedCheck,
  `LeanCodegen.Source.Claim.argumentsCasted_of_entryCheck,
  -- the module lowering theorem with refining primitive calls, the function map of
  -- a module linked with the header functions, and the call steps for every call `let` that is not
  -- a self tail call (Simulation/Concrete/Body/Callee.lean, Call/Module.lean, Call/Header.lean,
  -- Call/Let.lean, Body/Validate.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.lower_refines_of_callsRefine,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CallsRefine.mono,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CallsRefine.or,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Header.linkFunctions,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Header.linkFunctions_of_eq_some,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Header.linkFunctions_of_eq_none,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Header.callsRefine_linkFunctions,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.isTailCall_let_fap,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.BodyModule.checkCall_isTailCall_eq_false,
  -- the module route: a module member's refinement with the closed calls of the whole module, from
  -- the ready callees of the members (EndToEnd/Closing/Module.lean)
  `LeanCodegen.EndToEnd.ModuleCallRefines,
  `LeanCodegen.EndToEnd.Closing.moduleFunctions,
  `LeanCodegen.EndToEnd.Closing.moduleFunctions_eq_none,
  `LeanCodegen.EndToEnd.Closing.moduleFunctions_eq_none_of_mem_primNames,
  `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.readyCallee,
  `LeanCodegen.EndToEnd.Closing.Input.LineCalleeReady.readyCallee,
  `LeanCodegen.EndToEnd.Closing.moduleCallRefines,
  -- level 3 with the result read from the final memory: the readback of constructor
  -- allocations and boxings, images of results in memory, and the module route over
  -- clightMemorySystem (Source/Readback.lean, Source/Claim/ScalarCall.lean,
  -- Source/Claim/Image.lean, Source/Claim/ObjectCall.lean)
  `LeanCodegen.Source.Claim.boxSmall?_sound,
  `LeanCodegen.Source.Claim.Image.read?,
  `LeanCodegen.Source.Claim.Image.Holds,
  `LeanCodegen.Source.Claim.Image.holds_of_read,
  `LeanCodegen.Source.Claim.Encoding,
  `LeanCodegen.Source.Claim.MemRep.image,
  `LeanCodegen.Source.Claim.image_transports,
  `LeanCodegen.Source.Claim.Encoding.option,
  `LeanCodegen.Source.Claim.Encoding.prod,
  `LeanCodegen.Source.Claim.argumentsRelation_immediates,
  `LeanCodegen.Source.Claim.payloadExternals_of_namedFundefs,
  `LeanCodegen.Source.Claim.ClosedBody,
  `LeanCodegen.Source.Claim.ClosedBody.ofModuleCallRefines,
  `LeanCodegen.Source.Claim.totalCorrect_of_closedBody_memory,
  `LeanCodegen.Source.Claim.totalCorrect_of_closedBody_image,
  `LeanCodegen.Source.Claim.totalCorrect_of_moduleCallRefines_image_scalars,
  -- level 3 with the result read from the final memory in every generated runtime,
  -- the statement of the callee and line routes for a one-value, `Option` or product result, and
  -- its body profile (Source/Claim/ObjectCall.lean, Tactic/Body/Profile.lean)
  `LeanCodegen.Source.Claim.ClosedBody.ofModuleCallRefinesAt,
  `LeanCodegen.Source.Claim.totalCorrect_of_generatedRuntime_image,
  `LeanCodegen.Source.Claim.totalCorrect_of_generatedRuntime_image_scalars,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.BodyProfile.generatedRuntime,
  `LeanCodegen.Source.Claim.Encoding.nat,
  `LeanCodegen.Source.Claim.Encoding.uint8,
  `LeanCodegen.Source.Claim.Encoding.uint16,
  `LeanCodegen.Source.Claim.Encoding.uint32,
  `LeanCodegen.Source.Claim.Encoding.bool,
  -- the width-generic unsigned header theorems over `UIntType`, one tactic for every
  -- width (Tactic/Header/Unsigned.lean), and the zero-extension facts of `size_t` that it rewrites
  -- with (Tactic/Header/Word.lean)
  `LeanCodegen.Tactic.Header.UIntType.computes_add,
  `LeanCodegen.Tactic.Header.UIntType.computes_sub,
  `LeanCodegen.Tactic.Header.UIntType.computes_mul,
  `LeanCodegen.Tactic.Header.UIntType.computes_div,
  `LeanCodegen.Tactic.Header.UIntType.computes_mod,
  `LeanCodegen.Tactic.Header.UIntType.computes_land,
  `LeanCodegen.Tactic.Header.UIntType.computes_lor,
  `LeanCodegen.Tactic.Header.UIntType.computes_xor,
  `LeanCodegen.Tactic.Header.UIntType.computes_shiftLeft,
  `LeanCodegen.Tactic.Header.UIntType.computes_shiftRight,
  `LeanCodegen.Tactic.Header.UIntType.computes_complement,
  `LeanCodegen.Tactic.Header.UIntType.computes_neg,
  `LeanCodegen.Tactic.Header.UIntType.computes_decEq,
  `LeanCodegen.Tactic.Header.UIntType.computes_decLt,
  `LeanCodegen.Tactic.Header.UIntType.computes_decLe,
  `LeanCodegen.Tactic.Header.UIntType.computes_conversion,
  `LeanCodegen.Tactic.Header.USize.setWidth_toBitVec_inj,
  `LeanCodegen.Tactic.Header.USize.setWidth_toBitVec_eq_zero,
  `LeanCodegen.Tactic.Header.USize.setWidth_toBitVec_ult,
  `LeanCodegen.Tactic.Header.USize.setWidth_toBitVec_ule,
  -- and the signed header rows over the bits (Tactic/Header/Signed.lean) and the `Bool`
  -- conversions with a signed or identity body (Tactic/Header/Bool.lean)
  `LeanCodegen.Tactic.Header.Int8.computes_add,
  `LeanCodegen.Tactic.Header.Int8.computes_sub,
  `LeanCodegen.Tactic.Header.Int8.computes_mul,
  `LeanCodegen.Tactic.Header.Int8.computes_neg,
  `LeanCodegen.Tactic.Header.Int16.computes_add,
  `LeanCodegen.Tactic.Header.Int16.computes_sub,
  `LeanCodegen.Tactic.Header.Int16.computes_mul,
  `LeanCodegen.Tactic.Header.Int16.computes_neg,
  `LeanCodegen.Tactic.Header.Int32.computes_add,
  `LeanCodegen.Tactic.Header.Int32.computes_sub,
  `LeanCodegen.Tactic.Header.Int32.computes_mul,
  `LeanCodegen.Tactic.Header.Int32.computes_neg,
  `LeanCodegen.Tactic.Header.Int64.computes_add,
  `LeanCodegen.Tactic.Header.Int64.computes_sub,
  `LeanCodegen.Tactic.Header.Int64.computes_mul,
  `LeanCodegen.Tactic.Header.Int64.computes_neg,
  `LeanCodegen.Tactic.Header.Bool.computes_toUInt8,
  `LeanCodegen.Tactic.Header.Bool.computes_toInt8,
  `LeanCodegen.Tactic.Header.Bool.computes_toInt16,
  `LeanCodegen.Tactic.Header.Bool.computes_toInt32,
  `LeanCodegen.Tactic.Header.Bool.computes_toInt64,
  `LeanCodegen.Tactic.Header.Bool.toISize_toUSize_toNat,
  `LeanCodegen.Tactic.Header.Bool.computes_toISize,
  `LeanCodegen.Tactic.Header.Bool.computes_strictOr,
  `LeanCodegen.Tactic.Header.Bool.computes_strictAnd,
  -- and the signed conversions to `double` (Tactic/Header/Float.lean, LeanFloat.lean)
  `LeanCodegen.Tactic.Header.Float.computes_ofInt8,
  `LeanCodegen.Tactic.Header.Float.computes_ofInt16,
  `LeanCodegen.Tactic.Header.Float.computes_ofInt32,
  `LeanCodegen.Tactic.Header.Float.computes_ofInt64,
  `LeanCodegen.CompCert.V318.Concrete.Binary64.signed_cast_i8,
  `LeanCodegen.CompCert.V318.Concrete.Binary64.signed_cast_i16,
  `LeanCodegen.CompCert.V318.Concrete.Binary64.ofWord32_signed_int8,
  `LeanCodegen.CompCert.V318.Concrete.Binary64.ofWord32_signed_int16,
  `LeanCodegen.CompCert.V318.Concrete.Binary64.ofWord32_signed_int32,
  `LeanCodegen.CompCert.V318.Concrete.Binary64.ofWord64_signed_int64,
  `LeanCodegen.Tactic.Header.Int8.computes_toFloat,
  `LeanCodegen.Tactic.Header.Int16.computes_toFloat,
  `LeanCodegen.Tactic.Header.Int32.computes_toFloat,
  `LeanCodegen.Tactic.Header.Int64.computes_toFloat,
  `LeanCodegen.Tactic.Header.ISize.computes_toFloat,
  -- and the integer conversions to `float` (Tactic/Header/Generate/Float32.lean, LeanFloat32.lean)
  `LeanCodegen.CompCert.V318.Concrete.Binary32.ofWord32_unsigned_uint8,
  `LeanCodegen.CompCert.V318.Concrete.Binary32.ofWord32_unsigned_uint16,
  `LeanCodegen.CompCert.V318.Concrete.Binary32.ofWord32_unsigned,
  `LeanCodegen.CompCert.V318.Concrete.Binary32.ofWord64_unsigned,
  `LeanCodegen.CompCert.V318.Concrete.Binary32.ofWord64_unsigned_usize,
  `LeanCodegen.CompCert.V318.Concrete.Binary32.ofWord32_signed_int8,
  `LeanCodegen.CompCert.V318.Concrete.Binary32.ofWord32_signed_int16,
  `LeanCodegen.CompCert.V318.Concrete.Binary32.ofWord32_signed_int32,
  `LeanCodegen.CompCert.V318.Concrete.Binary32.ofWord64_signed_int64,
  `LeanCodegen.Tactic.Header.UInt8.computes_toFloat32,
  `LeanCodegen.Tactic.Header.UInt16.computes_toFloat32,
  `LeanCodegen.Tactic.Header.UInt32.computes_toFloat32,
  `LeanCodegen.Tactic.Header.UInt64.computes_toFloat32,
  `LeanCodegen.Tactic.Header.USize.computes_toFloat32,
  `LeanCodegen.Tactic.Header.Int8.computes_toFloat32,
  `LeanCodegen.Tactic.Header.Int16.computes_toFloat32,
  `LeanCodegen.Tactic.Header.Int32.computes_toFloat32,
  `LeanCodegen.Tactic.Header.Int64.computes_toFloat32,
  `LeanCodegen.Tactic.Header.ISize.computes_toFloat32,
  -- and the conversions between the signed types (Tactic/Header/SignedConversion.lean)
  `LeanCodegen.Tactic.Header.Int8.computes_toInt16,
  `LeanCodegen.Tactic.Header.Int8.computes_toInt32,
  `LeanCodegen.Tactic.Header.Int8.computes_toInt64,
  `LeanCodegen.Tactic.Header.Int16.computes_toInt8,
  `LeanCodegen.Tactic.Header.Int16.computes_toInt32,
  `LeanCodegen.Tactic.Header.Int16.computes_toInt64,
  `LeanCodegen.Tactic.Header.Int32.computes_toInt8,
  `LeanCodegen.Tactic.Header.Int32.computes_toInt16,
  `LeanCodegen.Tactic.Header.Int32.computes_toInt64,
  `LeanCodegen.Tactic.Header.Int64.computes_toInt8,
  `LeanCodegen.Tactic.Header.Int64.computes_toInt16,
  `LeanCodegen.Tactic.Header.Int64.computes_toInt32,
  -- the accepted isShared shape of ExpandResetReuse, the reset and reuse switches
  -- (Source/Ownership/Check.lean), and `State.CoversExcept`, `State.Covers` without the edges of
  -- the exclusive reuse cells (Runtime/ReuseCells.lean)
  `LeanCodegen.Source.Ownership.resetSwitchOf?,
  `LeanCodegen.Source.Ownership.resetSwitch,
  `LeanCodegen.Source.Ownership.reuseSwitchOf?,
  `LeanCodegen.Source.Ownership.reuseSwitch,
  `LeanCodegen.Runtime.Heap.ownedCountUpToExcept,
  `LeanCodegen.Runtime.Heap.ownedCountUpToExcept_nil,
  `LeanCodegen.Runtime.Heap.ownedCountUpToExcept_le,
  `LeanCodegen.Runtime.Heap.ownedCountUpToExcept_cons_of_le,
  `LeanCodegen.Runtime.Heap.ownedCountUpToExcept_cons,
  `LeanCodegen.Runtime.State.heapOwnedCountExcept,
  `LeanCodegen.Runtime.State.CoversExcept,
  `LeanCodegen.Runtime.State.Covers.coversExcept,
  `LeanCodegen.Runtime.ownedAddressCount_le_of_sublist,
  `LeanCodegen.Runtime.State.CoversExcept.moveCell,
  `LeanCodegen.Runtime.State.Covers.coversExcept_ownedField,
  -- the soundness of `certified_decide`: a decidable proposition from the level-(3)
  -- claim of its root and an observed run, or the level-(3) claim for `true`, or an existing run
  -- (the premise of the native mode's axiom) (Source/Decide.lean)
  -- claim of its root and an observed run, or the level-(3) claim for `true` (Source/Decide.lean)
  -- (a premise that nothing assumes)
  -- (Source/Decide.lean)
  `LeanCodegen.Source.Claim.PartialCorrect.eq_true_of_run,
  `LeanCodegen.Source.Claim.TotalCorrect.of_run_true,
  `LeanCodegen.Source.Claim.TotalCorrect.of_totalCorrect_true,
  -- `Holds` between the ownership checker's states and counted states, its
  -- preservation rule by rule, and the checker's acceptance at each construct
  -- (Source/Ownership/Holds.lean)
  `LeanCodegen.Source.Ownership.Invariant.checkCodeWithFuel_jump,
  `LeanCodegen.Source.Ownership.Invariant.tokensOf_filter_perm,
  `LeanCodegen.Source.Ownership.Invariant.Holds.filter,
  `LeanCodegen.Source.Ownership.Invariant.Holds.check_jump,
  -- the caller's side of a call under `Holds` and `Tracks`: `call` moves the
  -- tokens of the arguments at the owned positions to the frame (Source/Ownership/Holds.lean,
  -- Source/Ownership/Values.lean)
  `LeanCodegen.Source.Ownership.Invariant.consumeArgs_of_call,
  `LeanCodegen.Source.Ownership.Invariant.Holds.call,
  `LeanCodegen.Source.Ownership.Invariant.letValue_of_call,
  `LeanCodegen.Source.Ownership.Invariant.Holds.check_call,
  `LeanCodegen.Source.Ownership.Invariant.Tracks.call,
  -- persistent values in the frame keep `Holds`
  -- (Source/Ownership/Values.lean)
  `LeanCodegen.Runtime.ownedAddressCount_eq_zero_of_persistent,
  `LeanCodegen.Source.Ownership.Invariant.Holds.append_persistent,
  -- the entry kinds at a jump under `Tracks`: `Holds` for the variables of
  -- the site in the domain with their records in the entry state (Source/Ownership/Values.lean)
  `LeanCodegen.Source.Ownership.Invariant.tokens_eq_of_agrees,
  `LeanCodegen.Source.Ownership.Invariant.tokens_of_entryCheck,
  `LeanCodegen.Source.Ownership.Invariant.tokensOf_withEntry_perm,
  `LeanCodegen.Source.Ownership.Invariant.Holds.withEntry,
  `LeanCodegen.Source.Ownership.Invariant.Tracks.check_jump,
  -- binding the parameters of a join point under `Holds`: their tokens come
  -- from the front of the frame (Source/Ownership/Holds.lean)
  `LeanCodegen.Source.Ownership.Invariant.Holds.pushFrame,
  `LeanCodegen.Source.Ownership.Invariant.Holds.bindParams,
  -- the tokens of the parameters at a jump: the tokens that `transfer` moves
  -- are the tokens `boundTokens` of the parameters (Source/Ownership/Values.lean)
  `LeanCodegen.Source.Ownership.Invariant.transferArgs_cons_of_ne_owned,
  `LeanCodegen.Source.Ownership.Invariant.Values.persistent_of_consumeArgs,
  `LeanCodegen.Source.Ownership.Invariant.Tracks.persistent_of_transfer,
  `LeanCodegen.Source.Ownership.Invariant.boundTokens_perm,
  `LeanCodegen.Source.Ownership.Invariant.Holds.boundTokens,
  `LeanCodegen.Source.Ownership.Invariant.entryParams_kind,
  `LeanCodegen.Source.Ownership.Invariant.Tracks.check_jump_params,
  `LeanCodegen.Source.Ownership.Invariant.Tracks.check_jump_bindParams,
  `LeanCodegen.Source.Ownership.Invariant.consumeArgs_of_transfer,
  `LeanCodegen.Source.Ownership.Invariant.Holds.transfer,
  `LeanCodegen.Source.Ownership.Invariant.get?_of_mem,
  `LeanCodegen.Source.Ownership.Invariant.tokens_eq_zero_of_alive_eq_false,
  `LeanCodegen.Source.Ownership.Invariant.tokensOf_map,
  `LeanCodegen.Source.Ownership.Invariant.keys_map,
  `LeanCodegen.Source.Ownership.Invariant.tokensOf_normalize,
  `LeanCodegen.Source.Ownership.Invariant.keys_normalize,
  `LeanCodegen.Source.Ownership.Invariant.Holds.normalize,
  `LeanCodegen.Source.Ownership.Invariant.Holds.jumpSite,
  -- the site of a jump under `Tracks`: `transfer` and `normalize` keep
  -- `Values` (Source/Ownership/Values.lean)
  `LeanCodegen.Source.Ownership.Invariant.Values.map,
  `LeanCodegen.Source.Ownership.Invariant.VarHolds.owned,
  `LeanCodegen.Source.Ownership.Invariant.Values.normalize,
  `LeanCodegen.Source.Ownership.Invariant.Values.transfer,
  `LeanCodegen.Source.Ownership.Invariant.Tracks.jumpSite,
  -- `jmp` in check mode under `Holds`: the inversion of the checker's
  -- acceptance, and `Holds` for the variables of the site in the domain of the join point
  `LeanCodegen.Source.Ownership.Invariant.Holds.set,
  -- constructor allocation: `State.CoversExcept` after a new cell with count 1
  -- whose fields are moved owned references, and `Holds` after it (Source/Ownership/Holds.lean)
  `LeanCodegen.Runtime.State.CoversExcept.allocateConstructor,
  `LeanCodegen.Source.Ownership.Invariant.Rel.allocateConstructor,
  `LeanCodegen.Source.Ownership.Invariant.Holds.allocateConstructor,
  `LeanCodegen.Source.Ownership.Invariant.ChildrenPresent.heapOwnedCountExcept_next,
  -- the no-sharing premise of an initial `Holds` from a heap image (stated
  -- only; Source/Ownership/Holds.lean)
  `LeanCodegen.Source.Ownership.Invariant.ImageUnshared,
  -- the checker's `let x := ctor` rule: `consumeArgs` moves tokens, then
  -- `Holds` after the allocation for fields bounded by those tokens (`argTokens`)
  `LeanCodegen.Source.Ownership.Invariant.Holds.consume,
  `LeanCodegen.Source.Ownership.Invariant.Holds.consumeArgs,
  `LeanCodegen.Source.Ownership.Invariant.keys_consumeArgs,
  `LeanCodegen.Source.Ownership.Invariant.letValue_of_constructor,
  `LeanCodegen.Source.Ownership.Invariant.Holds.replaceFront,
  `LeanCodegen.Source.Ownership.Invariant.Holds.check_constructor,
  `LeanCodegen.Source.Ownership.Invariant.takesTokenAt_set,
  `LeanCodegen.Source.Ownership.Invariant.takesTokenAt_consume,
  `LeanCodegen.Source.Ownership.Invariant.argTokens_congr,
  `LeanCodegen.Source.Ownership.Invariant.fresh_consumeArgs,
  `LeanCodegen.Source.Ownership.Invariant.Holds.check_box,
  `LeanCodegen.Source.Ownership.Invariant.Holds.dropHead,
  `LeanCodegen.Runtime.State.CoversExcept.increment,
  `LeanCodegen.Source.Ownership.Invariant.fvarId_beq_iff,
  `LeanCodegen.Source.Ownership.Invariant.varTokens,
  `LeanCodegen.Source.Ownership.Invariant.tokensOf,
  `LeanCodegen.Source.Ownership.Invariant.Holds,
  `LeanCodegen.Source.Ownership.Invariant.Holds.entry,
  `LeanCodegen.Source.Ownership.Invariant.Holds.of_entry,
  `LeanCodegen.Source.Ownership.Invariant.Holds.mono,
  `LeanCodegen.Source.Ownership.Invariant.Holds.perm,
  `LeanCodegen.Source.Ownership.Invariant.Holds.push,
  `LeanCodegen.Source.Ownership.Invariant.Holds.letScalar,
  `LeanCodegen.Source.Ownership.Invariant.Holds.objectProjection,
  `LeanCodegen.Source.Ownership.Invariant.Holds.increment_of_le,
  `LeanCodegen.Source.Ownership.Invariant.Holds.increment,
  `LeanCodegen.Source.Ownership.Invariant.Holds.increment_same,
  `LeanCodegen.Source.Ownership.Invariant.Holds.decrement,
  `LeanCodegen.Source.Ownership.Invariant.Holds.return,
  `LeanCodegen.Source.Ownership.Invariant.Holds.cases,
  `LeanCodegen.Source.Ownership.Invariant.checkCodeWithFuel_let,
  `LeanCodegen.Source.Ownership.Invariant.checkCodeWithFuel_return,
  `LeanCodegen.Source.Ownership.Invariant.checkCodeWithFuel_increment,
  `LeanCodegen.Source.Ownership.Invariant.checkCodeWithFuel_decrement,
  `LeanCodegen.Source.Ownership.Invariant.checkCodeWithFuel_cases,
  `LeanCodegen.Source.Ownership.Invariant.Holds.check_objectProjection,
  `LeanCodegen.Source.Ownership.Invariant.Holds.check_letScalar,
  `LeanCodegen.Source.Ownership.Invariant.Holds.check_increment,
  `LeanCodegen.Source.Ownership.Invariant.Holds.check_return,
  `LeanCodegen.Source.Ownership.Invariant.Holds.check_cases,
  `LeanCodegen.Source.Ownership.Invariant.Holds.check_decrement,
  -- OWN-8, `Holds` after a change of what the checker knows about one variable
  `LeanCodegen.Source.Claim.TotalCorrect.of_exists_run_true,
  -- the readback of the integer and address initializers of a global in
  -- CompCert's initial memory (Program/Ground/Load.lean), the constructor statics of Lean 4.35
  -- in the initial memory of an LP64 certificate (Program/Ground/Constructor.lean), and the
  -- representation `GroundRepresents` of the value of a ground constant by its statics
  -- (Program/Ground/Represents.lean)
  `LeanCodegen.CompCert.V318.Concrete.Global.initDataLoad_spec,
  `LeanCodegen.CompCert.V318.Concrete.Global.store_getCells_of_read_before,
  `LeanCodegen.CompCert.V318.Concrete.Global.store_getCells_same,
  `LeanCodegen.CompCert.V318.Concrete.Global.storeInitData_getCells_of_read_before,
  `LeanCodegen.CompCert.V318.Concrete.Global.storeInitDataList_getCells_of_read_before,
  `LeanCodegen.CompCert.V318.Concrete.Global.initDataListSize_append,
  `LeanCodegen.CompCert.V318.Concrete.Global.storeInitDataList_getCells_mem,
  `LeanCodegen.CompCert.V318.Concrete.Global.InitializersReadback.ofAgreesAt,
  `LeanCodegen.CompCert.V318.Concrete.Global.allocateGlobal_initializersReadback,
  `LeanCodegen.CompCert.V318.Concrete.Global.initialMemory_initializersReadback,
  `LeanCodegen.CompCert.V318.Concrete.Global.initDataListSize_wordInitializers,
  `LeanCodegen.CompCert.V318.Concrete.Global.InitializersReadback.constructor,
  `LeanCodegen.EmitC.Program.lp64ClightContext_lowerGlobalDefinition_groundObject,
  `LeanCodegen.EmitC.Program.Certificate.groundObject_initializersReadback,
  `LeanCodegen.EmitC.Program.Certificate.groundConstructorObject_readback,
  `LeanCodegen.EmitC.Program.Certificate.groundConstructorPointer_readback,
  `LeanCodegen.EmitC.ToClight.findGlobalDefinition?_eq_some,
  `LeanCodegen.CompCert.V318.Concrete.Global.mapM_number?_eq_some,
  `LeanCodegen.CompCert.V318.Concrete.Global.length_of_mapM_eq_some,
  `LeanCodegen.CompCert.V318.Concrete.Global.fieldsRepresent_of_mapM,
  `LeanCodegen.EmitC.Program.Certificate.groundValue?_represents,
  `LeanCodegen.EmitC.Program.Certificate.pointerGroundValue?_represents,
  `LeanCodegen.EmitC.ToClight.mem_of_mem_filterMap_getElem?,
  -- a function of `lean.h` whose body the lowered file takes from the header table is
  -- a definition of the program, the member of the call target of a header call on the call
  -- route (Tactic/Codegen/Calls.lean)
  `LeanCodegen.EndToEnd.Closing.Input.lowered_function_mem,
  -- a constructor with no runtime field (`CtorInfo.isScalar`) is the boxed
  -- scalar `.tagged cidx` of the source model and keeps the state, as the emitter's `lean_box`;
  -- its computable form, and the boxing simulations of both constructor cases
  `LeanCodegen.Runtime.ConstructorAllocation.iff_constructorAllocation_eq,
  `LeanCodegen.Runtime.ConstructorAllocation.scalar_iff,
  `LeanCodegen.Runtime.ConstructorAllocation.reference_iff,
  `LeanCodegen.Runtime.ConstructorAllocation.isScalar_eq_false_of_reference,
  `LeanCodegen.Runtime.ConstructorAllocation.allocate_of_reference,
  `LeanCodegen.Runtime.ExplicitArgsPlan.scalarConstructorLetSimulation,
  `LeanCodegen.Runtime.ExplicitArgsPlan.ConstructorReady.scalarConstructorLetSimulation_exists,
  `LeanCodegen.Simulation.Concrete.Heap.constructorAllocation_shaped,
  -- the callee-body node of a `let` of a constructor with no runtime field and the
  -- index 0 (`CalleeBodyReady.scalarConstructor`): its C code is that of `◾`, `lean_box(0)`, and
  -- its source step keeps the state and yields the boxed scalar 0; the check and its soundness
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.evalLet_constructor_allocation,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.BodyProfile.checkScalarConstructor_sound,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.BodyProfile.checkValueNode_sound,
  -- level 3 of the callee route for a result type with one value, read back from
  -- `lean_box(0)` (Source/Claim/Image.lean)
  `LeanCodegen.Source.Claim.Encoding.single,
  -- `Values`: the runtime meaning of the checker's scalar, persistent,
  -- projection and constructor records, and its preservation by let of a scalar, a projection
  -- and a constructor, cases, return, inc and dec (Source/Ownership/Values.lean)
  `LeanCodegen.Runtime.State.Retains,
  `LeanCodegen.Runtime.State.Retains.refl,
  `LeanCodegen.Runtime.State.Retains.trans,
  `LeanCodegen.Runtime.State.retains_replaceObject,
  `LeanCodegen.Runtime.State.retains_eraseObject,
  `LeanCodegen.Runtime.Increment.retains,
  `LeanCodegen.Runtime.SynchronousReleaseStep.retains,
  `LeanCodegen.Runtime.SynchronousRelease.retains,
  `LeanCodegen.Runtime.ReferenceDecrement.retains,
  `LeanCodegen.Runtime.State.allocateConstructor_heap_of_lt,
  `LeanCodegen.Source.Ownership.Invariant.FieldAt,
  `LeanCodegen.Source.Ownership.Invariant.CtorAt,
  `LeanCodegen.Source.Ownership.Invariant.VarHolds,
  `LeanCodegen.Source.Ownership.Invariant.Values,
  `LeanCodegen.Source.Ownership.Invariant.AltValue,
  `LeanCodegen.Source.Ownership.Invariant.mem_of_get?,
  `LeanCodegen.Source.Ownership.Invariant.VarHolds.congr,
  `LeanCodegen.Source.Ownership.Invariant.VarHolds.mono,
  `LeanCodegen.Source.Ownership.Invariant.VarHolds.retains,
  `LeanCodegen.Source.Ownership.Invariant.Values.nil,
  `LeanCodegen.Source.Ownership.Invariant.Values.retains,
  `LeanCodegen.Source.Ownership.Invariant.Values.set,
  `LeanCodegen.Source.Ownership.Invariant.Values.set_same,
  `LeanCodegen.Source.Ownership.Invariant.Values.setKind,
  `LeanCodegen.Source.Ownership.Invariant.Values.push,
  `LeanCodegen.Source.Ownership.Invariant.Values.letScalar,
  `LeanCodegen.Source.Ownership.Invariant.letValue_of_objectProjection_ref,
  `LeanCodegen.Source.Ownership.Invariant.Values.objectProjection,
  `LeanCodegen.Source.Ownership.Invariant.Values.increment,
  `LeanCodegen.Source.Ownership.Invariant.Values.decrement,
  `LeanCodegen.Source.Ownership.Invariant.Values.cases,
  `LeanCodegen.Source.Ownership.Invariant.consume_eq_ok_kind,
  `LeanCodegen.Source.Ownership.Invariant.Values.consume,
  `LeanCodegen.Source.Ownership.Invariant.Values.consumeArgs,
  `LeanCodegen.Source.Ownership.Invariant.Values.allocateConstructor,
  `LeanCodegen.Source.Ownership.Invariant.Values.constructor,
  `LeanCodegen.Source.Ownership.Invariant.Values.box,
  -- the fields premise of `Holds.check_constructor` from `Values`, the
  -- companion invariant `Tracks`, and the initial `Holds`/`Values`/`Tracks` from a heap image
  -- under `ImageUnshared` (Source/Ownership/Values.lean, Holds.lean, Initial.lean)
  `LeanCodegen.Runtime.State.Persistent.ownedAddressCount_eq_zero,
  `LeanCodegen.Source.Ownership.Invariant.kind_of_consume,
  `LeanCodegen.Source.Ownership.Invariant.fields_of_consumeArgs,
  `LeanCodegen.Source.Ownership.Invariant.Holds.constructor_of_values,
  `LeanCodegen.Source.Ownership.Invariant.Holds.check_constructor_of_values,
  `LeanCodegen.Source.Ownership.Invariant.Tracks.check_constructor,
  `LeanCodegen.Source.Ownership.Invariant.tokensOf_append,
  `LeanCodegen.Source.Ownership.Invariant.tokensOf_reverse_perm,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.HeapImage.sourceFrom_next,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.HeapImage.read_sourceFrom,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.HeapImage.sourceFrom_heapBelowNext,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.HeapImage.sourceFrom_isSome,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.HeapImage.sourceFrom_heapOwnedCountExcept,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.HeapImage.source_references,
  `LeanCodegen.Source.Ownership.Invariant.mem_of_mem_paramTokens,
  `LeanCodegen.Source.Ownership.Invariant.tokensOf_params,
  `LeanCodegen.Source.Ownership.Invariant.read_of_bindParams,
  `LeanCodegen.Source.Ownership.Invariant.Holds.initial,
  `LeanCodegen.Source.Ownership.Invariant.Values.initial,
  `LeanCodegen.Source.Ownership.Invariant.Tracks.initial,
  -- `dec` of a variable of kind `persistent` under `Tracks`: the counted
  -- decrement of a persistent value keeps the state (Source/Ownership/Values.lean)
  `LeanCodegen.Runtime.SynchronousRelease.eq_of_uncounted,
  `LeanCodegen.Runtime.ReferenceDecrement.eq_of_persistent,
  `LeanCodegen.Source.Ownership.Invariant.checkCodeWithFuel_decrement_persistent,
  `LeanCodegen.Source.Ownership.Invariant.Tracks.check_decrement_persistent,
  -- the site of a jump under `Holds`: `transfer` moves the tokens of the
  -- arguments of the owned parameters to the frame, and `normalize` keeps `Holds`
  -- the model's function classifier against `Concrete.classifyFunction`
  -- (the classifier the Rocq bridge relates to `classify_fun`): agreement on every type, the
  -- pointers to function types included (Concrete/Laws.lean)
  `LeanCodegen.CompCert.V318.Concrete.Laws.clightModel_classifyFunction,
  `LeanCodegen.CompCert.V318.Concrete.Laws.classifyFunction_of_clightModel,
  `LeanCodegen.CompCert.V318.Concrete.Laws.classifyFunction_of_clightModel_none,
  -- calls of header-table functions on the line and module routes: the functions of
  -- the declaration or the module linked with the functions of `lean.h` of the lowered file
  -- (Call/Header.lean, Closing/Callee.lean, Closing/Line.lean, Closing/Module.lean)
  -- a `let` of a value that lowers to `lean_box(index)` for an index below 2^31
  -- (`BoxedScalarValue index`: `◾` at 0, a constructor with no runtime field at its index):
  -- its lowering, the concrete call and assignment, the located edge, and the framed,
  -- straight-line and scalar-heap steps (Simulation/Let/BoxedScalar.lean,
  -- Simulation/Concrete/Let/BoxedScalar.lean)
  `LeanCodegen.EmitC.Clight1.BoxedScalarValue.of_erased,
  `LeanCodegen.EmitC.Clight1.BoxedScalarValue.isTailCall_let,
  `LeanCodegen.EmitC.Clight1.BoxedScalarValue.emitLet_eq,
  `LeanCodegen.EmitC.Clight1.BoxedScalarLetLowering.ofEmission,
  `LeanCodegen.EmitC.Clight1.BoxedScalarLetLowering.prefixLowering,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.boxLiteralArgumentCast,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.boxTaggedWord_ofNat,
  `LeanCodegen.EmitC.Clight1.BoxCallExecution.LiteralCallAssignmentExecution.steps,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.clight1BoxedScalarLetAssignmentOutcome,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Clight1BoxedScalarLetExecution.convertedValue_eq,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Clight1BoxedScalarLetExecution.afterLexicalEntry,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.clight1BoxedScalarLetExecution,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Clight1BoxedScalarLetExecution.targetStepsAt,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.AllocationEntryInvariant.afterBoxedScalarLet,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.AllocationEntryRelation.afterBoxedScalarLet,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.afterBoxedScalarLet,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.BoxedScalarLetEdge.ofLocatedEntry,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ErasedLetProgramEnvironment.boxedScalarLetEdge,
  `LeanCodegen.EmitC.Clight1.BoxedScalarValue.evalLet_result,
  `LeanCodegen.EmitC.Clight1.BoxedScalarValue.letResultTypeReady,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.boxedScalarLetScalarRecursive,
  -- a call-free body with object `cases` refines in the model of its closed calls
  -- (Simulation/Concrete/Body/ShapedClosed.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ShapedCallRefines,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ShapedBodyReady.closedCallRun,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ShapedBodyReady.shapedCallRefines,
  -- the closing theorem of a call-free body with object `cases` from the shaped
  -- validator, over the inline-closure header (EndToEnd/Closing/Shaped.lean)
  `LeanCodegen.EndToEnd.Closing.Input.program_eq_headerProgram,
  `LeanCodegen.EndToEnd.Closing.Input.shapedCallRefines_of_validateShaped,
  -- the counted route of certify: the counted simulation at floor 0, the
  -- counted run at the entry from `CountsReady`, the LP64 ownership header certificate and
  -- `EntryCountedRefines` of the callee and line routes
  -- (Simulation/Concrete/Body/CountedValidate.lean, EndToEnd/Closing/Counted.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountedBodyReady.countedFramedLocatedRecursive_zero,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountedBodyReady.entryCountedCallRun_zero,
  `LeanCodegen.EndToEnd.lp64OwnershipHeader,
  `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.entryCountedRefines,
  `LeanCodegen.EndToEnd.Closing.Input.CalleeReady.entryCountedRefines,
  `LeanCodegen.EndToEnd.Closing.Input.LineCalleeReady.entryCountedRefines,
  -- and the drop band of the `m_rc` word (Runtime/RefCount/Sticky.lean)
  -- and the drop band of the `m_rc` word and `CountsTracked`, `CountsReady` without room
  -- (Runtime/RefCount/Sticky.lean, Simulation/Concrete/Heap/Tracked.lean)
  `LeanCodegen.Runtime.RcModel.isDropStopped_incRefN,
  `LeanCodegen.Runtime.RefCount.Encodes.incrementFits_zero,
  `LeanCodegen.Runtime.RefCount.Encodes.isDropStopped_incRefN,
  `LeanCodegen.Runtime.RefCount.Encodes.incRefN_or_isDropStopped,
  -- calls of header-table functions on the line route: the declaration's function
  -- linked with the functions of `lean.h` of the lowered file (Call/Header.lean,
  -- Closing/Callee.lean, Closing/Line.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Header.HeaderLink.of_headerFunctions,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Header.headerLinks_nil,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Header.headerLinks_cons,
  `LeanCodegen.EndToEnd.Closing.Input.linkedFunctions_nil,
  `LeanCodegen.EndToEnd.Closing.Input.linkedFunctions_declaration,
  `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.callRefines_linked,
  `LeanCodegen.EndToEnd.Closing.Input.LineCalleeReady.callRefines_linked,
  `LeanCodegen.EndToEnd.Closing.moduleLinkedFunctions_nil,
  `LeanCodegen.EndToEnd.Closing.moduleCallRefines_linked,
  -- `Values` records the whole layout of a constructor cell and the meaning of
  -- `slot?` (`SlotAt`); `uproj`/`sproj` record a slot and `uset`/`sset` forget every slot
  -- (Source/Ownership/Values.lean)
  `LeanCodegen.Source.Ownership.Invariant.SlotValue,
  `LeanCodegen.Source.Ownership.Invariant.SlotAt,
  `LeanCodegen.Source.Ownership.Invariant.SlotAt.usizeProjection,
  `LeanCodegen.Source.Ownership.Invariant.SlotAt.scalarProjection,
  `LeanCodegen.Source.Ownership.Invariant.eq_const_of_scalarTypeName?,
  `LeanCodegen.Source.Ownership.Invariant.get?_of_discard_requireAlive,
  `LeanCodegen.Source.Ownership.Invariant.letValue_of_usizeProjection,
  `LeanCodegen.Source.Ownership.Invariant.letValue_of_scalarProjection,
  `LeanCodegen.Source.Ownership.Invariant.Values.usizeProjection,
  `LeanCodegen.Source.Ownership.Invariant.Values.scalarProjection,
  `LeanCodegen.Source.Ownership.Invariant.Values.forgetSlots_replaceObject,
  `LeanCodegen.Source.Ownership.Invariant.Values.usizeSet,
  `LeanCodegen.Source.Ownership.Invariant.Values.scalarSet,
  `LeanCodegen.Source.Ownership.Invariant.checkCodeWithFuel_usizeSet,
  `LeanCodegen.Source.Ownership.Invariant.checkCodeWithFuel_scalarSet,
  -- the two arms of the `isShared` switch and the reuse switch on counted states, for
  -- object fields (Source/Ownership/Reuse.lean)
  `LeanCodegen.Runtime.Heap.ownedCountUpToExcept_congr_outside,
  `LeanCodegen.Runtime.State.CoversExcept.of_count,
  `LeanCodegen.Runtime.State.CoversExcept.perm,
  `LeanCodegen.Runtime.State.CoversExcept.dropFront,
  `LeanCodegen.Runtime.State.CoversExcept.queue,
  `LeanCodegen.Runtime.State.CoversExcept.replaceCell,
  `LeanCodegen.Runtime.HeapObject.withObjectField_header,
  `LeanCodegen.Runtime.CellStores,
  `LeanCodegen.Runtime.CellStores.coversExcept,
  `LeanCodegen.Runtime.State.CoversExcept.releaseCell,
  `LeanCodegen.Runtime.State.CellsOwnedBy,
  `LeanCodegen.Runtime.State.CellsOwnedBy.of_count,
  `LeanCodegen.Runtime.State.CellsOwnedBy.congr,
  `LeanCodegen.Runtime.State.CellsOwnedBy.not_mem_of_queued,
  `LeanCodegen.Runtime.SynchronousReleaseStep.coversExcept,
  `LeanCodegen.Runtime.SynchronousRelease.coversExcept,
  `LeanCodegen.Runtime.State.CoversExcept.referenceDecrement,
  `LeanCodegen.Runtime.Decrements,
  `LeanCodegen.Runtime.Decrements.coversExcept,
  `LeanCodegen.Runtime.State.CellsOwnedBy.increment,
  `LeanCodegen.Runtime.Increments,
  `LeanCodegen.Runtime.Increments.coversExcept,
  `LeanCodegen.Runtime.Increments.cellsOwnedBy,
  `LeanCodegen.Runtime.State.CoversExcept.exclusiveArm,
  `LeanCodegen.Runtime.State.CoversExcept.sharedArm,
  `LeanCodegen.Runtime.State.ReuseOutcome,
  `LeanCodegen.Runtime.State.CoversExcept.reuseOutcome_fast,
  `LeanCodegen.Runtime.State.CoversExcept.reuseOutcome_slow,
  `LeanCodegen.Runtime.State.CoversExcept.isShared_reuse,
  -- the counted runs of the two arms of the reset switch for object fields, the
  -- allocation side conditions from `ChildrenPresent`, and the address renaming that the
  -- two-arm case needs (Source/Ownership/ReuseRun.lean)
  `LeanCodegen.Runtime.State.CoversExcept.toReuseCell,
  `LeanCodegen.instLawfulBEqArgImpure,
  `LeanCodegen.Runtime.SynchronousRelease.withLocals,
  `LeanCodegen.Runtime.ReferenceDecrement.withLocals,
  `LeanCodegen.Runtime.Decrements.withLocals,
  `LeanCodegen.Runtime.Increment.withLocals,
  `LeanCodegen.Runtime.Increments.withLocals,
  `LeanCodegen.Source.Ownership.releasedFields_succ_eq_some,
  `LeanCodegen.Source.Ownership.maskedFields_succ_eq_some,
  `LeanCodegen.Source.Ownership.resetSwitchOf?_eq_some,
  `LeanCodegen.Exec.releasedFields_decrements,
  `LeanCodegen.Exec.exclusiveArm,
  `LeanCodegen.Exec.maskedFields_increments,
  `LeanCodegen.Exec.sharedArm,
  `LeanCodegen.Exec.releasedFields_jump,
  `LeanCodegen.Exec.resetSwitch_arm,
  `LeanCodegen.Exec.resetSwitch_jump,
  `LeanCodegen.Exec.resetSwitch_exclusive,
  `LeanCodegen.Exec.resetSwitch_shared,
  `LeanCodegen.Runtime.Increments.countErasure,
  `LeanCodegen.Runtime.Decrements.countErasure,
  `LeanCodegen.Runtime.State.cellsOwnedBy_nil,
  `LeanCodegen.Runtime.State.CellsOwnedBy.of_exclusive,
  `LeanCodegen.Runtime.State.CellsOwnedBy.next_not_mem,
  `LeanCodegen.Source.Ownership.Invariant.ownedAddressCount_next_eq_zero,
  `LeanCodegen.Source.Ownership.Invariant.heapOwnedCountExcept_next_eq_zero,
  `LeanCodegen.Source.Ownership.Invariant.sharedArm_reuseOutcome,
  `LeanCodegen.Source.Ownership.Invariant.Rel.reuseCell_ne_next,
  `LeanCodegen.Source.Ownership.Invariant.Rel.not_write_of_ne,
  `LeanCodegen.Source.Ownership.Invariant.Rel.not_reuse_allocation,
  `LeanCodegen.Runtime.Value.rename,
  `LeanCodegen.Runtime.TaskState.rename,
  `LeanCodegen.Runtime.Payload.rename,
  `LeanCodegen.Runtime.HeapObject.rename,
  `LeanCodegen.Runtime.Value.rename_id,
  `LeanCodegen.Runtime.TaskState.rename_id,
  `LeanCodegen.Runtime.Payload.rename_id,
  `LeanCodegen.Runtime.HeapObject.rename_id,
  `LeanCodegen.Source.Ownership.Invariant.RelRenamed,
  `LeanCodegen.Source.Ownership.Invariant.Rel.relRenamed,
  `LeanCodegen.Source.Ownership.Invariant.RelRenamed.not_shared_reuse,
  -- the name conditions of the `isShared` switch in `resetSwitch` and the forms of
  -- the switch runs that take an accepted check (Source/Ownership/Check.lean, ReuseRun.lean)
  `LeanCodegen.Source.Ownership.ResetSwitch.namesFresh,
  `LeanCodegen.Source.Ownership.resetSwitch_namesFresh,
  `LeanCodegen.Source.Ownership.ResetSwitch.namesFresh_spec,
  `LeanCodegen.Source.Ownership.ResetSwitch.namesFresh_slow,
  `LeanCodegen.Source.Ownership.ResetSwitch.released_name_ne,
  `LeanCodegen.Exec.resetSwitch_jump_of_check,
  `LeanCodegen.Exec.resetSwitch_exclusive_of_check,
  `LeanCodegen.Exec.resetSwitch_shared_of_check,
  -- the stuck count `RefCount.stuck`, the saturating increment and its encoding in the
  -- drop band (Runtime/Ownership.lean, Runtime/RefCount/Headroom.lean, Sticky.lean), and the room
  -- of the source count floors (`CountsFit`, Simulation/Concrete/Data/RefCount.lean)
  `LeanCodegen.Runtime.RefCount.decrementNonfinal_eq_self_of_count?_eq_none,
  `LeanCodegen.Runtime.RefCount.count?_of_increment,
  `LeanCodegen.Runtime.RefCount.increment_singleThreaded_of_lt,
  `LeanCodegen.Runtime.RefCount.increment_multiThreaded_of_lt,
  `LeanCodegen.Runtime.RefCount.increment_eq_stuck_of_not_incrementFits,
  `LeanCodegen.Runtime.RefCount.Encodes.incRefN,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountsFit,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountsFit.mono,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountsFit.of_countsReady,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountsFit.of_heap_eq,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountsFit.write,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountsFit.replaceObject,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountsFit.increment,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountsFit.decrementNonfinal,
  -- the closing theorem of the shaped route for an input of the line route
  -- (EndToEnd/Closing/Shaped.lean)
  -- stated facts no declaration uses: the certificates of the ExitSeven and KeepOpt
  -- examples and the literal boundary of ToneOf (as for PairWith, DropExport and MkPair32), the
  -- finite simulation of dead-code elimination, the join-summary agreement beside `wp_jp`, the
  -- ownership header certificate of `build` and the rendering of a many-argument call
  `LeanCodegen.EndToEnd.ExitSeven.translationUnit,
  `LeanCodegen.Runtime.DeadCodeTrace.ClosedCertificate.simulateFinite,
  `LeanCodegen.EmitC.OwnershipHeaderClight.certificate_of_build,
  `LeanCodegen.EmitC.ClosureApplication.manyCallWithHeaderPrototype_render_eq_emitted,
  -- the arms of the reset switch in the logical run, where every `isShared` answers
  -- `1`, against the counted arms, and the ownership facts that `Holds` gives at a count of `1`
  -- and at two token holders (Source/Ownership/ReuseArms.lean)
  `LeanCodegen.Runtime.RefCount.eq_of_isExclusive,
  `LeanCodegen.Runtime.State.CoversExcept.sole_owner,
  `LeanCodegen.Runtime.State.CoversExcept.isExclusive_eq_false,
  `LeanCodegen.Runtime.IsSharedLogical,
  `LeanCodegen.Source.Ownership.logicalModel,
  `LeanCodegen.Source.Ownership.resetSwitch_origin_tokens,
  `LeanCodegen.Source.Ownership.bindParams_of_resetSwitchOf?,
  `LeanCodegen.Source.Ownership.Invariant.ownedAddressCount_varTokens_le,
  `LeanCodegen.Source.Ownership.Invariant.ownedAddressCount_varTokens_add_le,
  `LeanCodegen.Source.Ownership.Invariant.Holds.sole_owner,
  `LeanCodegen.Source.Ownership.Invariant.Holds.isExclusive_eq_false,
  `LeanCodegen.Source.Ownership.Invariant.RelOutside,
  `LeanCodegen.Source.Ownership.Invariant.RelRenamed.not_of_read_scalar_ne,
  `LeanCodegen.Exec.maskedFields_logical,
  `LeanCodegen.Exec.resetSwitch_logical,
  `LeanCodegen.Exec.resetSwitch_lockstep,
  `LeanCodegen.Exec.resetSwitch_mixed,
  `LeanCodegen.Exec.resetSwitch_lockstep_of_check,
  `LeanCodegen.Exec.resetSwitch_mixed_of_check,
  -- the 113 integer and `Bool` rows of the header table (`Source.rowTable`): their
  -- the optimized byte `if`, the `oproj` step and the return leaf, once for every
  -- result relation
  -- closed constants: the guard that `Source.Model.prims` has no step for a
  -- closed-term name, the table of ground statics, `Placed` with its transport along a framed
  -- call and its monotonicity, and the identity allocation that places a table of valid targets
  -- (Simulation/Concrete/Body/Ground.lean)
  `LeanCodegen.Source.Model.closedTermName,
  `LeanCodegen.Source.Model.primNames_not_closedTermName,
  `LeanCodegen.Source.Model.prims_call_not_closedTermName,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GroundStatics,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GroundStatics.PointerBlock,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GroundStatics.Placed,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GroundStatics.Placed.mono,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.BlockAllocation.identity,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.BlockAllocation.identity_toBlock,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GroundStatics.placed_identityAllocation,
  -- the optimized byte `if` and the `oproj` step, once for every result relation
  -- one name for the counts without room, `CountsReady 0`, and the increment step
  -- without room at headroom 0 (Simulation/Concrete/Heap/Tracked.lean, Heap/Counted.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountsReady.of_zero,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountsReady.increment_zero,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.framedIncRecursive_zero,
  -- the optimized `if` on a byte, once for every result relation
  `LeanCodegen.CompCert.V318.Concrete.Runtime.OptimizedIfAlternatives.of_route,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.OptimizedIfAlternatives.lowering,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.OptimizedIfAlternatives.basicBlockSimulation,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.scalarIfSimulation,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.projectionLetSimulation,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.AllocationEntryRelation.returnLeafResourcesOf,
  `LeanCodegen.CompCert.V318.Concrete.Laws.boxedArgumentMemoryLaws,
  -- the reuse switch in the body of a `resetjp`: the stores into the reused cell in
  -- the counted run against the allocation in the logical run, from `RelOutside` to
  -- `RelRenamedOutside` with the renaming of the allocation onto the cell (
  -- Source/Ownership/ReuseBody.lean)
  `LeanCodegen.Runtime.reuseRename,
  `LeanCodegen.Runtime.reuseRename_of_lt,
  `LeanCodegen.Runtime.reuseRename_self,
  `LeanCodegen.Runtime.reuseRename_add_one,
  `LeanCodegen.Runtime.Value.Below,
  `LeanCodegen.Runtime.Value.rename_eq_self,
  `LeanCodegen.Runtime.Value.rename_reuseRename_of_below,
  `LeanCodegen.Runtime.Value.map_rename_eq_self,
  `LeanCodegen.Runtime.Payload.rename_eq_self,
  `LeanCodegen.Runtime.HeapObject.rename_eq_self,
  `LeanCodegen.Runtime.CellStores.frame,
  `LeanCodegen.Source.Ownership.Invariant.RelRenamedOutside,
  `LeanCodegen.Source.Ownership.Invariant.RelRenamedOutside.write,
  `LeanCodegen.Source.Ownership.Invariant.Allocation,
  `LeanCodegen.Source.Ownership.Invariant.Allocation.mono,
  `LeanCodegen.Source.Ownership.Invariant.Allocation.allocate,
  `LeanCodegen.Source.Ownership.Invariant.Allocation.write,
  `LeanCodegen.Source.Ownership.Invariant.Allocation.replaceObject,
  `LeanCodegen.Source.Ownership.Invariant.BelowNext,
  `LeanCodegen.Source.Ownership.Invariant.RelOutside.reuse_allocate,
  `LeanCodegen.Runtime.HeapObject.withUSizeField_header,
  `LeanCodegen.Runtime.HeapObject.withUSizeField_synchronousChildren?,
  `LeanCodegen.Runtime.HeapObject.withScalarBytes_header,
  `LeanCodegen.Runtime.HeapObject.withScalarBytes_synchronousChildren?,
  `LeanCodegen.Runtime.CellStores.lookup,
  `LeanCodegen.Runtime.ObjectSet.locals,
  `LeanCodegen.Runtime.SetTag.locals,
  `LeanCodegen.Source.Ownership.storedFields_succ_eq_some,
  `LeanCodegen.Source.Ownership.storedScalars_succ_eq_some,
  `LeanCodegen.Source.Ownership.reuseSwitchOf?_eq_some,
  `LeanCodegen.Exec.storedFields_cellStores,
  `LeanCodegen.Exec.storedScalars_allocation,
  `LeanCodegen.EvalArg.erased_or_fvar,
  `LeanCodegen.bindParams_eq_some_singleton,
  `LeanCodegen.Exec.reuseSwitch_fast,
  `LeanCodegen.Exec.reuseSwitch_slow,
  `LeanCodegen.Source.Ownership.Invariant.BelowNext.evalArgs,
  `LeanCodegen.Exec.reuseSwitch_reuse_allocate,
  -- the covering of the reset token from `Holds` at any count, the reset switch in
  -- lockstep from `Holds`, and scalar stores into a cell in both runs keeping `Tracks`
  -- (Source/Ownership/ReuseArms.lean, Source/Ownership/ReuseBody.lean)
  `LeanCodegen.Source.Ownership.Invariant.Holds.coversExcept_token,
  `LeanCodegen.Exec.resetSwitch_lockstep_of_holds,
  `LeanCodegen.Runtime.HeapObject.withUSizeField_withReferences,
  `LeanCodegen.Runtime.HeapObject.withScalarBytes_withReferences,
  `LeanCodegen.Source.Ownership.Invariant.tokensOf_of_locals,
  `LeanCodegen.Source.Ownership.Invariant.Holds.replaceObject,
  `LeanCodegen.Source.Ownership.Invariant.Values.replaceObject_of_slots,
  `LeanCodegen.Source.Ownership.Invariant.Values.slot_lt_next,
  `LeanCodegen.Source.Ownership.Invariant.SameCellStore,
  `LeanCodegen.Source.Ownership.Invariant.SameCellStore.usizeSet,
  `LeanCodegen.Source.Ownership.Invariant.SameCellStore.scalarSet,
  `LeanCodegen.Source.Ownership.Invariant.Tracks.sameCellStore,
  `LeanCodegen.Source.Ownership.Invariant.Tracks.usizeSet,
  `LeanCodegen.Source.Ownership.Invariant.Tracks.scalarSet,
  -- `Values.cases` without the premise `AltValue` where the checker state determines
  -- the scrutinee (Source/Ownership/CasesKnown.lean)
  `LeanCodegen.Source.Ownership.Invariant.Values.cases_default,
  `LeanCodegen.Source.Ownership.Invariant.Values.cases_of_scalar,
  `LeanCodegen.Source.Ownership.Invariant.Values.cases_of_ctor,
  `LeanCodegen.Source.Ownership.Invariant.CtorAt.caseTag?_eq,
  -- `State.CellsOwnedBy` at every count from a balanced state and from `Holds` with
  -- the surplus references (Source/Ownership/ReuseArms.lean)
  `LeanCodegen.Runtime.State.OwnershipBalanced.cellsOwnedBy,
  `LeanCodegen.Runtime.State.Covers.cellsOwnedBy_surplus,
  `LeanCodegen.Runtime.State.CellsOwnedBy.of_cons_heap,
  `LeanCodegen.Source.Ownership.Invariant.Holds.cellsOwnedBy_surplus,
  `LeanCodegen.Source.Ownership.Invariant.Holds.of_cells_nil,
  -- the slow arm of the reset switch in the checker keeps `Holds`
  -- (Source/Ownership/ReuseArms.lean)
  `LeanCodegen.Source.Ownership.Invariant.get?_set_of_ne,
  `LeanCodegen.Source.Ownership.Invariant.maskedSlow,
  `LeanCodegen.Source.Ownership.Invariant.maskedSlow_cons_of_get?,
  `LeanCodegen.Source.Ownership.Invariant.maskedSlow_cons_of_get?_eq_none,
  `LeanCodegen.Source.Ownership.Invariant.keys_maskedSlow,
  `LeanCodegen.Source.Ownership.Invariant.get?_maskedSlow,
  `LeanCodegen.Source.Ownership.Invariant.Holds.maskedSlow,
  `LeanCodegen.Source.Ownership.Invariant.Holds.resetSlow,
  `LeanCodegen.Source.Ownership.Invariant.mapM_eq_some_map,
  `LeanCodegen.Source.Ownership.Invariant.nodup_map_of_nodup_map,
  `LeanCodegen.Source.Ownership.Invariant.nodup_of_distinct,
  `LeanCodegen.Source.Ownership.Invariant.resetSwitch_slow,
  `LeanCodegen.Source.Ownership.Invariant.name_ne_of_get?_eq_none,
  `LeanCodegen.Source.Ownership.Invariant.Holds.resetSlow_of_check,
  `LeanCodegen.Source.Ownership.Invariant.jump_fixed_noTokens,
  `LeanCodegen.Source.Ownership.Invariant.Holds.jump_fixed,
  `LeanCodegen.Source.Ownership.Invariant.Holds.resetSlow_site_of_check,
  `LeanCodegen.Source.Ownership.Invariant.Values.slots_ne_of_next_le,
  `LeanCodegen.Source.Ownership.Invariant.tokensOf_forgetSlots,
  `LeanCodegen.Source.Ownership.Invariant.Holds.forgetSlots,
  `LeanCodegen.Source.Ownership.Invariant.Tracks.sameCellStore_forgetSlots,
  `LeanCodegen.Source.Ownership.Invariant.Tracks.usizeSet_forgetSlots,
  -- the 113 integer and `Bool` rows of the header table (`Source.rowTable`): their
  -- step in the source model (`Source.Model.Prim.row`), their result types, their runs on Clight
  -- from the table bodies (`Header.rowBodies`) and the callee route linked with them
  -- (Source/Header.lean, Source/Model.lean, Call/Rows.lean, Call/Header.lean, Call/Let.lean,
  -- Closing/Callee.lean)
  `LeanCodegen.Source.boolOf?_map,
  `LeanCodegen.Source.rowOf?_mem,
  `LeanCodegen.Source.Model.rowCall?_mem,
  `LeanCodegen.Source.Model.rowCall?_eq_some,
  `LeanCodegen.Source.Model.Prim.of_rowCall?,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CallResultType.externType?_of_rowOf?,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CallResultType.checkExtern_eq_false_of_rowOf?,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Header.value_of_word?,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Header.argumentValues_of_words?,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Header.scalarValue_related,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Header.computes_of_rowCall?,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Header.clightCallRun_of_rowCall?,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Header.Prim.rowCall?,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Header.callsRefine_rows,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Header.rowBodies_rows,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Header.rowBodyOf?_row,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Header.rowOf?_of_rowBodyOf?,
  `LeanCodegen.EndToEnd.Closing.Input.CalleeReady.callRefines_linked,
  -- the counted knot at a set of headrooms (`CountedCallsOn`, `CountedBodiesOn`),
  -- with the knot at every headroom as its corollary (Heap/CountedCalls.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountedBodyOn.of_countedReturnRecursive,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountedBodiesOn.countedCallReturns,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountedBodiesOn.countedCalls,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedSignatureLetRecursiveOn,
  -- counted steps of the certified body constructors (Heap/CountedSteps.lean),
  -- and the counts across an assignment at every offset and bitfield (Heap/Run.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountsReady.assign,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedBoxedScalarLetRecursive,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedErasedLetRecursive,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedNaturalLetRecursive,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedUnreachableRecursive,
  -- the counted simulation of every certified body by induction on
  -- `CalleeBodyReady`, with the remaining counted steps (Heap/CountedSteps.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedScalarIfRecursive,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ScalarSetChain.countedRecursive,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedReferenceConstructorLetStripRecursive,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountedCallsRefine.of_none,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CalleeBodyReady.countedReturnRecursive,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ReadySignaturesAt.countedCallsRefine_of_countedCallsOn,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ReadySignaturesAt.countedBodiesOn,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ReadySignaturesAt.countedCallsRefine,
  -- the counted certified bodies `CalleeBodyReadyAt true`, with non-persistent
  -- increments (`inc`), the embedding of `CalleeBodyReady` and their counted simulation
  -- (Body/Ready.lean, Heap/CountedSteps.lean), and the increment at headroom 0 at every result
  -- relation (Heap/Run.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CalleeBodyReadyWith.emitJoinPoints_eq,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CalleeBodyReady.counted,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CalleeBodyReadyAt.countedReturnRecursive,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedIncRecursive_zero,
  -- the counted check of the body validator (`BodyModule.checkAt` at
  -- `counted = true`, whose `rc` nodes take a nonpersistent `inc`) and its soundness
  `LeanCodegen.CompCert.V318.Concrete.Runtime.BodyModule.checkAt,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.BodyModule.checkAt_sound,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.BodyModule.checkArmsAt_sound,
  -- the unsigned widths `UIntWidth` (`Runtime/Header/Inline/Width.lean`): the laws of
  -- `toNat` and `ofNat`, and the lemmas of the widths promoted to `int` and of every width, proved
  -- once over the width (the `header_simp` lemmas of `Tactic/Header/Word.lean` are instances)
  `LeanCodegen.Runtime.Header.Inline.UIntWidth.toNat_lt,
  `LeanCodegen.Runtime.Header.Inline.UIntWidth.toNat_ofNat,
  `LeanCodegen.Runtime.Header.Inline.UIntWidth.toNat_inj,
  `LeanCodegen.Runtime.Header.Inline.UIntWidth.two_pow_bits_le,
  `LeanCodegen.Runtime.Header.Inline.UIntWidth.two_pow_bits_dvd,
  `LeanCodegen.Runtime.Header.Inline.UIntWidth.toNat_toUInt32,
  `LeanCodegen.Runtime.Header.Inline.UIntWidth.toNat_ofNat_two_pow,
  `LeanCodegen.Runtime.Header.Inline.UIntWidth.mod_two_pow_32_mod,
  `LeanCodegen.Runtime.Header.Inline.UIntWidth.toNat_mod_two_pow_32,
  `LeanCodegen.Runtime.Header.Inline.UIntWidth.two_pow_32_sub_add_mod,
  `LeanCodegen.Runtime.Header.Inline.UIntWidth.msb_setWidth,
  `LeanCodegen.Runtime.Header.Inline.UIntWidth.setWidth_inj,
  `LeanCodegen.Runtime.Header.Inline.UIntWidth.setWidth_eq_zero_iff,
  `LeanCodegen.Runtime.Header.Inline.UIntWidth.add_toUInt32,
  `LeanCodegen.Runtime.Header.Inline.UIntWidth.sub_toUInt32,
  `LeanCodegen.Runtime.Header.Inline.UIntWidth.mul_toUInt32,
  `LeanCodegen.Runtime.Header.Inline.UIntWidth.land_toUInt32,
  `LeanCodegen.Runtime.Header.Inline.UIntWidth.lor_toUInt32,
  `LeanCodegen.Runtime.Header.Inline.UIntWidth.xor_toUInt32,
  `LeanCodegen.Runtime.Header.Inline.UIntWidth.signedLess_toUInt32,
  `LeanCodegen.Runtime.Header.Inline.UIntWidth.signedLessEqual_toUInt32,
  `LeanCodegen.Runtime.Header.Inline.UIntWidth.setWidth_ne_minSigned,
  `LeanCodegen.Runtime.Header.Inline.UIntWidth.setWidth_ne_zero,
  `LeanCodegen.Runtime.Header.Inline.UIntWidth.signedDiv?_setWidth,
  `LeanCodegen.Runtime.Header.Inline.UIntWidth.signedRem?_setWidth,
  `LeanCodegen.Runtime.Header.Inline.UIntWidth.signedRem?_bits,
  `LeanCodegen.Runtime.Header.Inline.UIntWidth.div_toUInt32_mod,
  `LeanCodegen.Runtime.Header.Inline.UIntWidth.mod_toUInt32_mod,
  `LeanCodegen.Runtime.Header.Inline.UIntWidth.complement_toUInt32,
  `LeanCodegen.Runtime.Header.Inline.UIntWidth.neg_toUInt32,
  `LeanCodegen.Runtime.Header.Inline.UIntWidth.toNat_mod_lt,
  `LeanCodegen.Runtime.Header.Inline.UIntWidth.shiftLeft_toUInt32,
  `LeanCodegen.Runtime.Header.Inline.UIntWidth.signedShiftRight_toUInt32,
  `LeanCodegen.Runtime.Header.Inline.UIntWidth.toNat_mod_bits_lt,
  `LeanCodegen.Runtime.Header.Inline.UIntWidth.toBitVec_eq_zero_iff,
  `LeanCodegen.Runtime.Header.Inline.UIntWidth.ult_toBitVec,
  `LeanCodegen.Runtime.Header.Inline.UIntWidth.ule_toBitVec,
  -- and the `rfl` `header_simp` lemmas of `Tactic/Header/Word.lean` that state `T.div` and `T.mod`
  -- as `/` and `%`: `simp` rewrites with them by `dsimp`, so no compiled term records them, and the
  -- `div`, `mod` and shift rows of `Tactic/Header/Unsigned.lean` do not build without them
  `LeanCodegen.Tactic.Header.UInt8.div_eq,
  `LeanCodegen.Tactic.Header.UInt8.mod_eq,
  `LeanCodegen.Tactic.Header.UInt16.div_eq,
  `LeanCodegen.Tactic.Header.UInt16.mod_eq,
  `LeanCodegen.Tactic.Header.UInt32.div_eq,
  `LeanCodegen.Tactic.Header.UInt32.mod_eq,
  `LeanCodegen.Tactic.Header.UInt64.div_eq,
  `LeanCodegen.Tactic.Header.UInt64.mod_eq,
  -- declarations used where no compiled term records it, or results with a reason
  -- of their own
  -- coercions, unfolded at elaboration: `locals identifier` (Semantics/Model.lean and its users),
  -- `blocks address` and `embedding address` (Runtime/Concrete/Value.lean)
  `LeanCodegen.CompCert.V318.ClightSemantics.instCoeFunLocalEnvironmentDataForallIdentOptionProdCType,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.instCoeFunBlockMapForallSourceAddressBlock,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.instCoeFunBlockEmbeddingForallSourceAddressBlock,
  -- applied as a function in `exists_assign` (Simulation/Locals/Store.lean) and in
  -- `GeneratedBoxedArgumentDestinationLocals.existsStoreResources` (Simulation/Entry/Args.lean)
  `LeanCodegen.CompCert.V318.ClightSemantics.instCoeFunByValueLocalStoreAvailableForallForallForallForallForallByValueTypeForallEqOptionProdBlockCTypeLookupSomeMkExistsMemoryAssignZeroOffsetFullBitfield,
  -- `ToExpr` instances synthesized when a term is quoted: `certify --compcert` at run time
  -- (pinned by tests/LeanCodegenTest/EndToEnd/RunTimeInstances.lean), `kernel_eval lp64Header`
  -- (EndToEnd/Config.lean) and `kernel_eval evaluation` (the examples' Certificate modules)
  `LeanCodegen.Tactic.Quote.instToExprHeaderBoundary,
  `LeanCodegen.EndToEnd.instToExprEvaluation,
  -- the `cpass` installer that Lean's pass manager runs under `leanCodegen.source.dropRC`
  `LeanCodegen.Source.DropRC.dropRC,
  -- inputs of `lake exe certify`
  `LeanCodegen.EndToEnd.Examples.addOne,
  `LeanCodegen.EndToEnd.Examples.getOr0,
  -- emitted by `certify_codegen` with every certificate (`certificateSuffixes`,
  -- Tactic/Codegen/Verdict.lean); the object route states `refines` without it
  `LeanCodegen.EndToEnd.IsSome.isSome'.codegen.params,
  `LeanCodegen.EndToEnd.GetOr0.getOr0.codegen.params,
  -- the frontend helpers of the Rocq encoding fixture
  `LeanCodegen.CompCert.V318.FrontendHelpers.definitions,
  `LeanCodegen.CompCert.V318.FrontendHelpers.identifiers,
  -- the imported initializers of a recording, which the declarations of CertiLean read
  -- (CertiLean/CertiLean/Declarations.lean)
  `LeanCodegen.EndToEnd.Recording.importedInitializers?,
  -- the `RefCount` view agrees with the Lean FRO's `m_rc` model (`RcModel.run_spec`) over every
  -- sequence of increments and drops, the stuck band included
  `LeanCodegen.Runtime.RefCount.Encodes.run,
  -- decided by `decide` in the `example`s of tests/LeanCodegenTest/CompCert.lean, which leave
  -- no declaration
  `LeanCodegen.CompCert.V318.Concrete.Memory.instDecidableEqPermission,
  `LeanCodegen.CompCert.V318.Concrete.instDecidableEqBitfield,
  -- an instance that `decide` reads, which leaves no declaration
  `LeanCodegen.EmitC.IntArithClight.instDecidableEqKind,
  -- a `dsimp` step of `ctorComposite_layout`'s `simp` (Runtime/Concrete/Layout.lean), which records
  -- no reference
  `LeanCodegen.CompCert.V318.Concrete.CompositeEnvironment.empty_apply,
  -- `objectPointerIndex` (Simulation/Concrete/Data/Proj.lean) rewrites with it
  `LeanCodegen.CompCert.V318.Concrete.sizeOf_pointer,
  -- `dsimp` steps that record no reference: the `simpa`s of
  -- `EntryAdapter.Certificate.lp64_headerCheckedProgram`, `Certificate.ofEntryAdapter` and
  -- `Certificate.lp64_adaptedExecutionResources` (Simulation/Concrete/Main/Program.lean) and of
  -- `assignmentAtDestination` (Simulation/Concrete/Jump/Erased.lean)
  `LeanCodegen.EmitC.Program.Certificate.lp64_headerCheckedProgram_input,
  `LeanCodegen.EmitC.EntryAdapter.Certificate.lp64_headerCheckedProgram_input,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.AllocationJumpDestination.rebaseLoweringState_binding,
  -- the complete-program form of the located-entry scalar-boxing edge: its exact statement is not
  -- a short corollary of `boxLetRecursive` (Simulation/Concrete/Data/Box.lean), so it stays
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ScalarBoxingProgramEnvironment.scalarBoxingEdge,
  -- the call of a generated function of a module runs its body in every runtime and
  -- at every continuation (`ReadyCallee.execution_closed`, entered by
  -- `GeneratedCallee.locatedRootAt`), and the call of `top` in every runtime with the
  -- scalar-boxing and constructor layers as its corollaries
  -- (Closing/Module.lean, Call/Callee.lean, CallChain/Mid.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ReadyCallee.execution_closed,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedCallee.locatedRootAt,
  `LeanCodegen.EndToEnd.CallChain.chainJoinsScoped,
  `LeanCodegen.EndToEnd.CallChain.topValue_eq,
  `LeanCodegen.EndToEnd.CallChain.topParams_eq,
  `LeanCodegen.EndToEnd.CallChain.topDeclaration_name,
  `LeanCodegen.EndToEnd.CallChain.topInputReady,
  `LeanCodegen.EndToEnd.CallChain.lookup_mid,
  `LeanCodegen.EndToEnd.CallChain.topReady,
  `LeanCodegen.EndToEnd.CallChain.topLookup,
  `LeanCodegen.EndToEnd.CallChain.topExecution_closed,
  `LeanCodegen.EndToEnd.CallChain.topDenote,
  `LeanCodegen.EndToEnd.CallChain.exists_topClosedSourceRun,
  `LeanCodegen.EndToEnd.CallChain.topReturns_some,
  -- a shaped body (object `cases` on a parameter) whose arms call the functions of a
  -- module of ready callees refines under the closed calls of the module, and its closing theorem
  -- from `BodyModule.validateShaped` over the program of the inline-closure header
  -- (Closing/ShapedModule.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ShapedBodyReady.shapedModuleCallRefines,
  `LeanCodegen.EndToEnd.Closing.Input.shapedModuleCallRefines_of_validateShaped,
  -- `codegen_certificate` (Tactic/Codegen/Certificate.lean), the generator of the
  -- per-example certificate lemmas: its lemma for an `okValue … |>.get` definition, and the
  -- `render_eq` it states on its own in the four examples whose `checks` held it as a field
  `LeanCodegen.EndToEnd.eq_ok_some_get,
  `LeanCodegen.EndToEnd.WrapOf.render_eq,
  `LeanCodegen.EndToEnd.CallChain.render_eq,
  `LeanCodegen.EndToEnd.FlipLoop.render_eq,
  `LeanCodegen.EndToEnd.ShiftLoop.render_eq,
  -- the located entry across a generated setter call, for every setter update
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.afterSetter,
  -- the `box` let step for every result relation
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.boxLetSimulation,
  -- the `UInt32` `unbox` let step for every result relation
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.unboxUInt32LetSimulation,
  -- every component of a lowered function
  `LeanCodegen.EmitC.SemanticBridge.lowerFunction_eq,
  -- the small natural literal let step for every result relation
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.naturalLetSimulation,
  -- the arguments of every unsigned width are canonical for its `uintN_t`
  `LeanCodegen.Runtime.Header.Inline.UIntWidth.castedValue,
  -- the link of the `Nat` comparisons at every runtime that includes the contracts
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.NatComparison.inline_of_prim,
  -- the concrete ghost reading of MPZ objects ties every source heap
  `LeanCodegen.CompCert.V318.Concrete.Runtime.MpzGhost.ofHeap_ties,
  -- every runtime extended by the contract layer includes it
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ContractLayer.includes_extend,
  -- the counted route of certify through `checkAt true`: the validator at `counted`,
  -- the counted run of a `CalleeBodyReadyAt` callee at headroom 0, its entry form, the counted
  -- call premise for unmapped calls, and `CountedBodyReady` without shapes at floor 0 as
  -- `CalleeBodyReadyAt … true`
  `LeanCodegen.CompCert.V318.Concrete.Runtime.BodyModule.validateAt_sound,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CalleeBodyReadyAt.countedClightCallRun_zero,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountedClightCallRun.entryCountedCallRun,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountedCallsRefine.of_eq_none,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountedBodyReady.calleeBodyReadyAt,
  -- header-row calls as counted runs that keep the counts of the caller, and the
  -- counted closing theorems over the header links of the callee route
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Header.countedCallsRefine_links,
  `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.entryCountedRefines_linked,
  `LeanCodegen.EndToEnd.Closing.Input.LineCalleeReady.entryCountedRefines_linked,
  -- the execution of a `box` let from its located entry, the scalar literal let
  -- step for every result relation, Clight tail and root, and the `lean_box(index)` let step for
  -- every result relation and Clight tail
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.boxLetExecution,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.scalarLiteralLetSimulation,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.boxedScalarLetSimulation,
  -- the closing theorem `certify_codegen` generates for the copy of
  -- `ObjectCasesModule.someByteIfEmpty`, at its generated parameters and shape context, on the
  -- empty list and on a `List.cons` object of the heap: the entry premises and the runs of the C
  -- function (tests/LeanCodegenTest/Codegen/ObjectCasesModuleRun.lean)
  `LeanCodegenTest.Codegen.ObjectCasesModuleRun.params_eq,
  `LeanCodegenTest.Codegen.ObjectCasesModuleRun.shapes_eq,
  `LeanCodegenTest.Codegen.ObjectCasesModuleRun.functionParameterTypes,
  `LeanCodegenTest.Codegen.ObjectCasesModuleRun.nilDenote,
  `LeanCodegenTest.Codegen.ObjectCasesModuleRun.consDenote,
  `LeanCodegenTest.Codegen.ObjectCasesModuleRun.calleeJoinsScoped,
  `LeanCodegenTest.Codegen.ObjectCasesModuleRun.exec_of_denote,
  `LeanCodegenTest.Codegen.ObjectCasesModuleRun.nilEntry,
  `LeanCodegenTest.Codegen.ObjectCasesModuleRun.consEntry_of_shapes,
  `LeanCodegenTest.Codegen.ObjectCasesModuleRun.consEntry,
  `LeanCodegenTest.Codegen.ObjectCasesModuleRun.nilCallRun,
  `LeanCodegenTest.Codegen.ObjectCasesModuleRun.consCallRun,
  `LeanCodegenTest.Codegen.ObjectCasesModuleRun.nilReturns_some,
  `LeanCodegenTest.Codegen.ObjectCasesModuleRun.consReturns_none,
  -- cross-module linking (LeanCodegen/EndToEnd/Closing/Link.lean): the
  -- certificate of a callee module is the contract of the calls the caller types, over the
  -- typed import of the callee's declarations, with its premises
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ParametersTyped.of_types_eq,
  `LeanCodegen.EndToEnd.callsRefine_importModule,
  `LeanCodegen.EndToEnd.SignaturesAgree.importModule_call,
  `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.moduleCertified,
  `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.callsRefine_importModule,
  -- the link of two Clight programs and its global environment
  -- (LeanCodegen/CompCert/V318/Concrete/Link.lean)
  `LeanCodegen.CompCert.V318.Concrete.Global.Environment.Resolves.empty,
  `LeanCodegen.CompCert.V318.Concrete.Global.Environment.Resolves.add,
  `LeanCodegen.CompCert.V318.Concrete.Global.Environment.Resolves.foldl,
  `LeanCodegen.CompCert.V318.Concrete.Global.DefinitionsBelowFrontier.foldl,
  -- the premises of the linking contract and the lookups in the merge of the C files
  -- for the two test modules LinkCallee and LinkCaller (tests/LeanCodegenTest/Codegen/LinkCaller.lean)
  `LeanCodegenTest.Codegen.LinkCaller.namesDisjoint,
  `LeanCodegenTest.Codegen.LinkCaller.signaturesAgree,
  `LeanCodegenTest.Codegen.LinkCaller.importModule_call,
  `LeanCodegenTest.Codegen.LinkCaller.callsRefine,
  `LeanCodegenTest.Codegen.LinkCaller.callerValid,
  `LeanCodegenTest.Codegen.LinkCaller.callerChecks,
  `LeanCodegenTest.Codegen.LinkCaller.identifier_eq,
  `LeanCodegenTest.Codegen.LinkCaller.tagDeclaration_lookup,
  `LeanCodegenTest.Codegen.LinkCaller.tagDeclaration_mem,
  `LeanCodegenTest.Codegen.LinkCaller.declaresFunction,
  `LeanCodegenTest.Codegen.LinkCaller.calleeLookup,
  -- the setup of a branch on the tag of an object discriminant: the call of
  -- lean_obj_tag runs and the lowered tag evaluates to the source case tag
  `LeanCodegen.CompCert.V318.Concrete.Runtime.exists_framedObjectTagSetup,
  -- an object cases emitted as a switch on lean_obj_tag
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.framedObjectTagSwitchRecursive,
  -- the source model of the generated claims runs `dec` and `del` by the concrete
  -- reference effects; code without them has the same runs at the empty relations
  `LeanCodegen.Runtime.ReferenceDecrement.nonfinal,
  `LeanCodegen.Source.exec_withReferenceEffects,
  `LeanCodegen.Source.exec_withReferenceEffects_iff,
  `LeanCodegen.Source.Model.prims_decrementRefinement,
  `LeanCodegen.Source.Model.exec_dec_persistent,
  `LeanCodegen.Source.Model.exec_dec_nonfinal,
  `LeanCodegen.Source.Model.exec_model_iff_of_releaseFree,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.prims_withPartialApply_decrementRefinement,
  `LeanCodegen.Source.Claim.releaseFree_of_scopedOk,
  `LeanCodegen.Source.Claim.exec_literalPrimitives_of_denote,
  -- rules for `lean_dec` and `lean_dec_ref` in the reference-count layer
  `LeanCodegen.CompCert.V318.Concrete.Runtime.DecRefRuntimeLayer.Release.functional,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.exists_taggedDec_transition,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.exists_heapDec_transition,
  -- contract theorems that only the elaboration of
  -- tests/LeanCodegenTest/Header/Contract.lean uses (no compiled term refers to them)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ContractLayer.extend_eq_of_includes,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.NatComparison.rule_det,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ContractLayer.Includes.lift,
  -- contract theorems that only the elaboration of
  -- tests/LeanCodegenTest/Header/Contract.lean uses (no compiled term refers to them)
  `LeanCodegen.EmitC.Direct.unboxOperationResultType_ne_void,
  `LeanCodegen.EmitC.Correspondence.SupportedType.boxOperationName_eq,
  `LeanCodegen.EmitC.Correspondence.SupportedType.unboxOperationName_eq,
  -- CompCert's partial link of two Clight programs (link_prog, link_program), the
  -- merge it returns and the global environment of the merge
  -- (LeanCodegen/CompCert/V318/Concrete/Link.lean)
  `List.eq_of_isEqv,
  `LeanCodegen.CompCert.V318.Clight.Fundef.isSome_link?_of_linkCheck,
  `LeanCodegen.CompCert.V318.Clight.GlobVar.isSome_link?_of_linkCheck,
  `LeanCodegen.CompCert.V318.Clight.GlobDef.isSome_link?_of_linkCheck,
  `LeanCodegen.CompCert.V318.Clight.GlobDef.link?_getD_of_keepCheck,
  `LeanCodegen.CompCert.V318.Clight.Member.eq_of_beq,
  `LeanCodegen.CompCert.V318.Clight.CompositeDefinition.eq_of_beq,
  `LeanCodegen.CompCert.V318.Clight.ProgramInput.linkable_of_linkableCheck,
  `LeanCodegen.CompCert.V318.Clight.ProgramInput.linkInPlace?_eq_some_of_linkableCheck,
  `LeanCodegen.CompCert.V318.Clight.ProgramInput.linkEntry_eq_of_keepCheck,
  -- the certificates of a module move into a program extension and into its in-place
  -- link (LeanCodegen/EndToEnd/Closing/Link.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ConstructorRuntimeLayer.Call.of_composites_eq,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ConstructorRuntimeLayer.extend_eq_of_composites_eq,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ScalarSetRuntimeLayer.Call.of_composites_eq,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ScalarSetRuntimeLayer.extend_eq_of_composites_eq,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ArgumentsCasted.of_withInput,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClightCallRun.ofProgramExtension,
  `LeanCodegen.EndToEnd.dispatcher_eq_of_composites_eq,
  `LeanCodegen.EndToEnd.ModuleCertified.ofProgramExtension,
  `LeanCodegen.EndToEnd.ModuleCertified.ofLinkInPlace,
  -- the certificate of tagByte in the in-place link of the callee's program with the
  -- caller's declaration (tests/LeanCodegenTest/Codegen/LinkCaller.lean)
  `LeanCodegenTest.Codegen.LinkCaller.calleeFirst_linkable,
  `LeanCodegenTest.Codegen.LinkCaller.calleeEntries_unchanged,
  `LeanCodegenTest.Codegen.LinkCaller.calleeFirst_compositeTypes,
  `LeanCodegenTest.Codegen.LinkCaller.calleeFirstProgram,
  `LeanCodegenTest.Codegen.LinkCaller.calleeFirst_link,
  `LeanCodegenTest.Codegen.LinkCaller.calleeFirst_callsRefine,
  `LeanCodegen.CompCert.V318.Clight.GlobDef.link?_getD_of_isInternal,
  `LeanCodegen.CompCert.V318.Clight.GlobDef.link?_of_isExternalDeclaration,
  `LeanCodegen.CompCert.V318.Clight.GlobDef.DeclaresFunction.isExternalDeclaration,
  `LeanCodegen.CompCert.V318.Clight.linkEntry_fst,
  `LeanCodegen.CompCert.V318.Clight.linkEntry_of_link?_getD,
  `LeanCodegen.CompCert.V318.Clight.linkEntry_of_isExternalDeclaration,
  `LeanCodegen.CompCert.V318.Concrete.Global.resolves_merge,
  `LeanCodegen.CompCert.V318.Concrete.Global.ofProgram_merge,
  `LeanCodegen.CompCert.V318.Concrete.Global.ofProgram_merge_findSymbol,
  `LeanCodegen.CompCert.V318.Concrete.Global.ofProgram_merge_findDefinition,
  `LeanCodegen.CompCert.V318.Concrete.Global.ofProgram_merge_findFunction,
  `LeanCodegen.CompCert.V318.Concrete.Global.ofProgram_merge_member,
  `LeanCodegen.CompCert.V318.Concrete.Global.ofProgram_merge_resolved,
  -- the caller's and the callee's C files do not link (static _G_initialized); the
  -- caller's declaration alone links with the callee (tests/LeanCodegenTest/Codegen/LinkCaller.lean)
  `LeanCodegenTest.Codegen.LinkCaller.merge_resolves_tagIdentifier,
  `LeanCodegenTest.Codegen.LinkCaller.tagIdentifier_not_internal,
  `LeanCodegenTest.Codegen.LinkCaller.declarationProgram_linkable,
  -- the cons branch of someByteIfEmpty from every memory, through the heap image of
  -- one List.cons object (tests/LeanCodegenTest/Codegen/ObjectCasesModuleRun.lean)
  `LeanCodegenTest.Codegen.ObjectCasesModuleRun.consImage_wellFormed,
  `LeanCodegenTest.Codegen.ObjectCasesModuleRun.consMemory_related,
  `LeanCodegenTest.Codegen.ObjectCasesModuleRun.cons_header,
  `LeanCodegenTest.Codegen.ObjectCasesModuleRun.consMemory_holds,
  `LeanCodegenTest.Codegen.ObjectCasesModuleRun.consReturns_none_of_consMemory,
  -- the Nat comparisons of the contract registry as uint8 externs
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CallResultType.externType?_of_contractNames,
  -- the Clight1 bodies of lean_nat_{eq,lt,le} and lean_nat_dec_{eq,lt,le} pinned to
  -- the CompCert 3.18 slice, and their steps (LeanCodegen/Runtime/Header/NatCompare.lean)
  `LeanCodegen.EmitC.NatCompareClight.clight1CompareFunction_body,
  `LeanCodegen.EmitC.NatCompareClight.clight1DecFunction_body,
  `LeanCodegen.EmitC.NatCompareClight.clight1_compare_scalar_steps,
  `LeanCodegen.EmitC.NatCompareClight.clight1_compare_heap_steps,
  `LeanCodegen.EmitC.NatCompareClight.clight1_dec_steps,
  -- the source-stage initialization certificate of the data header, sibling of the
  -- Inline and DataSetter certificates above; no proof uses it since BuildWitness extends SourceStageWitness
  `LeanCodegen.EmitC.GeneratedMain.DataRuntimeHeaderClight.initializationBoundaryCertificate_of_build,
  -- the nonpersistent `inc`, `dec` and checked `dec` steps at every root frame, fact
  -- and result relation (LeanCodegen/Simulation/Concrete/Heap/Counted.lean), and the unframed
  -- counted simulations as their case of no reserved block
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedIncRecursive,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedDecRecursive,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedCheckedDecRecursive,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.FactLocatedRecursive.countedLocatedRecursiveWith,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.FactLocatedRecursive.of_countedLocatedRecursiveWith,
  -- the counted step of a nonpersistent `dec` over the dispatcher rules
  -- `Call.taggedDec` and `Call.heapDec` (LeanCodegen/Simulation/Concrete/Heap/DecrementCall.lean),
  -- the LP64 decrement header, the validator's rejection of a nonpersistent `dec`, and the source
  -- release of a count that is not final (LeanCodegen/Runtime/RefCount/KeptFields.lean), and the
  -- encoding of a final count (LeanCodegen/Runtime/RefCount/Encoding.lean)
  `LeanCodegen.EmitC.OwnershipDecrement.singleCall_lowering,
  `LeanCodegen.EmitC.OwnershipDecrementExecution.selectedExternal_eq,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedDecCallRecursive,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.BodyModule.checkAt_rc_dec_nonpersistent,
  `LeanCodegen.Runtime.SynchronousRelease.eq_of_decrementNonfinal_self,
  `LeanCodegen.Runtime.SynchronousRelease.decrementNonfinal_of_not_final,
  `LeanCodegen.Runtime.RefCount.Final.encodes_eq,
  -- the Nat comparisons on the concrete model under the contract: the concrete
  -- instances of the step hypotheses, the call run and the call route
  -- (LeanCodegen/Runtime/Contract/NatCompare.lean, Contract/Call.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.NatComparison.binary_long,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.NatComparison.natOf_shape,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.NatComparison.slice_slicesProgram,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.NatComparison.arguments_of_entry,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.NatComparison.environment_of_entry,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.NatComparison.scalarBranch_of_tagged,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.NatComparison.heapBranch_of_not_tagged,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.NatComparison.compare_callReturn,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.NatComparison.dec_callReturn,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.NatComparison.source_of_ofSource?,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.NatComparison.prim_arguments,
  -- the heap step that grows the MPZ objects, and call runs under every invariant that the calls
  -- keep (Contract/Call.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.MpzGrown.allocate,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClightCallRun.when,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CallsRefine.when,
  -- CompCert's definition map prog_defmap (last definition wins), linkability over it,
  -- the definition map of the merge, and the in-place link, which is not CompCert's link (
  -- LeanCodegen/CompCert/V318/Concrete/Link.lean)
  `LeanCodegen.CompCert.V318.Clight.definitionMap_nil,
  `LeanCodegen.CompCert.V318.Clight.foldl_setDefinition,
  `LeanCodegen.CompCert.V318.Clight.definitionMap_cons,
  `LeanCodegen.CompCert.V318.Clight.definitionMap_append,
  `LeanCodegen.CompCert.V318.Clight.definitionMap_eq_none_iff,
  `LeanCodegen.CompCert.V318.Clight.definitionMap_eq_lookup,
  `LeanCodegen.CompCert.V318.Clight.definitionMap_map,
  `LeanCodegen.CompCert.V318.Clight.definitionMap_filter,
  `LeanCodegen.CompCert.V318.Clight.ProgramInput.definitionMap_merge,
  `LeanCodegen.CompCert.V318.Clight.ProgramInput.linkInPlace?_eq_some_iff,
  `LeanCodegen.CompCert.V318.Clight.ProgramInput.not_linkable_of_private,
  `LeanCodegen.CompCert.V318.Concrete.Global.ofProgram_linkInPlace_findSymbol,
  `LeanCodegen.CompCert.V318.Concrete.Global.ofProgram_linkInPlace_findFunction,
  `LeanCodegen.CompCert.V318.Concrete.Global.ofProgram_linkInPlace_member,
  `LeanCodegen.CompCert.V318.Concrete.Global.ofProgram_linkInPlace_resolved,
  -- the LinkCaller lookups over the definition map and the counterexample to a lookup at the source map
  -- (tests/LeanCodegenTest/Codegen/LinkCaller.lean)
  `LeanCodegenTest.Codegen.LinkCaller.calleeDefinitionMap,
  `LeanCodegenTest.Codegen.LinkCaller.not_linkable,
  `LeanCodegenTest.Codegen.LinkCaller.declarationProgram_linkInPlace_resolves,
  `LeanCodegenTest.Codegen.LinkCaller.duplicateFirst_linkable,
  `LeanCodegenTest.Codegen.LinkCaller.duplicateFirst_definitionMap_merge,
  -- Clight executions under a larger global environment and more external calls
  -- (LeanCodegen/Simulation/Main/RuntimeExtension.lean)
  `LeanCodegen.CompCert.V318.ClightSemantics.Model.Globals,
  `LeanCodegen.CompCert.V318.ClightSemantics.Model.withGlobals,
  `LeanCodegen.CompCert.V318.ClightSemantics.Continuation.withGlobals,
  `LeanCodegen.CompCert.V318.ClightSemantics.State.withGlobals,
  `LeanCodegen.CompCert.V318.ClightSemantics.Continuation.restrict,
  `LeanCodegen.CompCert.V318.ClightSemantics.Continuation.withGlobals_restrict,
  `LeanCodegen.CompCert.V318.ClightSemantics.EvalExpr.withGlobals,
  `LeanCodegen.CompCert.V318.ClightSemantics.EvalLValue.withGlobals,
  `LeanCodegen.CompCert.V318.ClightSemantics.EvalExprList.withGlobals,
  `LeanCodegen.CompCert.V318.ClightSemantics.AllocateVariables.withGlobals,
  `LeanCodegen.CompCert.V318.ClightSemantics.BindParameters.withGlobals,
  `LeanCodegen.CompCert.V318.ClightSemantics.createUndefinedTemps_withGlobals,
  `LeanCodegen.CompCert.V318.ClightSemantics.FunctionEntry1.withGlobals,
  `LeanCodegen.CompCert.V318.ClightSemantics.Step.withGlobals,
  `LeanCodegen.CompCert.V318.ClightSemantics.Steps.withGlobals,
  `LeanCodegen.CompCert.V318.Concrete.CheckedProgram.withInput,
  `LeanCodegen.CompCert.V318.Concrete.checkProgram_withInput,
  `LeanCodegen.CompCert.V318.Concrete.clightGlobals,
  `LeanCodegen.CompCert.V318.Concrete.Steps.ofProgramExtension,
  -- the in-place link keeps every function of a first program whose definitions it
  -- does not change (LeanCodegen/CompCert/V318/Concrete/Link.lean)
  `LeanCodegen.CompCert.V318.Concrete.Global.ofProgram_linkInPlace_findFunction_of_linkEntry_eq,
  -- Boolean linkability and keep tests that the kernel evaluates, and their soundness
  -- one step per construct for every root frame, invariant and result relation
  -- (LocatedRecursiveWith, Simulation/Concrete/Recursive.lean; framed twins)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.intro,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.elim,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.WritableLocatedRecursiveWith.intro,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.WritableLocatedRecursiveWith.elim,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RootFrame.Preserves.ofAvoids,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.returnLocal,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.unreachable,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.scalarIf,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.scalarTwoConstructor,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.boxedScalarLet,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.naturalLet,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.scalarLet,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.projectionLet,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.unboxUInt32Let,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RootFrame.Preserves.existing,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RootFrame.Preserves.assignLocation,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LetPreservesWith.holds,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedFunctionStateRelation.moduleCallAssignment_after_of_rootFrame,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.callLet_of_lowering,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.callLet,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.externCallLet,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.selfTailLet,
  -- the self tail restart and closed runs at every root frame
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RootFrame.ReturnTyped,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RootFrame.withPremises.intro,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RootFrame.withPreserves.intro,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.SelfTailFunction.BodyAt,
  -- the release premise of the counted `dec` step and its instances; the counted
  -- route on the module route (ready signatures from the members' counted callees); the
  -- persistent `inc` and `dec` steps at every root frame, invariant and result relation
  -- the lowered translation unit defines the Nat comparison bodies, the call step
  -- under a world predicate (`ClightCallRunWhen`)
  `LeanCodegen.EmitC.ToClight.forall_mem_of_mapM_eq_ok,
  `LeanCodegen.EmitC.ToClight.exists_of_mem_natCompareDefinitions,
  `LeanCodegen.EmitC.ToClight.exists_of_mem_headerDefinitions,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClightCallRunWhen.resultTyped_of_relation,
  -- the contract route of a body: the line check over the alternatives, and the
  -- linked closing step at the contract runtime
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ContractLine.check_of_checkAlternativeList,
  `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.contractCallRefines_linked,
  `LeanCodegen.EndToEnd.Closing.Input.lowered_mem,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.BodyProfile.contract,
  -- Clight runs under injective identifier renamings (withGlobals: the identity)
  `LeanCodegen.CompCert.V318.Clight.Expr.rename,
  `LeanCodegen.CompCert.V318.Clight.Expr.typeOf_rename,
  `LeanCodegen.CompCert.V318.Clight.Expr.rename_id,
  `LeanCodegen.CompCert.V318.Clight.Statement.rename,
  `LeanCodegen.CompCert.V318.Clight.LabeledStatements.rename,
  `LeanCodegen.CompCert.V318.Clight.Statement.rename_id,
  `LeanCodegen.CompCert.V318.Clight.LabeledStatements.rename_id,
  `LeanCodegen.CompCert.V318.Clight.Function.rename,
  `LeanCodegen.CompCert.V318.Clight.Function.rename_id,
  `LeanCodegen.CompCert.V318.Clight.Fundef.rename,
  `LeanCodegen.CompCert.V318.Clight.Fundef.rename_id,
  `LeanCodegen.CompCert.V318.Clight.InitData.rename,
  `LeanCodegen.CompCert.V318.Clight.GlobDef.rename,
  `LeanCodegen.CompCert.V318.Clight.ProgramInput.rename,
  `LeanCodegen.CompCert.V318.Clight.Function.FixesLocals,
  `LeanCodegen.CompCert.V318.Clight.Ident.swap,
  `LeanCodegen.CompCert.V318.Clight.Ident.swap_swap,
  `LeanCodegen.CompCert.V318.Clight.Ident.swap_injective,
  `LeanCodegen.CompCert.V318.Clight.Ident.swapAll,
  `LeanCodegen.CompCert.V318.Clight.Ident.swapAll_injective,
  `LeanCodegen.CompCert.V318.Clight.ProgramInput.localsFixed,
  `LeanCodegen.CompCert.V318.Clight.ProgramInput.fixesLocals_of_localsFixed,
  `LeanCodegen.CompCert.V318.ClightSemantics.fundefType_rename,
  `LeanCodegen.CompCert.V318.ClightSemantics.sequenceOfLabeledStatements_rename,
  `LeanCodegen.CompCert.V318.ClightSemantics.selectSwitchDefault_rename,
  `LeanCodegen.CompCert.V318.ClightSemantics.selectSwitchCase_rename,
  `LeanCodegen.CompCert.V318.ClightSemantics.selectSwitch_rename,
  `LeanCodegen.CompCert.V318.ClightSemantics.Continuation.rename,
  `LeanCodegen.CompCert.V318.ClightSemantics.State.rename,
  `LeanCodegen.CompCert.V318.ClightSemantics.Continuation.rename_id,
  `LeanCodegen.CompCert.V318.ClightSemantics.State.rename_id,
  `LeanCodegen.CompCert.V318.ClightSemantics.Continuation.callContinuation_rename,
  `LeanCodegen.CompCert.V318.ClightSemantics.Continuation.IsCall.rename,
  `LeanCodegen.CompCert.V318.ClightSemantics.foundRename,
  `LeanCodegen.CompCert.V318.ClightSemantics.findLabel_rename,
  `LeanCodegen.CompCert.V318.ClightSemantics.findLabelInLabeled_rename,
  `LeanCodegen.CompCert.V318.ClightSemantics.LocalEnvironment.Fixes,
  `LeanCodegen.CompCert.V318.ClightSemantics.Continuation.Fixes,
  `LeanCodegen.CompCert.V318.ClightSemantics.Continuation.Fixes.callContinuation,
  `LeanCodegen.CompCert.V318.ClightSemantics.findLabel_fixes,
  `LeanCodegen.CompCert.V318.ClightSemantics.findLabelInLabeled_fixes,
  `LeanCodegen.CompCert.V318.ClightSemantics.EvalExpr.rename,
  `LeanCodegen.CompCert.V318.ClightSemantics.EvalLValue.rename,
  `LeanCodegen.CompCert.V318.ClightSemantics.EvalExprList.rename,
  `LeanCodegen.CompCert.V318.ClightSemantics.Model.Renaming,
  `LeanCodegen.CompCert.V318.ClightSemantics.State.Fixes,
  `LeanCodegen.CompCert.V318.ClightSemantics.Step.rename,
  `LeanCodegen.CompCert.V318.ClightSemantics.Steps.rename,
  `LeanCodegen.CompCert.V318.ClightSemantics.Continuation.fixes_id,
  `LeanCodegen.CompCert.V318.ClightSemantics.State.fixes_id,
  `LeanCodegen.CompCert.V318.ClightSemantics.Model.Renaming.ofExtension,
  `LeanCodegen.CompCert.V318.Concrete.Global.ofProgram_rename_findSymbol,
  `LeanCodegen.CompCert.V318.Concrete.Global.ofProgram_rename_findFunction,
  `LeanCodegen.CompCert.V318.Concrete.Global.foldl_findDefinition_mem,
  `LeanCodegen.CompCert.V318.Concrete.Global.ofProgram_findFunction_mem,
  `LeanCodegen.CompCert.V318.Concrete.clightRenaming,
  `LeanCodegen.CompCert.V318.Concrete.Steps.ofRenaming,
  -- block relocation of the concrete memory and scalar operations (Relocate.lean)
  `LeanCodegen.CompCert.V318.Concrete.Value.relocate,
  `LeanCodegen.CompCert.V318.Concrete.Value.relocate_id,
  `LeanCodegen.CompCert.V318.Concrete.Value.relocate_injective,
  `LeanCodegen.CompCert.V318.Concrete.Memory.MemValue.relocate,
  `LeanCodegen.CompCert.V318.Concrete.Memory.MemValue.relocate_id,
  `LeanCodegen.CompCert.V318.Concrete.Memory.MemValue.relocate_injective,
  `LeanCodegen.CompCert.V318.Concrete.Memory.MemValue.map_relocate_injective,
  `LeanCodegen.CompCert.V318.Concrete.Memory.projectBytes_relocate,
  `LeanCodegen.CompCert.V318.Concrete.Memory.injectBytes_relocate,
  `LeanCodegen.CompCert.V318.Concrete.Memory.undefinedCells_relocate,
  `LeanCodegen.CompCert.V318.Concrete.Memory.injectValueRec_relocate,
  `LeanCodegen.CompCert.V318.Concrete.Memory.injectValue_relocate,
  `LeanCodegen.CompCert.V318.Concrete.Memory.projectValue_relocate,
  `LeanCodegen.CompCert.V318.Concrete.Memory.loadResult_relocate,
  `LeanCodegen.CompCert.V318.Concrete.Memory.encode_relocate,
  `LeanCodegen.CompCert.V318.Concrete.Memory.decode_relocate,
  `LeanCodegen.CompCert.V318.Concrete.Memory.getCells_relocate,
  `LeanCodegen.CompCert.V318.Concrete.Memory.setCells_relocate,
  `LeanCodegen.CompCert.V318.Concrete.Memory.State.Relocates.refl,
  `LeanCodegen.CompCert.V318.Concrete.Memory.State.Relocates.contents_eq,
  `LeanCodegen.CompCert.V318.Concrete.Memory.State.Relocates.hasPermission,
  `LeanCodegen.CompCert.V318.Concrete.Memory.State.Relocates.rangePermission,
  `LeanCodegen.CompCert.V318.Concrete.Memory.State.Relocates.validAccess,
  `LeanCodegen.CompCert.V318.Concrete.Memory.State.Relocates.validPointer,
  `LeanCodegen.CompCert.V318.Concrete.Memory.State.Relocates.weakValidPointer,
  `LeanCodegen.CompCert.V318.Concrete.Memory.State.Relocates.load,
  `LeanCodegen.CompCert.V318.Concrete.Memory.State.Relocates.loadBytes,
  `LeanCodegen.CompCert.V318.Concrete.Memory.State.Relocates.updateContents,
  `LeanCodegen.CompCert.V318.Concrete.Memory.State.Relocates.store,
  `LeanCodegen.CompCert.V318.Concrete.Memory.State.Relocates.storeBytes,
  `LeanCodegen.CompCert.V318.Concrete.Memory.State.Relocates.allocate,
  `LeanCodegen.CompCert.V318.Concrete.Memory.State.Relocates.clearRange_relocate,
  `LeanCodegen.CompCert.V318.Concrete.Memory.State.Relocates.free,
  `LeanCodegen.CompCert.V318.Concrete.Memory.State.Relocates.freeList,
  `LeanCodegen.CompCert.V318.Concrete.Memory.State.Relocates.dropPermission,
  `LeanCodegen.CompCert.V318.Concrete.Scalar.valueOfBool_relocate,
  `LeanCodegen.CompCert.V318.Concrete.Scalar.weakValidPointer_relocate,
  `LeanCodegen.CompCert.V318.Concrete.Scalar.cast_relocate,
  `LeanCodegen.CompCert.V318.Concrete.Scalar.boolValue_relocate,
  `LeanCodegen.CompCert.V318.Concrete.Scalar.pointerCompare_relocate,
  `LeanCodegen.CompCert.V318.Concrete.Scalar.evaluateWord32_relocate,
  `LeanCodegen.CompCert.V318.Concrete.Scalar.evaluateWord64_relocate,
  `LeanCodegen.CompCert.V318.Concrete.Scalar.evaluateBinary64_relocate,
  `LeanCodegen.CompCert.V318.Concrete.Scalar.evaluateBinary32_relocate,
  `LeanCodegen.CompCert.V318.Concrete.Scalar.binaryArithmetic_relocate,
  `LeanCodegen.CompCert.V318.Concrete.Scalar.add_relocate,
  `LeanCodegen.CompCert.V318.Concrete.Scalar.subtract_relocate,
  `LeanCodegen.CompCert.V318.Concrete.Scalar.compare_relocate,
  `LeanCodegen.CompCert.V318.Concrete.Scalar.unary_relocate,
  `LeanCodegen.CompCert.V318.Concrete.Scalar.binary_relocate,
  `LeanCodegen.CompCert.V318.Concrete.Scalar.switchArgument_relocate,
  `LeanCodegen.CompCert.V318.Concrete.Memory.State.Relocates.eq_of_id,
  `LeanCodegen.CompCert.V318.Concrete.Global.storeZeroBytes_relocate,
  `LeanCodegen.CompCert.V318.Concrete.Global.storeZeros_relocate,
  `LeanCodegen.CompCert.V318.Concrete.Global.storeInitData_relocate,
  `LeanCodegen.CompCert.V318.Concrete.Global.storeInitDataList_relocate,
  `LeanCodegen.CompCert.V318.Concrete.Global.allocateGlobal_relocate,
  `LeanCodegen.CompCert.V318.Concrete.Global.allocateGlobals_relocate,
  -- initial memory of a merge, and the renumbering of the blocks of its second program
  `LeanCodegen.CompCert.V318.Concrete.Global.allocateGlobals_append,
  `LeanCodegen.CompCert.V318.Concrete.Global.allocateGlobals_merge_first,
  `LeanCodegen.CompCert.V318.Concrete.Global.initialMemory_merge,
  `LeanCodegen.CompCert.V318.Concrete.Global.Environment.SymbolsDistinct.empty,
  `LeanCodegen.CompCert.V318.Concrete.Global.Environment.SymbolsDistinct.add,
  `LeanCodegen.CompCert.V318.Concrete.Global.Environment.SymbolsDistinct.foldl,
  `LeanCodegen.CompCert.V318.Concrete.Global.ofProgram_symbolsDistinct,
  -- completeness of linkableCheck (it accepts exactly the linkable programs)
  -- Clight expression evaluation, dereference and assignment under relocation
  `LeanCodegen.CompCert.V318.Concrete.Memory.State.Relocates.loadPointer,
  `LeanCodegen.CompCert.V318.Concrete.Memory.dereferenceLocation_relocate,
  `LeanCodegen.CompCert.V318.Concrete.Memory.State.Relocates.storePointer,
  `LeanCodegen.CompCert.V318.Concrete.Memory.assignLocation_relocate,
  `LeanCodegen.CompCert.V318.Concrete.EvalRelocation.refl,
  `LeanCodegen.CompCert.V318.Concrete.EvalRelocation.expr,
  `LeanCodegen.CompCert.V318.Concrete.EvalRelocation.lvalue,
  `LeanCodegen.CompCert.V318.Concrete.EvalRelocation.exprList,
  -- Clight steps, runs and the function entry of clightModel under relocation
  `LeanCodegen.CompCert.V318.Concrete.FrameRelocation.refl,
  `LeanCodegen.CompCert.V318.Concrete.FrameRelocation.elements,
  `LeanCodegen.CompCert.V318.Concrete.FrameRelocation.blocksOfLocals,
  `LeanCodegen.CompCert.V318.Concrete.FrameRelocation.set,
  `LeanCodegen.CompCert.V318.Concrete.FrameRelocation.setOptionalTemp,
  `LeanCodegen.CompCert.V318.Concrete.ContinuationRelocation.callContinuation,
  `LeanCodegen.CompCert.V318.Concrete.ContinuationRelocation.isCall,
  `LeanCodegen.CompCert.V318.Concrete.findLabel_relocate,
  `LeanCodegen.CompCert.V318.Concrete.findLabelInLabeled_relocate,
  `LeanCodegen.CompCert.V318.Concrete.LabelRelocation.of_some,
  `LeanCodegen.CompCert.V318.Concrete.Value.map_relocate_id,
  `LeanCodegen.CompCert.V318.Concrete.StepRelocation.refl,
  `LeanCodegen.CompCert.V318.Concrete.StepRelocation.evalRelocation,
  `LeanCodegen.CompCert.V318.Concrete.StepRelocation.findFunction,
  `LeanCodegen.CompCert.V318.Concrete.StepRelocation.step,
  `LeanCodegen.CompCert.V318.Concrete.StepRelocation.steps,
  `LeanCodegen.CompCert.V318.Concrete.createUndefinedTemps_relocate,
  `LeanCodegen.CompCert.V318.Concrete.bindParameters_relocate,
  `LeanCodegen.CompCert.V318.Concrete.allocateVariables_relocate,
  `LeanCodegen.CompCert.V318.Concrete.functionEntry1_relocate,
  `LeanCodegen.CompCert.V318.Concrete.StepRelocation.ofFunctionEntry1,
  -- keepCheck is not complete
  `LeanCodegen.CompCert.V318.Clight.GlobDef.exists_link?_eq_self_keepCheck_eq_false,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.DecrementKept,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.DecrementKept.of_countsAbove,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.DecrementKept.of_pairCell,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.DecrementKept.decrementReady,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.DecrementReady,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.DecrementReady.of_ownedLocalsReady,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.DecrementReady.of_countsAbove,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ReadySignaturesAt.exists_of_callees,
  `LeanCodegen.EndToEnd.ModuleEntryCountedRefines,
  `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.exists_countedCallee,
  `LeanCodegen.EndToEnd.Closing.moduleEntryCountedRefines_linked,
  `LeanCodegen.EndToEnd.Closing.moduleEntryCountedRefines,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.persistentIncRecursive,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.persistentDecRecursive,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedPersistentIncRecursive,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedPersistentDecRecursive,
  -- one-direction inversions in place of two equivalences (4(h))
  `LeanCodegen.EvalLet.literal_inv,
  `LeanCodegen.Runtime.State.CoversExcept.covers_of_nil,
  -- the owner count of a constructor-field transfer, shared by the balanced and
  -- covering forms
  `LeanCodegen.Runtime.State.transferConstructorField_owners,
  -- the counted partial-application let (`CalleeBodyReadyAt.pap`), its memory facts and
  -- the soundness of its check (`BodyProfile.checkPap`)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.PapLetMemoryRun.agreesAt,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.PapLetMemoryRun.freshCount,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.PapLetMemoryRun.preservesReservedBlocks,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountsReady.papLet,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedPapLetRecursive,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.not_mem_of_localAbsent,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.PapLetCallee.exists_of_check,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.BodyProfile.checkPap_sound,
  -- the callee route takes partial applications: the callable readiness of a
  -- member of the function section, the partial-application readiness at the certified program,
  -- the arities of the globals, and the callee at a readiness of the program
  `LeanCodegen.EmitC.PartialApplicationCallableReadiness.DeclarationsReady.declReady_of_mem,
  `LeanCodegen.EndToEnd.Closing.Input.partialApplicationsReadyAt,
  `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.calleeWith,
  `LeanCodegen.EndToEnd.Closing.contextCoversGlobals_of_functionArity,
  -- and the compiler-produced partial application of `addTo`, with a captured object and no
  -- increment, on the counted route: the kernel evaluation of `checkPap`, its soundness theorem,
  -- the Clight statement and run, and the arity rejection
  -- (tests/LeanCodegenTest/Codegen/CountedPap.lean)
  `LeanCodegen.Tactic.CountedPapTests.addTo.codegen.refines,
  `LeanCodegen.Tactic.CountedPapTests.addTo_checkPap,
  `LeanCodegen.Tactic.CountedPapTests.addTo_bodyReady,
  `LeanCodegen.Tactic.CountedPapTests.addTo_refines,
  `LeanCodegen.Tactic.CountedPapTests.addToGlobals_target,
  `LeanCodegen.Tactic.CountedPapTests.addTo_sourceRun,
  `LeanCodegen.Tactic.CountedPapTests.addTo_clightRun,
  `LeanCodegen.Tactic.CountedPapTests.addTo_checkPap_arity,
  -- the external declarations that a unit repeats from its header are dropped by
  -- `Program.assemble`
  `LeanCodegen.EmitC.Program.eq_of_declarationTypeBEq,
  `LeanCodegen.EmitC.Program.eq_of_declarationTypesBEq,
  `LeanCodegen.EmitC.Program.ExternalType.eq_of_ctorIdx_eq,
  `LeanCodegen.EmitC.Program.eq_of_externalTypesBEq,
  `LeanCodegen.EmitC.Program.eq_of_externalDeclarationBEq,
  `LeanCodegen.EmitC.Program.mem_of_repeatsDeclaration,
  `LeanCodegen.EmitC.Program.mem_or_mem_withoutRepeatedDeclarations,
  `LeanCodegen.EmitC.Program.withoutRepeatedDeclarations_sublist,
  `LeanCodegen.EmitC.Program.withoutRepeatedDeclarations_idem,
  `LeanCodegen.EmitC.Program.mem_names_withoutRepeatedDeclarations,
  `LeanCodegen.EmitC.Program.unresolvedHeaderCallees_withoutRepeatedDeclarations,
  -- closed constants: the statics function of a table of ground statics, the
  -- source read of a closed term under `withGroundStatics`, and the table placed in the initial
  -- memory of a certificate's program (Simulation/Concrete/Body/Ground.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GroundStatics.staticAddress,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GroundStatics.staticAddress_of_mem,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GroundStatics.withGroundStatics_read,
  `LeanCodegen.CompCert.V318.Concrete.Global.GroundRepresents.pointer,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GroundStatics.placed_initialMemory,
  -- the ground read `x = (lean_object *)(g);`, its lowering inversion and the step lemma at
  -- `LocatedRecursiveWith` (Simulation/Concrete/Body/GroundRead.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.groundReadLowering,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.dereference_objectPointer_of_load,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.evalGroundReadExpression,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LetAssignmentExecution.steps,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LetAssignmentExecution.capturedRead,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LetAssignmentExecution.afterCapturedReads,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LetAssignmentExecution.afterLocated,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LetAssignmentExecution.groundRead,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RootFrame.StaticsPlaced.entry,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.groundReadLet,
  -- runs of a program under a resolution that defines a function the program declares
  -- external, with `Step.rename` its corollary (LeanCodegen/Simulation/Main/RuntimeExtension.lean),
  -- and the input of `callTag` that ties the body of the link to its declaration
  -- (tests/LeanCodegenTest/Codegen/LinkCaller.lean)
  `LeanCodegen.CompCert.V318.ClightSemantics.Model.Resolution,
  `LeanCodegen.CompCert.V318.ClightSemantics.Model.Renaming.toResolution,
  `LeanCodegen.CompCert.V318.ClightSemantics.State.resolve,
  `LeanCodegen.CompCert.V318.ClightSemantics.Model.Renaming.resolve_eq,
  `LeanCodegen.CompCert.V318.ClightSemantics.State.Unresolved,
  `LeanCodegen.CompCert.V318.ClightSemantics.Model.Renaming.unresolved,
  `LeanCodegen.CompCert.V318.ClightSemantics.State.CallingIsCall,
  `LeanCodegen.CompCert.V318.ClightSemantics.Step.callingIsCall,
  `LeanCodegen.CompCert.V318.ClightSemantics.Step.resolve,
  `LeanCodegen.CompCert.V318.ClightSemantics.Step.resolveSteps,
  `LeanCodegen.CompCert.V318.ClightSemantics.Steps.resolve,
  `LeanCodegen.CompCert.V318.Concrete.Laws.Clight1FunctionEntry.rename,
  `LeanCodegen.CompCert.V318.Concrete.Laws.Clight1FunctionEntry.fixes,
  `LeanCodegen.CompCert.V318.Clight.Fundef.resolveImport,
  `LeanCodegen.CompCert.V318.Clight.Fundef.resolveImport_external,
  `LeanCodegen.CompCert.V318.Concrete.Global.ofProgram_merge_findDefinition_linkEntry,
  `LeanCodegen.CompCert.V318.Concrete.Global.ofProgram_merge_findFunction_of_linkEntry,
  `LeanCodegen.CompCert.V318.Concrete.Global.ofProgram_linkInPlace_findFunction_of_linkEntry,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.linkResolution,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClightCallRun.ofResolution,
  `LeanCodegenTest.Codegen.LinkCaller.callTagInput,
  `LeanCodegenTest.Codegen.LinkCaller.callTagInput_name,
  `LeanCodegenTest.Codegen.LinkCaller.callTagInput_lookup,
  `LeanCodegenTest.Codegen.LinkCaller.twoBody_callTag,
  -- Int in the source model (the representation, the comparison steps and their
  -- read-back) and the comparison family over the number domain (Nat, Int).
  `LeanCodegen.Source.Model.IntSmall,
  `LeanCodegen.Source.Model.intPayload,
  `LeanCodegen.Source.Model.intOfPayload,
  `LeanCodegen.Source.Model.intPayload_lt,
  `LeanCodegen.Source.Model.intOfPayload_intPayload,
  `LeanCodegen.Source.Model.intPayload_intOfPayload,
  `LeanCodegen.Source.Model.IntRep,
  `LeanCodegen.Source.Model.IntRep.unique,
  `LeanCodegen.Source.Model.intOf?,
  `LeanCodegen.Source.Model.intOf?_iff,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.MpzGhost.intOf,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.MpzGhost.intOf_of_intRep,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.IsTaggedWord.exists_long,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.NumberDomain.Rep,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.NumberDomain.read,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.NumberDomain.read_of_rep,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.NatComparison.all,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.NatComparison.domain,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.NatComparison.wordTest_of_read,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.NatComparison.read_shape,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.NatComparison.cast_of_read,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.NatComparison.readback_of_read,
  -- events of a run under a resolution (`Model.EventsEq`,
  -- LeanCodegen/Simulation/Main/RuntimeExtension.lean), the import runtime of a caller module and
  -- the resolution of its link with the trace clause proved
  -- (LeanCodegen/EndToEnd/Closing/Import.lean), and their closed instances
  -- (tests/LeanCodegenTest/Codegen/LinkImport.lean)
  `LeanCodegen.CompCert.V318.Clight.exportedImports,
  `LeanCodegen.CompCert.V318.Clight.exportedImports_eq_some,
  `LeanCodegen.CompCert.V318.Clight.ProgramInput.importCheck,
  `LeanCodegen.CompCert.V318.Clight.ProgramInput.linkEntry_eq_resolveImport_of_importCheck,
  `LeanCodegen.EndToEnd.DispatcherName,
  `LeanCodegen.EndToEnd.dispatcherName_of_externalCall,
  `LeanCodegen.EndToEnd.not_externalCall_dispatcher_of_startsWith,
  `LeanCodegen.EndToEnd.not_externalCall_dispatcher_of_exportedImports,
  `LeanCodegenTest.Codegen.LinkImport.callerImports,
  `LeanCodegenTest.Codegen.LinkImport.callerFirst_link,
  `LeanCodegenTest.Codegen.LinkImport.callerFirst_compositeTypes,
  `LeanCodegenTest.Codegen.LinkImport.callerFirstProgram,
  `LeanCodegenTest.Codegen.LinkImport.callerImportRuntime,
  `LeanCodegenTest.Codegen.LinkImport.callerFirst_imported,
  `LeanCodegenTest.Codegen.LinkImport.callerImports_excludes,
  `LeanCodegenTest.Codegen.LinkImport.callerFirstResolution,
  `LeanCodegenTest.Codegen.LinkImport.callerFirstResolution_resolve,
  `LeanCodegenTest.Codegen.LinkImport.callTag_linked,
  `LeanCodegen.CompCert.V318.ClightSemantics.Model.EventsEq,
  `LeanCodegen.CompCert.V318.ClightSemantics.Model.EventsEq.refl,
  `LeanCodegen.CompCert.V318.ClightSemantics.Model.EventsEq.append,
  `LeanCodegen.CompCert.V318.ClightSemantics.Model.EventsEq.of_silent,
  `LeanCodegen.CompCert.V318.ClightSemantics.Model.EventsEq.concat_eq,
  `LeanCodegen.CompCert.V318.Clight.namedImports,
  `LeanCodegen.CompCert.V318.Clight.Fundef.importOf,
  `LeanCodegen.CompCert.V318.Clight.Fundef.importOf_typed,
  `LeanCodegen.CompCert.V318.Clight.Fundef.importOf_external,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ImportRuntimeLayer.Call,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ImportRuntimeLayer.extend,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ImportRuntimeLayer.call_of_clightCallRun,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ImportRuntimeLayer.linkResolution,
  `LeanCodegenTest.Codegen.LinkImport.importingProgram,
  `LeanCodegenTest.Codegen.LinkImport.importing_link,
  `LeanCodegenTest.Codegen.LinkImport.importing_compositeTypes,
  `LeanCodegenTest.Codegen.LinkImport.importing_imported,
  `LeanCodegenTest.Codegen.LinkImport.importResolution,
  `LeanCodegenTest.Codegen.LinkImport.importResolution_resolve,
  `LeanCodegenTest.Codegen.LinkImport.tagImportRuntime,
  `LeanCodegenTest.Codegen.LinkImport.tagByte_importCall,
  -- the call of a function definition, internal or external, and the import calls of a caller
  -- module into a certified callee module (LeanCodegen/Simulation/Concrete/Call/Module.lean,
  -- LeanCodegen/Simulation/Concrete/Call/Let.lean, LeanCodegen/Simulation/Concrete/Call/External.lean,
  -- LeanCodegen/EndToEnd/Closing/ImportCall.lean, tests/LeanCodegenTest/Codegen/LinkImportCall.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ArgumentsCasted.transfer,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.FundefCallRunAt,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClightCallRunAt.fundefCallRunAt,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LetCallOutcome.nonempty_of_fundefRun_of_avoids,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedFunctionStateRelation.fundefCallAssignment_after_of_avoids,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ExternalCallRunAt,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ExternalCallRunAt.fundefCallRunAt,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedRuntime.externalCall_of_base,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ImportRuntimeLayer.interface,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ImportRuntimeLayer.Call.assigned,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ImportRuntimeLayer.not_externalCall_interface,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ImportRuntimeLayer.excludesOn_interface,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ImportCallsRefine,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.importCallsRefine_of_callsRefine,
  `LeanCodegenTest.Codegen.LinkImportCall.tagExternal,
  `LeanCodegenTest.Codegen.LinkImportCall.tagSignature,
  `LeanCodegenTest.Codegen.LinkImportCall.tagExternal_eq,
  `LeanCodegenTest.Codegen.LinkImportCall.tagExternals,
  `LeanCodegenTest.Codegen.LinkImportCall.tagImports_excludesOn,
  `LeanCodegenTest.Codegen.LinkImportCall.tagByte_importCallsRefine,
  `LeanCodegenTest.Codegen.LinkImportCall.tagByte_fundefCallRunAt,
  `LeanCodegenTest.Codegen.LinkImportCall.not_importCall_unlisted,
  -- the induction over `allocateVariables` behind the local-block facts
  -- (LeanCodegen/CompCert/V318/Concrete/Memory/Locals.lean), and the shared proof of the
  -- internal call of a generated callee from its body simulation, with the counts at the entry
  -- (LeanCodegen/Simulation/Concrete/Call/Callee.lean)
  `LeanCodegen.CompCert.V318.Concrete.Memory.preserved_of_allocateVariables,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountsReady.of_bindParams,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedCallee.returning_of_bodyRecursiveWith,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedCallee.callRun_of_bodyRecursiveWith,
  -- the located entry after an instruction the emitter does not print
  -- (LeanCodegen/Simulation/Concrete/Data/RefCount.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.afterSilent,
  -- the steps of an ordinary-entry call from a body certificate at every function entry
  -- (LeanCodegen/Simulation/Entry/Ordinary.lean)
  `LeanCodegen.EmitC.Simulation.BodyCertificate.exists_steps,
  -- the soundness of the ground read of the body validator, which gives the case
  -- `CalleeBodyReadyAt.groundRead` at the table of ground statics of the call table
  -- (LeanCodegen/Simulation/Concrete/Body/Validate.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.BodyModule.checkGroundRead_sound,
  -- the write cases of explicit boxing from a concrete write simulation
  -- (LeanCodegen/Passes/Boxing/Simulation.lean)
  `LeanCodegen.Runtime.ExplicitCastPlan.Simulation.afterWrite_nonempty,
  -- the two kinds of call of a runtime-layer union
  -- (LeanCodegen/Simulation/Concrete/Layers/Union.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.externalCall_externalUnion_left,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.externalCall_externalUnion_right,
  -- the wrapper route: a body that returns the call of a shaped body of its module
  -- refines from arguments with the shapes of the callee
  -- (LeanCodegen/EndToEnd/Closing/Wrapper.lean), and the closed example `Box.ctorIdx`
  -- (tests/LeanCodegenTest/Codegen/ModuleWrapperRun.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ShapedCallRefines.callsRefine,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.exec_shapedClosedCalls_of_wrapper,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ShapedCallRefines.wrapper,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ShapedCallRefines.wrapper_of_readyCallee,
  `LeanCodegen.EndToEnd.Closing.Input.wrapperCallRefines,
  `LeanCodegenTest.Codegen.ModuleWrapperRun.Box.ctorIdx.codegen.refines,
  `LeanCodegenTest.Codegen.ModuleWrapperRun.emptyEntry,
  `LeanCodegenTest.Codegen.ModuleWrapperRun.fullEntry,
  `LeanCodegenTest.Codegen.ModuleWrapperRun.emptyCallRun,
  `LeanCodegenTest.Codegen.ModuleWrapperRun.fullCallRun,
  -- the lowering state after a successful string registration
  -- (LeanCodegen/ToClight/Expr.lean)
  `LeanCodegen.EmitC.ToClight.registerString_run_eq,
  -- a successful run of a computation that restores the saved local stack
  -- (LeanCodegen/ToClight/Expr.lean)
  `LeanCodegen.EmitC.ToClight.scoped_run_eq,
  -- a variable binding at the lowering of `lean_object *` and its read expression have the
  -- runtime header's object-pointer type (LeanCodegen/Simulation/Locals/Captured.lean)
  `LeanCodegen.EmitC.RuntimeRefinement.objectPointerLocal,
  -- the memory denoted by a generated string-literal address
  -- (LeanCodegen/Simulation/Concrete/Abi.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.literalStringArgumentMemory_of_address,
  -- the partial-application readiness of a line body in every Clight model and its
  -- value case: the line callee at every checked program
  -- (LeanCodegen/EndToEnd/Closing/Line.lean)
  `LeanCodegen.EndToEnd.Closing.partialApplicationReady_of_lineValueCheck,
  `LeanCodegen.EndToEnd.Closing.LineReady.partialApplicationsReady,
  -- the framed simulation of a body certified at a table of ground statics, with
  -- the table placed at the root, whose case `groundRead` is `groundReadLet`
  -- (LeanCodegen/Simulation/Concrete/Body/Callee.lean), and the world at the frontier of the
  -- initial memory that places the table and avoids its pointer blocks
  -- (LeanCodegen/Simulation/Concrete/Body/Ground.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CalleeBodyReadyAt.framedLocatedRecursive,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GroundStatics.placed_avoidingAllocation,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GroundStatics.pointerTargets_initialMemory,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GroundStatics.placed_avoids_initialMemory,
  -- the Int orders Int.decLt and Int.decLe in the comparison family: the lean_unbox
  -- contract, the steps of lean_scalar_to_int and of the int compare body, its call return, the
  -- signed comparison of the payloads, and the header's lean_unbox in the assembled program
  -- (LeanCodegen/Runtime/Contract.lean, Runtime/Header/NatCompare.lean,
  -- Runtime/Contract/NatCompare.lean, Runtime/Contract/Closing.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.unboxEntry_mem_registry,
  `LeanCodegen.EmitC.NatCompareClight.clight1_scalarToInt_steps,
  `LeanCodegen.EmitC.NatCompareClight.clight1_compare_int_steps,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.NatComparison.binary_int,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.NatComparison.IntSlice.of_word,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.NatComparison.scalarToInt_callReturn,
  `LeanCodegen.EndToEnd.Closing.Input.header_mem,
  -- the imports of a link at its exported identifiers, the kernel-decided test of the
  -- `imported` premise of `ImportRuntimeLayer.linkResolution`, the runtime names of the dispatcher
  -- and its `excludes` premise (LeanCodegen/EndToEnd/Closing/Import.lean), and the resolution of
  -- the caller-first link of LinkCaller with every premise closed
  -- the counts of the inline-closure header profile: the increment declarations
  -- of a header that declares them as externals (LeanCodegen/Tactic/Body/Profile.lean), and the
  -- counted module entry claim at any program, runtime and projection identifiers
  -- (LeanCodegen/EndToEnd/Closing/Counted.lean)
  `LeanCodegen.EndToEnd.ownershipHeader_of_externals,
  `LeanCodegen.EndToEnd.ownershipSpecs_mem_externalSpecs,
  `LeanCodegen.EndToEnd.inlineOwnershipHeader,
  `LeanCodegen.EndToEnd.Closing.moduleEntryCountedRefinesAt_linked,
  -- the counted module entry claim with the closures of the partial applications
  -- allocated at an arity map `globals` (`ModuleEntryCountedRefinesWith`), for module bodies that
  -- partially apply functions that are not members, and its closing theorem, of which
  -- `moduleEntryCountedRefinesAt_linked` is the case `GlobalInfo.ofDecls` of the members
  -- (LeanCodegen/EndToEnd/Closing/Counted.lean)
  `LeanCodegen.EndToEnd.ModuleEntryCountedRefinesWith,
  `LeanCodegen.EndToEnd.Closing.moduleEntryCountedRefinesWith_linked,
  -- the call run at one caller world, which generalizes the framed call run at every
  -- caller world (LeanCodegen/Simulation/Concrete/Call/Callee.lean), and the ground route: the body
  -- readiness at a table of ground statics, the table check of a closing input and the claim of a
  -- callee at the caller worlds that place the table (LeanCodegen/EndToEnd/Closing/Ground.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedCallee.callRun_at,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CalleeBodyReadyWith.withCall,
  `LeanCodegen.EndToEnd.Closing.Input.of_groundTableCheck,
  `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.groundCallRefines,
  `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.staticCallRefines,
  `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.staticLinkedCallRefines,
  `LeanCodegen.EndToEnd.groundCallRefines_iff,
  `LeanCodegen.Runtime.Primitives.withGroundStatics_eq_withWarmCells,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GroundStatics.values_stored,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GroundStatics.placed_iff,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.StaticValues.Placed.transport,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.StaticValues.placed_nil,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.StaticValues.stored_of_mem,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.StaticValues.exists_mem_of_stored,
  -- the initial memory of a certificate with the Clight1 header
  -- (LeanCodegen/Program/InitMem/Clight1.lean), the valid pointer blocks of the ground statics in
  -- the initial memory and a source state in AllocationStateRelation with a world at the frontier
  -- of a memory (LeanCodegen/Simulation/Concrete/Body/Ground.lean), and the claim of the
  -- ground route at the initial memory of the program, with the kernel's check of the pointer
  -- globals of the statics (LeanCodegen/EndToEnd/Closing/Ground.lean); the valid block
  -- of every symbol of the initial memory, and the load of a pointer global that holds the address
  -- of a global (LeanCodegen/Simulation/Concrete/Body/Ground.lean)
  `LeanCodegen.EmitC.Clight1.RuntimeHeader.build_initializersReady,
  `LeanCodegen.EmitC.Program.Certificate.lp64Clight1_initialMemory_exists,
  `LeanCodegen.CompCert.V318.Concrete.Global.initialMemory_findSymbol_validBlock,
  `LeanCodegen.EmitC.Program.Certificate.pointerTarget?_load,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GroundStatics.initialSource_heap,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.AllocationStateRelation.ofInitialSource,
  `LeanCodegen.EndToEnd.Config.lp64WithFacts_initialMemory_exists,
  `LeanCodegen.EndToEnd.GroundCallRefines.from_placed,
  `LeanCodegen.EndToEnd.Closing.Input.initialMemory_exists,
  `LeanCodegen.EndToEnd.Closing.Input.of_groundReadCheck,
  `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.groundInitialRefines,
  -- the partial-application let with erased fixed arguments, which EmitC passes as
  -- `lean_box(0)`: the arguments, setter lowering and setter runs after the box calls, and the
  -- state relation after them (LeanCodegen/Simulation/Concrete/Closure/Erased.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.AllocationRemainingFVarReads.papSetterArguments_of_erased,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.papSetterLowering_of_erased,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.exists_papSetterRuns_of_erased_of_papAllocationExecution,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.stateRelation_of_papLetMemoryRun_of_preserves,
  -- `Int.ofNat` in the source model: its result relation (the argument kept, or one
  -- fresh MPZ object for a tagged `Nat` above `INT_MAX`), its frame and uniqueness
  -- (LeanCodegen/Source/Model.lean), and its computable summary (LeanCodegen/Source/Readback.lean)
  `LeanCodegen.Source.Model.IntOfNatResult.frame,
  `LeanCodegen.Source.Model.IntOfNatResult.unique,
  `LeanCodegen.Source.Model.intOfNatResult?_iff,
  `LeanCodegen.Source.Model.intOfNatResult?_locals,
  -- the CompCert 3.18 Clight1 body of `lean_nat_to_int` (lean.h:1879-1889), the
  -- restoration of its lifted local, and its executions in any Clight model on the heap and the
  -- scalar paths (LeanCodegen/Runtime/Header/Inline/NatToIntDefinitions.lean,
  -- LeanCodegen/Runtime/Header/NatToInt.lean)
  `LeanCodegen.EmitC.NatToIntClight.clight1NatToIntFunction_body,
  `LeanCodegen.EmitC.NatToIntClight.sliceIdentifiers_separated,
  `LeanCodegen.EmitC.NatToIntClight.clight1_natToInt_heap_steps,
  `LeanCodegen.EmitC.NatToIntClight.clight1_natToInt_scalar_steps,
  -- the ground claim at the initial memory with the values of the string statics
  -- (LeanCodegen/EndToEnd/Closing/GroundString.lean) and the run of a body that reads a static
  -- and returns it (LeanCodegen/EndToEnd/Closing/GroundRun.lean)
  `LeanCodegen.EmitC.ToClight.pointerGroundValue?_eq_bind,
  `LeanCodegen.EndToEnd.Closing.Input.of_groundStringCheck,
  `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.groundStringInitialRefines,
  `LeanCodegen.EndToEnd.GroundStringInitialRefines.groundInitialRefines,
  `LeanCodegen.EndToEnd.readReturn?_run,
  `LeanCodegen.EndToEnd.GroundCallRefinesFrom.groundReadReturnFrom,
  `LeanCodegen.EndToEnd.GroundStringInitialRefines.groundStringInitialRuns,
  `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.groundStringInitialRuns,
  -- the call knot at an invariant of the world, the source state and the memory
  -- (`ClightCallRunAt`, LeanCodegen/Runtime/Contract/Route.lean); the knot at a world predicate
  -- (`ClightCallRunWhen`) is its instance
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClightCallRunAt.mono,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.moduleCallRunAt_of_closedCall,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.callsRefineAt_closeCalls,
  -- the contract route at the inline-closure header (`HeaderContractCallRefines`,
  -- its profile with the generated-main projection facts, LeanCodegen/Runtime/Contract/Header.lean)
  `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.headerContractCallRefines_linked,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.BodyProfile.headerContract,
  -- general forms: `sizeof` at
  -- a size value of the concrete model (LeanCodegen/Simulation/Concrete/Abi.lean), a lifted
  -- `Except` lowering step (LeanCodegen/ToClight/Expr.lean) and the source typing after a `let`
  -- of a typed value (LeanCodegen/Simulation/Concrete/Lexical.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.evalSizeOf_of_sizeValue,
  `LeanCodegen.EmitC.ToClight.lift_run_state,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.SourceStateTyped.afterTypedLet,
  -- global information with one function is covered by a context whose
  -- function table holds its ready signature (seven end-to-end examples are now instances), and
  -- the list checker that the six declaration-list readiness checkers apply
  -- (LeanCodegen/EmitC/Ready/Basic.lean)
  `LeanCodegen.EmitC.Readiness.ContextCoversGlobals.ofSingleFunction,
  `LeanCodegen.EmitC.Readiness.checkEvery,
  -- a successful permission restriction keeps the contents and the
  -- allocation frontier (LeanCodegen/CompCert/V318/Concrete/InitMem.lean)
  `LeanCodegen.CompCert.V318.Concrete.Global.State.contents_nextBlock_dropPermission,
  -- no byte of the initial memory of a Clight program is freeable, so no
  -- block of it satisfies the constructor header relation and no source state related to it
  -- holds a constructor object (LeanCodegen/Simulation/Concrete/Body/GroundInitialHeap.lean)
  `LeanCodegen.CompCert.V318.Concrete.Global.hasPermission_freeable_of_initialMemory,
  `LeanCodegen.CompCert.V318.Concrete.Global.rangePermission_freeable_of_initialMemory,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.AllocationStateRelation.payload_ne_constructor_of_initialMemory,
  -- the partial-application let with variable fixed arguments at every function entry
  -- from the runs of setters without setup at one entry
  -- (LeanCodegen/Simulation/Concrete/Closure/VariableLetStep.lean)
  `LeanCodegen.CompCert.V318.ClightSemantics.Steps.eq_of_skip_stop,
  `LeanCodegen.EmitC.Simulation.PapSetterRuns.withoutSetup,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.PapLetRun.targetSteps_of_variables,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.PapLetRun.nonempty_resources_of_variables,
  -- object cases whose arms call functions of `lean.h`, the shaped route over the
  -- header table (LeanCodegen/EndToEnd/Closing/ShapedLinked.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ShapedBodyReady.linkedCallRefines,
  `LeanCodegen.EndToEnd.Closing.Input.shapedCallRefines_of_validateShaped_linked,
  -- Nat results at every runtime: the header's `lean_unsigned_to_nat` below 2 ^ 32
  -- makes no external call (LeanCodegen/Simulation/Concrete/UnsignedToNat.lean), the runs of the
  -- runtime without external calls are the only executions at every runtime
  -- (LeanCodegen/Simulation/Concrete/InternalRun.lean), and level 3 at a tagged `Nat` result
  -- (LeanCodegen/Source/Claim/TotalNat.lean)
  `LeanCodegen.CompCert.V318.ClightSemantics.InternalSteps.follows,
  `LeanCodegen.CompCert.V318.Concrete.InternalSteps.ofSilent,
  `LeanCodegen.EndToEnd.Refines.returns_tagged,
  `LeanCodegen.Source.Claim.totalCorrect_of_silentRuns,
  `LeanCodegen.Source.Claim.totalCorrect_of_refines_denote_nat,
  -- warm once-cells of extracted closed terms (level 1 under `OnceStatics.Warm`):
  -- the source read of a filled cell, the warm-cell premise and its transport along framed
  -- calls, the two stores of `lean_obj_once_cold`, and the Clight of `lean_obj_once` with its
  -- warm-path execution (LeanCodegen/Simulation/Concrete/Body/OnceRead.lean,
  -- LeanCodegen/Runtime/Header/Once.lean)
  `LeanCodegen.Runtime.WarmCellRead.closedConstantRead,
  `LeanCodegen.Runtime.Primitives.withWarmCells_call_stored,
  `LeanCodegen.Runtime.Primitives.withWarmCells_call_other,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.OnceStatics.Warm.transport,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.OnceStatics.warm_nil,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.OnceStatics.decode_encode_int64_of_object,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.OnceStatics.warm_singleton_of_stores,
  `LeanCodegen.EmitC.OnceHeaderClight.onceFunction_type,
  `LeanCodegen.EmitC.OnceExecution.WarmBodyExecution.stateEvaluation,
  `LeanCodegen.EmitC.OnceExecution.WarmBodyExecution.conditionEvaluation,
  `LeanCodegen.EmitC.OnceExecution.WarmBodyExecution.slotEvaluation,
  `LeanCodegen.EmitC.OnceExecution.WarmBodyExecution.steps,
  -- the Clight1 `lean_obj_once` that a unit with a once cell defines, its warm
  -- call in the concrete model, and the step lemma of the once read at `LocatedRecursiveWith`
  -- under `RootFrame.OnceFilled` (LeanCodegen/Runtime/Header/Once.lean, OnceClight1.lean,
  -- LeanCodegen/ToClight/Function.lean, LeanCodegen/Simulation/Concrete/Body/OnceReadLet.lean)
  `LeanCodegen.EmitC.OnceHeaderClight.clight1Function_type,
  `LeanCodegen.EmitC.ToClight.exists_of_mem_onceDefinitions,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.clight1OnceWarm_callReturn,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RootFrame.OnceFilled.of_warm,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.onceReadLet,
  -- the once read at the slot type of every IR type with a once read: the slot
  -- chunk of a stored value is the access mode of the slot type, the lowering of the read at
  -- that type, and the read of a stored value by the warm primitives
  -- (LeanCodegen/Simulation/Concrete/Body/OnceReadLet.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedValueType.accessMode_slotChunk,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.typedOnceReadLowering,
  `LeanCodegen.Runtime.Primitives.withWarmCells_call_eq,
  -- the slot of an object is read as a 64-bit word
  -- (LeanCodegen/Simulation/Concrete/Body/OnceRead.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.OnceStatics.slotChunk_of_isObject,
  -- the `int (void)` process entry: its body agrees with the emitted `main` except the
  -- direct call of `run_main`, its lowering has CompCert's entry type, and the program with it at
  -- a fresh identifier as `main` keeps every other definition
  -- (LeanCodegen/EmitC/ZeroParameterMain.lean)
  `LeanCodegen.EmitC.EntryPointClight.mainDefinition_body_agree,
  `LeanCodegen.EmitC.EntryPointClight.lowerFunction_zeroParameterMain,
  `LeanCodegen.EmitC.EntryPointClight.zeroParameterProgram_main,
  `LeanCodegen.EmitC.EntryPointClight.zeroParameterProgram_lookup_of_ne,
  -- the constructor header relation in two storage modes, a freeable heap block
  -- or a persistent (uncounted, readable, read-only count word) static, with the lemmas that
  -- carry the mode through agreement, stores and count changes; the writable constructor block
  -- of a freeable block; and every constructor object related at the initial memory is
  -- uncounted (LeanCodegen/Runtime/Concrete/Ctor.lean, LeanCodegen/Simulation/Concrete/Heap/
  -- Boundary.lean, LeanCodegen/Simulation/Concrete/Body/GroundInitialHeap.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ConstructorStorage.of_rangePermission_eq,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ConstructorStorage.ofAgreesAt,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ConstructorStorage.store,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ConstructorStorage.withReferences,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ConstructorStorage.storeCount,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ConstructorStorage.freeable_of_ne_uncounted,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ConstructorStorage.freeable_of_countWritable,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.constructorBlock_validAccess,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ConstructorHeaderRelation.uncounted_of_initialMemory,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.AllocationStateRelation.uncounted_of_initialMemory,
  -- the permissions that initial memory gives a global variable (read-only for
  -- a const variable), the packed header word of a fitting header, and the persistent
  -- constructor relation of every const `lean_ctor_object` static of a certificate that
  -- `persistentConstructor?` accepts (LeanCodegen/Simulation/Concrete/Body/GroundPersistent.lean)
  `LeanCodegen.CompCert.V318.Concrete.Global.hasPermission_allocateGlobal_variable,
  `LeanCodegen.CompCert.V318.Concrete.Global.initialMemory_hasPermission_variable,
  `LeanCodegen.CompCert.V318.Concrete.Global.initialMemory_readonly_variable,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.packedConstructorHeader_eq_ofNat,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.constructorBlockBytes_words,
  `LeanCodegen.EmitC.ToClight.lowerGlobalDefinition_readonly,
  `LeanCodegen.EmitC.ToClight.ObjectHeader.fits_of_ofInitializer?,
  `LeanCodegen.EmitC.ToClight.GroundObject.constructor_fits,
  `LeanCodegen.EmitC.Program.Certificate.groundConstructorObject_headerRelation,
  `LeanCodegen.EmitC.Program.Certificate.persistentConstructor?_headerRelation,
  -- the Clight arguments of the ground routes: the casts to the C parameter types
  -- of parameters that pass the entry check of the callee route fix related values, and the
  -- read-and-return claim on immediate arguments, from the initial memory to the pointer to the
  -- block of the ground string object (LeanCodegen/EndToEnd/Closing/GroundArguments.lean)
  `LeanCodegen.EndToEnd.Closing.CalleeParameterReady.canonicalFor,
  `LeanCodegen.EndToEnd.argumentsCasted_of_calleeParametersReady,
  `LeanCodegen.EndToEnd.GroundReadReturnFrom.immediates,
  `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.parametersReady,
  `LeanCodegen.EndToEnd.GroundStringInitialRuns.immediates,
  -- constructor statics on the ground route: the source state of static objects
  -- and its relation to a memory that represents them (Body/Ground.lean), the flat constructor
  -- statics whose fields are boxed scalars and their blocks in the initial memory
  -- (Body/GroundConstructor.lean), and the claim with their objects
  -- (LeanCodegen/EndToEnd/Closing/GroundConstructor.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GroundStatics.initialSourceOf_heap,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.AllocationStateRelation.ofInitialObjects,
  `LeanCodegen.EndToEnd.Closing.Input.findSymbol_pointerTarget,
  `LeanCodegen.CompCert.V318.Concrete.Global.getElem?_of_mapM_eq_some,
  `LeanCodegen.EmitC.ToClight.persistentConstructor?_eq_some,
  `LeanCodegen.EmitC.ToClight.flatConstructor?_eq_flatObject,
  `LeanCodegen.EmitC.ToClight.exists_of_flatConstructorStatics,
  `LeanCodegen.EmitC.Program.Certificate.flatConstructor?_blockRelation,
  `LeanCodegen.EndToEnd.GroundConstructorInitialRefines.groundInitialRefines,
  `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.groundConstructorInitialRefines,
  -- memory operations keep a block without write permission
  -- (LeanCodegen/CompCert/V318/Concrete/Memory/Frame.lean)
  `LeanCodegen.CompCert.V318.Concrete.Memory.State.store_agreesAt_of_not_writable,
  `LeanCodegen.CompCert.V318.Concrete.Memory.State.storeBytes_agreesAt_of_not_writable,
  `LeanCodegen.CompCert.V318.Concrete.Memory.State.free_agreesAt_of_not_freeable,
  -- `lean_box_uint32` as a payload of the generated runtime: its calls are
  -- functional (LeanCodegen/Simulation/Concrete/Data/GeneratedRuntime.lean), the closed external
  -- list with it (LeanCodegen/Source/Claim/ObjectCall.lean), and boxed `Char` results
  -- (LeanCodegen/Source/Claim/Image.lean); level 3 for an `Option UInt32` argument over
  -- `IsScalarRuntimeLayer.extend base` (LeanCodegen/Source/Claim/Object.lean), and the level-3
  -- claim that certify now gives `getOr0` (an `Option UInt32` argument whose field it reads,
  -- `EndToEnd.GetOr0.Source`)
  `LeanCodegen.EndToEnd.GetOr0.getOr0.codegen.total,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ScalarBoxingRuntimeLayer.Call.functional_uint32,
  `LeanCodegen.Source.Claim.payloadExternals_cons_boxUInt32,
  `LeanCodegen.Source.Claim.Encoding.char,
  `LeanCodegen.Source.Claim.isScalar_externalsFunctional,
  `LeanCodegen.Source.Claim.isScalarCheck,
  `LeanCodegen.Source.Claim.isScalarExternals_of_check,
  `LeanCodegen.Source.Claim.totalCorrect_of_objectReturns,
  `LeanCodegen.Source.Claim.totalCorrect_of_objectRefines_denote,
  -- the level-3 claim that certify now gives `isSome'` (an `Option UInt32`
  -- argument, `EndToEnd.IsSome.Source`)
  `LeanCodegen.EndToEnd.IsSome.isSome'.codegen.total,
  -- the read-only blocks across a Clight run: memory operations, the runtime
  -- layers and the Clight steps preserve the blocks without writable byte, and the block of a
  -- `const` global has none in the initial memory (LeanCodegen/CompCert/V318/Concrete/Memory/
  -- Frame.lean, LeanCodegen/Simulation/Concrete/Body/GroundFrame.lean)
  `LeanCodegen.CompCert.V318.Concrete.Memory.State.PreservesExistingBlocks.preservesReadOnlyBlocks,
  `LeanCodegen.CompCert.V318.Concrete.Memory.State.preservesReadOnlyBlocks_assignLocation,
  `LeanCodegen.CompCert.V318.Concrete.Memory.State.preservesReadOnlyBlocks_freeList,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.preservesReadOnlyBlocks_extend,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.preservesReadOnlyBlocks_dataRuntime,
  `LeanCodegen.CompCert.V318.ClightSemantics.Step.preservesReadOnlyBlocks,
  `LeanCodegen.CompCert.V318.ClightSemantics.Steps.preservesReadOnlyBlocks,
  `LeanCodegen.CompCert.V318.Concrete.Global.BytesReadback.of_steps,
  `LeanCodegen.CompCert.V318.Concrete.Global.initialMemory_hasPermission_writable_readonly,
  `LeanCodegen.EmitC.Program.Certificate.hasPermission_writable_of_const,
  -- the ground string claims keep the bytes of each static across every run over
  -- a runtime that preserves the read-only blocks (LeanCodegen/EndToEnd/Closing/GroundString.lean)
  `LeanCodegen.EndToEnd.dispatcher_preservesReadOnlyBlocks,
  -- the run of a body that cases on a parameter and returns the static of the
  -- selected arm, and the call of its Clight function on immediate arguments under the constructor
  -- claim (LeanCodegen/EndToEnd/Closing/GroundRun.lean, GroundArguments.lean)
  `LeanCodegen.EndToEnd.casesReturn?_run,
  `LeanCodegen.EndToEnd.GroundCallRefinesFrom.groundReturnAt,
  `LeanCodegen.EndToEnd.GroundCallRefinesFrom.groundReturnAt_cases,
  `LeanCodegen.EndToEnd.GroundReturnAt.immediates,
  `LeanCodegen.EndToEnd.GroundConstructorInitialRefines.casesImmediates,
  -- the once read on the callee route: the LP64 identifiers of `lean_obj_once`, the
  -- kernel check of a once read by name lookups, and the refinement of a callee whose body reads
  -- one closed term through `lean_obj_once` under `OnceStatics.Warm`
  -- (LeanCodegen/EndToEnd/Closing/Once.lean); the warm premise at a populated root frame
  -- for a heap object (tests/LeanCodegenTest/Codegen/OnceRead.lean)
  `LeanCodegen.EndToEnd.lp64OnceIds_separated,
  `LeanCodegen.EndToEnd.lp64OnceIds_stateOffset,
  `LeanCodegen.EndToEnd.Closing.Input.of_onceReadCheck,
  `LeanCodegenTest.Codegen.OnceRead.onceHeap_warm,
  `LeanCodegenTest.Codegen.OnceRead.onceHeap_filled,
  -- the callee refinement in every runtime interface
  -- (LeanCodegen/EndToEnd/Closing/Callee.lean), the profile of the callee route's validator in
  -- every runtime interface (LeanCodegen/Tactic/Body/Profile.lean), the total of a closed body
  -- over related arguments (LeanCodegen/Source/Claim/ScalarCall.lean), and at immediate
  -- arguments, tagged `Nat` values among them (LeanCodegen/Source/Claim/ImmediateCall.lean)
  `LeanCodegen.EndToEnd.ModuleCallRefinesAt,
  `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.callRefines_linked_at,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.BodyProfile.everyRuntime,
  `LeanCodegen.Source.Claim.totalCorrect_of_relatedCallRuns,
  `LeanCodegen.Source.Claim.totalCorrect_of_closedBody_related,
  -- the constructor literals of the statics and the run of a cases body on
  -- immediate arguments in the claim of the ground route: the core run from a placed world, the
  -- objects of the constructor statics with the global each is read from, the kernel check of
  -- the constructor literals of the recorded declarations, and `GroundConstructorInitialRuns`
  -- (LeanCodegen/EndToEnd/Closing/GroundArguments.lean, GroundConstructor.lean,
  -- GroundLiteral.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedRuntime.preservesReadOnlyBlocks,
  `LeanCodegen.EndToEnd.preservesReadOnlyBlocks_empty,
  `LeanCodegen.EndToEnd.RunsKeepBytes.generatedRuntime,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.EmbeddedConstructorBlockRelation.of_preservesReadOnlyBlocks,
  `LeanCodegen.EmitC.Program.Certificate.flatConstructor?_notWritable,
  `LeanCodegen.EndToEnd.runsKeepConstructor_of_flatConstructor?,
  `LeanCodegen.EndToEnd.RunsKeepConstructor.generatedRuntime,
  `LeanCodegen.EndToEnd.GroundCallRefinesFrom.casesImmediates,
  `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.groundConstructorObjects,
  `LeanCodegen.EndToEnd.eq_of_isConstructorLiteralObject,
  `LeanCodegen.EndToEnd.Closing.Input.of_constructorLiteralCheck,
  `LeanCodegen.EndToEnd.GroundConstructorInitialRuns.groundConstructorInitialRefines,
  `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.groundConstructorInitialRuns,
  -- the read-only blocks at every generated runtime over a base that
  -- preserves them, the bytes of the string statics and the objects of the constructor statics
  -- kept by every run over such a runtime (LeanCodegen/EndToEnd/Closing/GroundString.lean,
  -- the totals on an input image of an `Option UInt32` and scalar or tagged
  -- arguments, in every runtime interface on the callee route and over the dispatcher on the
  -- module route (LeanCodegen/Source/Claim/ImageCall.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ImageValue.generatedValueType_source,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.HeapImage.cast_target,
  `LeanCodegen.Source.Claim.argumentsRelation_imageArguments,
  `LeanCodegen.Source.Claim.totalCorrect_of_imageCallRuns,
  `LeanCodegen.Source.Claim.totalCorrect_of_closedBody_images,
  `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.totalCorrect_of_images,
  -- level 3 in every runtime interface from the runs of the silent runtime with the
  -- continuation `stop` (LeanCodegen/Source/Claim/TotalNat.lean), the call run of a closed body
  -- from its readback equation (LeanCodegen/Source/Claim/ScalarCall.lean), and the total of a
  -- closed body from its refinement in the silent runtime, on immediate arguments with a scalar
  -- or a tagged `Nat` result (LeanCodegen/Source/Claim/ImmediateCall.lean)
  `LeanCodegen.Source.Claim.totalCorrect_of_silentStopRuns,
  `LeanCodegen.Source.Claim.callRun_of_closedBody,
  `LeanCodegen.Source.Claim.totalCorrect_of_silentClosedBody,
  `LeanCodegen.Source.Claim.holds_of_valueRelation_tagged,
  `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.totalCorrect_of_silentImmediates,
  `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.totalCorrect_of_silentNatImmediates,
  `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.totalCorrect_of_silentTaggedImmediates,
  -- the cold path of a once cell: the contract of `lean_obj_once_cold`, the
  -- `lean_mark_persistent` memory effect keeps the global blocks, a cold transition leaves the
  -- cell warm with the initializer's value, and a cold call whose initializer refines the source
  -- run of the closed term ends warm with the slot representing the source value, and the cold
  -- branch of the Clight1 `lean_obj_once` calls `lean_obj_once_cold` and returns its result;
  -- stores and the marking keep the local-allocation invariant, and a call of the Clight1
  -- `lean_obj_once` from a cold cell returns the word of the source value in a warm memory
  -- (LeanCodegen/Simulation/Concrete/Body/OnceCold.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.AllocationStateRelation.storeReserved,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.OnceCellUnlocked.ofAgreesAt,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.OnceCellUnlocked.of_store_zero,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.OnceColdRuntimeLayer.Call.onceCellUnlocked,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.OnceColdRuntimeLayer.InitSilent.of_trace_eq,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.MarkPersistentMemory.agreesAt,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.OnceColdRuntimeLayer.call_extend,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.OnceStatics.warm_of_cold,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.OnceColdRuntimeLayer.Call.cold_warm_of_callRun,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.MarkPersistentMemory.localAllocationInvariant,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.OnceColdRuntimeLayer.clight1OnceCold_callReturn,
  -- the memory walk of `lean_mark_persistent` follows the source walk, and every
  -- run of it is a sequence of `m_rc = 0` stores outside the global blocks; the once read of a cold
  -- or warm cell with the source read `ClosedConstantRead`
  -- (LeanCodegen/Simulation/Concrete/Body/OnceMark.lean, Body/OnceCold.lean)
  `LeanCodegen.Runtime.MarkPersistentRun.memoryRun,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.MarkPersistentMemoryRun.markPersistentMemory,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.OnceStatics.Warm.coldOrWarm,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.OnceColdRuntimeLayer.clight1Once_closedConstantRead,
  -- every once cell is cold in the initial memory, and cold-or-warm passes to a
  -- memory that preserves the reserved blocks (Body/OnceCold.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.OnceStatics.ColdOrWarm.transport,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.OnceStatics.coldOrWarm_initialMemory,
  -- the kernel's check of the slot and cell definitions of a once table gives the
  -- cold initial memory (Body/OnceCold.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.OnceStatics.eq_initializerData_of_isCellInitializer,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.OnceStatics.coldOrWarm_initialMemory_of_cellsDefinedCheck,
  -- the warm path of the once read at a slot type (Header/OnceClight1.lean,
  -- Body/OnceReadLet.lean)
  `LeanCodegen.EmitC.OnceExecution.Clight1TypedWarmExecution.steps,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.clight1TypedOnceWarm_callReturn,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.typedOnceReadArguments_evaluation,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.typedOnceReadStatement_warm,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.typedOnceResolution,
  -- the lock word of a once cell: a store into a reserved block keeps the relation,
  -- the cell stays unlocked in an agreeing memory and after the release store, every call of the
  -- `lean_obj_once_cold` contract starts and ends unlocked, and every function is a silent
  -- initializer when every trace is the empty one
  -- the entry premises of `LocatedRecursiveWith` are a list parameter; adding entry
  -- premises at the end keeps a simulation (Simulation/Concrete/Recursive.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.withEntryPremises_append,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.append_entryPremises,
  -- the general entry (LeanCodegen/EndToEnd/Entry.lean): appending a definition under
  -- a fresh name is the identity step relocation, a run to an integer return moves along it to a
  -- final state, and the `int (void)` entry that calls a function with a `Returns` fact on fixed
  -- scalars runs from every initial state of the program with it appended to the final state
  -- with the result, at every checked program and runtime interface
  `LeanCodegen.CompCert.V318.Concrete.StepRelocation.ofAppend,
  `LeanCodegen.CompCert.V318.Concrete.StepRelocation.finalState_of_steps,
  `LeanCodegen.EndToEnd.ofProgram_zeroParameterProgram,
  `LeanCodegen.EndToEnd.scalarValue_canonical,
  `LeanCodegen.EndToEnd.evalExprList_scalarConstant,
  `LeanCodegen.EndToEnd.entryProgram_runs,
  -- the refinement of a module in any runtime interface, from ready callees there
  -- (Closing/Module.lean); `moduleCallRefines_linked` is its instance at `EndToEnd.dispatcher`
  `LeanCodegen.EndToEnd.Closing.moduleCallRefines_linked_at,
  -- release frees from byte -8 (CompCert's `extcall_free_sem`): `free`
  -- reads the size word at -8 and frees [-8, size) (Memory/Lemmas.lean); after `malloc` it gives
  -- back the memory with the block's permissions removed on [-8, size); constructor and closure
  -- blocks hold the size word and are freeable on [-8, size)
  `LeanCodegen.CompCert.V318.Concrete.Memory.State.mallocFree_eq_free,
  `LeanCodegen.CompCert.V318.Concrete.Memory.State.mallocFree_of_load,
  `LeanCodegen.CompCert.V318.Concrete.Memory.State.mallocFree_eq_clearRange,
  `LeanCodegen.CompCert.V318.Concrete.Memory.State.mallocFree_malloc,
  `LeanCodegen.CompCert.V318.Concrete.Memory.State.load_malloc,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ConstructorStorage.mallocFree_exists,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ConstructorStorage.sizeWord_of_countWritable,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.closureAllocationMemory_sizeWordRead,
  -- the extern table keyed by C function (Source/Extern.lean): each alias agrees
  -- with its extern, and a primitive step at an alias is the step at its extern and back
  `LeanCodegen.Source.externTable_agree,
  `LeanCodegen.Source.canonical_eq_or_mem,
  `LeanCodegen.Source.Model.Prim.of_canonical,
  `LeanCodegen.Source.Model.Prim.toCanonical,
  -- the cold paths of the scalar once reads in the contract of the once cold
  -- path, and every call of the contract leaves its cell warm (Body/OnceCold.lean)
  `LeanCodegen.EmitC.OnceHeaderClight.ScalarOnceKind.mem_scalarColdPaths,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.OnceColdRuntimeLayer.Call.rewarm,
  -- the Clight-level cold read of the once read at every slot type: the cold body
  -- execution and its steps at a typed slot, the entry of the typed Clight1 once read, and the
  -- call of a scalar once read from a cold, unlocked cell with a silent initializer that refines
  -- the closed term, one theorem for every kind of `ScalarOnceKind` (Body/OnceCold.lean)
  `LeanCodegen.EmitC.OnceExecution.Clight1TypedColdExecution.conditionEvaluation,
  `LeanCodegen.EmitC.OnceExecution.Clight1TypedColdExecution.steps,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedValueType.slotChunk_eq_chunk,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedValueType.mem_scalarColdPaths,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.OnceStatics.Warm.restrict_singleton,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.OnceColdRuntimeLayer.clight1TypedOnce_entry,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.OnceColdRuntimeLayer.clight1TypedOnceCold_steps,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.OnceColdRuntimeLayer.Call.scalarCold_warm_of_callRun,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.OnceColdRuntimeLayer.clight1ScalarOnceCold_callReturn,
  -- a slot writable as a 64-bit word is writable at the slot chunk of every stored
  -- value, for the cold cells of `OnceStatics.ColdOrWarm` at every slot type (Body/OnceCold.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.OnceStatics.validAccess_slotChunk_of_int64,
  -- `Returns` at one runtime interface (`ReturnsAt`), the quantifier step from
  -- `Inline.Computes` (Refinement.lean), the entry run at one runtime (Entry.lean), and the
  -- result of a call that returns as the Lean definition applied, from level 2/3 (Claim.lean)
  `LeanCodegen.EndToEnd.returns_iff_forall_returnsAt,
  `LeanCodegen.EndToEnd.ReturnsAt.of_computes,
  `LeanCodegen.EndToEnd.Returns.of_computes,
  `LeanCodegen.Source.Claim.clightSystem_ends_of_returning_stop,
  `LeanCodegen.EndToEnd.ReturnsAt.rep_of_partialCorrect,
  `LeanCodegen.EndToEnd.ReturnsAt.of_totalCorrect,
  `LeanCodegen.EndToEnd.Returns.of_totalCorrect,
  -- the return from every call continuation (`ReturnsAtCalls`) of a total, and the
  -- entry run from it
  `LeanCodegen.EndToEnd.ReturnsAt.atCalls,
  `LeanCodegen.EndToEnd.ReturnsAtCalls.of_totalCorrect,
  `LeanCodegen.Source.Claim.clightSystem_steps_of_ends,
  `LeanCodegen.EndToEnd.entryProgram_runs_atCalls,
  -- the generated runtime over a runtime that has the closure
  -- and data rules as calls is that runtime (Runtime/Includes.lean), so the generated runtime meets
  -- the helper contracts at every external function (`IncludesOn.generatedRuntime`,
  -- Runtime/IncludesOn.lean), and the transport of `ReturnsAtCalls` to every runtime that meets
  -- them (Refinement.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClosureRuntimeLayer.includes_generatedRuntime,
  -- the entry run at the cast of the result to `int` (the low 32 bits of
  -- a 64-bit result)
  `LeanCodegen.EndToEnd.entryProgram_runs_atCalls_of_cast,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedRuntime.eq_of_includes,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedRuntime.IncludesOn.generatedRuntime,
  `LeanCodegen.EndToEnd.ReturnsAtCalls.of_generatedRuntime,
  -- the return from every continuation from the return from every call
  -- continuation (Runtime/ReturnsAt.lean: `Steps.rebase_returning`, rebasing a run onto any
  -- continuation), so a scalar total at every runtime interface gives `Returns`; the entry run as
  -- one def (`RunsToFinal`, Entry.lean)
  `LeanCodegen.CompCert.V318.ClightSemantics.Steps.rebase_returning,
  `LeanCodegen.EndToEnd.ReturnsAt.of_atCalls,
  `LeanCodegen.EndToEnd.Returns.of_forall_returnsAtCalls,
  `LeanCodegen.EndToEnd.RunsToFinal,
  -- the conclusion of the three entry theorems as one def (`EntryRuns`, Entry.lean)
  `LeanCodegen.EndToEnd.EntryRuns,
  -- the shared premise of the refinement theorems of the callee and line routes
  -- (Closing/Callee.lean)
  `LeanCodegen.EndToEnd.Closing.Input.BodyReady,
  -- the comparisons `decEq`, `decLt` and `decLe` of the signed integer types against
  -- their `lean.h` bodies, and the injectivity of the sign extension (Tactic/Header/SignedCompare.lean)
  `BitVec.signExtend_inj,
  `LeanCodegen.Tactic.Header.Int8.computes_decEq,
  `LeanCodegen.Tactic.Header.Int8.computes_decLt,
  `LeanCodegen.Tactic.Header.Int8.computes_decLe,
  `LeanCodegen.Tactic.Header.Int16.computes_decEq,
  `LeanCodegen.Tactic.Header.Int16.computes_decLt,
  `LeanCodegen.Tactic.Header.Int16.computes_decLe,
  `LeanCodegen.Tactic.Header.Int32.computes_decEq,
  `LeanCodegen.Tactic.Header.Int32.computes_decLt,
  `LeanCodegen.Tactic.Header.Int32.computes_decLe,
  `LeanCodegen.Tactic.Header.Int64.computes_decEq,
  `LeanCodegen.Tactic.Header.Int64.computes_decLt,
  `LeanCodegen.Tactic.Header.Int64.computes_decLe,
  -- the claim of a body that reads a scalar once cell from a cold or warm caller
  -- world, under the premise `OnceInitRefines` of the initializer (Closing/OnceCold.lean), its
  -- `let` step (Body/OnceColdReadLet.lean) and the callee run at a smaller kept frame
  `LeanCodegen.CompCert.V318.Concrete.Runtime.typedOnceReadStatement_of_call,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.onceColdReadLet,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedCallee.callRun_kept,
  `LeanCodegen.EndToEnd.Closing.Input.scalarOnceColdMember,
  `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.onceColdCallRefines,
  -- the profile under which the once route of certify validates the body after a
  -- scalar once read for the cold claim (Closing/OnceCold.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.BodyProfile.onceCold,
  -- the helper contracts of the generated runtime at the external functions of a
  -- set `E` only (`GeneratedRuntime.IncludesOn`, Runtime/IncludesOn.lean), the transport of a run
  -- that calls only external functions of `E` to such a runtime, and `ReturnsAtCalls` moved by it
  -- (Refinement.lean); `wrapOf` at every runtime with the contracts at the three external
  -- functions it calls (WrapOf/IncludesFor.lean); the generated runtime cut down to `E` meets them
  -- at `E` (`GeneratedRuntime.restrict`), and `wrapOf` runs at the one cut down to its three
  `LeanCodegen.CompCert.V318.ClightSemantics.ExternalCallsState.steps_externalIn,
  `LeanCodegen.CompCert.V318.ClightSemantics.Steps.withGlobalsOn,
  `LeanCodegen.CompCert.V318.Concrete.Steps.ofRuntimeExtensionOn,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedRuntime.Steps.of_includesOn,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedRuntime.Steps.of_includesOn_returning,
  `LeanCodegen.EndToEnd.ReturnsAtCalls.of_includesOn,
  -- the external functions that a set of functions calls, computed from their
  -- Clight bodies (Runtime/CalledExternals.lean), and the three of `wrapOf` as that set; no
  -- global variable of `wrapOf`'s program is volatile (the premise of the `lean_ctor_set` contract)
  `LeanCodegen.Source.Claim.externalCallsClosed_of_callsClosedCheck,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedRuntime.Steps.of_callsClosedCheck,
  `LeanCodegen.EndToEnd.WrapOf.calledExternals_eq,
  `LeanCodegen.EndToEnd.WrapOf.checked_variables_not_volatile,
  `LeanCodegen.EndToEnd.WrapOf.wrapOfReturns_some_of_includesFor,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedRuntime.externalCall_withCalls,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedRuntime.includesOn_restrict,
  `LeanCodegen.EndToEnd.WrapOf.wrapOfReturns_some_restrict,
  -- the certified bodies with a table of the once cells they read
  -- (`CalleeBodyReadyWith`, Body/Ready.lean), their framed simulation (Body/Callee.lean) and the
  -- warm claim of a body over every once cell it reads, anywhere in it (Closing/Once.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CalleeBodyReadyWith.framedLocatedRecursive,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CalleeBodyReadyWith.withWarmCells,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.OnceStatics.stored_of_mem,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.OnceStatics.exists_mem_of_stored,
  `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.onceCellsCallRefines,
  -- the validator's node `once i` and certify's once route at the table of the once
  -- reads of a body (Body/Validate.lean, Closing/OnceCold.lean), at two first targets
  -- (tests/LeanCodegenTest/Codegen/OnceCells.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.BodyModule.checkOnceRead_sound,
  `LeanCodegen.EndToEnd.Closing.Input.of_onceCellsCheck,
  `LeanCodegen.EndToEnd.Closing.Input.onceTarget,
  `LeanCodegenTest.Codegen.OnceCells.boolToInt_refines,
  `LeanCodegenTest.Codegen.OnceCells.signal_refines,
  -- the body `return a1*a2;` of `lean_usize_mul` at `size_t` computes `USize.mul`
  -- under `System.Platform.numBits = 64` (Tactic/Header/Unsigned.lean, its row in
  -- Tactic/Header/USize.lean, the word lemma in Tactic/Header/Word.lean), and the row bodies of
  -- `USize` from the `size_t` words (Simulation/Concrete/Call/Rows.lean); a family of rows for
  -- 64-bit targets only
  `LeanCodegen.Tactic.Header.UIntType.computes_sizeMul,
  `LeanCodegen.Tactic.Header.USize.computes_mul,
  `LeanCodegen.Tactic.Header.USize.toUInt64_mul,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Header.computes_of_toUSize,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Header.computes_of_toUSize₂,
  -- the comparisons of `ISize`, the bodies of `lean_int64_dec_*` on the `size_t`
  -- words, under `System.Platform.numBits = 64`, from those of `Int64` at `ISize.toInt64`
  -- (Tactic/Header/SignedCompare.lean); a family of rows for 64-bit targets only
  `ISize.toInt64_inj,
  `LeanCodegen.Tactic.Header.ISize.toUSize_toUInt64,
  `LeanCodegen.Tactic.Header.ISize.computes_of_toInt64,
  `LeanCodegen.Tactic.Header.ISize.computes_decEq,
  `LeanCodegen.Tactic.Header.ISize.computes_decLt,
  `LeanCodegen.Tactic.Header.ISize.computes_decLe,
  -- the `int (void)` entry that calls a function and returns an
  -- expression runs to its result from every initial state, the one that returns a tagged scalar
  -- field of the object the call returns (Runtime/FieldEntry.lean), and the field entry of
  -- `wrapOf` at every runtime with the contracts at its three external functions
  -- (WrapOf/IncludesFor.lean)
  `LeanCodegen.CompCert.V318.Concrete.Memory.dereference_full_of_accessMode,
  `LeanCodegen.EndToEnd.entryProgram_runs_with,
  `LeanCodegen.EndToEnd.entryProgram_runs_field,
  `LeanCodegen.EndToEnd.WrapOf.wrapOfEntry_runs,
  -- the `int (void)` entry that calls a function on argument expressions and returns
  -- an expression runs to its result from every initial state (EndToEnd/Entry.lean);
  -- `entryProgram_runs_atCalls_of_cast` and `entryProgram_runs_with` are its instances
  `LeanCodegen.EndToEnd.entryProgram_runs_on,
  -- the explicit-boxing simulation packages: the full-call, partial-application, object-result
  -- closure-application and reuse packages from the one direct-result construction
  -- `ExplicitDirectLetSimulation.of_step`, the two closure branches from the shared step
  -- `closureApplyStep_exists` (Passes/Boxing/Calls.lean), and the retained erased,
  -- object-projection and reset declarations (Passes/Boxing/Lets.lean)
  `LeanCodegen.Runtime.ExplicitDirectLetSimulation.of_step,
  `LeanCodegen.Runtime.ExplicitArgsPlan.CallReady.fullApplyDirectSimulation_exists,
  `LeanCodegen.Runtime.ExplicitArgsPlan.ConstructorReady.partialApplySimulation_exists,
  `LeanCodegen.Runtime.ExplicitArgsPlan.ConstructorReady.closureApplyStep_exists,
  `LeanCodegen.Runtime.ExplicitArgsPlan.ConstructorReady.closureApplyDirectSimulation_exists,
  `LeanCodegen.Runtime.ExplicitArgsPlan.ConstructorReady.reuseSimulation_exists,
  `LeanCodegen.Runtime.erasedSimulation,
  `LeanCodegen.Runtime.objectProjectionSimulation_exists,
  `LeanCodegen.Runtime.resetSimulation_exists,
  -- the results whose conclusion is an existential, an
  -- equivalence, a structure or a simulation fact that no other theorem states, with
  -- their statements and helpers, the derivable ones as corollaries
  `LeanCodegen.CompCert.V318.Clight.CompositeDefinition.beq_self,
  `LeanCodegen.CompCert.V318.Clight.Fundef.linkCheck_of_isSome_link?,
  `LeanCodegen.CompCert.V318.Clight.GlobDef.linkCheck_of_isSome_link?,
  `LeanCodegen.CompCert.V318.Clight.GlobVar.linkCheck_of_isSome_link?,
  `LeanCodegen.CompCert.V318.Clight.Member.beq_self,
  `LeanCodegen.CompCert.V318.Clight.ProgramInput.linkInPlace?_eq_none_iff,
  `LeanCodegen.CompCert.V318.Clight.ProgramInput.linkableCheck_eq_true_iff,
  `LeanCodegen.CompCert.V318.Clight.ProgramInput.linkableCheck_of_linkable,
  `LeanCodegen.CompCert.V318.Clight.typeBeq_self,
  `LeanCodegen.CompCert.V318.Concrete.Global.foldl_findSymbol_of_lt,
  `LeanCodegen.CompCert.V318.Concrete.Global.foldl_nextBlock_toNat,
  `LeanCodegen.CompCert.V318.Concrete.Global.mem_merge_names_of_second,
  `LeanCodegen.CompCert.V318.Concrete.Global.mergeSecondBlocks,
  `LeanCodegen.CompCert.V318.Concrete.Global.mergeSecondBlocks_injective,
  `LeanCodegen.CompCert.V318.Concrete.Global.mergeSecondBlocks_nextBlock,
  `LeanCodegen.CompCert.V318.Concrete.Global.mergeSecondBlocks_of_le,
  `LeanCodegen.CompCert.V318.Concrete.Global.nextBlock_le_merge,
  `LeanCodegen.CompCert.V318.Concrete.Global.ofProgram_findSymbol_of_lt,
  `LeanCodegen.CompCert.V318.Concrete.Global.ofProgram_merge_findSymbol_second,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer.call_cases,
  `LeanCodegen.EmitC.ConcreteTypeLayout.Projection.lp64ObjectsEnvironment_object,
  `LeanCodegen.EmitC.ConcreteTypeLayout.Projection.objectComposite_eq_objects,
  `LeanCodegen.EmitC.DeleteExecution.argumentsExecute,
  `LeanCodegen.EmitC.DeleteExecution.resolvedTarget_of_function_entry,
  `LeanCodegen.EmitC.EntryAdapter.Certificate.lp64_initialExecutionMemory_exists,
  `LeanCodegen.EmitC.GeneratedMain.DataRuntimeHeaderClight.exclusiveBoundaryCertificate_of_build,
  `LeanCodegen.EmitC.GeneratedMain.DataSetterRuntimeHeaderClight.exclusiveBoundaryCertificate_of_build,
  `LeanCodegen.EmitC.GeneratedMain.DataSetterRuntimeHeaderClight.ownershipCertificate_of_build,
  `LeanCodegen.EmitC.GeneratedMain.DataSetterRuntimeHeaderClight.releaseBoundaryCertificate_of_build,
  `LeanCodegen.EmitC.InitializationSimulation.InitializationAllocationResources.localAllocationInvariant,
  `LeanCodegen.EmitC.Pipeline.FileEnvelopeCertificate.output_contains_text,
  `LeanCodegen.EmitC.Pipeline.GeneratedCTranslationUnitCertificate.output_contains_text,
  `LeanCodegen.EmitC.RuntimeRefinement.emittedExecutionResourcesConstructedWithCompCertMemoryLaws,
  `LeanCodegen.EmitC.RuntimeRefinement.emittedInternalFunctionExecutionConstructedWithCompCertMemoryLaws,
  `LeanCodegen.EmitC.SemanticBridge.BasicBlockSimulation.persistentDecrement,
  `LeanCodegen.EmitC.SemanticBridge.BasicBlockSimulation.persistentIncrement,
  `LeanCodegen.EmitC.SemanticBridge.GeneratedFunctionJoinPlacement.boxedDestinationMembersInFunction,
  `LeanCodegen.EmitC.SetTagExecution.argumentsExecute,
  `LeanCodegen.EmitC.SetTagExecution.resolvedTarget_of_function_entry,
  `LeanCodegen.EmitC.Simulation.JumpCapturedReadBoundary.afterParameterAssignment,
  `LeanCodegen.EmitC.Simulation.RuntimeRefinement.EntryRelation.persistentDecrement,
  `LeanCodegen.EmitC.Simulation.RuntimeRefinement.EntryRelation.persistentIncrement,
  `LeanCodegen.EndToEnd.FirstExport.exists_tailRecursive,
  `LeanCodegen.Runtime.ConstructorReleaseFields.preserves_ownershipBalanced_withRoots,
  `LeanCodegen.Runtime.DeleteObject.preserves_wellFormed,
  `LeanCodegen.Runtime.ExplicitArgsPlan.Evaluation.outputArgs,
  `LeanCodegen.Runtime.ObjectSet.preserves_wellFormed,
  `LeanCodegen.Runtime.ResetEvaluation.preserves_wellFormed,
  `LeanCodegen.Runtime.ScalarRepresentation.cast_exists,
  `LeanCodegen.Runtime.ScalarRepresentation.fragment_exists,
  `LeanCodegen.Runtime.SetTag.preserves_wellFormed,
  `LeanCodegen.Runtime.State.ownershipBalanced_iff_covers,
  `LeanCodegen.Runtime.SynchronousRelease.preserves_wellFormed,
  `LeanCodegen.Simulation.Concrete.Heap.HeapBoundary.preserveTarget,
  `List.isEqv_self_of_reflexive,
  -- `lean_usize_to_nat` of every `size_t` word below `2 ^ 63` (`LEAN_MAX_SMALL_NAT`)
  -- returns `lean_box` of it, its tagged word, with no external call at every runtime; the tagged
  -- branch for every such word, `lean_box` of every word, and the internal return shared with
  -- `lean_unsigned_to_nat`; both compute their tagged words (`Computes`), and a call that computes
  -- a tagged word is a `ClightCallRun` for every scalar kind of argument
  -- (LeanCodegen/Simulation/Concrete/UnsignedToNat.lean)
  `LeanCodegen.Source.Model.Prim.uintToNat_inv,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Clight1Literal.toNat_internalSteps_of_shape,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Clight1Literal.literalUnsignedToNat_internalSteps,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Clight1Literal.literalUnsignedToNat_computes,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Clight1Literal.sourceIdentifier_usizeToNat,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Clight1Literal.uintToNat_computes_word,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Clight1Literal.callsRefine_uintToNat,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Clight1Literal.usizeSmallExecution_of_lt,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Clight1Literal.boxTaggedWord_eq_taggedWord,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Clight1Literal.ReturnsInternally.of_callReturn,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Clight1Literal.ReturnsInternally.computes,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Clight1Literal.clightCallRun_tagged,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Clight1Literal.usizeToNat_computes,
  -- the cold claim of a body that starts with scalar once reads of distinct cells
  -- (a chain of `onceColdReadLet` steps, each frame without the slot and the cell of its read),
  -- its blocks kept, and the premise `OnceInitRefines` of an initializer that computes
  -- (LeanCodegen/EndToEnd/Closing/OnceCold.lean)
  `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.onceColdReadsCallRefines,
  `LeanCodegen.EndToEnd.Closing.Input.ScalarColdRead.located,
  `LeanCodegen.EndToEnd.Closing.Input.ScalarColdRead.keptBlocks_of_outsideCells,
  `LeanCodegen.EndToEnd.OnceInitRefines.of_computes,
  -- the source step of `USize.toNat` on a word below `2 ^ 63` (and of `USize.toBitVec`,
  -- the other constant of `lean_usize_to_nat`), its `lean_object*` result type, and the
  -- refinement of its calls over the header's `lean_usize_to_nat` at every runtime interface
  -- (LeanCodegen/Source/Model.lean, LeanCodegen/Simulation/Concrete/Call/Let.lean,
  -- LeanCodegen/Simulation/Concrete/UnsignedToNat.lean); `lean_uintN_to_nat` over the parameter
  -- size (`lean_uint8/16/32_to_nat` and `lean_unsigned_to_nat`) returns `lean_box(a)` with no
  -- external call at every runtime interface (LeanCodegen/Simulation/Concrete/UnsignedToNat.lean)
  `LeanCodegen.Source.Model.Prim.usizeToNat_inv,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CallResultType.externType?_of_natObjectNames,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Clight1Literal.callsRefine_usizeToNat,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Clight1Literal.uintToNat_internalSteps,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Clight1Literal.uintToNat_computes,
  -- the claims of the once and ground routes at a body that calls functions of
  -- `lean.h` through header links: its calls refine at the function map of the links
  -- (`Header.callsRefine_rows`), and the declaration is not a row of the header table
  -- (LeanCodegen/EndToEnd/Closing/Callee.lean, Once.lean, Ground.lean)
  `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.undeclared,
  `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.callsRefine_links,
  `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.onceCellsLinkedCallRefines,
  `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.groundLinkedCallRefines,
  -- the calls of a declaration that reads warm cells refine over header
  -- links (LeanCodegen/EndToEnd/Closing/Once.lean)
  `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.callsRefine_warmLinks,
  -- the level-3 claim from `EndToEnd.Returns` for a call-free body
  `LeanCodegen.Source.Claim.totalCorrect_of_returns,
  -- the source step of `UInt8.toNat`, `UInt16.toNat` and `UInt32.toNat` (and of their
  -- aliases `toBitVec`) on every word (LeanCodegen/Source/Model.lean); every function of one
  -- unsigned parameter whose body returns `lean_usize_to_nat` of it returns `lean_box(a)` with no
  -- external call at every runtime interface, at the header's `lean_unsigned_to_nat` and at the
  -- table bodies of `lean_uint8/16/32_to_nat`, whose calls compute the tagged `Nat` of every
  -- word and refine at every runtime interface
  -- the run of a function's Clight program at every argument from its level-3 total
  -- at every runtime interface, the statement of `f.codegen.returnsValue` (
  -- LeanCodegen/EndToEnd/Runtime/ReturnsAt.lean)
  `LeanCodegen.EndToEnd.Returns.of_forall_totalCorrect,
  -- the same from a total whose outcomes pin the result scalar, as the tagged word of a `Nat` result
  -- (`MemRep.nat_value`): the statement of `f.codegen.returnsValue` at a `Nat` result
  `LeanCodegen.EndToEnd.ReturnsAtCalls.of_totalValue,
  `LeanCodegen.EndToEnd.Returns.of_forall_totalValue,
  `LeanCodegen.Source.Claim.MemRep.nat_value,
  -- the links of a body to the table bodies of the header or to the functions of the
  -- narrow conversions `lean_uint8/16/32_to_nat` (`Header.ExternLink`): their calls refine at the
  -- function map of the links at every runtime interface, by `Header.callsRefine_rows` or by
  -- `Clight1Literal.callsRefine_uintToNat`, for a declaration that is no modeled extern
  -- (LeanCodegen/Simulation/Concrete/Call/ExternLink.lean,
  -- LeanCodegen/EndToEnd/Closing/Callee.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Header.externLinks_of_headerLinks,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Header.externLinks_cons,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Header.mem_externNames_of_canonical_mem,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Header.ExternLink.mem_primNames,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Header.callsRefine_externLinks,
  `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.callsRefine_externLinks,
  -- the header-row and conversion links (`Header.ExternLink`) under the contract
  -- invariant, so the contract route takes a body that calls a narrow conversion (
  -- LeanCodegen/Runtime/Contract/Call.lean)
  -- the counted route takes the header-row and conversion links (`Header.ExternLink`):
  -- a call whose function computes its result keeps the counts, and the links of a body refine at
  -- the function map of the links for a declaration that is no modeled extern
  -- (LeanCodegen/Simulation/Concrete/Heap/HeaderCalls.lean); `lean_box` on every `size_t` word
  -- returns its tagged word (LeanCodegen/Tactic/Header/Bool.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Header.CountedClightCallRun.of_computes,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Header.countedCallsRefine_externLinks,
  `LeanCodegen.Tactic.Header.Bool.computes_box,
  -- `USize.toNat` is linked by `Header.ExternLink` to the header's `lean_usize_to_nat`
  -- over the LP64 identifiers, for its small branch (`n.toNat < smallNatBound lean64`, a premise
  -- of the source step) (LeanCodegen/Simulation/Concrete/UnsignedToNat.lean,
  -- LeanCodegen/Simulation/Concrete/Call/ExternLink.lean); the program of every input defines it
  -- (LeanCodegen/Tactic/Codegen/Calls.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Clight1Literal.usizeToNatFunction_eq,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Clight1Literal.canonical_of_usizeToNatFunctions,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Clight1Literal.usizeToNatFunctions_eq,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Header.mem_externNames_of_narrowToNat,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Header.mem_externNames_of_usizeToNat,
  `LeanCodegen.EndToEnd.Closing.Input.usizeToNat_mem,
  -- `lean_unbox` on every word `w` returns `w >>> 1`, at every inline-header identifiers
  -- and runtime interface (LeanCodegen/Tactic/Header/Unbox.lean)
  `LeanCodegen.Tactic.Header.Unbox.computes_unbox,
  -- `lean_nat_to_int` on the tagged word of `n < 2 ^ 31` returns that word, at every
  -- runtime that includes the adapted `lean_is_scalar`, in every program whose `lean_unbox` is the
  -- inline header's body, with no contract of `lean_unbox` or `lean_big_size_t_to_int` (
  -- LeanCodegen/Tactic/Header/NatToInt.lean)
  `LeanCodegen.Tactic.Header.NatToInt.computes_natToInt_small,
  -- `lean_int_dec_eq`, `lean_int_dec_lt` and `lean_int_dec_le` on the tagged words of two
  -- `Int`s between `-2 ^ 31` and `2 ^ 31`, and `lean_nat_dec_eq`, `lean_nat_dec_lt` and `lean_nat_dec_le`
  -- on those of two `Nat`s below `2 ^ 63`, return the `uint8_t` of the comparison, at every runtime
  -- that includes the adapted `lean_is_scalar`, with no contract (
  -- LeanCodegen/Tactic/Header/NatCompare.lean)
  `LeanCodegen.Tactic.Header.NatCompare.computes_intDec_small,
  `LeanCodegen.Tactic.Header.NatCompare.computes_natDec_small,
  -- the release calls `lean_dec` and `lean_dec_ref` of the dispatcher are functional
  -- beside the payload (every call of the other five layers is at a `NonReleaseName`), and level 3
  -- at the dispatcher from the Boolean checks `callsClosedCheck` and `calledExternalsCheck` with
  -- payload and release externals (EndToEnd/Runtime/ReleaseFunctional.lean,
  -- Tactic/Header/ClaimDispatcher.lean, EndToEnd/Runtime/CalledExternals.lean,
  -- CompCert/V318/Semantics/DeterministicExternal.lean, EndToEnd/Dispatcher.lean)
  `LeanCodegen.CompCert.V318.ClightSemantics.ExternalsFunctional.mono,
  `LeanCodegen.Source.Claim.calledExternalsCheck,
  `LeanCodegen.Source.Claim.mem_of_calledExternalsCheck,
  `LeanCodegen.EndToEnd.closure_nonReleaseName,
  `LeanCodegen.EndToEnd.constructor_nonReleaseName,
  `LeanCodegen.EndToEnd.scalarBoxing_nonReleaseName,
  `LeanCodegen.EndToEnd.isScalar_nonReleaseName,
  `LeanCodegen.EndToEnd.scalarSet_nonReleaseName,
  `LeanCodegen.EndToEnd.ReleaseExternal.named,
  `LeanCodegen.EndToEnd.refCountCall_of_dispatcher_release,
  `LeanCodegen.EndToEnd.externalsFunctional_dispatcher_release,
  `LeanCodegen.EndToEnd.externalsFunctional_dispatcher_payloadRelease,
  `LeanCodegen.Tactic.Header.totalCorrect_of_computes_calledExternalsCheck,
  -- the closure calls of the generated runtime (`lean_alloc_closure`,
  -- `lean_closure_set`) are functional, so the level-3 premise `ExternalsFunctional` holds for
  -- them beside `GeneratedRuntime.Payload` at every base that answers neither, the empty base of
  -- the dispatcher included (LeanCodegen/Simulation/Concrete/Data/GeneratedClosures.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClosureRuntimeLayer.Call.functional,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedRuntime.externalsFunctional_closures,
  `LeanCodegen.EndToEnd.excludesClosuresOn_empty,
  `LeanCodegen.EndToEnd.externalsFunctional_dispatcher_closures,
  -- the small branch of a 64-bit `to_nat` conversion whose large branch calls any
  -- function `big` returns `lean_box(n)` on every word below `2 ^ 63`, at every runtime interface:
  -- `lean_usize_to_nat` (the body of `lean_uint64_to_nat` has its own temporaries and
  -- its own theorems, below) (LeanCodegen/Simulation/Concrete/UnsignedToNat.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Clight1Literal.wideToNat_internalSteps,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Clight1Literal.wideToNat_computes,
  -- the calls of `UInt64.toNat` and `UInt64.toBitVec` refine over the body of
  -- `lean_uint64_to_nat` at every runtime interface, the last case of `Header.ExternLink`
  -- (LeanCodegen/Source/Model.lean, LeanCodegen/Simulation/Concrete/UnsignedToNat.lean,
  -- LeanCodegen/Simulation/Concrete/Call/ExternLink.lean)
  `LeanCodegen.Source.Model.Prim.uint64ToNat_inv,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Clight1Literal.usizeToNatFunction_withBig_eq,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Clight1Literal.canonical_of_uint64ToNatFunctions,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Clight1Literal.uint64ToNatFunctions_eq,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Clight1Literal.callsRefine_uint64ToNat,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Header.mem_externNames_of_uint64ToNat,
  -- two runs that return to `stop` from a state of `ExternalCallsState` agree; the
  -- exclusive and shared calls of `lean_apply_1` are functional when their callees are closed
  -- under calls (the increments of a shared closure's fixed arguments are a function), so the
  -- level-3 premise `ExternalsFunctional` holds for `lean_apply_1` beside the payload and
  -- closure calls over the generated runtime and over the dispatcher
  -- (LeanCodegen/Simulation/Concrete/Data/GeneratedClosures.lean)
  `LeanCodegen.CompCert.V318.ClightSemantics.ExternalCallsState.steps_returning_unique,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClosureApplicationRuntimeLayer.FixedIncrements.functional,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClosureApplicationRuntimeLayer.Call.functional,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClosureApplicationRuntimeLayer.externalsFunctional_extend,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedRuntime.apply_not_call,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedRuntime.externalsFunctional_application,
  `LeanCodegen.EndToEnd.externalsFunctional_applyDispatcher,
  -- the body of `lean_uint64_to_nat` that the lowered file defines (the table entry
  -- `UIntHeaderClight.uint64ToNatDefinition`, lean.h:1644) returns `lean_box(n)` on every word
  -- below `2 ^ 63`, at every runtime interface: the tagged branch of `lean_usize_to_nat` over its
  -- own temporaries and `lean_big_uint64_to_nat` (LeanCodegen/Simulation/Concrete/Inline.lean,
  -- LeanCodegen/Simulation/Concrete/UnsignedToNat.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Clight1Literal.usizeSmallExecution_of_lt_temporaries,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Clight1Literal.uint64ToNatIds_parameter_ne,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Clight1Literal.uint64ToNat_internalSteps,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Clight1Literal.uint64ToNat_computes,
  -- the calls of `UInt8.ofNat`, `UInt16.ofNat`, `UInt32.ofNat`, `UInt64.ofNat` and
  -- `USize.ofNat` on a tagged `n < 2 ^ 63` step in the source model (`Prim.uintOfNat`) and
  -- refine under `MpzTied` over the bodies of `lean_uint8_of_nat`, ...,
  -- `lean_usize_of_nat` that the lowered file defines (lean.h:2154, 2192, 2229, 2267, 2313),
  -- the big branch `lean_uintN_of_big_nat` not modeled (LeanCodegen/Source/Model.lean,
  -- LeanCodegen/Runtime/Header/OfNat.lean, LeanCodegen/Runtime/Contract/OfNat.lean)
  `LeanCodegen.Source.ScalarKind.ofNatName_mem,
  `LeanCodegen.Source.ScalarKind.ofNatName_inj,
  `LeanCodegen.Source.Model.ofNatNames_facts,
  `LeanCodegen.Source.Model.Prim.uintOfNat_inv,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CallResultType.externType?_of_ofNatName,
  `LeanCodegen.EmitC.ToClight.exists_of_mem_ofNatDefinitions,
  `LeanCodegen.EmitC.OfNatClight.clight1OfNatFunction_body,
  `LeanCodegen.EmitC.OfNatClight.scalarValue_eval,
  `LeanCodegen.EmitC.OfNatClight.clight1_ofNat_scalar_steps,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.OfNat.resultValue_related,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.OfNat.taggedWord_shiftRight,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.OfNat.cast_i16_unsigned_signed,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.OfNat.ofNat_casts,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.OfNat.slice_slicesProgram,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.OfNat.ofNat_callReturn,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.OfNat.ofNatName_of_ofSource?,
  -- the table definitions, and the derived `DecidableEq` of their kinds
  `LeanCodegen.EmitC.OfNatClight.definitions,
  `LeanCodegen.EmitC.OfNatClight.instDecidableEqKind,
  -- the calls of `Int8.ofNat`, `Int16.ofNat`, `Int32.ofNat`, `Int64.ofNat` and
  -- `ISize.ofNat` on a tagged `n < 2 ^ 63` step in the source model (`Prim.uintOfNat` at
  -- `signed = true`) and refine under `MpzTied` over the bodies of
  -- `lean_int8_of_nat`, ..., `lean_isize_of_nat` that the lowered file defines (lean.h:2382,
  -- 2523, 2663, 2803, 2945): the signed cast through the local `res` and back, the big branch
  -- `lean_intN_of_big_int` not modeled (LeanCodegen/Runtime/Header/OfNat.lean,
  -- LeanCodegen/Runtime/Contract/OfNat.lean), and the table definitions
  `LeanCodegen.EmitC.OfNatClight.clight1IntOfNatFunction_body,
  `LeanCodegen.EmitC.OfNatClight.clight1_intOfNat_scalar_steps,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.OfNat.cast_i8_unsigned_signed,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.OfNat.intOfNat_casts,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.OfNat.intOfNat_callReturn,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.OfNat.ofNatName_true_of_intOfSource?,
  `LeanCodegen.EmitC.OfNatClight.intDefinitions,
  -- the contract of `lean_big_size_t_to_int`, its satisfiability
  -- at `MpzGhost.ofWord`/`withWord`, and the contract route at a ghost that ties the entry heap
  `LeanCodegen.CompCert.V318.Concrete.Runtime.MpzGhost.ofWord_preserved,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.MpzGhost.withWord_ties,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.MpzGhost.withWord_preserved,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.bigSizeToInt_exists,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.withWord_admits,
  -- the frame law of a ghost and its instance at `withWord`, the
  -- tie across a step that grows the MPZ objects, the entry premise `MpzTied` and its instance
  -- at the entry, and the registry of the routes without `lean_big_size_t_to_int`, the
  -- contract layer with it
  `LeanCodegen.CompCert.V318.Concrete.Runtime.MpzGhost.withWord_framed,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.MpzGhost.withWord_mpzTied,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.MpzGhost.Ties.of_mpzGrown,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.mem_layerRegistry_of_mem_registry,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ContractLayer.IncludesOf.mono,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ContractLayer.includesOf_extend,
  -- the call `let` under a run predicate that reads the memory, at
  -- an entry premise of the recursive simulation, and the entry premise's introduction,
  -- elimination and discharge
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClightCallRunAt.resultTyped_of_relation,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.intro_entryPremise,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.elim_entryPremise,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.drop_entryPremise,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.callLetAt_of_lowering,
  -- the calls of `Int8.ofInt`, `Int16.ofInt`, `Int32.ofInt`, `Int64.ofInt` and
  -- `ISize.ofInt` on a small `Int` (`IntSmall`) step in the source model (`Prim.intOfInt`, the
  -- word of `i mod 2 ^ 64`) and refine under `MpzTied` over the bodies of
  -- `lean_int8_of_int`, ..., `lean_isize_of_int` (lean.h:2370, 2511, 2651, 2791, 2933), whose
  -- scalar branch calls the body of `lean_scalar_to_int64` (lean.h:1863), the big branch
  -- `lean_intN_of_big_int` not modeled (LeanCodegen/Source/Model.lean,
  -- LeanCodegen/Runtime/Header/OfNat.lean, LeanCodegen/Runtime/Contract/NatCompare.lean,
  -- LeanCodegen/Runtime/Contract/OfNat.lean), and the table definitions
  `LeanCodegen.Source.ScalarKind.ofIntName_mem,
  `LeanCodegen.Source.ScalarKind.ofIntName_inj,
  `LeanCodegen.Source.Model.ofIntNames_facts,
  `LeanCodegen.Source.Model.Prim.intOfInt_inv,
  `LeanCodegen.Source.Model.Prim.intOfInt_tagged,
  `LeanCodegen.EmitC.OfNatClight.clight1_intOfNat_inner_steps,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.NatComparison.scalarToInt_callReturn_at,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.NatComparison.scalarToInt64_callReturn,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.OfNat.scalarToInt64_taggedWord,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.OfNat.ofIntInner_storeType,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.OfNat.ofInt_casts,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.OfNat.ofIntSlice_ofIntSlicesProgram,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.OfNat.ofInt_callReturn,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.OfNat.ofIntName_of_ofIntSource?,
  `LeanCodegen.EmitC.OfNatClight.ofIntDefinitions,
  `LeanCodegen.EmitC.OfNatClight.scalarToInt64Definition,
  -- the slices of a selection of the comparisons and the `ofNat` and `ofInt`
  -- conversions of the contract route (`Closing.ContractSelection.Slices`) have instances
  -- (LeanCodegen/Runtime/Contract/Closing.lean)
  `LeanCodegen.EndToEnd.Closing.ContractSelection.slices_slicesPrograms,
  -- the calls of `UInt8.ofBitVec`, `UInt16.ofBitVec`, `UInt32.ofBitVec`,
  -- `UInt64.ofBitVec` and `USize.ofBitVec` on a tagged `n < 2 ^ 63` step in the source model
  -- (`Prim.uintOfBitVec`, the word of `n`) and refine under `MpzTied` over the
  -- bodies of `lean_uint8_of_nat_mk`, ..., `lean_usize_of_nat_mk` (lean.h:2156, 2194, 2231,
  -- 2269, 2315), which call the body of `lean_uintN_of_nat` and the scalar path of the Clight1
  -- `lean_dec`, the big branches `lean_uintN_of_big_nat` and `lean_dec_ref` not modeled
  -- (LeanCodegen/Source/Model.lean, LeanCodegen/Simulation/Concrete/Call/Let.lean,
  -- LeanCodegen/Runtime/Header/Inline/OfNatDefinitions.lean,
  -- LeanCodegen/Runtime/Contract/OfBitVec.lean), and the selection slices of the contract route
  -- gain `lean_uintN_of_nat_mk` (LeanCodegen/Runtime/Contract/Closing.lean)
  `LeanCodegen.Source.ScalarKind.ofBitVecName_mem,
  `LeanCodegen.Source.ScalarKind.ofBitVecName_inj,
  `LeanCodegen.Source.Model.ofBitVecNames_facts,
  `LeanCodegen.Source.Model.Prim.uintOfBitVec_inv,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CallResultType.externType?_of_ofBitVecName,
  `LeanCodegen.EmitC.OfNatClight.ofBitVecDefinitions,
  `LeanCodegen.EmitC.OfNatClight.clight1OfNatMkFunction_body,
  `LeanCodegen.EmitC.OfNatClight.clight1_ofNatMk_steps,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.OfBitVec.decScalar_callSteps,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.OfBitVec.decFunction_type,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.OfBitVec.mem_kinds,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.OfBitVec.ofBitVecSlice_ofBitVecSlicesProgram,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.OfBitVec.ofBitVec_callReturn,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.OfBitVec.ofBitVecName_of_ofBitVecSource?,
  -- the contract calls of the `ofNat`/`ofInt` conversions and of the
  -- slow comparisons under every invariant of the world, the source state and the memory that
  -- the call keeps (`ClightCallRunAt`)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.OfNat.callRunAt_of_tagged,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.NatComparison.clightCallRunAt,
  -- the contract call of `Int.ofNat` (`lean_nat_to_int`, lean.h:1879-1889) under
  -- every invariant that the call keeps and that the fresh MPZ object of
  -- `lean_big_size_t_to_int` keeps, its instance at `MpzTied` (non-vacuity) and the slice facts
  -- at a program
  -- (LeanCodegen/Runtime/Contract/IntOfNat.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.IntOfNat.clightCallRunAt,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.IntOfNat.clightCallRunAt_mpzTied,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.IntOfNat.slice_slicesProgram,
  -- the framed simulation of a body of the contract route under the
  -- memory-reading entry premise `MpzTied ghost entry` (LeanCodegen/Runtime/Contract/Route.lean)
  -- and the `Int.ofNat` calls under `CallsRefineAt` at that invariant, an instance of its call
  -- premise (LeanCodegen/Runtime/Contract/IntOfNat.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CalleeBodyReady.framedLocatedRecursive_mpzTied,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.IntOfNat.callsRefineAt_prim,
  -- the call premise of that route for the six comparisons: the calls
  -- refine under every invariant at which the `dec` wrappers run the source steps, and at `MpzTied`
  -- of every ghost with the frame law (LeanCodegen/Runtime/Contract/NatCompare.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.NatComparison.callsRefineAt_of_runs,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.NatComparison.callsRefineAt_prim,
  -- the same for the `ofNat` externs of both signednesses: the call
  -- runs and the calls refine under every invariant that a call keeping the state and every
  -- existing block keeps (MpzTied of a ghost with the frame law)
  -- (LeanCodegen/Runtime/Contract/OfNat.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.OfNat.callRunAt_of_callReturn,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.OfNat.clightCallRunAt,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.OfNat.callsRefineAt_prim,
  -- the same for the `ofInt` externs (`lean_intN_of_int`)
  -- (LeanCodegen/Runtime/Contract/OfNat.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.OfNat.ofIntCallRunAt,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.OfNat.callsRefineAt_ofInt,
  -- the same for the `ofBitVec` externs (`lean_uintN_of_nat_mk`)
  -- (LeanCodegen/Runtime/Contract/OfBitVec.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.OfBitVec.ofBitVecCallRunAt,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.OfBitVec.callsRefineAt_ofBitVec,
  -- the join of two function maps under every invariant
  -- (LeanCodegen/Simulation/Concrete/Call/Module.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CallsRefineAt.or,
  -- a header without the external declarations that a lowered
  -- internal function defines at the same Clight type (parameter types, return type, calling
  -- convention), every other header definition kept (LeanCodegen/Program/Assemble.lean)
  `LeanCodegen.EmitC.Program.exists_of_definesDeclaration,
  `LeanCodegen.EmitC.Program.HeaderBoundary.mem_withoutDefined,
  -- the tied call run of a contract body: the release of the local
  -- blocks at the `return` keeps the MPZ tie, the `return` and `unreachable` leaves under the
  -- result relation that keeps an entry premise, the call run of a body under that premise
  -- (LeanCodegen/Runtime/Contract/Route.lean) and `BodiesRefineAt` at `MpzTied` for the
  -- callee of a closing input (LeanCodegen/Runtime/Contract/Closing.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.MpzTied.freeList,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.returnLocal_at,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.unreachable_at,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClightCallRunAt.of_locatedRecursive,
  `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.bodiesRefineAt_mpzTied,
  -- the header externs under every invariant that a block-preserving
  -- call keeps: a linked extern call computes, and the header-row and conversion externs refine
  -- under such an invariant (LeanCodegen/Runtime/Contract/Call.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Clight1Literal.computes_tagged,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Header.ExternLink.computes,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Header.callsRefineAt_externLinks,
  -- the closing route under the memory-reading invariant: the
  -- calls of a closing input closed by `callsRefineAt_closeCalls` and `CallsRefineAt.or`, with
  -- `Int.ofNat` (LeanCodegen/Runtime/Contract/Closing.lean)
  `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.canonical_ne,
  `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.contractCallRefinesTied_linked,
  -- the lowered definitions of the `UIntN.ofBitVec` calls
  -- with an internal `lean_dec` (LeanCodegen/Runtime/Header/Inline/OfBitVecUnit.lean), which
  -- define exactly the LP64 header's external `lean_dec`, and the program certificate against
  -- the header without the declarations a unit defines (LeanCodegen/EndToEnd/DefinedHeader.lean)
  `LeanCodegen.EmitC.OfNatClight.ofBitVecUnit,
  `LeanCodegen.EmitC.Program.definesDeclaration_eq_false,
  `LeanCodegen.EmitC.Program.Certificate.mem_or_defined,
  `LeanCodegen.EndToEnd.Evaluation.Checks.defined,
  `LeanCodegen.EndToEnd.Evaluation.Valid.definedCertificate,
  `LeanCodegen.EndToEnd.Evaluation.Valid.definedProgram,
  `LeanCodegen.EndToEnd.Evaluation.Valid.mem_definedProgram,
  `LeanCodegen.EndToEnd.lp64OfBitVecUnit_defined,
  -- the object path of the Clight1 `lean_dec` through the
  -- external `lean_dec_ref` under its contract `DecRefRuntimeLayer.OwnedDecrement`, next to the
  -- scalar path `decScalar_callSteps` (LeanCodegen/Runtime/Contract/OfBitVecDec.lean)
  `LeanCodegen.EmitC.GeneratedMain.Clight1Execution.RefCount.decRefExternalFundef,
  `LeanCodegen.EmitC.GeneratedMain.Clight1Execution.RefCount.DecHeapExternalExecution,
  `LeanCodegen.EmitC.GeneratedMain.Clight1Execution.RefCount.DecHeapExternalExecution.steps,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.DecRef.exists_decHeapExternalExecution,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.OfBitVec.decObject_callSteps,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.OfBitVec.ofBitVecDecRefProgram,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.OfBitVec.decObject_callSteps_ofBitVecDecRefProgram,
  -- the lowering's `lean_nat_to_int` (`ToClight.natToIntDefinitions`) at
  -- the LP64 identifiers and the `Slice` of every program that defines its callees there
  -- (LeanCodegen/Runtime/Contract/IntOfNat.lean), the premise of the tied claim of certify
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.IntOfNat.identifiersIn_lp64,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.IntOfNat.natToIntDefinitions_lp64,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.IntOfNat.lp64Identifiers_separated,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.IntOfNat.Slice.lp64,
  -- the header certificates of a body profile transported to the
  -- header without the declarations a unit defines, the kernel check `definesOnly`, a body
  -- profile moved to that header (`BodyProfile.withoutDefined`) and its instance, the dispatcher
  -- profile at the LP64 ofBitVec unit (LeanCodegen/EndToEnd/DefinedHeader/Transport.lean), and the
  -- filtered header of a unit whose checks hold is the header (LeanCodegen/EndToEnd/DefinedHeader.lean)
  `LeanCodegen.EmitC.Program.HeaderBoundary.Keeps,
  `LeanCodegen.EmitC.Program.HeaderBoundary.mem_withoutDefined_internal,
  `LeanCodegen.EmitC.Program.HeaderBoundary.mem_withoutDefined_of_keeps,
  `LeanCodegen.EmitC.Program.HeaderBoundary.definesOnly,
  `LeanCodegen.EmitC.Program.HeaderBoundary.definesOnly_sound,
  `LeanCodegen.EmitC.Program.HeaderBoundary.keeps_of_definesOnly,
  `LeanCodegen.EmitC.RuntimeHeaderClight.ExternalBoundaryCertificate.withoutDefined,
  `LeanCodegen.EmitC.Clight1.RuntimeHeader.InitializationBoundaryCertificate.withoutDefined,
  `LeanCodegen.EmitC.Clight1.RuntimeHeader.BoxBoundaryCertificate.withoutDefined,
  `LeanCodegen.EmitC.Clight1.BoxHeader.HeaderBoundaryCertificate.withoutDefined,
  `LeanCodegen.EmitC.Clight1.ObjectSet.HeaderBoundaryCertificate.withoutDefined,
  `LeanCodegen.EmitC.Clight1.LiteralRuntimeHeader.InlineBoundaryCertificate.withoutDefined,
  `LeanCodegen.EmitC.LiteralHeaderClight.ExternalBoundaryCertificate.withoutDefined,
  `LeanCodegen.EmitC.Clight1.LiteralRuntimeHeader.BoundaryCertificate.withoutDefined,
  `LeanCodegen.EmitC.Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate.withoutDefined,
  `LeanCodegen.EmitC.OwnershipHeaderClight.HeaderBoundaryCertificate.withoutDefined,
  `LeanCodegen.EmitC.PartialApplicationHeaderClight.HeaderBoundaryCertificate.withoutDefined,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ScalarSetters.externalWithoutDefined,
  `LeanCodegen.EndToEnd.lp64OfBitVecLowered,
  `LeanCodegen.EndToEnd.lp64OfBitVecLowered_eq,
  `LeanCodegen.EndToEnd.lp64OfBitVecLowered_definesOnly,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.BodyProfile.headerNames,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.BodyProfile.withoutDefined,
  `LeanCodegen.EndToEnd.dispatcher_withoutDefined,
  `LeanCodegen.EmitC.Program.HeaderBoundary.withoutDefined_eq_self,
  `LeanCodegen.EndToEnd.Evaluation.Checks.withoutDefined_eq,
  -- `Closing.Input` over `Evaluation.DefinedChecks`: the flag
  -- `filtered`, the header `Closing.Input.header` of the program and its membership facts, the
  -- body boundaries at that header (LeanCodegen/EndToEnd/Closing.lean), the inline-closure build
  -- equation at it (LeanCodegen/EndToEnd/Closing/Object.lean), and the checks of a unit whose
  -- `Evaluation.Checks` hold (LeanCodegen/EndToEnd/DefinedHeader.lean, Transport.lean)
  `LeanCodegen.EndToEnd.Evaluation.Checks.definesDeclaration_eq_false,
  `LeanCodegen.EndToEnd.Evaluation.Checks.definesOnly,
  `LeanCodegen.EndToEnd.Closing.definableHeaderNames,
  `LeanCodegen.EndToEnd.Closing.Input.ofChecks,
  `LeanCodegen.EndToEnd.Closing.Input.header,
  `LeanCodegen.EndToEnd.Closing.Input.header_eq,
  `LeanCodegen.EndToEnd.Closing.Input.header_of_unfiltered,
  `LeanCodegen.EndToEnd.Closing.Input.unfiltered_of_inline,
  `LeanCodegen.EndToEnd.Closing.Input.mem_header,
  `LeanCodegen.EndToEnd.Closing.Input.mem_of_mem_header,
  `LeanCodegen.EndToEnd.Closing.Input.mem_program,
  `LeanCodegen.EndToEnd.Closing.Input.headerCertificates,
  `LeanCodegen.EndToEnd.Closing.Input.inlineHeader_build_eq,
  -- the base contract statement, with its definitions
  -- written out, as an instance of the tied route: the run under `MpzTied ghost entry` at every
  -- framed ghost and its instance at the ghost of the entry heap
  -- (LeanCodegen/Runtime/Contract/Closing.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.MpzGhost.ofHeap_framed,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClightCallRunAt.of_good,
  `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.contractCallRunAt_linked,
  `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.contractCallRefinesAt_linked,
  -- the ofBitVec unit's definitions lowered by `ToClight.headerDefinitions`
  -- (LeanCodegen/ToClight/Function.lean)
  `LeanCodegen.EmitC.ToClight.exists_of_mem_ofBitVecUnitDefinitions,
  -- the contract route at persistent increments, constructor allocations and once
  -- reads of closed terms: the strip of a body that passes `ContractLine.check`, the tie across a
  -- constructor allocation, the steps of the persistent `inc`, the once read at an entry premise
  -- that its call and store keep (LeanCodegen/Simulation/Concrete/Body/OnceReadLet.lean), the
  -- constructor `let` under `MpzTied`, the framed run at once cells and the warm call run
  -- (LeanCodegen/Runtime/Contract/Route.lean), and the claim `ContractOnceCallRefines` from a
  -- caller world whose once cells read are warm (LeanCodegen/Runtime/Contract/Closing.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ContractLine.strip_of_check,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.MpzTied.allocateConstructor,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.persistentInc_entryPremise,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.onceReadLet_entryPremise,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.referenceConstructorLet_mpzTied,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CalleeBodyReadyWith.framedLocatedRecursive_mpzTied,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClightCallRunAt.of_locatedRecursive_warm,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CallsRefineAt.closedCall_withWarmCells,
  `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.contractPrimitivesRefineAt,
  `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.contractOnceCallRefines_linked,
  -- the filtered input of a unit that defines `lean_dec` and the membership
  -- of the external `lean_unbox` in its program (LeanCodegen/EndToEnd/FilteredInput.lean)
  `LeanCodegen.EndToEnd.Evaluation.definedChecks_of_definedGlobalsTest,
  `LeanCodegen.EndToEnd.Evaluation.definedChecks_of_definedGlobalsTest_of_eq,
  `LeanCodegen.EndToEnd.Closing.Input.ofDefinedChecks,
  `LeanCodegen.EndToEnd.Closing.Input.ofDefinedChecks_filtered,
  `LeanCodegen.EndToEnd.Closing.Input.header_mem_of_kept,
  -- the contract route for a module with members, at the two runtimes
  -- (LeanCodegen/Runtime/Contract/Route.lean and LeanCodegen/Runtime/Contract/Module.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ReadyCallee.bodiesRefineAt_mpzTied,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ReadyCallee.closedCallRunAt_mpzTied,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CallsRefineAt.of_unnamed,
  `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.contractModulePrimitivesRefineAt,
  `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.contractModuleCallRefinesTied_linked,
  `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.contractModuleCallRefines_linked,
  `LeanCodegen.EndToEnd.Closing.Input.contractModuleLines,
  -- at a second program, the field entry of `top` (CallChain) at every runtime with
  -- the helper contracts at `lean_alloc_ctor` and `lean_ctor_set`, and the general move of a field
  -- return from the generated runtime (LeanCodegen/EndToEnd/Runtime/FieldEntryOn.lean and
  -- LeanCodegen/EndToEnd/CallChain/IncludesFor.lean)
  `LeanCodegen.EndToEnd.ReturnsFieldAtCalls.of_includesOn,
  `LeanCodegen.EndToEnd.CallChain.lookup_topIdentifier,
  `LeanCodegen.EndToEnd.CallChain.topLowered_parameterTypes,
  `LeanCodegen.EndToEnd.CallChain.calledExternals_eq,
  `LeanCodegen.EndToEnd.CallChain.includesFor_restrict,
  `LeanCodegen.EndToEnd.CallChain.topReturnsField,
  `LeanCodegen.EndToEnd.CallChain.topEntry_runs,
  -- the Boolean check of the entry run of a function of the closed fragments, its
  -- soundness at every certificate, and its instances at `answer`, `identity` and `classify`
  -- (LeanCodegen/EndToEnd/EntryCheck.lean, tests/LeanCodegenTest/EndToEnd/EntryCheck.lean)
  `LeanCodegen.EndToEnd.EntryCheck.check,
  `LeanCodegen.EndToEnd.EntryCheck.check_sound,
  `LeanCodegenTest.EndToEnd.EntryCheck.answer_check,
  `LeanCodegenTest.EndToEnd.EntryCheck.answer_runs,
  `LeanCodegenTest.EndToEnd.EntryCheck.identity_check,
  `LeanCodegenTest.EndToEnd.EntryCheck.classify_check,
  -- the set of external functions that a program's functions call, from a kernel
  -- evaluation of their list, the general step of `CallChain.calledExternals_eq` and
  -- `WrapOf.calledExternals_eq` (LeanCodegen/EndToEnd/IncludesFor.lean), and the kernel checks
  -- of `callsClosedCheck` at both programs, the base statements of `CallChain.callsClosed` and
  -- `WrapOf.callsClosed` (tests/LeanCodegenTest/EndToEnd/IncludesFor.lean)
  `LeanCodegen.Source.Claim.mem_calledExternalList,
  `LeanCodegen.Source.Claim.calledExternals_eq_of_check,
  `LeanCodegenTest.EndToEnd.IncludesFor.callChain_callsClosed,
  `LeanCodegenTest.EndToEnd.IncludesFor.wrapOf_callsClosed,
  -- the check of the entry run with a data certificate (`valid` rechecked in `check`),
  -- the general rendering of the typed initialization sections (`render_eq` of every valid evaluation, with no
  -- `initializersCheck`), long and pointer results in `wordCheck`, and its
  -- instances at `mask` (UInt64) and `second` (USize)
  -- (LeanCodegen/EndToEnd/EntryCheck.lean, LeanCodegen/EndToEnd/EntryCheck/Render.lean,
  -- tests/LeanCodegenTest/EndToEnd/EntryCheck.lean)
  `LeanCodegen.EndToEnd.EntryCheck.Render.sections_render,
  `LeanCodegen.EndToEnd.EntryCheck.Render.render_eq_of_valid,
  `LeanCodegen.EndToEnd.EntryCheck.inputOf,
  `LeanCodegen.EndToEnd.EntryCheck.inputCheck_sound,
  `LeanCodegen.EndToEnd.EntryCheck.cast_toInt_eq,
  `LeanCodegen.EndToEnd.EntryCheck.of_wordCheck,
  `LeanCodegenTest.EndToEnd.EntryCheck.answer_inputCheck,
  `LeanCodegenTest.EndToEnd.EntryCheck.mask_check,
  `LeanCodegenTest.EndToEnd.EntryCheck.second_check,
  `LeanCodegenTest.EndToEnd.EntryCheck.second_runs,
  -- the ofBitVec family on the call route (`CallsRefine`, the form `CallsRefine.or`
  -- composes), one theorem for every width of the `kinds` table; its join with the extern links
  -- of the header; the non-vacuity at `ofBitVecSlicesProgram`; and the `roundTrip` fixture's
  -- filtered input (LeanCodegen/Runtime/Contract/OfBitVecRoute.lean,
  -- tests/LeanCodegenTest/Header/OfBitVecRoundTrip.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.OfBitVec.callsRefine_ofBitVec,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.OfBitVec.canonical_ne_ofBitVecName,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Header.callsRefine_externLinks_ofBitVec,
  `LeanCodegenTest.Header.OfBitVecRoundTrip.callsRefine_ofBitVec_slicesProgram,
  `LeanCodegenTest.Header.OfBitVecRoundTrip.roundTripChecks,
  `LeanCodegenTest.Header.OfBitVecRoundTrip.roundTrip_small,
  -- the distinctness checks of `Closing.Input.check` over the names themselves, no number
  -- computed from a name (Rocq's `vm_compute` of the imported check runs over unary naturals), and
  -- the closing check with them, equal to `Closing.Input.check` (LeanCodegen/EndToEnd/NameIndex.lean)
  `LeanCodegen.EndToEnd.NameIndex.natNodupCheck_map_eq_decide,
  `LeanCodegen.EndToEnd.NameIndex.stringNat_injective,
  `LeanCodegen.EndToEnd.NameIndex.namesCheck_eq,
  `LeanCodegen.EndToEnd.NameIndex.localNamesCheck_eq,
  `LeanCodegen.EndToEnd.Closing.Input.checkWithoutNumbers,
  `LeanCodegen.EndToEnd.Closing.Input.checkWithoutNumbers_eq,
  -- the check of the entry run at the certificate's own program input,
  -- identifier and function (`inputCheckAt`, `checkAt`: the Boolean decides no equality of a
  -- program input, an identifier or a function given from outside), `check` as `checkAt` and the
  -- decision of the target (`check_eq`, every input), and the instances at `answer`, `identity`
  -- and `classify` (LeanCodegen/EndToEnd/EntryCheck.lean,
  -- tests/LeanCodegenTest/EndToEnd/EntryCheck.lean)
  `LeanCodegen.EndToEnd.EntryCheck.inputCheckAt_sound,
  `LeanCodegen.EndToEnd.EntryCheck.checkAt,
  `LeanCodegen.EndToEnd.EntryCheck.check_eq,
  `LeanCodegen.EndToEnd.EntryCheck.checkAt_sound,
  `LeanCodegenTest.EndToEnd.EntryCheck.answer_checkAt,
  `LeanCodegenTest.EndToEnd.EntryCheck.answer_target,
  `LeanCodegenTest.EndToEnd.EntryCheck.identity_checkAt,
  `LeanCodegenTest.EndToEnd.EntryCheck.identity_target,
  `LeanCodegenTest.EndToEnd.EntryCheck.classify_checkAt,
  `LeanCodegenTest.EndToEnd.EntryCheck.classify_target,
  -- the global-name checks of `inputOf` on the `Clight.Positive` identifiers
  -- (no number computed from a name), equal to the tests by numbers at every evaluation, and the
  -- instances at `answer`, `identity` and `classify` (LeanCodegen/EndToEnd/EntryCheck.lean,
  -- tests/LeanCodegenTest/EndToEnd/EntryCheck.lean)
  `LeanCodegen.EndToEnd.any_beq_map_eq_decide,
  `LeanCodegen.EndToEnd.natDisjointCheck_map_eq_decide,
  `LeanCodegen.EndToEnd.Evaluation.globalsCheckWithoutNumbers_eq,
  `LeanCodegen.EndToEnd.Evaluation.definedGlobalsTestWithoutNumbers_eq,
  `LeanCodegenTest.EndToEnd.EntryCheck.answer_globals,
  `LeanCodegenTest.EndToEnd.EntryCheck.identity_globals,
  `LeanCodegenTest.EndToEnd.EntryCheck.classify_globals,
  `LeanCodegenTest.EndToEnd.EntryCheck.answer_definedGlobals,
  -- the typed initialization builder marks a parameterless declaration's value
  -- persistent exactly at an object type (as Lean 4.35's C emitter does), so the rendering theorems need
  -- no `initializersCheck`; the regression at the erased type (the base builder marked it), the
  -- object-type case, and the base rendering theorems at the base builders as corollaries of the
  -- current ones (LeanCodegen/EmitC/Init.lean, LeanCodegen/EndToEnd/EntryCheck/Render.lean,
  -- tests/LeanCodegenTest/EndToEnd/ErasedInitializer.lean)
  `LeanCodegenTest.EndToEnd.ErasedInitializer.isObj_eq_false_of_isScalar,
  `LeanCodegenTest.EndToEnd.ErasedInitializer.declarationStatements_base,
  `LeanCodegenTest.EndToEnd.ErasedInitializer.mapM_agree,
  `LeanCodegenTest.EndToEnd.ErasedInitializer.mapM_base,
  `LeanCodegenTest.EndToEnd.ErasedInitializer.localStatements_base,
  `LeanCodegenTest.EndToEnd.ErasedInitializer.phaseSection_base,
  `LeanCodegenTest.EndToEnd.ErasedInitializer.build_base,
  `LeanCodegenTest.EndToEnd.ErasedInitializer.clightBuild_base,
  `LeanCodegenTest.EndToEnd.ErasedInitializer.erased_statements,
  `LeanCodegenTest.EndToEnd.ErasedInitializer.base_erased_statements,
  `LeanCodegenTest.EndToEnd.ErasedInitializer.base_erased_excluded,
  `LeanCodegenTest.EndToEnd.ErasedInitializer.object_statements,
  `LeanCodegenTest.EndToEnd.ErasedInitializer.erased_text,
  `LeanCodegenTest.InitializerBase.LeanCodegen.EndToEnd.EntryCheck.Render.of_initializersCheck,
  `LeanCodegenTest.InitializerBase.LeanCodegen.EndToEnd.EntryCheck.Render.declarationStatements_render,
  `LeanCodegenTest.InitializerBase.LeanCodegen.EndToEnd.EntryCheck.Render.mapM_render,
  `LeanCodegenTest.InitializerBase.LeanCodegen.EndToEnd.EntryCheck.Render.localStatements_render,
  `LeanCodegenTest.InitializerBase.LeanCodegen.EndToEnd.EntryCheck.Render.phaseSection_render,
  `LeanCodegenTest.InitializerBase.LeanCodegen.EndToEnd.EntryCheck.Render.initialization_render,
  `LeanCodegenTest.InitializerBase.LeanCodegen.EndToEnd.EntryCheck.Render.sections_render,
  `LeanCodegenTest.InitializerBase.LeanCodegen.EndToEnd.EntryCheck.Render.render_eq_of_valid,
  -- a base-valid evaluation is valid when every declaration passes the base
  -- `initializerTypesCheck` (tests/LeanCodegenTest/EndToEnd/ErasedInitializer.lean)
  `LeanCodegenTest.EndToEnd.ErasedInitializer.valid_base,
  -- the String/WF closure of `lp64Header_eq`: the byte decision of
  -- string equality and its equation with `instDecidableEqString`, the structural UTF-8 decoder and
  -- prefix test with their equations, `sourceIdentifier` by the decoder, the structural bitwise or,
  -- `externalFunction` by the bytes of its name and its equation with the string comparisons
  -- (LeanCodegen/EmitC/Utf8.lean, LeanCodegen/ToClight/Basic.lean, LeanCodegen/ToClight/LP64.lean,
  -- LeanCodegen/ToClight/Ground.lean)
  `LeanCodegen.EmitC.Utf8.bytes_inj,
  `LeanCodegen.EmitC.Utf8.decEq_eq,
  `LeanCodegen.EmitC.Utf8.codes.go_utf8EncodeChar,
  `LeanCodegen.EmitC.Utf8.codes.go_flatMap,
  `LeanCodegen.EmitC.Utf8.bytes_eq_flatMap,
  `LeanCodegen.EmitC.Utf8.codes_bytes,
  `LeanCodegen.EmitC.Utf8.startsWith_eq,
  `LeanCodegen.EmitC.LP64ClightContext.sourceIdentifier_eq_foldl,
  `LeanCodegen.EmitC.ToClight.orBitsFuel_eq,
  `LeanCodegen.EmitC.ToClight.orBits_eq,
  `LeanCodegen.EmitC.ToClight.externalFunction_eq,
  -- the default-instance forms of the definitions that compare strings by bytes, which
  -- the proofs about them rewrite with (LeanCodegen/EmitC/Utf8.lean, LeanCodegen/ToClight/LP64.lean,
  -- LeanCodegen/Runtime/Header/Basic.lean, LeanCodegen/Runtime/Header/Main.lean)
  `LeanCodegen.EmitC.Utf8.beq_eq,
  `LeanCodegen.EmitC.LP64ClightContext.globalInitializer_eq,
  `LeanCodegen.EmitC.RuntimeHeaderClight.externalSpecsWithInitializers_eq,
  `LeanCodegen.EmitC.GeneratedMain.InlineRuntimeHeaderClight.isTransparentName_eq,
  `LeanCodegen.EmitC.GeneratedMain.InlineRuntimeHeaderClight.externalSpecsWithInitializers_eq,
  -- the bitwise operations `land`, `lor`, `xor` and `complement` of the
  -- signed integer types against their `lean.h` bodies, generated by one command per type; those
  -- of `ISize` from `Int64` under `System.Platform.numBits = 64` (Tactic/Header/SignedBitwise.lean)
  `LeanCodegen.Tactic.Header.ISize.toInt64_not,
  `LeanCodegen.Tactic.Header.ISize.computes_word_of_toInt64,
  `LeanCodegen.Tactic.Header.Int8.computes_land,
  `LeanCodegen.Tactic.Header.Int8.computes_lor,
  `LeanCodegen.Tactic.Header.Int8.computes_xor,
  `LeanCodegen.Tactic.Header.Int8.computes_complement,
  `LeanCodegen.Tactic.Header.Int16.computes_land,
  `LeanCodegen.Tactic.Header.Int16.computes_lor,
  `LeanCodegen.Tactic.Header.Int16.computes_xor,
  `LeanCodegen.Tactic.Header.Int16.computes_complement,
  `LeanCodegen.Tactic.Header.Int32.computes_land,
  `LeanCodegen.Tactic.Header.Int32.computes_lor,
  `LeanCodegen.Tactic.Header.Int32.computes_xor,
  `LeanCodegen.Tactic.Header.Int32.computes_complement,
  `LeanCodegen.Tactic.Header.Int64.computes_land,
  `LeanCodegen.Tactic.Header.Int64.computes_lor,
  `LeanCodegen.Tactic.Header.Int64.computes_xor,
  `LeanCodegen.Tactic.Header.Int64.computes_complement,
  `LeanCodegen.Tactic.Header.ISize.computes_land,
  `LeanCodegen.Tactic.Header.ISize.computes_lor,
  `LeanCodegen.Tactic.Header.ISize.computes_xor,
  `LeanCodegen.Tactic.Header.ISize.computes_complement,
  -- `kernel_eval`'s partwise equations, the lemma that joins the parts of an
  -- `Except` result, and the partwise equations of tests/LeanCodegenTest/Tactic/Kernel.lean
  -- (an `Except`, an `Option`, a plain and a nested structure result)
  `LeanCodegen.EndToEnd.eq_ok_of_okValue_eq,
  `LeanCodegen.Tactic.KernelTests.okPair_eq,
  `LeanCodegen.Tactic.KernelTests.somePair_eq,
  `LeanCodegen.Tactic.KernelTests.plainPair_eq,
  `LeanCodegen.Tactic.KernelTests.nested_eq,
  -- the entry checks compare names by the UTF-8 bytes of their components
  -- (LeanCodegen/EmitC/NameBytes.lean, `EntryCheck.typeCheck`, the lexical checks of Fragment.lean)
  `LeanCodegen.EmitC.Utf8.Name.bytesEq_eq,
  `LeanCodegen.EmitC.Utf8.Name.bytesEq_iff,
  `LeanCodegen.EmitC.Utf8.FVarId.bytesBEq_eq,
  `LeanCodegen.EmitC.Utf8.FVarId.contains_bytesBEq,
  `LeanCodegen.EndToEnd.argumentsCheck_eq,
  `LeanCodegen.EndToEnd.valueBound_eq,
  -- `ISize` as the 64-bit word (Tactic/Header/SignedWord.lean): the round trip of
  -- `Int64.toISize` and the 12 header rows of `Generate.wordRows`
  `LeanCodegen.Tactic.Header.ISize.toInt64_toISize,
  `LeanCodegen.Tactic.Header.ISize.computes_add,
  `LeanCodegen.Tactic.Header.ISize.computes_sub,
  `LeanCodegen.Tactic.Header.ISize.computes_mul,
  `LeanCodegen.Tactic.Header.ISize.computes_neg,
  `LeanCodegen.Tactic.Header.Int8.computes_toISize,
  `LeanCodegen.Tactic.Header.Int16.computes_toISize,
  `LeanCodegen.Tactic.Header.Int32.computes_toISize,
  `LeanCodegen.Tactic.Header.Int64.computes_toISize,
  `LeanCodegen.Tactic.Header.ISize.computes_toInt8,
  `LeanCodegen.Tactic.Header.ISize.computes_toInt16,
  `LeanCodegen.Tactic.Header.ISize.computes_toInt32,
  `LeanCodegen.Tactic.Header.ISize.computes_toInt64,
  -- the shifts of `Int8` … `Int64` (Tactic/Header/SignedShift.lean): the shift
  -- amount and the shifts at the promoted width, and the 8 header rows of
  -- `Generate.signedShiftRows`
  `LeanCodegen.Tactic.Header.Shift.srem_add_srem_eq,
  `LeanCodegen.Tactic.Header.Shift.toNat_smod,
  `LeanCodegen.Tactic.Header.Shift.setWidth_sshiftRight_signExtend,
  `LeanCodegen.Tactic.Header.Int8.computes_shiftLeft,
  `LeanCodegen.Tactic.Header.Int8.computes_shiftRight,
  `LeanCodegen.Tactic.Header.Int16.computes_shiftLeft,
  `LeanCodegen.Tactic.Header.Int16.computes_shiftRight,
  `LeanCodegen.Tactic.Header.Int32.computes_shiftLeft,
  `LeanCodegen.Tactic.Header.Int32.computes_shiftRight,
  `LeanCodegen.Tactic.Header.Int64.computes_shiftLeft,
  `LeanCodegen.Tactic.Header.Int64.computes_shiftRight,
  -- `abs`, `div` and `mod` of `Int8` … `ISize` (Tactic/Header/SignedArithmetic.lean):
  -- the division lemmas, the `toInt64` lemmas of `ISize` and the 15 header theorems.
  `LeanCodegen.Tactic.Header.Division.signExtend_setWidth_signExtend,
  `LeanCodegen.Tactic.Header.Division.setWidth_sdiv_signExtend,
  `LeanCodegen.Tactic.Header.Division.setWidth_srem_signExtend,
  `LeanCodegen.Tactic.Header.Division.signExtend_eq_zero_iff,
  `LeanCodegen.Tactic.Header.Division.signExtend_ne_minSigned,
  `LeanCodegen.Tactic.Header.Division.signedDiv?_signExtend,
  `LeanCodegen.Tactic.Header.Division.signedRem?_signExtend,
  `LeanCodegen.Tactic.Header.Division.longMinimum_value,
  `LeanCodegen.Tactic.Header.Division.longMinusOne_value,
  `LeanCodegen.Tactic.Header.Division.minSigned_value,
  `LeanCodegen.Tactic.Header.Division.minusOne_value,
  `LeanCodegen.Tactic.Header.ISize.toInt64_abs,
  `LeanCodegen.Tactic.Header.ISize.toInt64_div,
  `LeanCodegen.Tactic.Header.Int8.computes_abs,
  `LeanCodegen.Tactic.Header.Int8.computes_div,
  `LeanCodegen.Tactic.Header.Int8.computes_mod,
  `LeanCodegen.Tactic.Header.Int16.computes_abs,
  `LeanCodegen.Tactic.Header.Int16.computes_div,
  `LeanCodegen.Tactic.Header.Int16.computes_mod,
  `LeanCodegen.Tactic.Header.Int32.computes_abs,
  `LeanCodegen.Tactic.Header.Int32.computes_div,
  `LeanCodegen.Tactic.Header.Int32.computes_mod,
  `LeanCodegen.Tactic.Header.Int64.computes_abs,
  `LeanCodegen.Tactic.Header.Int64.computes_div,
  `LeanCodegen.Tactic.Header.Int64.computes_mod,
  `LeanCodegen.Tactic.Header.ISize.computes_abs,
  `LeanCodegen.Tactic.Header.ISize.computes_div,
  `LeanCodegen.Tactic.Header.ISize.computes_mod,
  -- the entry check of a body that calls the lowered file's internal
  -- functions (Certify4_addOne, route calls): a fuel-bounded run of the C body and of the bodies it
  -- calls, sound for `CallsReturn` and the entry program's run; its instance at `addOne`, and the
  -- row it refused, `nextTwice`, whose callee `next` is a `switch`
  -- (LeanCodegen/EndToEnd/EntryCheck/Calls.lean, tests/LeanCodegenTest/EndToEnd/EntryCheck/Calls.lean)
  `LeanCodegen.CompCert.V318.Concrete.Scalar.cast_of_noValidPointer,
  `LeanCodegen.CompCert.V318.Concrete.Scalar.boolValue_of_noValidPointer,
  `LeanCodegen.CompCert.V318.Concrete.Scalar.unary_of_noValidPointer,
  `LeanCodegen.CompCert.V318.Concrete.Scalar.binary_of_noValidPointer,
  `LeanCodegen.EndToEnd.EntryCheck.Calls.overlay_of_lookup,
  `LeanCodegen.EndToEnd.EntryCheck.Calls.evalAt_sound,
  `LeanCodegen.EndToEnd.EntryCheck.Calls.evalArgsAt_sound,
  `LeanCodegen.EndToEnd.EntryCheck.Calls.casted_of_castedCheck,
  `LeanCodegen.EndToEnd.EntryCheck.Calls.computes_of_entered,
  `LeanCodegen.EndToEnd.EntryCheck.Calls.runStmt_sound,
  `LeanCodegen.EndToEnd.EntryCheck.Calls.callRun_sound,
  `LeanCodegen.EndToEnd.EntryCheck.Calls.lookup_of_loweredFunction,
  `LeanCodegen.EndToEnd.EntryCheck.Calls.inputCheckAt_sound,
  `LeanCodegen.EndToEnd.EntryCheck.Calls.check,
  `LeanCodegen.EndToEnd.EntryCheck.Calls.check_sound,
  `LeanCodegenTest.EndToEnd.EntryCheck.Calls.addOne_check,
  `LeanCodegenTest.EndToEnd.EntryCheck.Calls.addOne_wrong,
  `LeanCodegenTest.EndToEnd.EntryCheck.Calls.addOne_runs,
  `LeanCodegenTest.EndToEnd.EntryCheck.Calls.nextTwice_input,
  -- the switch rule of `CallsReturn` and `EntryCheck.Calls.runStmt` (a `switch`
  -- whose selected case returns), so the calls-form check holds at nextTwice, classify and tone,
  -- and refuses a `break` or the end of a switch; the base `CallsReturn`, the base check and its
  -- `nextTwice` tests, kept word for word, and the embedding of the base `CallsReturn`
  -- (LeanCodegen/Runtime/Header/Inline/CallSite.lean, LeanCodegen/EndToEnd/EntryCheck/Calls.lean,
  -- tests/LeanCodegenTest/EndToEnd/EntryCheck/Calls.lean)
  `LeanCodegen.Runtime.Header.Inline.CallsReturn.switch,
  `LeanCodegenTest.EndToEnd.EntryCheck.Calls.nextTwice_check,
  `LeanCodegenTest.EndToEnd.EntryCheck.Calls.nextTwice_wrong,
  `LeanCodegenTest.EndToEnd.EntryCheck.Calls.nextTwice_runs,
  `LeanCodegenTest.EndToEnd.EntryCheck.Calls.classify_check,
  `LeanCodegenTest.EndToEnd.EntryCheck.Calls.classify_wrong,
  `LeanCodegenTest.EndToEnd.EntryCheck.Calls.classify_runs,
  `LeanCodegenTest.EndToEnd.EntryCheck.Calls.tone_input,
  `LeanCodegenTest.EndToEnd.EntryCheck.Calls.toneOf_input,
  `LeanCodegenTest.EndToEnd.EntryCheck.Calls.tone_check,
  `LeanCodegenTest.EndToEnd.EntryCheck.Calls.tone_wrong,
  `LeanCodegenTest.EndToEnd.EntryCheck.Calls.tone_runs,
  `LeanCodegenTest.EndToEnd.EntryCheck.Calls.toneOf_check,
  `LeanCodegenTest.EndToEnd.EntryCheck.Calls.breakSwitch_break,
  `LeanCodegenTest.EndToEnd.EntryCheck.Calls.breakSwitch_end,
  `LeanCodegenTest.EndToEnd.EntryCheck.Calls.breakSwitch_return,
  `LeanCodegenTest.EndToEnd.EntryCheck.Calls.callsReturn_of_base,
  `LeanCodegenTest.CallsBase.LeanCodegen.Runtime.Header.Inline.CallsReturn,
  `LeanCodegenTest.CallsBase.LeanCodegen.EndToEnd.EntryCheck.Calls.check,
  `LeanCodegenTest.CallsBase.LeanCodegenTest.EndToEnd.EntryCheck.Calls.nextTwice_stops,
  `LeanCodegenTest.CallsBase.LeanCodegenTest.EndToEnd.EntryCheck.Calls.nextTwice_refused,
  -- more fuel gives the same run of `EntryCheck.Calls.runStmt` and
  -- `callRun`; under `CallsClosed` a value a call `Computes` is the value of every result it
  -- `ReturnsAt`; `EntryCheck.Certificate.toCalls`, and `EntryCheck.check` with a run of `callRun`
  -- gives `Calls.check`; at a call-free body every value of `callRun` is that of the result, so
  -- any value gives `Calls.check`; their instances at `breakSwitch` and `classify`
  -- (LeanCodegen/EndToEnd/EntryCheck/Calls.lean, tests/LeanCodegenTest/EndToEnd/EntryCheck/CallsFragment.lean)
  `LeanCodegen.EndToEnd.EntryCheck.Calls.runStmt_mono,
  `LeanCodegen.EndToEnd.EntryCheck.Calls.callRun_mono,
  `LeanCodegen.EndToEnd.EntryCheck.Calls.eq_of_computes_of_returnsAt,
  `LeanCodegen.EndToEnd.EntryCheck.Calls.toCalls_input?,
  `LeanCodegenTest.FragmentBase.LeanCodegen.EndToEnd.EntryCheck.Calls.inputCheckAt_of_entryInputCheckAt,
  `LeanCodegen.EndToEnd.EntryCheck.Calls.check_of_entryCheck,
  `LeanCodegenTest.FragmentBase.LeanCodegen.EndToEnd.EntryCheck.Calls.eq_of_callRun_of_entryInputCheckAt,
  `LeanCodegen.EndToEnd.EntryCheck.Calls.eq_of_callRun_of_entryCheck,
  `LeanCodegen.EndToEnd.EntryCheck.Calls.check_of_entryCheck_of_callFree,
  `LeanCodegenTest.EndToEnd.EntryCheck.Calls.breakSwitch_return_two,
  `LeanCodegenTest.EndToEnd.EntryCheck.Calls.breakSwitch_return_more,
  `LeanCodegenTest.EndToEnd.EntryCheck.Calls.classifyEntryCertificate_toCalls,
  `LeanCodegenTest.EndToEnd.EntryCheck.Calls.classifyEntry_input,
  `LeanCodegenTest.EndToEnd.EntryCheck.Calls.classify_entryCheck,
  `LeanCodegenTest.EndToEnd.EntryCheck.Calls.classifyEntry_callRun,
  `LeanCodegenTest.EndToEnd.EntryCheck.Calls.classify_check_of_entryCheck,
  `LeanCodegenTest.EndToEnd.EntryCheck.Calls.classifyEntry_callFree,
  `LeanCodegenTest.EndToEnd.EntryCheck.Calls.classifyEntry_callRun_eq,
  `LeanCodegenTest.EndToEnd.EntryCheck.Calls.classify_check_of_callFree,
  -- progress of `EntryCheck.Calls.runStmt` at a call-free body: a Clight run that
  -- returns, from a statement that `flowCheck` accepts, is a run of `runStmt`, so `callRun` gives
  -- a value; at the fuel `statementSize` of the body (`runStmt_of_runSize_le`) the `callRun`
  -- premise of `check_of_entryCheck` is `callRun_of_fragment` from `progressCheck` (`check_of_check`),
  -- and `check_sound_of_entryCheck` is the fragment soundness through the calls form
  -- (LeanCodegen/EndToEnd/EntryCheck/Calls.lean, tests/LeanCodegenTest/EndToEnd/EntryCheck/CallsFragment.lean)
  `LeanCodegen.CompCert.V318.Concrete.Scalar.cast_eq_noValidPointer,
  `LeanCodegen.CompCert.V318.Concrete.Scalar.boolValue_eq_noValidPointer,
  `LeanCodegen.CompCert.V318.Concrete.Scalar.unary_eq_noValidPointer,
  `LeanCodegen.CompCert.V318.Concrete.Scalar.binary_eq_noValidPointer,
  `LeanCodegen.CompCert.V318.Concrete.Scalar.nonPointer_of_cast,
  `LeanCodegen.CompCert.V318.Concrete.Scalar.nonPointer_of_binary,
  `LeanCodegen.CompCert.V318.Concrete.Scalar.nonPointer_pointer,
  `LeanCodegen.CompCert.V318.Concrete.Scalar.nonPointer_undefined,
  `LeanCodegen.CompCert.V318.Concrete.Scalar.nonPointer_int,
  `LeanCodegen.CompCert.V318.Concrete.Scalar.nonPointer_long,
  `LeanCodegen.CompCert.V318.Concrete.Scalar.nonPointer_float,
  `LeanCodegen.CompCert.V318.Concrete.Scalar.nonPointer_single,
  `LeanCodegen.EndToEnd.EntryCheck.Calls.runStmt_of_runSize_le,
  `LeanCodegen.EndToEnd.EntryCheck.Calls.evalAt_of_evalExpr,
  `LeanCodegen.EndToEnd.EntryCheck.Calls.runStmt_of_steps,
  `LeanCodegen.EndToEnd.EntryCheck.Calls.parameterValue?_isSome,
  `LeanCodegen.EndToEnd.EntryCheck.Calls.callRun_of_returnsAt,
  `LeanCodegenTest.FragmentBase.LeanCodegen.EndToEnd.EntryCheck.Calls.callRun_of_entryInputCheckAt,
  `LeanCodegen.EndToEnd.EntryCheck.Calls.callRun_of_fragment,
  `LeanCodegen.EndToEnd.EntryCheck.Calls.check_of_check,
  `LeanCodegen.EndToEnd.EntryCheck.Calls.check_sound_of_entryCheck,
  `LeanCodegenTest.EndToEnd.EntryCheck.Calls.classifyEntry_progressCheck,
  `LeanCodegenTest.EndToEnd.EntryCheck.Calls.classifyEntry_callRun_body,
  `LeanCodegenTest.EndToEnd.EntryCheck.Calls.classifyEntryCertificate_progressCheck,
  `LeanCodegenTest.EndToEnd.EntryCheck.Calls.classify_check_of_check,
  `LeanCodegenTest.EndToEnd.EntryCheck.Calls.classify_runs_of_entryCheck,
  `LeanCodegenTest.EndToEnd.EntryCheck.Calls.breakSwitch_flowCheck,
  -- one value at a body with calls: `closedCheck` computes the internal functions
  -- that a call reaches (`callClosure`) and checks them closed under calls with no external
  -- function, so a value of `callRun` is the returned one (`eq_of_callRun_of_closedCheck`);
  -- instances at `addOne` (a call of `lean_uint32_add`), `nextTwice`, `toneOf` and `classify`
  -- (LeanCodegen/EndToEnd/EntryCheck/Calls.lean, tests/LeanCodegenTest/EndToEnd/EntryCheck/Calls.lean)
  `LeanCodegen.EndToEnd.EntryCheck.Calls.externalCallsClosed_of_closedCheck,
  `LeanCodegen.EndToEnd.EntryCheck.Calls.not_calledExternals_of_closedCheck,
  `LeanCodegen.EndToEnd.EntryCheck.Calls.eq_of_computes_of_closedCheck,
  `LeanCodegen.EndToEnd.EntryCheck.Calls.eq_of_callRun_of_closedCheck,
  `LeanCodegen.EndToEnd.EntryCheck.Calls.check_of_entryCheck_of_closedCheck,
  `LeanCodegenTest.EndToEnd.EntryCheck.Calls.addOne_input,
  `LeanCodegenTest.EndToEnd.EntryCheck.Calls.addOne_callFree,
  `LeanCodegenTest.EndToEnd.EntryCheck.Calls.addOne_callClosure,
  `LeanCodegenTest.EndToEnd.EntryCheck.Calls.addOne_closedCheck,
  `LeanCodegenTest.EndToEnd.EntryCheck.Calls.nextTwice_closedCheck,
  `LeanCodegenTest.EndToEnd.EntryCheck.Calls.toneOf_closedCheck,
  `LeanCodegenTest.EndToEnd.EntryCheck.Calls.classifyEntry_closedCheck,
  `LeanCodegenTest.EndToEnd.EntryCheck.Calls.classify_check_of_closedCheck,
  -- progress at bodies with calls, the call segments: a run from a call that
  -- returns to `stop` splits at the call into the callee's run and a shorter run of the caller
  -- (`Steps.unrebase`), the function called at a call target is its internal callee, the frame of
  -- an `entered` function, progress at a call-free callee from a run that returns, and the value
  -- and memory of a returning call of the closure, the values of the call step and the callee
  -- `entered` on them, and the values of `runStmt` no pointer
  -- (LeanCodegen/EndToEnd/EntryCheck/CallSteps.lean)
  `LeanCodegen.EndToEnd.EntryCheck.Calls.steps_call_split,
  `LeanCodegen.EndToEnd.EntryCheck.Calls.steps_internal_split,
  `LeanCodegen.EndToEnd.EntryCheck.Calls.calledFunction_eq_of_callTarget,
  `LeanCodegen.EndToEnd.EntryCheck.Calls.steps_callTarget_split,
  `LeanCodegen.EndToEnd.EntryCheck.Calls.entryFrame_of_entered,
  `LeanCodegen.EndToEnd.EntryCheck.Calls.callRun_of_steps,
  `LeanCodegen.EndToEnd.EntryCheck.Calls.eq_of_steps_of_closedCheck,
  `LeanCodegen.EndToEnd.EntryCheck.Calls.evalArgsAt_of_evalExprList,
  `LeanCodegen.EndToEnd.EntryCheck.Calls.castedCheck_of_evalArgsAt,
  `LeanCodegen.EndToEnd.EntryCheck.Calls.entered_of_evalArgsAt,
  `LeanCodegen.EndToEnd.EntryCheck.Calls.nonPointer_of_evalAt,
  `LeanCodegen.EndToEnd.EntryCheck.Calls.nonPointer_of_evalArgsAt,
  `LeanCodegen.EndToEnd.EntryCheck.Calls.nonPointer_of_runStmt,
  -- the external declarations of the inline generated-main header as the list literal that
  -- `entries_except%` generates from the runtime table: its equation with the filter by `isTransparentName`
  -- and its membership lemma (LeanCodegen/Runtime/Header/Main.lean)
  `LeanCodegen.EmitC.GeneratedMain.InlineRuntimeHeaderClight.externalSpecs_eq_filter,
  `LeanCodegen.EmitC.GeneratedMain.InlineRuntimeHeaderClight.mem_externalSpecs,
  -- the fixed-arity
  -- closure applications as the list literal that `entries%` generates from the map over the
  -- arities, its equation with the map (LeanCodegen/Runtime/Header/Basic.lean)
  `LeanCodegen.EmitC.RuntimeHeaderClight.closureApplySmallSpecs_eq_map,
  -- the shifts of `USize` and `ISize`
  -- (Tactic/Header/SizeShift.lean): `sizeof(long)`, the `UInt64` and `Int64` of the shifts on
  -- 64-bit targets, the bodies of `Runtime.Header.Inline.SizeShift` and the 4 header rows
  `LeanCodegen.Tactic.Header.SizeShift.sizeOf_long,
  `LeanCodegen.Tactic.Header.USize.toUInt64_shiftLeft_of_numBits,
  `LeanCodegen.Tactic.Header.USize.toUInt64_shiftRight_of_numBits,
  `LeanCodegen.Tactic.Header.ISize.toInt64_shiftLeft,
  `LeanCodegen.Tactic.Header.ISize.toInt64_shiftRight,
  `LeanCodegen.Tactic.Header.UIntType.computes_sizeShiftLeft,
  `LeanCodegen.Tactic.Header.UIntType.computes_sizeShiftRight,
  `LeanCodegen.Tactic.Header.ISize.computes_sizeShiftLeft,
  `LeanCodegen.Tactic.Header.ISize.computes_sizeShiftRight,
  `LeanCodegen.Tactic.Header.ISize.computes_shiftLeft,
  `LeanCodegen.Tactic.Header.ISize.computes_shiftRight,
  `LeanCodegen.Tactic.Header.USize.computes_shiftLeft,
  `LeanCodegen.Tactic.Header.USize.computes_shiftRight,
  -- the frozen `nextTwice` tests at the current header tables
  -- (tests/LeanCodegenTest/EndToEnd/EntryCheck/Calls.lean): the header and `Nat` comparison
  -- bodies at the unit of `nextTwice` are empty over every table; `decide` at Clight functions
  -- does not read the instance
  `LeanCodegenTest.EndToEnd.EntryCheck.Calls.nextTwice_declared_defined,
  `LeanCodegenTest.EndToEnd.EntryCheck.Calls.filter_declared_eq_nil,
  `LeanCodegenTest.EndToEnd.EntryCheck.Calls.nextTwice_headerBodies,
  `LeanCodegenTest.EndToEnd.EntryCheck.Calls.nextTwice_headerBodies_any,
  `LeanCodegenTest.EndToEnd.EntryCheck.Calls.nextTwice_natCompareBodies,
  `LeanCodegenTest.EndToEnd.EntryCheck.Calls.decide_function_eq,
  -- progress at bodies with internal calls: one step of a Clight run from a
  -- statement that `flowCheckCalls` accepts (`runStmt_of_step`), a run that returns from a body
  -- whose closure passes `bodiesCheck` is a run of `runStmt` (`runStmt_of_steps_calls`, by
  -- strong induction on the length of the run), so `callRun` gives a value at some fuel and the
  -- check and its soundness follow from `progressCheckCalls`; instances at `addOne`, `nextTwice`
  -- (two internal calls of `next`, from its level-3 `returnsAtCalls`) and `classify`
  -- (LeanCodegen/EndToEnd/EntryCheck/Calls.lean, LeanCodegen/EndToEnd/EntryCheck/CallSteps.lean,
  -- tests/LeanCodegenTest/EndToEnd/EntryCheck/Calls.lean, CallsFragment.lean)
  `LeanCodegen.EndToEnd.EntryCheck.Calls.flowCheckCalls_nil,
  `LeanCodegen.EndToEnd.EntryCheck.Calls.runStmt_of_step,
  `LeanCodegen.EndToEnd.EntryCheck.Calls.calleeChecks_of_bodiesCheck,
  `LeanCodegen.EndToEnd.EntryCheck.Calls.runStmt_of_steps_calls,
  `LeanCodegen.EndToEnd.EntryCheck.Calls.callRun_of_steps_calls,
  `LeanCodegen.EndToEnd.EntryCheck.Calls.callRun_of_returnsAt_calls,
  `LeanCodegenTest.FragmentBase.LeanCodegen.EndToEnd.EntryCheck.Calls.returns_of_inputCheckAt,
  `LeanCodegen.EndToEnd.EntryCheck.Calls.check_of_entryCheck_of_progressCheckCalls,
  `LeanCodegen.EndToEnd.EntryCheck.Calls.check_sound_of_progressCheckCalls,
  `LeanCodegenTest.EndToEnd.EntryCheck.Calls.addOne_progressCheckCalls,
  `LeanCodegenTest.EndToEnd.EntryCheck.Calls.nextTwice_progressCheckCalls,
  `LeanCodegenTest.EndToEnd.EntryCheck.Calls.nextTwice_programInput,
  `LeanCodegenTest.EndToEnd.EntryCheck.Calls.nextTwice_function,
  `LeanCodegenTest.EndToEnd.EntryCheck.Calls.nextTwice_callRun,
  `LeanCodegenTest.EndToEnd.EntryCheck.Calls.classifyEntry_progressCheckCalls,
  `LeanCodegenTest.EndToEnd.EntryCheck.Calls.classify_check_of_progressCheckCalls,
  `LeanCodegenTest.EndToEnd.EntryCheck.Calls.classify_runs_of_progressCheckCalls,
  -- the external declarations of the data and setter runtime headers as the list literals that
  -- `entries_except%` generates (their equations with the filters by `isInternalName` and `isSetterName`), the one
  -- duplicate removal of the imported initialization functions by bytes (its default-equality form)
  `LeanCodegen.EmitC.RuntimeHeaderClight.importedInitializationSpecs_eq,
  `LeanCodegen.EmitC.GeneratedMain.DataRuntimeHeaderClight.externalSpecs_eq_filter,
  `LeanCodegen.EmitC.GeneratedMain.DataSetterRuntimeHeaderClight.externalSpecs_eq_filter,
  -- the module route of a body with internal calls (outside the closure of
  -- `check_sound`): `Returns` and the entry run from the `ReadyCallee`s of the module's members at
  -- every runtime interface, the closure and entry checks and the readback equation; instance at
  -- `nextTwice` (two calls of `next`), whose bodies `body_ready` certifies under
  -- `BodyProfile.everyRuntime` (LeanCodegen/EndToEnd/EntryCheck/ModuleReturns.lean;
  -- tests/LeanCodegenTest/EndToEnd/EntryCheck/ModuleReturns.lean)
  `LeanCodegen.EndToEnd.EntryCheck.Calls.returns_of_moduleReadback,
  `LeanCodegen.EndToEnd.EntryCheck.Calls.runs_of_moduleReadback,
  `LeanCodegenTest.EndToEnd.EntryCheck.ModuleReturns.nextTwice_moduleBodyReady,
  `LeanCodegenTest.EndToEnd.EntryCheck.ModuleReturns.next_moduleBodyReady,
  `LeanCodegenTest.EndToEnd.EntryCheck.ModuleReturns.nextTwice_moduleCallees,
  `LeanCodegenTest.EndToEnd.EntryCheck.ModuleReturns.nextTwice_moduleReadback,
  `LeanCodegenTest.EndToEnd.EntryCheck.ModuleReturns.nextTwice_moduleReturns,
  `LeanCodegenTest.EndToEnd.EntryCheck.ModuleReturns.nextTwice_moduleRuns,
  -- the entry check's C name distinctness on byte lists (`decide_nodup_map`)
  `LeanCodegen.EndToEnd.NameIndex.decide_nodup_map,
  -- `log2` as a header row at each width (Tactic/Header/Generate.lean, the
  -- shape `loop`): the theorem over the width (Tactic/Header/Log2.lean) and the five generated
  -- header rows `computes_log2` of `lean_uint8_log2`, …, `lean_usize_log2`
  `LeanCodegen.Tactic.Header.UIntType.computes_log2,
  `LeanCodegen.Tactic.Header.UInt8.computes_log2,
  `LeanCodegen.Tactic.Header.UInt16.computes_log2,
  `LeanCodegen.Tactic.Header.UInt32.computes_log2,
  `LeanCodegen.Tactic.Header.UInt64.computes_log2,
  `LeanCodegen.Tactic.Header.USize.computes_log2,
  -- the seven ofNat/ofBitVec selections of the lowering by UTF-8 bytes against
  -- pre-encoded keys (`utf8_bytes_of%`, `utf8_bytes%`) with the links of the key lists and the base bodies as
  -- equations (LeanCodegen/ToClight/Function.lean)
  `LeanCodegen.EmitC.ToClight.ofBitVecSymbolBytes_eq,
  `LeanCodegen.EmitC.ToClight.ofNatSymbolBytes_eq,
  `LeanCodegen.EmitC.ToClight.intOfNatSymbolBytes_eq,
  `LeanCodegen.EmitC.ToClight.ofIntSymbolBytes_eq,
  `LeanCodegen.EmitC.ToClight.decNameBytes_eq,
  `LeanCodegen.EmitC.ToClight.natToIntSymbolBytes_eq,
  `LeanCodegen.EmitC.ToClight.scalarToInt64NameBytes_eq,
  `LeanCodegen.EmitC.ToClight.ofBitVecBodies_eq,
  `LeanCodegen.EmitC.ToClight.decBody_eq,
  `LeanCodegen.EmitC.ToClight.ofNatBodies_eq,
  `LeanCodegen.EmitC.ToClight.intOfNatBodies_eq,
  `LeanCodegen.EmitC.ToClight.natToIntBody_eq,
  `LeanCodegen.EmitC.ToClight.ofIntBodies_eq,
  `LeanCodegen.EmitC.ToClight.scalarToInt64Bodies_eq,
  -- the impure-type helper selections of the emitter by the UTF-8 bytes of the type's
  -- name (`Correspondence.SupportedType.ofExpr?`, LeanCodegen/EmitC/Direct/SupportedType.lean) with their base
  -- pattern matches as equations (LeanCodegen/EmitC/Direct/Basic.lean, LeanCodegen/EmitC/Init.lean)
  `LeanCodegen.EmitC.Correspondence.SupportedType.expr_eq,
  `LeanCodegen.EmitC.Correspondence.SupportedType.nameBytes_eq,
  `LeanCodegen.EmitC.Correspondence.SupportedType.bytes_name_of_ofNameBytes?,
  `LeanCodegen.EmitC.Correspondence.SupportedType.ofExpr?_eq_some_iff,
  `LeanCodegen.EmitC.Direct.boxOperationName_eq,
  `LeanCodegen.EmitC.Direct.scalarProjectionName?_eq,
  `LeanCodegen.EmitC.Direct.closedTermReadName_eq,
  `LeanCodegen.EmitC.Initialization.unboxOpName_eq,
  -- the Boolean check of the callees of a module at every runtime
  -- interface: the body validator reads only the presence of its profile's facts
  -- (Tactic/Body/Uniform.lean), `calleesCheck` and its soundness (EndToEnd/EntryCheck/Callees.lean),
  -- the module returns from `calleesCheck` (EndToEnd/EntryCheck/ModuleReturns.lean) and the
  -- `nextTwice` instance (tests/LeanCodegenTest/EndToEnd/EntryCheck/ModuleReturns.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.BodyModule.checkAt_congr,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.BodyModule.validate_congr,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.BodyProfile.agree_everyRuntime,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.BodyModule.validate_everyRuntime,
  `LeanCodegen.EndToEnd.Closing.Input.mem_membersAt,
  `LeanCodegen.EndToEnd.Closing.Input.self_mem_membersAt,
  `LeanCodegen.EndToEnd.Closing.moduleFunctions_of_mem,
  `LeanCodegen.EndToEnd.EntryCheck.Calls.readyCallee_of_readyCheck,
  `LeanCodegen.EndToEnd.EntryCheck.Calls.nodup_of_calleesCheck,
  `LeanCodegen.EndToEnd.EntryCheck.Calls.callees_of_calleesCheck,
  `LeanCodegen.EndToEnd.EntryCheck.Calls.returns_of_calleesCheck,
  `LeanCodegen.EndToEnd.EntryCheck.Calls.runs_of_calleesCheck,
  `LeanCodegenTest.EndToEnd.EntryCheck.ModuleReturns.nextTwice_membersAt,
  `LeanCodegenTest.EndToEnd.EntryCheck.ModuleReturns.nextTwice_calleesCheck,
  `LeanCodegenTest.EndToEnd.EntryCheck.ModuleReturns.nextTwice_calleesReturns,
  `LeanCodegenTest.EndToEnd.EntryCheck.ModuleReturns.nextTwice_calleesRuns,
  -- the closure step: the module route of `EntryCheck.check` (the certificate's
  -- route `Route`, a fragment or a `ModuleCertificate`; `moduleCheck` with `calleesCheck`, which
  -- discharges `ReadyCallee` at every runtime interface), the return and entry run from either route
  -- and the readback check (LeanCodegen/EndToEnd/EntryCheck.lean, EntryCheck/Calls.lean), the
  -- instance `EntryCheck.check` at `nextTwice` by `decide +kernel` with `check_sound` and its refusals
  -- (tests/LeanCodegenTest/EndToEnd/EntryCheck/Module.lean), and the base forms of `Calls` over
  -- `EntryCheck.inputCheckAt` at a fragment, frozen (tests/LeanCodegenTest/EndToEnd/EntryCheck/CallsFragment.lean)
  `LeanCodegen.EndToEnd.EntryCheck.runs_of_returns,
  `LeanCodegen.EndToEnd.EntryCheck.of_inputCheckAt,
  `LeanCodegen.EndToEnd.EntryCheck.Calls.of_readbackCheck,
  `LeanCodegen.EndToEnd.EntryCheck.returns_of_moduleCheck,
  `LeanCodegen.EndToEnd.EntryCheck.of_routeCheckAt,
  `LeanCodegen.EndToEnd.EntryCheck.of_check,
  `LeanCodegen.EndToEnd.EntryCheck.Calls.eq_of_callRun_of_returns,
  `LeanCodegen.EndToEnd.EntryCheck.Calls.callRun_of_returns,
  `LeanCodegenTest.EndToEnd.EntryCheck.Module.nextTwice_check,
  `LeanCodegenTest.EndToEnd.EntryCheck.Module.nextTwice_runs,
  `LeanCodegenTest.EndToEnd.EntryCheck.Module.nextTwice_check_wrongResult,
  `LeanCodegenTest.EndToEnd.EntryCheck.Module.nextTwice_check_fragment,
  `LeanCodegenTest.FragmentBase.LeanCodegen.EndToEnd.EntryCheck.Calls.eq_of_callRun_of_closedCheck,
  -- the unboxing and scalar-update selections of the emitter by the UTF-8 bytes of the type's name
  -- (`Correspondence.SupportedType.ofExpr?`) with their base pattern matches as equations
  -- (LeanCodegen/EmitC/Direct/Basic.lean); the callable-occurrence search that builds
  -- the occurrence of the whole item list (LeanCodegen/EmitC/Ready/Callable.lean)
  `LeanCodegen.EmitC.Direct.unboxOperationName_eq,
  `LeanCodegen.EmitC.Direct.boxOperationParameterTypes_eq,
  `LeanCodegen.EmitC.Direct.unboxOperationResultType_eq,
  `LeanCodegen.EmitC.Direct.scalarUpdateName?_eq,
  `LeanCodegen.EmitC.Direct.scalarUpdateParameterTypes_eq,
  -- the boolean and decidable equalities of names by the UTF-8 bytes of their components, equal to the
  -- default ones, and the lawfulness of the boolean one (LeanCodegen/EmitC/NameBytes.lean); the emitter's name
  -- comparisons under them (Direct.requireFunction, Direct.isTailCall, Resolve.cName, Resolve.FunctionTable.lookup,
  -- Initialization.optionalMainText, Clight.build)
  `LeanCodegen.EmitC.Utf8.Name.bytesBEq_eq,
  `LeanCodegen.EmitC.Utf8.Name.bytesLawfulBEq,
  `LeanCodegen.EmitC.Utf8.Name.bytesDecEq_eq,
  -- the scalar and object type tests of the initialization emitter by the UTF-8 bytes of the type's name
  -- (`Correspondence.SupportedType.ofExpr?`) with Lean's `Lean.Expr.isScalar` and `Lean.Expr.isObj` as equations
  -- (LeanCodegen/EmitC/Init.lean), the boxed-name test by the UTF-8 bytes of the last component with Lean's
  -- `Lean.Compiler.LCNF.isBoxedName` as an equation (LeanCodegen/EmitC/Resolve.lean)
  `LeanCodegen.EmitC.Initialization.isScalarType_eq,
  `LeanCodegen.EmitC.Initialization.isObjType_eq,
  `LeanCodegen.EmitC.Resolve.boxedSuffixBytes_eq,
  `LeanCodegen.EmitC.Resolve.endsInBoxed_eq,
  -- Lean's `toString` on names and imports with the comparisons that decide the escape flag
  -- (`Lean.Name.isInaccessibleUserName`, `Lean.Name.hasMacroScopes`, the test for `_`) by UTF-8 bytes, with Lean's
  -- functions and instances as equations (LeanCodegen/EmitC/NameBytes.lean)
  `LeanCodegen.EmitC.Utf8.Name.bytesIsInaccessibleUserName_eq,
  `LeanCodegen.EmitC.Utf8.Name.bytesHasMacroScopes_eq,
  `LeanCodegen.EmitC.Utf8.Name.bytesText_eq,
  `LeanCodegen.EmitC.Utf8.Name.bytesToString_eq,
  `LeanCodegen.EmitC.Utf8.Name.toString_bytesToString,
  `LeanCodegen.EmitC.Utf8.Import.bytesToString_eq,
  `LeanCodegen.EmitC.Utf8.Import.toString_bytesToString,
  -- level 3 at every runtime interface from `Computes` at the runtime interface with no
  -- external call, the proof of the call route and of `certified_decide` on it
  -- (LeanCodegen/Tactic/Header/ClaimCalls.lean)
  `LeanCodegen.Tactic.Header.totalCorrect_of_computes_silent,
  -- the lean.h links of the module route: the call table of a module names the
  -- header-row externs of `UIntHeaderClight.definitions` besides its members, at the function map
  -- `Closing.moduleLinkedFunctions members (Calls.moduleLinks links)`; the lookup of a member at it
  -- and every link an `ExternLink` (EndToEnd/EntryCheck/Callees.lean), the module route with the
  -- certificate's `links` (EndToEnd/EntryCheck.lean); the instance `EntryCheck.check` at `addOne`
  -- (one call of `UInt32.add` of lean.h) by `decide +kernel` with `check_sound` and its refusals
  -- (tests/LeanCodegenTest/EndToEnd/EntryCheck/Module.lean)
  `LeanCodegen.EndToEnd.Closing.moduleLinkedFunctions_of_mem,
  `LeanCodegen.EndToEnd.EntryCheck.Calls.moduleLinks_linked,
  `LeanCodegenTest.EndToEnd.EntryCheck.Module.addOne_moduleCheck,
  `LeanCodegenTest.EndToEnd.EntryCheck.Module.addOne_moduleRuns,
  `LeanCodegenTest.EndToEnd.EntryCheck.Module.addOne_moduleCheck_wrongResult,
  `LeanCodegenTest.EndToEnd.EntryCheck.Module.addOne_moduleCheck_noLink,
  -- the links' map with the byte comparison is the map at the default comparison, the form of
  -- the links' refinements (`Header.callsRefine_externLinks`; LeanCodegen/EndToEnd/Closing/Module.lean)
  `LeanCodegen.EndToEnd.Closing.moduleLinkedFunctions_eq_or,
  -- the local write of the runtime state with the names of free variables compared by the UTF-8 bytes
  -- of their components (LeanCodegen/Runtime/Object.lean): the read-after-write equation under the default name
  -- equality
  `LeanCodegen.Runtime.State.read_write,
  -- the free variable lookups, the extern entry lookup, the runtime initializer choice and the exit-code
  -- test of the C emitter with the names compared by the UTF-8 bytes of the components (LeanCodegen/EmitC/Resolve.lean,
  -- Init.lean, Main.lean): the byte versions of the core definitions (LeanCodegen/EmitC/NameBytes.lean, Resolve.lean)
  `LeanCodegen.EmitC.Utf8.Expr.bytesIsConstOf_eq,
  `LeanCodegen.EmitC.Utf8.Name.bytesIsPrefixOf_eq,
  `LeanCodegen.EmitC.Resolve.externEntryFor?_eq,
  -- the void and erased tests of the C emitter and the extern check of the body validator with the
  -- name of the head constant compared by the UTF-8 bytes of the components (LeanCodegen/EmitC/NameBytes.lean,
  -- Direct/Body.lean, Direct.lean, Direct/Basic.lean, LeanCodegen/Simulation/Concrete/Body/Validate.lean): the byte
  -- versions of the core tests
  `LeanCodegen.EmitC.Utf8.Expr.bytesIsAppOf_eq,
  `LeanCodegen.EmitC.Utf8.Expr.bytesIsVoid_eq,
  `LeanCodegen.EmitC.Utf8.Expr.bytesIsErased_eq,
  -- the externals of the dispatcher with the big-number functions of lean.h, the release of a
  -- tagged scalar by lean_dec at the dispatcher (LeanCodegen/EndToEnd/Runtime/DispatcherExternals.lean) and the
  -- definitions of the inline-closure header in the program of an input (Tactic/Codegen/DispatcherNodes.lean)
  `LeanCodegen.EndToEnd.bignumName_eq_false_of_externalCall,
  `LeanCodegen.EndToEnd.bignumExternal_of_eq_true,
  `LeanCodegen.EndToEnd.not_externalCall_dispatcher_of_bignum,
  `LeanCodegen.EndToEnd.externalsFunctional_dispatcher_bignum,
  `LeanCodegen.EndToEnd.externalsFunctional_dispatcher_payloadReleaseBignum,
  `LeanCodegen.EndToEnd.payloadRelease_of_mem_dispatcherExternals,
  `LeanCodegen.EndToEnd.functional_of_mem_dispatcherAllowed,
  `LeanCodegen.EndToEnd.dispatcher_taggedDec,
  `LeanCodegen.EndToEnd.Closing.Input.inlineHeader_mem,
  -- assignments to the pointer-typed locals of a call-site body (Runtime/Header/Inline/CallSite.lean)
  `LeanCodegen.Runtime.Header.Inline.setDeclaredVariable,
  `LeanCodegen.Runtime.Header.Inline.FrameMemory.assignBy,
  `LeanCodegen.Runtime.Header.Inline.CallsReturn.assignDeclared,
  -- the Int arithmetic of lean.h (lean_int_neg/add/sub/mul at small arguments, with lean_scalar_to_int64
  -- and lean_int64_to_int) as header rows (LeanCodegen/Tactic/Header/IntArith.lean) and its definitions in the
  -- lowering (LeanCodegen/ToClight/Function.lean)
  `LeanCodegen.Tactic.Header.IntArith.toBitVec_ofNat_emod,
  `LeanCodegen.Tactic.Header.IntArith.neg_ofNat_emod,
  `LeanCodegen.Tactic.Header.IntArith.word_ofNat_emod,
  `LeanCodegen.Tactic.Header.IntArith.toInt_ofNat_emod,
  `LeanCodegen.Tactic.Header.IntArith.minimum_signedLessEqual,
  `LeanCodegen.Tactic.Header.IntArith.signedLessEqual_maximum,
  `LeanCodegen.Tactic.Header.IntArith.toNat_boxArgument,
  `LeanCodegen.Tactic.Header.IntArith.computes_scalarToInt64,
  `LeanCodegen.Tactic.Header.IntArith.computes_int64ToInt_small,
  `LeanCodegen.Tactic.Header.IntArith.computes_intNeg_small,
  `LeanCodegen.Tactic.Header.IntArith.computes_intBinary_small,
  `LeanCodegen.EmitC.ToClight.exists_of_mem_intArithDefinitions,
  -- lean_scalar_to_int at every return type (one theorem;
  -- LeanCodegen/Tactic/Header/NatCompare.lean)
  `LeanCodegen.Tactic.Header.NatCompare.computes_scalarToIntAt,
  -- lean_int8_to_int to lean_int32_to_int, and lean_int8_of_nat to lean_isize_of_nat
  -- on a small Nat (the modelled result; the dispatcher nodes are lean_int8_of_nat to
  -- lean_int64_of_nat only, intOfNatKinds) (LeanCodegen/Tactic/Header/IntArith.lean)
  `LeanCodegen.Tactic.Header.IntArith.toInt_small,
  `LeanCodegen.Tactic.Header.IntArith.cast_long,
  `LeanCodegen.Tactic.Header.IntArith.computes_intToInt,
  `LeanCodegen.Tactic.Header.IntArith.computes_intOfNat_small,
  -- the frame of a function entry (LeanCodegen/Runtime/Header/Inline/CallSite.lean),
  -- the call-site judgment over a predicate of the states it runs from
  -- (LeanCodegen/Runtime/Header/Inline/CallSiteFrom.lean), the call of lean_alloc_closure from
  -- those states (CallSiteClosure.lean), level 3 at the runtime with lean_apply_1 over the
  -- dispatcher (LeanCodegen/Tactic/Header/ClaimApplication.lean), and their instances
  -- (tests/LeanCodegenTest/Header/ApplicationTotal.lean)
  `LeanCodegen.Runtime.Header.Inline.FrameMemory.ofFunctionEntry,
  `LeanCodegen.Runtime.Header.Inline.Computes.callReturnsFrom,
  `LeanCodegen.Runtime.Header.Inline.CallsReturnFrom.steps,
  `LeanCodegen.Runtime.Header.Inline.CallsReturnFrom.ofFalse,
  `LeanCodegen.Runtime.Header.Inline.CallsReturn.callsReturnFrom,
  `LeanCodegen.Runtime.Header.Inline.computes_of_callsReturnFrom,
  `LeanCodegen.Runtime.Header.Inline.CallsReturnFrom.allocation,
  `LeanCodegen.Tactic.Header.definedFunctions_of_applyCalleesCheck,
  `LeanCodegen.Tactic.Header.totalCorrect_of_computes_applyCalleesCheck,
  `LeanCodegenTest.Header.ApplicationTotal.testFunction_computes_application,
  `LeanCodegenTest.Header.ApplicationTotal.testFunction_totalCorrect_application,
  `LeanCodegenTest.Header.ApplicationTotal.allocateFunction_computes,
  -- no Int body at the units of the inputs of `answer`, `identity`, `classify` and `nextTwice`
  -- (tests/LeanCodegenTest/EndToEnd/EntryCheck/NoIntBodies.lean)
  `LeanCodegenTest.EndToEnd.EntryCheck.NoIntBodies.answer_inputNoIntBodies,
  `LeanCodegenTest.EndToEnd.EntryCheck.NoIntBodies.identity_inputNoIntBodies,
  `LeanCodegenTest.EndToEnd.EntryCheck.NoIntBodies.classify_inputNoIntBodies,
  `LeanCodegenTest.EndToEnd.EntryCheck.NoIntBodies.nextTwice_inputNoIntBodies,
  -- the owned-block call contract: preservation of the blocks outside a set
  -- (`PreservesBlocksOutside`) and the frame memory that owns a set of blocks
  -- (LeanCodegen/Runtime/Header/Inline/FrameOwned.lean), the judgment `CallsReturnOwned` whose
  -- calls preserve the blocks outside the owned set, its soundness and the embedding of
  -- `CallsReturnFrom` (CallSiteFrom.lean), the call premise of lean_alloc_closure
  -- (CallSiteClosure.lean), the callee contract and the root `Computes`, the calls of
  -- lean_closure_set and the exclusive lean_apply_1 (CallSiteOwned.lean), and their instance
  -- allocation -> setter -> application -> result
  -- (tests/LeanCodegenTest/Header/OwnedApplication.lean)
  `LeanCodegen.CompCert.V318.Concrete.Memory.State.PreservesExistingBlocks.outside,
  `LeanCodegen.CompCert.V318.Concrete.Memory.State.PreservesBlocksOutside.refl,
  `LeanCodegen.CompCert.V318.Concrete.Memory.State.PreservesBlocksOutside.validBlock,
  `LeanCodegen.CompCert.V318.Concrete.Memory.State.PreservesBlocksOutside.trans,
  `LeanCodegen.CompCert.V318.Concrete.Memory.State.PreservesBlocksOutside.mono,
  `LeanCodegen.CompCert.V318.Concrete.Memory.State.PreservesBlocksOutside.preservesExistingBlocks,
  `LeanCodegen.CompCert.V318.Concrete.Memory.State.PreservesBlocksOutside.ofAgreesAtOther,
  `LeanCodegen.CompCert.V318.Concrete.Memory.State.PreservesBlocksOutside.store,
  `LeanCodegen.CompCert.V318.Concrete.Memory.State.PreservesBlocksOutside.assignLocation,
  `LeanCodegen.CompCert.V318.Concrete.Memory.State.PreservesBlocksOutside.mallocFree,
  `LeanCodegen.CompCert.V318.Concrete.Memory.State.PreservesBlocksOutside.freeList,
  `LeanCodegen.CompCert.V318.Concrete.Memory.LocalAllocationInvariant.ofPreservesBlocksOutside,
  `LeanCodegen.Runtime.Header.Inline.FrameMemory.toOwned,
  `LeanCodegen.Runtime.Header.Inline.reads_assignBy,
  `LeanCodegen.Runtime.Header.Inline.OwnedFrameMemory.evalVar,
  `LeanCodegen.Runtime.Header.Inline.OwnedFrameMemory.preserved,
  `LeanCodegen.Runtime.Header.Inline.OwnedFrameMemory.assignBy,
  `LeanCodegen.Runtime.Header.Inline.CallsReturnOwned.externalPreserving,
  `LeanCodegen.Runtime.Header.Inline.CallsReturnOwned.steps,
  `LeanCodegen.Runtime.Header.Inline.CallsReturnFrom.callsReturnOwned,
  `LeanCodegen.Runtime.Header.Inline.callReturnsFrom_of_callsReturnOwned,
  `LeanCodegen.Runtime.Header.Inline.computes_of_callsReturnOwned,
  `LeanCodegen.Runtime.Header.Inline.allocation_externalCall,
  `LeanCodegen.Runtime.Header.Inline.CallsReturnOwned.setter,
  `LeanCodegen.Runtime.Header.Inline.CallsReturnOwned.applyOneExclusive,
  `LeanCodegenTest.Header.OwnedApplication.firstFunction_computes,
  `LeanCodegenTest.Header.OwnedApplication.runFunction_computes,
  `LeanCodegenTest.Header.OwnedApplication.exists_firstBlock,
  `LeanCodegenTest.Header.OwnedApplication.runFunction_computes_some,
  -- a result relation for a fresh heap object of a stated layout, that freed storage
  -- is never such a result, its outputs for the level-3 routes, the string layout of
  -- lean_mk_string_unchecked and its instance on every generated literal, and the release of a
  -- string by mallocFree, the string model layer and its call-site lemma (a call of
  -- lean_mk_string_unchecked returns a fresh string) (LeanCodegen/Source/Claim/Fresh.lean, with
  -- its uses in tests/LeanCodegenTest/Source/Fresh.lean)
  `LeanCodegen.Source.Claim.MemRep.Fresh,
  `LeanCodegen.Source.Claim.MemRep.Fresh.readable,
  `LeanCodegen.Source.Claim.MemRep.Fresh.not_free,
  `LeanCodegen.Source.Claim.MemRep.Fresh.not_mallocFree,
  `LeanCodegen.Source.Claim.MemRep.freshOutputs,
  `LeanCodegen.Source.Claim.stringRep,
  `LeanCodegen.Source.Claim.stringAllocationMemory_fresh,
  `LeanCodegen.Source.Claim.stringAllocationMemory_sizeWord,
  `LeanCodegen.Source.Claim.stringAllocationMemory_mallocFree,
  `LeanCodegen.Source.Claim.exists_literalStringArgumentMemory,
  `LeanCodegen.Source.Claim.exists_stringFresh,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.StringModelRuntimeLayer.Call,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.StringModelRuntimeLayer.Call.string,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.StringModelRuntimeLayer.extend,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.StringModelRuntimeLayer.Call.stringLayer,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.StringModelRuntimeLayer.fresh_of_externalCall,
  -- the calls of lean_inc and of the shared lean_apply_1 on owned blocks and their
  -- preservation leaves (LeanCodegen/Runtime/Header/Inline/CallSiteOwned.lean), and their
  -- instance allocation -> setter -> lean_inc -> shared application -> exclusive application
  -- (tests/LeanCodegenTest/Header/SharedApplication.lean)
  `LeanCodegen.CompCert.V318.Concrete.Memory.State.PreservesBlocksOutside.incrementMemory,
  `LeanCodegen.CompCert.V318.Concrete.Memory.State.PreservesBlocksOutside.fixedIncrements,
  `LeanCodegen.CompCert.V318.Concrete.Memory.State.PreservesBlocksOutside.release_of_lt,
  `LeanCodegen.Runtime.Header.Inline.CallsReturnOwned.incRef,
  `LeanCodegen.Runtime.Header.Inline.CallsReturnOwned.applyOneShared,
  `LeanCodegenTest.Header.SharedApplication.firstFunction_computes,
  `LeanCodegenTest.Header.SharedApplication.ClosureAt.of_allocation,
  `LeanCodegenTest.Header.SharedApplication.ClosureAt.storeCount,
  `LeanCodegenTest.Header.SharedApplication.ClosureAt.preserved,
  `LeanCodegenTest.Header.SharedApplication.ClosureAt.countAt,
  `LeanCodegenTest.Header.SharedApplication.incRefN_one_one,
  `LeanCodegenTest.Header.SharedApplication.sharedFunction_computes,
  `LeanCodegenTest.Header.SharedApplication.exists_firstBlock,
  `LeanCodegenTest.Header.SharedApplication.sharedFunction_computes_some,
  -- the memory effect of a call of the string runtime layer, the call of
  -- lean_mk_string_unchecked over the string model layer as an owned-call step whose next state
  -- holds the allocation equation and a fresh string, for every generated literal
  -- (LeanCodegen/Runtime/Header/Inline/CallSiteString.lean), and its instance on "hi"
  -- (tests/LeanCodegenTest/Header/StringLiteralCall.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.StringRuntimeLayer.Call.objectAllocationMemory,
  `LeanCodegen.Runtime.Header.Inline.CallsReturnOwned.stringLiteral,
  `LeanCodegenTest.Header.StringLiteralCall.literalFunction_callsReturnOwned,
  `LeanCodegenTest.Header.StringLiteralCall.literalFunction_callsReturnOwned_some,
  -- the list layout as an object image (List.nil as lean_box(0), List.cons as a
  -- constructor with tag 1 and two object fields), the heap image of every list of boxed elements
  -- with its source read-back and the memory that holds it, from every initial memory
  -- (LeanCodegen/Source/Claim/ImageList.lean), and its instance on every string's list
  -- (tests/LeanCodegenTest/Source/ImageList.lean)
  `LeanCodegen.Source.Claim.Encoding.listImage,
  `LeanCodegen.Source.Claim.Encoding.list,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.HeapImage.sourceFrom_heap_below,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.HeapImage.sourceFrom_heap_add,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.HeapImage.listTail,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.HeapImage.listCells,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.HeapImage.ofList,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.HeapImage.length_listCells,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.HeapImage.getElem_listCells,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.HeapImage.wellFormedFrom_listCells,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.HeapImage.ofList_wellFormed,
  `LeanCodegen.Source.Claim.Image.read_ofList,
  `LeanCodegen.Source.Claim.Encoding.list_holds_ofList,
  `LeanCodegenTest.Source.ImageList.char_lt_bound,
  `LeanCodegenTest.Source.ImageList.stringList_holds,
  `LeanCodegenTest.Source.ImageList.hi_not_h,
  -- the frame of every image under a memory that preserves every block, the memory of
  -- every heap image preserves the initial memory and every object of a heap image is fresh with
  -- the reference count 1, so every nonempty list in the memory of its heap image is a fresh result
  -- (LeanCodegen/Source/Claim/ImageList.lean), and its instance on every nonempty string's list
  -- (tests/LeanCodegenTest/Source/ImageList.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.HeapImage.load_count_storeObjectFields,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.HeapImage.preservesExistingBlocks_targetFrom,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.HeapImage.preservesExistingBlocks_target,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.HeapImage.fresh_targetFrom,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.HeapImage.fresh_target,
  `LeanCodegen.Source.Claim.Image.Holds.preservesExistingBlocks,
  `LeanCodegen.Source.Claim.MemRep.image_holds_of_preserves,
  `LeanCodegen.Source.Claim.Encoding.list_fresh_ofList,
  `LeanCodegenTest.Source.ImageList.stringList_fresh,
  `LeanCodegenTest.Source.ImageList.stringList_kept,
  -- the frame of every image whose constructors have fewer than 256 object fields
  -- under every store at a count word and every run of the walk of lean_mark_persistent, the
  -- value of every nonempty list as a pointer of its heap image
  -- (LeanCodegen/Source/Claim/ImageCount.lean, LeanCodegen/Source/Claim/ImageList.lean), and its
  -- instances on every string's list (tests/LeanCodegenTest/Source/ImageList.lean)
  `LeanCodegen.Source.Claim.Image.FieldsFit,
  `LeanCodegen.Source.Claim.Image.Holds.store_count,
  `LeanCodegen.Source.Claim.Image.Holds.markPersistentMemoryRun,
  `LeanCodegen.Source.Claim.MemRep.image_holds_store_count,
  `LeanCodegen.Source.Claim.MemRep.image_holds_markPersistentMemoryRun,
  `LeanCodegen.Source.Claim.Encoding.listImage_fieldsFit,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.HeapImage.listTail_target_mem,
  `LeanCodegenTest.Source.ImageList.stringList_fieldsFit,
  `LeanCodegenTest.Source.ImageList.stringList_count_zero,
  `LeanCodegenTest.Source.ImageList.stringList_marked,
  -- the model layer of lean_string_data (String.toList): the release of the string,
  -- then the heap image of its character list; the call-site lemmas (every call on a string object
  -- returns the list, held in every release, fresh on a persistent string, kept by every walk of
  -- lean_mark_persistent); the frame of every string object under the count stores and the walk
  -- (LeanCodegen/Source/Claim/StringData.lean), and its instances on a persistent literal string
  -- (tests/LeanCodegenTest/Source/StringData.lean)
  `LeanCodegen.CompCert.V318.Concrete.Memory.State.loadBytes_store_of_ge,
  `LeanCodegen.Source.Claim.stringRep_holds_store_count,
  `LeanCodegen.Source.Claim.stringRep_holds_markPersistentMemoryRun,
  `LeanCodegen.Source.Claim.stringAllocationMemory_countWritable,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.StringDataRuntimeLayer.stringDataName,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.StringDataRuntimeLayer.stringDataExternal,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.StringDataRuntimeLayer.stringDataMemory,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.StringDataRuntimeLayer.stringDataValue,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.StringDataRuntimeLayer.Call,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.StringDataRuntimeLayer.Call.data,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.StringDataRuntimeLayer.extend,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.StringDataRuntimeLayer.eq_of_externalCall,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.StringDataRuntimeLayer.eq_of_externalCall_persistent,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.StringDataRuntimeLayer.holds_of_externalCall,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.StringDataRuntimeLayer.holds_of_externalCall_markPersistentMemoryRun,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.StringDataRuntimeLayer.fresh_of_externalCall_persistent,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.StringDataRuntimeLayer.stringDataChars,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.StringDataRuntimeLayer.stringDataChars_of_lt,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.StringDataRuntimeLayer.toNat_lt_smallNatBound,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.StringDataRuntimeLayer.holds_of_externalCall_of_lt,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.StringDataRuntimeLayer.fresh_of_externalCall_persistent_of_lt,
  `LeanCodegenTest.Source.StringData.persistentString,
  `LeanCodegenTest.Source.StringData.persistentString_marked,
  `LeanCodegenTest.Source.StringData.layer_empty,
  `LeanCodegenTest.Source.StringData.persistentString_call,
  `LeanCodegenTest.Source.StringData.hi_fresh,
  `LeanCodegenTest.Source.StringData.hi_holds,
  `LeanCodegenTest.Source.StringData.persistentString_result_marked,
  `LeanCodegenTest.Source.StringData.stringDataChars_of_length_eq,
  `LeanCodegenTest.Source.StringData.stringDataChars_of_length_eq_succ,
  `LeanCodegenTest.Source.StringData.wide,
  `LeanCodegenTest.Source.StringData.wide_length,
  `LeanCodegenTest.Source.StringData.wide_stringDataChars,
  `LeanCodegenTest.Source.StringData.wide_succ_stringDataChars,
  `LeanCodegenTest.Source.StringData.hi_stringDataChars,
  -- the call of lean_string_data over its model layer as an owned-call step on every
  -- string whose count the drop keeps, whose next state holds the release and the fresh list of
  -- the string (LeanCodegen/Runtime/Header/Inline/CallSiteString.lean), and its instance on a
  -- shared "hi" (tests/LeanCodegenTest/Header/StringDataCall.lean)
  `LeanCodegen.Runtime.Header.Inline.CallsReturnOwned.stringData,
  `LeanCodegenTest.Header.StringDataCall.toListFunction_callsReturnOwned,
  `LeanCodegenTest.Header.StringDataCall.sharedString,
  `LeanCodegenTest.Header.StringDataCall.toListFunction_callsReturnOwned_some,
  -- the emitted partial application for every arity, fixed count and stored values:
  -- the closure under construction (lean_alloc_closure, then lean_closure_set into the next slot),
  -- its reads, the closure object at every count (lean_inc/lean_dec_ref stores, preservation, the
  -- exclusive lean_apply_1 at count 1), and the calls of lean_alloc_closure and lean_closure_set
  -- as owned-call steps (LeanCodegen/Runtime/Header/Inline/CallSitePap.lean), and its instances on
  -- a closure of arity 3 with two fixed arguments, applied once exclusively and twice (shared,
  -- then exclusive) (tests/LeanCodegenTest/Header/PapInitialization.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.closureSetMemory_append_singleton,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClosureInitialization,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClosureInitialization.allocation,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClosureInitialization.exists_of_length_le,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClosureInitialization.store,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClosureInitialization.validBlock,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClosureInitialization.referenceCountRead,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClosureInitialization.headerRead,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClosureInitialization.functionRead,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClosureInitialization.arityRead,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClosureInitialization.fixedCountRead,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClosureInitialization.sizeWordRead,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClosureInitialization.freeable,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClosureInitialization.argumentWritable,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClosureInitialization.argumentLoads,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClosureInitialization.countWritable,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.closureArgumentLoads_eq_of_slots,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClosureObject,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClosureObject.storeCount,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClosureObject.preserved,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClosureObject.applyOneExclusiveCall,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClosureInitialization.closureObject,
  `LeanCodegen.Runtime.Header.Inline.CallsReturnOwned.allocation,
  `LeanCodegen.Runtime.Header.Inline.CallsReturnOwned.closureSet,
  `LeanCodegenTest.Header.PapInitialization.secondFunction_computes,
  `LeanCodegenTest.Header.PapInitialization.long_decoded,
  `LeanCodegenTest.Header.PapInitialization.runFunction_computes,
  `LeanCodegenTest.Header.PapInitialization.shareFunction_computes,
  `LeanCodegenTest.Header.PapInitialization.exists_secondBlock,
  `LeanCodegenTest.Header.PapInitialization.runFunction_computes_some,
  `LeanCodegenTest.Header.PapInitialization.shareFunction_computes_some,
  `LeanCodegenTest.Header.PapInitialization.initialization_exists,
  `LeanCodegenTest.CountAtAlias.LeanCodegen.CompCert.V318.Concrete.Runtime.ClosureObject.countAt,
  -- the callee contract of the owned-call steps from the caller's memory (the callee
  -- body may use the blocks that the caller passes) and the call of an internal function that
  -- receives owned objects of its caller, such as a closure, as an owned-call step
  -- (LeanCodegen/Runtime/Header/Inline/CallSiteOwned.lean), and its instance on a closure of arity
  -- 3 built by the caller and applied once exclusively by the callee
  -- (tests/LeanCodegenTest/Header/PapInitialization.lean)
  `LeanCodegen.Runtime.Header.Inline.callReturnsFrom_of_callsReturnOwned_at,
  `LeanCodegen.Runtime.Header.Inline.CallsReturnOwned.callPassing,
  `LeanCodegenTest.Header.PapInitialization.passFunction_computes,
  `LeanCodegenTest.Header.PapInitialization.passFunction_computes_some,
  -- an owned frame also reads, at a name that no local shadows, the global of that
  -- name, such as the code pointer of a function (LeanCodegen/Runtime/Header/Inline/FrameOwned.lean);
  -- the reads of an entry frame with code pointers
  -- (LeanCodegen/Runtime/Header/Inline/CodePointer.lean);
  -- a root that allocates a closure on the code pointer of a global function and passes it to a
  -- callee that applies it once exclusively (tests/LeanCodegenTest/Header/GlobalCodeClosure.lean)
  `LeanCodegen.Runtime.Header.Inline.OwnedFrameMemory.withGlobals,
  `LeanCodegen.Runtime.Header.Inline.GlobalRead.function,
  `LeanCodegen.Runtime.Header.Inline.reads_withCodePointers,
  `LeanCodegenTest.Header.GlobalCodeClosure.codeFunction_computes,
  `LeanCodegenTest.Header.GlobalCodeClosure.exists_codeBlock,
  `LeanCodegenTest.Header.GlobalCodeClosure.rootFunction_computes,
  -- the owned-call steps of a closure route (allocation, the code pointer, a pass of
  -- the closure to a callee, its count, shared and exclusive applications, calls, temporaries and
  -- branches at invariant states; LeanCodegen/Runtime/Header/Inline/CallSiteSteps.lean) and the
  -- allowed externals of a closure root's level-(3) claim
  -- (LeanCodegen/Tactic/Header/ClaimApplication.lean)
  `LeanCodegen.Runtime.Header.Inline.CallsReturnOwned.weaken,
  `LeanCodegen.Runtime.Header.Inline.CallsReturnOwned.setTempAt,
  `LeanCodegen.Runtime.Header.Inline.CallsReturnOwned.callAt,
  `LeanCodegen.Runtime.Header.Inline.CallsReturnOwned.tailAt,
  `LeanCodegen.Runtime.Header.Inline.exists_codeBlock_of_member,
  `LeanCodegen.Runtime.Header.Inline.CallsReturnOwned.ifThenElseAt,
  `LeanCodegen.Runtime.Header.Inline.CallsReturnOwned.incRefAt,
  `LeanCodegen.Runtime.Header.Inline.CallsReturnOwned.applySharedAt,
  `LeanCodegen.Runtime.Header.Inline.CallsReturnOwned.applyExclusiveAt,
  `LeanCodegen.Runtime.Header.Inline.CallsReturnOwned.allocationAt,
  `LeanCodegen.Runtime.Header.Inline.CallsReturnOwned.passClosureAt,
  `LeanCodegen.Runtime.Header.Inline.codesGlobal_singleton,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClosureObject.increment,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClosureObject.release,
  `LeanCodegen.Tactic.Header.functional_of_mem_closureAllowed,
  -- copies of call results into locals, the closure
  -- object across them, and its locals at entry (CallSitePap.lean, CallSiteSteps.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClosureObject.ofAgreesAt,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClosureObject.assignOther,
  `LeanCodegen.Runtime.Header.Inline.local_ne_nextBlock_of_functionEntry,
  `LeanCodegen.Runtime.Header.Inline.InvariantStates.assign,
  `LeanCodegen.Runtime.Header.Inline.closureObject_keepAssign,
  -- the quiet runtime of a callee's derivation (its
  -- external calls with the empty trace), its steps at the runtime, and the calls of
  -- `lean_is_scalar` and `lean_dec` on tagged words at it (CallSiteSteps.lean)
  `LeanCodegen.CompCert.V318.ClightSemantics.Step.trace_eq_emptyTrace_of_quiet,
  `LeanCodegen.CompCert.V318.ClightSemantics.Steps.traces_empty_of_quiet,
  `LeanCodegen.CompCert.V318.Concrete.Steps.ofQuiet,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer.Includes.quietTagged,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.Includes.quietTaggedDec,
  -- the calls of `lean_is_scalar` and
  -- `lean_dec` on tagged words at every runtime that includes them (CallSiteSteps.lean)
  `LeanCodegen.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer.Includes.tagged,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.Includes.taggedDec,
  -- the Clight1 `lean_nat_sub` on two small `Nat`s
  -- (Tactic/Header/NatSub.lean), the row behind the extern `Nat.sub` before its wiring
  `LeanCodegen.Tactic.Header.NatSub.computes_natSub_small,
  -- the Clight1 `lean_usize_to_nat` on a small word at a call
  -- target and the Clight1 `lean_nat_add` on two small `Nat`s (Tactic/Header/NatAdd.lean), the row
  -- behind the extern `Nat.add` before its wiring
  `LeanCodegen.Tactic.Header.NatAdd.computes_usizeToNat_small,
  `LeanCodegen.Tactic.Header.NatAdd.computes_natAdd_small,
  -- the Clight1 `lean_nat_add` and `lean_nat_sub` bodies on the fast path of the arithmetic
  -- contract (Tactic/Header/NatArithFast.lean)
  `LeanCodegen.Tactic.Header.NatArithFast.computes_natAdd_inline_fast,
  `LeanCodegen.Tactic.Header.NatArithFast.computes_natSub_inline_fast,
  -- the Clight1 `lean_nat_add` and `lean_nat_sub` bodies on a heap argument, under the
  -- contracts of `lean_nat_big_add` and `lean_nat_big_sub` (Tactic/Header/NatArithBig.lean)
  `LeanCodegen.Tactic.Header.NatArithBig.HeapPair.not_tagged,
  `LeanCodegen.Tactic.Header.NatArithBig.castedValue_of_natOf,
  `LeanCodegen.Tactic.Header.NatArithBig.big_callReturn,
  `LeanCodegen.Tactic.Header.NatArithBig.natAdd_big_callReturn,
  `LeanCodegen.Tactic.Header.NatArithBig.natSub_big_callReturn,
  `LeanCodegen.Tactic.Header.NatArithBig.natSub_callReturn,
  `LeanCodegen.Tactic.Header.NatArithBig.usizeToNat_big_callReturn,
  `LeanCodegen.Tactic.Header.NatArithBig.natAdd_overflow_callReturn,
  `LeanCodegen.Tactic.Header.NatArithBig.natAdd_callReturn,
  `LeanCodegen.Tactic.Header.NatArithRun.mpzOf_of_natOf,
  `LeanCodegen.Tactic.Header.NatArithRun.clightCallRunAt,
  `LeanCodegen.Tactic.Header.NatArithRun.clightCallRunAt_mpzTied,
  `LeanCodegen.Tactic.Header.NatArithRun.arguments_of_prim,
  `LeanCodegen.Tactic.Header.NatArithRun.callsRefineAt_prim,
  `LeanCodegen.Tactic.Header.NatArithRun.kindDefinitions_lp64,
  -- the generic `lean_unbox` call of the arithmetic bodies, internal or external
  -- (Tactic/Header/UnboxCall.lean), the slice of a lowered program at one arithmetic kind and its
  -- return premise (Tactic/Header/NatArithRun.lean), the lowering of the arithmetic definitions
  -- (ToClight/Function.lean), and the primitive route over a selection of kinds
  -- (Tactic/Header/NatArithRoute.lean)
  `LeanCodegen.Tactic.Header.Unbox.UnboxCall.absent,
  `LeanCodegen.Tactic.Header.Unbox.UnboxCall.callsReturn,
  `LeanCodegen.Tactic.Header.Unbox.UnboxCall.steps,
  `LeanCodegen.Tactic.Header.NatArithRun.Slice.returnsApply,
  `LeanCodegen.EmitC.ToClight.exists_of_mem_natArithDefinitions,
  `LeanCodegen.Tactic.Header.NatArithRun.includesOf_extend,
  `LeanCodegen.Tactic.Header.NatArithRun.kindOp_stepped,
  `LeanCodegen.Tactic.Header.NatArithRun.callsRefineAt_selected,
  -- the contract claim at the Nat arithmetic contracts: the run joined with a further function
  -- map (Runtime/Contract/Closing.lean), the claim at `NatArithRun.extend` and the slice of the
  -- assembled program of a closing input (Tactic/Header/NatArithClosing.lean)
  `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.contractCallRunAt_with,
  `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.natArithCallRefines_linked,
  `LeanCodegen.Tactic.Header.NatArithRun.lookup_sliceHeaderDefinitions,
  `LeanCodegen.Tactic.Header.NatArithRun.mem_of_sliceHeaderDefinitions,
  `LeanCodegen.Tactic.Header.NatArithRun.Slice.ofInput,
  -- the claim at every base runtime, the `lean_is_scalar` layer of its base at the inline-closure
  -- header, and the call of `lean_unbox` of a slice at either header
  -- (Tactic/Header/NatArithClosing.lean, NatArithRun.lean)
  `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.natArithCallRefinesOver_linked,
  `LeanCodegen.EndToEnd.headerNatArith_isScalar,
  `LeanCodegen.Tactic.Header.NatArithRun.Slice.unboxCall,
  -- the Clight1 `lean_int64_to_int_sint` on an `Int64` with a small
  -- `Int` (Tactic/Header/Int64Sint.lean), the row behind `Int64.toInt` before its wiring
  `LeanCodegen.Tactic.Header.IntArith.ofNat_toInt_emod,
  `LeanCodegen.Tactic.Header.IntArith.computes_int64ToIntSint_small,
  -- the Clight1 `lean_uintN_of_nat` on a small `Nat` at call targets
  -- (Tactic/Header/UIntOfNat.lean), the call-route row behind `Char.ofNatAux` and `UIntN.ofNat`
  `LeanCodegen.Tactic.Header.UIntOfNat.computes_uintOfNat_small,
  -- closures with fixed arguments (their construction,
  -- `lean_closure_set`, and `lean_apply_1` past them), calls that return a value into the frame,
  -- and the claim at a tower of application layers (CallSiteFixed.lean, ApplicationTower.lean,
  -- ClaimApplication.lean)
  `LeanCodegen.Runtime.Header.Inline.CallsReturnOwned.applySharedFixedAt,
  `LeanCodegen.Runtime.Header.Inline.CallsReturnOwned.applyExclusiveFixedAt,
  `LeanCodegen.Runtime.Header.Inline.CallsReturnOwned.callFromAt,
  `LeanCodegen.Runtime.Header.Inline.CallsReturnOwned.allocationFromAt,
  `LeanCodegen.Runtime.Header.Inline.CallsReturnOwned.closureSetAt,
  `LeanCodegen.Runtime.Header.Inline.CallsReturnOwned.ofClosureConstruction,
  `LeanCodegen.Runtime.Header.Inline.applies_extend,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClosureConstruction.closureObject,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClosureApplicationRuntimeLayer.applyCall_tower,
  `LeanCodegen.Tactic.Header.totalCorrect_of_computes_applyCalleesCheck_tower,
  -- the closed checks of the level-(3) claims with the identifiers compared as
  -- numbers (LeanCodegen/EndToEnd/Runtime/CalledExternalsKey.lean), which `Calls.closedChecks`
  -- (Tactic/Codegen/CallGraph.lean) gives the level-(3) theorems
  `LeanCodegen.Source.Claim.callsClosedCheck_of_key,
  `LeanCodegen.Source.Claim.calledExternalsCheck_of_key,
  `LeanCodegen.Source.Claim.lookup_of_lookupKey,
  -- the row of the `Nat` comparisons at the dispatcher, whose result is the `Bool`
  -- of `Nat.decEq`, `Nat.decLt` or `Nat.decLe` (LeanCodegen/Tactic/Header/NatCompare.lean), that
  -- `Calls.natDecDispatcherNodes` (Tactic/Codegen/DispatcherNodes.lean) gives the call route
  `LeanCodegen.Tactic.Header.NatCompare.natTest_eq_test,
  `LeanCodegen.Tactic.Header.NatCompare.computes_natTest_small,
  -- the self tail calls that `EmitC` lowers as `goto _start`,
  -- by well-founded induction on the arguments, for every function, label, relation and reader
  -- (LeanCodegen/Runtime/Header/Inline/CallSiteLoop.lean), that `Calls.computesLoopTheoremAt`
  -- (Tactic/Codegen/Recursion.lean) gives the call route
  `LeanCodegen.Runtime.Header.Inline.CallsReturn.mono,
  `LeanCodegen.Runtime.Header.Inline.CallsReturn.loop,
  `LeanCodegen.Runtime.Header.Inline.computes_of_callsReturn_loop,
  -- the remainder and the correction of the fast
  -- path of `lean_int_emod` on two small `Int`s at the words of the model
  -- (Tactic/Header/IntEmod.lean), before its Clight1 body, row, dispatcher node and lowering
  `LeanCodegen.Tactic.Header.IntArith.emod_eq_tmod_correction,
  `LeanCodegen.Tactic.Header.IntArith.emod_small,
  `LeanCodegen.Tactic.Header.IntArith.rem?_ofNat_emod,
  `LeanCodegen.Tactic.Header.IntArith.emodCorrection_word,
  `LeanCodegen.Tactic.Header.IntArith.emodFastPath_word,
  -- the test `d == 0`, the `0` at `long`, and the header row of
  -- `lean_int_emod` on two small `Int`s (Tactic/Header/IntEmod.lean)
  `LeanCodegen.Tactic.Header.IntArith.equal_zero_ofNat_emod,
  `LeanCodegen.Tactic.Header.IntArith.toLong_zero,
  `LeanCodegen.Tactic.Header.IntArith.computes_intEmod_small,
  -- `lean_int_mod`: the bounds of `Int.tmod` (Tactic/Header/IntEmod.lean),
  -- the remainder of `lean_int_mod` and its header row on two small `Int`s
  -- (Tactic/Header/IntMod.lean), before its dispatcher node and lowering
  `LeanCodegen.Tactic.Header.IntArith.tmod_bounds,
  `LeanCodegen.Tactic.Header.IntArith.tmod_small,
  `LeanCodegen.Tactic.Header.IntArith.rem?_ofNat_tmod,
  `LeanCodegen.Tactic.Header.IntArith.computes_intTmod_small,
  -- the release cascade of `lean_del_core` on a heap whose counts cover the references, its
  -- source release in any order, the `lean_dec_ref` call that runs it, and the two-object heap
  -- whose child reaches count zero
  `LeanCodegen.Runtime.ReleaseReady.final,
  `LeanCodegen.Runtime.ReleaseReady.nonfinal,
  `LeanCodegen.Runtime.ReleaseReady.count_le_one,
  `LeanCodegen.Runtime.State.parentChild_releaseReady,
  `LeanCodegen.Runtime.State.parentChild_release,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedFunctionStateRelation.exists_cascadeDrops,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedFunctionStateRelation.exists_cascade,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedFunctionStateRelation.exists_coldRelease,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.DecRef.exists_decRefCascadeExecution,
  -- the counted `lean_dec_ref` step on a heap whose counts cover the references, and the heap
  -- invariant of the locals that a body releases
  `LeanCodegen.Runtime.LocalsReady.releaseReady,
  `LeanCodegen.Runtime.State.parentChild_localsReady,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedDecCascadeRecursive,
  -- the `Nat` arithmetic of `lean.h`: its fast paths against the Lean definitions, its runtime
  -- functions as contracts, their satisfiability at `MpzGhost.ofExtent`, and the meaning of the
  -- inline functions under the contracts
  `LeanCodegen.CompCert.V318.Concrete.Runtime.MpzGhost.ofExtent_framed,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.MpzGhost.ofExtent_preserved,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.NatArith.fastPath_tagged,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.NatArith.fastPath_some,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.NatArith.natOf_of_returns,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.NatArith.domain_exists,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.NatArith.Slow.Domain.retained,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.NatArith.returns_exists,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.NatArith.slowCall_effect,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.NatArith.inline_returns,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.NatArith.prim_inv,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.NatArith.inline_of_prim,
  -- the `Int` arithmetic of `lean.h` likewise, and the allocation the runtime functions share
  `LeanCodegen.CompCert.V318.Concrete.Runtime.MpzGhost.taggedWord_shiftRight_toNat,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.MpzGhost.ofExtent_allocate,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.allocates_exists,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.Family.entry_mem_entries,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.Family.rule_result_eq,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.Family.ofExtent_admits,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.Family.includes_ofExtent,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.Family.call_returns,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.MpzGhost.ofExtent_store,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.Effect.remainder_retained,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.retains_exists,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.Retains.natOf_eq,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.Retains.intOf_eq,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.withWord_allocates,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.ofExtent_satisfiable,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.withWord_satisfiable,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.Family.admits_of_satisfiable,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.Family.withWord_admits,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.IntArith.fastPath_tagged,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.IntArith.ediv_value,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.IntArith.emod_value,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.IntArith.intOf_of_returns,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.IntArith.domain_exists,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.IntArith.Slow.Domain.retained,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.IntArith.returns_exists,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.IntArith.apply_bounds,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.IntArith.inline_returns,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.FundefLetTarget,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CallLetTarget.toFundef,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.FundefCallLet,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CallLet.toFundef,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.FundefCallLet.lowering_setup,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CallsRefineAt.fundefCalls,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.fundefCallLetAt_of_lowering,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.fundefCallLet_of_lowering,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ImportCallLet,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ImportCallsRefine.fundefCalls,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.importCallLet,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ImportTarget,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ImportTarget.check,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ImportTarget.elim_check,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.importCallLet_of_check,
  `LeanCodegen.EndToEnd.ResultTypesAgree,
  `LeanCodegen.EndToEnd.NamesDisjoint.resultTypesAgree,
  `LeanCodegen.EndToEnd.resultTypesAgree_self,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClosureBlockRelation.withReferences,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClosureBlockRelation.storeCount,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ClosureBlockRelation.countWritable,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.EmbeddedClosureHeapRelation.increment,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.EmbeddedClosureHeapRelation.decrement,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.EmbeddedClosureHeapRelation.release,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.EmbeddedClosureHeapRelation.countsReady,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.EmbeddedClosureHeapRelation.keepsIncrementZero,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.EmbeddedClosureHeapRelation.keepsDecrement,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.EmbeddedClosureHeapRelation.keepsRelease,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.EmbeddedClosureHeapRelation.keepsPreserveTarget,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.ApplyOneExclusiveRelease.release,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.exists_fixedIncrements,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.decode_sharedApplyClosure,
  `LeanCodegen.Source.Model.IntResult.frame,
  `LeanCodegen.Source.Model.IntResult.unique,
  `LeanCodegen.Source.Model.IntResult.exists,
  `LeanCodegen.Source.Model.IntReps.unique,
  `LeanCodegen.Source.Model.IntOp.mem_all,
  `LeanCodegen.Source.Model.IntOp.name_inj,
  `LeanCodegen.Source.Model.intOpNames_facts,
  `LeanCodegen.Source.Model.IntOp.facts,
  `LeanCodegen.Source.Model.Prim.intArith_inv,
  `LeanCodegen.Source.Model.intArith_contract,
  `LeanCodegen.Source.Model.intResult?_iff,
  `LeanCodegen.Source.Model.intsOf?_iff,
  `LeanCodegen.Source.Model.intOp?_name,
  `LeanCodegen.Source.Model.intOp?_eq_none,
  `LeanCodegen.Source.Model.intOp?_of_name,
  `LeanCodegen.Source.Model.prim_of_primExtern?,
  `LeanCodegen.Source.Model.primExtern?_of_prim,
  `LeanCodegen.Source.Model.intResult?_locals,
  `LeanCodegen.Source.Model.Prim.wideToNat_inv,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.IntArith.intOp_agrees,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.exists_nonfinalRelease,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.CountedStoppedCallRun.of_computes,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.exists_sharedCall,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.exists_exclusiveCall,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.countedApplicationsRefine,
  `LeanCodegen.EmitC.ToClight.addVariable,
  `LeanCodegen.EmitC.ToClight.mem_addVariable,
  `LeanCodegen.EmitC.ToClight.addVariable_of_not_mem,
  `LeanCodegen.EmitC.SemanticBridge.BoxedArgumentEntryStoreLowering.variables_eq,
  `LeanCodegen.Source.Model.IntOp.retained?_some,
  `LeanCodegen.Source.Model.IntOp.rep_of_retained?,
  `LeanCodegen.Source.Model.IntOp.Result.frame,
  `LeanCodegen.Source.Model.IntOp.Result.unique,
  `LeanCodegen.Source.Model.IntOp.Result.exists,
  `LeanCodegen.Source.Model.intStep?_iff,
  `LeanCodegen.Source.Model.intStep?_locals,
  `LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.IntArith.retained?_iff_effect,
  -- the `float` operations and comparisons at `Float32` (Tactic/Header/LeanFloat32.lean) and the
  -- facts about Lean's unpacked model for every format (Tactic/Header/LeanFloat.lean)
  `LeanCodegen.Tactic.Header.LeanFloat32.model_ofBits_toBits,
  `LeanCodegen.Tactic.Header.LeanFloat32.ofBits_toBits,
  `LeanCodegen.Tactic.Header.LeanFloat32.model_eq_nan_of_isNaN,
  `LeanCodegen.Tactic.Header.LeanFloat32.decide_lt,
  `LeanCodegen.Tactic.Header.LeanFloat32.decide_le,
  `LeanCodegen.Tactic.Header.LeanFloat32.Float32Rep,
  `LeanCodegen.Tactic.Header.LeanFloat32.float32Rep_distinguishes,
  `LeanCodegen.Tactic.Header.LeanFloat32.Float32PairRep,
  `LeanCodegen.Tactic.Header.LeanFloat32.float32PairRep_covers,
  `LeanCodegen.Tactic.Header.LeanFloat32.Float32ArgRep,
  `LeanCodegen.Tactic.Header.LeanFloat32.float32ArgRep_covers,
  `LeanCodegen.Tactic.Header.LeanFloat32.totalCorrect_add,
  `LeanCodegen.Tactic.Header.LeanFloat32.totalCorrect_sub,
  `LeanCodegen.Tactic.Header.LeanFloat32.totalCorrect_mul,
  `LeanCodegen.Tactic.Header.LeanFloat32.totalCorrect_div,
  `LeanCodegen.Tactic.Header.LeanFloat32.totalCorrect_neg,
  `LeanCodegen.Tactic.Header.LeanFloat32.totalCorrect_beq,
  `LeanCodegen.Tactic.Header.LeanFloat32.totalCorrect_lt,
  `LeanCodegen.Tactic.Header.LeanFloat32.totalCorrect_le,
  `LeanCodegen.Tactic.Header.Float32.computes_add,
  `LeanCodegen.Tactic.Header.Float32.computes_sub,
  `LeanCodegen.Tactic.Header.Float32.computes_mul,
  `LeanCodegen.Tactic.Header.Float32.computes_div,
  `LeanCodegen.Tactic.Header.Float32.computes_negate,
  `LeanCodegen.Tactic.Header.Float32.computes_beq,
  `LeanCodegen.Tactic.Header.Float32.computes_decLe,
  `LeanCodegen.Tactic.Header.Float32.computes_decLt,
  `LeanCodegen.Tactic.Header.Float32.computes_beq_toBits,
  `LeanCodegen.Tactic.Header.Float32.computes_lt_toBits,
  `LeanCodegen.Tactic.Header.Float32.computes_decLt_toBits,
  `LeanCodegen.Tactic.Header.Float32.computes_le_toBits,
  `LeanCodegen.Tactic.Header.Float32.computes_decLe_toBits,
  `LeanCodegen.CompCert.V318.Concrete.Binary32.model_add,
  `LeanCodegen.CompCert.V318.Concrete.Binary32.model_sub,
  `LeanCodegen.CompCert.V318.Concrete.Binary32.model_mul,
  `LeanCodegen.CompCert.V318.Concrete.Binary32.model_div,
  `LeanCodegen.CompCert.V318.Concrete.Binary32.model_neg,
  `LeanCodegen.CompCert.V318.Concrete.Binary32.ofBits_add,
  `LeanCodegen.CompCert.V318.Concrete.Binary32.ofBits_sub,
  `LeanCodegen.CompCert.V318.Concrete.Binary32.ofBits_mul,
  `LeanCodegen.CompCert.V318.Concrete.Binary32.ofBits_div,
  `LeanCodegen.CompCert.V318.Concrete.Binary32.ofBits_neg,
  `LeanCodegen.CompCert.V318.Concrete.Binary32.equal_eq_beq,
  `LeanCodegen.CompCert.V318.Concrete.Binary32.less_eq_lt,
  `LeanCodegen.CompCert.V318.Concrete.Binary32.lessEqual_eq_le,
  `LeanCodegen.Tactic.Header.LeanFloat.unpack_eq_notANumber,
  `LeanCodegen.Tactic.Header.LeanFloat.packComponents_unpack,
  -- The binary `Int` arithmetic of lean.h (`lean_int_add`, `lean_int_sub`, `lean_int_mul`) on every
  -- pair of `Int`s under the contracts of `Contract.IntArith.family`, its call runs for the source
  -- steps of `Int.add`, `Int.sub` and `Int.mul`, and the Clight run of the slow path and the route
  -- premises that it shares with the Nat arithmetic.
  `LeanCodegen.Tactic.Header.NatArithBig.heap_callReturn,
  `LeanCodegen.Tactic.Header.IntArithBig.intBinary_heap_callReturn,
  `LeanCodegen.Tactic.Header.IntArithBig.intBinary_small_callReturn,
  `LeanCodegen.Tactic.Header.IntArithBig.int64ToInt_big_callReturn,
  `LeanCodegen.Tactic.Header.IntArithBig.intBinary_overflow_callReturn,
  `LeanCodegen.Tactic.Header.IntArithBig.intBinary_callReturn,
  `LeanCodegen.Tactic.Header.NatArithRun.mpzTied_reads,
  `LeanCodegen.Tactic.Header.NatArithRun.mpzTied_grows,
  `LeanCodegen.Tactic.Header.IntArithRun.mpzOf_of_intOf,
  `LeanCodegen.Tactic.Header.IntArithRun.intObject_valid,
  `LeanCodegen.Tactic.Header.IntArithRun.prim_inv,
  `LeanCodegen.Tactic.Header.IntArithRun.clightCallRunAt,
  `LeanCodegen.Tactic.Header.IntArithRun.clightCallRunAt_mpzTied,
  `LeanCodegen.Tactic.Header.IntArithRun.arguments_of_prim,
  `LeanCodegen.Tactic.Header.IntArithRun.callsRefineAt_prim,
  -- `lean_scalar_to_int64` and the fast path of the binary `Int` arithmetic at either header's
  -- `lean_unbox` (Tactic/Header/NatCompare.lean, IntArith.lean), the LP64 lowering and the slice
  -- of an operation and the primitive route over a selection of operations
  -- (Tactic/Header/IntArithRoute.lean), and the contract claim at the `Int` arithmetic contracts
  -- with the slice of the assembled program of a closing input (Tactic/Header/IntArithClosing.lean)
  `LeanCodegen.Tactic.Header.NatCompare.computes_scalarToIntAt_of_unboxCall,
  `LeanCodegen.Tactic.Header.IntArith.computes_scalarToInt64_of_unboxCall,
  `LeanCodegen.Tactic.Header.IntArith.computes_intBinary_small_of_unboxCall,
  `LeanCodegen.Tactic.Header.IntArithRun.identifiersIn_lp64,
  `LeanCodegen.Tactic.Header.IntArithRun.kindDefinitions_lp64,
  `LeanCodegen.Tactic.Header.IntArithRun.scalarToInt64Definitions_lp64,
  `LeanCodegen.Tactic.Header.IntArithRun.Slice.unboxCall,
  `LeanCodegen.Tactic.Header.IntArithRun.Slice.returnsApply,
  `LeanCodegen.Tactic.Header.IntArithRun.includesOf_extend,
  `LeanCodegen.Tactic.Header.IntArithRun.callsRefineAt_selected,
  `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.intArithCallRefinesOver_linked,
  `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.intArithCallRefines_linked,
  `LeanCodegen.Tactic.Header.IntArithRun.lp64Identifiers_box,
  `LeanCodegen.Tactic.Header.IntArithRun.Slice.ofInput,
  `LeanCodegen.Tactic.Header.FloatOrder.compare_scaled,
  `LeanCodegen.Tactic.Header.FloatOrder.canonical_of_unpack,
  `LeanCodegen.Tactic.Header.FloatOrder.lt_iff,
  `LeanCodegen.Tactic.Header.FloatOrder.toInt_of_le_false,
  `LeanCodegen.Tactic.Header.FloatOrder.le_toInt,
  `LeanCodegen.Tactic.Header.FloatOrder.floatToIntInRange_eq,
  `LeanCodegen.Tactic.Header.FloatCast.computes_cast,
  `LeanCodegen.Tactic.Header.Float.computes_toUInt8,
  `LeanCodegen.Tactic.Header.Float.computes_toUInt16,
  `LeanCodegen.Tactic.Header.Float.computes_toUInt32,
  `LeanCodegen.Tactic.Header.Float.computes_toUInt64,
  `LeanCodegen.Tactic.Header.FloatOrder.roundToInt_negative,
  `LeanCodegen.Tactic.Header.FloatOrder.beq_self_iff,
  `LeanCodegen.Tactic.Header.FloatOrder.lt_neg_iff,
  `LeanCodegen.Tactic.Header.FloatOrder.pos_of_scaled,
  `LeanCodegen.Tactic.Header.FloatOrder.toInt_le,
  `LeanCodegen.Tactic.Header.FloatOrder.le_toInt_signed,
  `LeanCodegen.Tactic.Header.FloatOrder.floatToIntInRange_signed,
  `LeanCodegen.Tactic.Header.FloatCast.notEqual_self,
  `LeanCodegen.Tactic.Header.FloatCast.lessEqual_zero_of_notEqual,
  `LeanCodegen.Tactic.Header.FloatCast.cast_i8_signed_mod,
  `LeanCodegen.Tactic.Header.FloatCast.cast_i16_signed_mod,
  `LeanCodegen.Tactic.Header.Float.computes_toInt8,
  `LeanCodegen.Tactic.Header.Float.computes_toInt16,
  `LeanCodegen.Tactic.Header.Float.computes_toInt32,
  `LeanCodegen.Tactic.Header.Float.computes_toInt64
  ]

run_cmd do
  let env ← getEnv
  let missing := targets.filter fun name => !env.contains name
  unless missing.isEmpty do
    throwError "audit targets missing from the library: {missing}"
  LeanCodegen.Tactic.Axioms.assertAxioms targets
    LeanCodegen.Tactic.Axioms.defaultAllowed

end LeanCodegen.Audit.Axioms

#assert_axioms prefix LeanCodegen
