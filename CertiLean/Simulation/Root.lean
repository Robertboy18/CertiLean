/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Region

/-!
# Root occurrence

The root occurrence of a generated function's code in the complete program, derived
from the function emission.
-/

@[expose] public section

/-!
## Root occurrence of generated code

This module constructs the first compositional generated-code region from the
actual function emission. The proof derives both relevant
freshness facts from the exact emitter:

* the automatic unpack prefix contains no label that can shadow the generated
  body; and
* the reserved `_start` label cannot occur inside recursively generated LCNF
  code.

The resulting region is indexed by the exact singleton body lowering and
therefore exposes the real recursive basic-block state and nested-join tail.
-/

namespace CertiLean.EmitC.Simulation

open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.EmitC.SemanticBridge

namespace SingletonEmittedCodeLowering

/--
Locate the exact lowered body under the emitted `_start` label.

The region continuation is the CompCert call continuation used by `goto`
lookup. It is intentionally distinct from the normal function-entry
continuation, which keeps the certificate valid for arbitrary callers.
-/
def rootRegion
    {model : ClightSemantics.Model}
    {directContext : Direct.Context}
    {code : Code .impure}
    {clightContext : ToClight.Context}
    {lowered : ToClight.LoweredFunction}
    {continuation : ClightSemantics.Continuation model}
    (emitted :
      EmittedFunctionStartPlacement directContext code clightContext
        lowered continuation)
    (singleton :
      SingletonEmittedCodeLowering directContext clightContext code
        emitted.body emitted.bodyInitialLoweringState
        emitted.bodyFinalLoweringState emitted.bodyStatements)
    {baseContext : Direct.Context}
    {declaration : Decl .impure}
    {info : Direct.FunctionInfo}
    (context_eq :
      directContext = {
        baseContext with
        currentFunction := declaration.name
        currentParameters := declaration.params
      })
    (functionInfo :
      Direct.requireFunction baseContext declaration.name =
        .ok info)
    (active :
      ¬(info.hasInitAttribute ||
        info.declarationMode = .simpleGround))
    (value : declaration.value = .code code)
    (functionEmission :
      Direct.emitFunctionDefinition baseContext declaration =
        .ok (some emitted.definition))
    (labelsUnique :
      GeneratedLabelReadiness.Code.GeneratedLabelsUnique
        directContext code)
    (sourceIdentifiersInjective :
      clightContext.SourceIdentifiersInjective) :
    CodeRegion model directContext clightContext
      lowered.function lowered.stringTable
      singleton.lowering.basicInitialState
      continuation continuation.callContinuation code
      singleton.lowering.clightJoins := by
  have entryLayout :=
    emitted.emittedLabelLayout context_eq functionInfo active value
      functionEmission emitted.entryLabel
  have beforeDisjoint :
      LabelInventoriesDisjoint
        (Clight.StatementList.declaredLabels emitted.clightOuterBefore)
        (Clight.Statement.label emitted.entryLabel
          singleton.clightBody).declaredLabels := by
    intro label labelInBefore _labelInBody
    have labelAbsent :=
      (emitted.emittedLabelLayout context_eq functionInfo active value
        functionEmission label).2
    exact
      ((Clight.StatementList.labelAbsent_iff_not_mem_declaredLabels
        label emitted.clightOuterBefore).1 labelAbsent) labelInBefore
  have surfaceEntryAbsent :
      emitted.entryName ∉ emitted.body.declaredLabels := by
    rw [entryLayout.1,
      GeneratedLabelReadiness.emitCode_declaredLabels
        emitted.bodyEmission]
    exact
      GeneratedLabelReadiness.Code.start_not_mem_emittedLabels
        directContext code
  have sourceListEntryAbsent :
      emitted.entryName ∉
        Surface.Statements.declaredLabels [emitted.body] := by
    simpa [Surface.Statements.declaredLabels] using surfaceEntryAbsent
  have bodyLabelsCorrespond :=
    LabelReadiness.ToClight.lowerStatements_producesResolvedLabels
      clightContext [emitted.body]
      emitted.bodyInitialLoweringState emitted.bodyStatements
      emitted.bodyFinalLoweringState emitted.bodyLowering
  have sourceBodyLabelsNodup :
      (Surface.Statements.declaredLabels [emitted.body]).Nodup := by
    have emittedLabels :=
      GeneratedLabelReadiness.emitCode_declaredLabels
        emitted.bodyEmission
    simpa only [Surface.Statements.declaredLabels,
      List.append_nil, emittedLabels,
      GeneratedLabelReadiness.Code.GeneratedLabelsUnique] using
        labelsUnique
  have bodyStatementLabelsNodup :
      (Clight.StatementList.declaredLabels
        emitted.bodyStatements).Nodup :=
    bodyLabelsCorrespond.target_nodup sourceIdentifiersInjective
      sourceBodyLabelsNodup
  have clightBodyLabelsNodup :
      singleton.clightBody.declaredLabels.Nodup := by
    rw [singleton.bodies_eq] at bodyStatementLabelsNodup
    simpa only [Clight.StatementList.declaredLabels,
      List.append_nil] using bodyStatementLabelsNodup
  have bodyListEntryAbsent :
      Clight.StatementList.LabelAbsent emitted.entryLabel
        emitted.bodyStatements :=
    LabelReadiness.ToClight.StatementListLabelsCorrespond.labelAbsent
      sourceIdentifiersInjective emitted.entryIdentifier
      bodyLabelsCorrespond sourceListEntryAbsent
  have bodyEntryAbsent :
      singleton.clightBody.LabelAbsent emitted.entryLabel := by
    rw [singleton.bodies_eq] at bodyListEntryAbsent
    exact bodyListEntryAbsent singleton.clightBody (by simp)
  have outerLabelsEmpty :
      Clight.StatementList.declaredLabels emitted.clightOuterBefore = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro label
    exact
      (Clight.StatementList.labelAbsent_iff_not_mem_declaredLabels
        label emitted.clightOuterBefore).1
        (emitted.emittedLabelLayout context_eq functionInfo active value
          functionEmission label).2
  have functionBody :
      lowered.function.body =
        Clight.Statement.sourceSeq
          (emitted.clightOuterBefore ++
            Clight.Statement.label emitted.entryLabel
              singleton.clightBody :: []) := by
    have generatedBody :=
      lowerFunction_generatedStart_body emitted.definitionBody
        emitted.parametersLowering emitted.entryIdentifier
        emitted.outerBeforeLowering emitted.bodyLowering
        emitted.functionLowering
    rw [singleton.bodies_eq,
      Clight.Statement.sourceSeq_singleton] at generatedBody
    simpa only using generatedBody
  have occurrence :
      StatementRegion model lowered.function continuation
        continuation.callContinuation singleton.clightBody := by
    simpa [ClightSemantics.Continuation.afterSourceSeq,
      Clight.Statement.sourceSeq] using
        (StatementRegion.ofSourceSeqLabelBody
          (model := model)
          (functionContinuation := continuation)
          (before := emitted.clightOuterBefore)
          (after := [])
          (entryLabel := emitted.entryLabel)
          (body := singleton.clightBody)
          functionBody beforeDisjoint bodyEntryAbsent)
  have basicOccurrence :
      StatementRegion model lowered.function continuation
        continuation.callContinuation
        (Clight.Statement.sourceSeq
          (singleton.lowering.clightBasic ++
            singleton.lowering.clightJoins)) := by
    rw [← singleton.lowering.clightBodyShape]
    exact occurrence
  have combinedLabelsNodup :
      (Clight.StatementList.declaredLabels
        (singleton.lowering.clightBasic ++
          singleton.lowering.clightJoins)).Nodup := by
    rw [← Clight.Statement.declaredLabels_sourceSeq,
      ← singleton.lowering.clightBodyShape]
    exact clightBodyLabelsNodup
  have functionLabelsNodup :
      lowered.function.body.declaredLabels.Nodup := by
    rw [functionBody, Clight.Statement.declaredLabels_sourceSeq,
      Clight.StatementList.declaredLabels_append, outerLabelsEmpty]
    simp only [Clight.StatementList.declaredLabels,
      Clight.Statement.declaredLabels, List.append_nil, List.nil_append,
      List.nodup_cons]
    exact
      ⟨(Clight.Statement.labelAbsent_iff_not_mem_declaredLabels
          emitted.entryLabel singleton.clightBody).1 bodyEntryAbsent,
        clightBodyLabelsNodup⟩
  have splitLabelsNodup :
      (Clight.StatementList.declaredLabels
          singleton.lowering.clightBasic ++
        Clight.StatementList.declaredLabels
          singleton.lowering.clightJoins).Nodup := by
    rw [← Clight.StatementList.declaredLabels_append]
    exact combinedLabelsNodup
  have basicJoinDisjoint :
      LabelInventoriesDisjoint
        (Clight.StatementList.declaredLabels
          singleton.lowering.clightBasic)
        (Clight.StatementList.declaredLabels
          singleton.lowering.clightJoins) :=
    LabelInventoriesDisjoint.of_nodup_append splitLabelsNodup
  exact {
    lowering := {
      surfaceStatements := singleton.lowering.surfaceBasic
      clightStatements := singleton.lowering.clightBasic
      finalState := singleton.lowering.basicFinalState
      emission := singleton.lowering.basicEmission
      lowering := singleton.lowering.basicLowering
    }
    occurrence := basicOccurrence
    functionLabelsNodup := functionLabelsNodup
    joinInitialState := singleton.lowering.basicFinalState
    basicFinalVariableMember := fun _ member => member
    basicFinalStringEntryMember := fun _ member => member
    joinLowering :=
      JoinTailLoweringCertificate.ofEmittedCode
        singleton.lowering
    joinOccurrence :=
      basicOccurrence.sourceSeqSuffix basicJoinDisjoint
    codeLabelsNodup := combinedLabelsNodup
    joinLabelsNodup :=
      (List.nodup_append.mp splitLabelsNodup).2.1
    joinFinalVariableMember := by
      intro item member
      rw [emitted.functionVariables]
      have bodyMember :
          item ∈ emitted.bodyFinalLoweringState.variables := by
        rw [singleton.lowering.finalStateShape]
        exact member
      simpa using bodyMember
    joinFinalStringEntryMember := by
      intro entry member
      rw [emitted.functionStringTable,
        singleton.lowering.finalStateShape]
      exact member
  }

end SingletonEmittedCodeLowering

end CertiLean.EmitC.Simulation
