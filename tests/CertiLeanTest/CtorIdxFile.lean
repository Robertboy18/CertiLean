/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Program.Certificate.FunctionMember
import CertiLean.EndToEnd.Evaluation.Assembly
import CertiLeanTest.CtorIdxLowering

/-! # The translation unit of a constructor index -/

namespace CertiLeanTest.CtorIdxFile

open CertiLean.EmitC CertiLean.CompCert.V318 CtorIdxLowering

private abbrev context := LP64ClightContext.context

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

private theorem file_succeeds : (ToClight.lowerTranslationUnit context toneFile).toOption.isSome :=
  by decide +kernel

private theorem ok_of_some {ε α : Type} (result : Except ε α) (succeeds : result.toOption.isSome) :
    result = .ok (result.toOption.get succeeds) := by
  cases result with
  | error => cases succeeds
  | ok => rfl

/-- The full non-Windows unit, including the generated initialization sections. -/
def fileUnit : ToClight.LoweredTranslationUnit :=
  (ToClight.lowerTranslationUnit context toneFile).toOption.get file_succeeds

theorem file_lowered : ToClight.lowerTranslationUnit context toneFile = .ok fileUnit :=
  ok_of_some _ file_succeeds

theorem section_prefix : ∃ suffix, toneFile.items = toneSection.items ++ suffix :=
  ⟨toneFile.items.drop toneSection.items.length, by with_unfolding_all rfl⟩

theorem wrapper_mem : (ByteTagCaller.lp64Ids.wrapper,
    .function (.internal (OriginalImmediateHeader.wrapperFunction ByteTagCaller.lp64Ids))) ∈
    fileUnit.definitions := by
  obtain ⟨suffix, prefix_eq⟩ := section_prefix
  have belongs : .functionDeclaration toneWrapper ∈ toneFile.items := by
    rw [prefix_eq]; exact List.mem_append_left suffix enum_wrapper_mem
  obtain ⟨definition, equality, member⟩ := ToClight.lowerTranslationUnit_functionDeclaration_mem
    context belongs (by decide +kernel) file_lowered
  rw [enum_wrapper_lowering] at equality
  exact (Except.ok.inj equality) ▸ member

theorem caller_mem : (LP64ClightContext.sourceIdentifier toneBody.name,
    .function (.internal toneFunction)) ∈ fileUnit.definitions := by
  obtain ⟨suffix, prefix_eq⟩ := section_prefix
  have belongs : .functionDefinition toneBody ∈ toneFile.items := by
    rw [prefix_eq]; exact List.mem_append_left suffix enum_body_mem
  apply (ToClight.lowerTranslationUnit_functionDefinition_mem context belongs file_lowered).function_mem rfl
  intro table
  with_unfolding_all rfl

/-- Every successful assembly exports the actual C caller at its offset-zero function pointer,
independently of whether the program header implements its callees. -/
theorem caller_exported {header : Program.HeaderBoundary}
    {strings : Program.StringGlobalOrder fileUnit.stringGlobals} {main : Clight.Ident}
    {program : Clight.ProgramInput}
    (assembled : Program.assemble context header fileUnit strings main = .ok program) :
    LP64ClightContext.sourceIdentifier toneBody.name ∈ program.publicNames ∧ ∃ block,
      (Concrete.Global.ofProgram program).findSymbol (LP64ClightContext.sourceIdentifier toneBody.name) =
        some block ∧ (Concrete.Global.ofProgram program).findFunction (.pointer block Concrete.Offset.zero) =
        some (.internal toneFunction) :=
  Program.assemble_exportedFunction_resolution (by decide +kernel) caller_mem assembled

/-- In any successful assembly of this file, the caller identified in the globals is
the one that returns each enum's tagged index, using only internal header calls. -/
theorem enum_assembled_returns {base : Program.HeaderBoundary}
    {strings : Program.StringGlobalOrder fileUnit.stringGlobals} {main : Clight.Ident}
    {program : Concrete.CheckedProgram}
    (boxed : (ByteTagCaller.lp64Ids.release.box.box, .function (.internal
      (Clight1.InitializationHeader.boxFunction context ByteTagCaller.lp64Ids.release.box))) ∈
      base.definitions)
    (assembled : Program.assemble context (OriginalImmediateHeader.extend base ByteTagCaller.lp64Ids)
      fileUnit strings main = .ok program.input) :
    (LP64ClightContext.sourceIdentifier toneBody.name, .function (.internal toneFunction)) ∈
      program.input.definitions ∧
    ∀ value : Tone, CertiLean.EndToEnd.Returns program toneFunction [.uint8 value.ctorIdx.toUInt8]
      (.uint64 (Concrete.Runtime.taggedWord value.ctorIdx)) :=
  ⟨Program.assemble_loweredDefinition_mem _ _ _ _ _ _ caller_mem assembled,
    enum_returns (Program.assemble_definitionNamesNodup _ _ _ _ _ _ assembled)
      (OriginalImmediateHeader.required_mem_of_assemble boxed wrapper_mem assembled)⟩

private def cfg := CertiLean.EndToEnd.Config.lp64OriginalImmediate toneInitializers
private def linked := (cfg.link fileUnit).toOption.get (by decide +kernel)

/-- The program assembled from this file and its recorded initializers, after layout checking. -/
def enumProgram : Concrete.CheckedProgram := linked.program

/-- Calls through the file's exported symbol return the Lean constructor index. The program,
its checked layout and all its internal callees are determined by the recorded file. -/
theorem enum_export_returns :
    LP64ClightContext.sourceIdentifier toneBody.name ∈ enumProgram.input.publicNames ∧ ∃ block,
      (Concrete.Global.ofProgram enumProgram.input).findSymbol (LP64ClightContext.sourceIdentifier toneBody.name) =
        some block ∧ (Concrete.Global.ofProgram enumProgram.input).findFunction (.pointer block Concrete.Offset.zero) =
        some (.internal toneFunction) ∧ ∀ value : Tone,
          CertiLean.EndToEnd.Returns enumProgram toneFunction [.uint8 value.ctorIdx.toUInt8]
            (.uint64 (Concrete.Runtime.taggedWord value.ctorIdx)) := by
  obtain ⟨publicName, block, symbol, body⟩ := caller_exported linked.assemble_eq
  refine ⟨publicName, block, symbol, body, ?_⟩
  exact enum_returns (Program.assemble_definitionNamesNodup _ _ _ _ _ _ linked.assemble_eq)
    (OriginalImmediateHeader.required_mem_of_build linked.header_eq
      ByteTagCaller.lp64Ids_eq wrapper_mem linked.assemble_eq)

end CertiLeanTest.CtorIdxFile
