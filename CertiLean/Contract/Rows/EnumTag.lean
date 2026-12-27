/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Closing
public import CertiLean.Runtime.Header.Inline.Original.Box
public import CertiLean.Simulation.Concrete.Cases.ObjTagNat
public import CertiLean.Simulation.Concrete.Layers.Includes

/-!
# Exact box and object-tag calls on immediate values

These rows prove complete returning calls of the header bodies used by the recorded enum
comparisons. The object-tag row uses the existing adapted scalar-test layer. Its explicit slice
keeps global membership, unique names, checked object layout and identifier separation; its
caller still checks the exact wrapper body, function type, arguments and absence of shadowing.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.EnumTag

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.Clight1.InternalExecution
open CertiLean.Runtime.Header.Inline
open CertiLean.EndToEnd

/-- The initialization identifiers of the pinned LP64 header. -/
def boxIds : InitializationHeaderClight.Identifiers :=
  ((RuntimeHeaderClight.identifiers LP64ClightContext.context).toOption).get (by decide +kernel)

/-- The internal box body selected by the instruction node. -/
def boxFunction : Clight.Function :=
  Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds

/-- Boxing the byte after the C argument conversion returns its exact immediate representation. -/
theorem box_computes (program : CheckedProgram) (runtime : Runtime.Interface) (byte : UInt8) :
    Computes program runtime boxFunction
      [.long (Clight1Literal.widenedUInt32 byte.toUInt32)] (.long (taggedWord byte.toNat)) := by
  intro initial
  obtain ⟨final, frame, run⟩ := Clight1.InitializationHeader.box_word_steps
    (program := program) (runtime := runtime) LP64ClightContext.context rfl boxIds
      (Clight1Literal.widenedUInt32 byte.toUInt32) initial
  refine ⟨final, frame, fun continuation => ⟨[runtime.emptyTrace, runtime.emptyTrace], ?_⟩⟩
  simpa only [boxFunction, Laws.Clight1FunctionEntry, Clight1Literal.widenedUInt32_toNat,
    UInt8.toNat_toUInt32] using run continuation

/- The wrapper step proof is retained up to its whole-call return, before adding the separate
caller return-state transition used by `exists_clight1ObjectTagNatExecution`. -/
private theorem whole_run
    (program : CheckedProgram)
    (base : Runtime.Interface)
    {ids : InlineHeaderClight.Identifiers}
    {boxIds : InitializationHeaderClight.Identifiers}
    (slice : Clight1ObjectTagNatSlice program ids boxIds)
    {parameter tagTemporary boxTemporary : Clight.Ident}
    (objectTag_ne : ids.objectTag ≠ parameter)
    (box_ne : boxIds.box ≠ parameter)
    {objectValue : Value}
    {memory : Memory.State}
    {tag : UInt32}
    (readback :
      ClightSemantics.AssignmentReadback (clightModel program (extend base))
        (InlineHeaderClight.objectTagIdentifiers ids).objectPointerType objectValue)
    (objectCast :
      ∀ castMemory : Memory.State,
        (clightModel program (extend base)).cast objectValue (InlineHeaderClight.objectTagIdentifiers ids).objectPointerType
            (InlineHeaderClight.objectTagIdentifiers ids).objectPointerType castMemory =
          some objectValue)
    (objectTagCallee :
      ∀ (bodyMemory : Memory.State)
        (locals : ClightSemantics.LocalEnvironment (clightModel program (extend base)))
        (temps : ClightSemantics.TempEnvironment (clightModel program (extend base))),
        memory.PreservesExistingBlocks bodyMemory →
        ∃ tagMemory,
          Nonempty
              (RuntimeRefinement.InternalCalleeExecution
                (clightModel program (extend base))
                (Laws.Clight1FunctionEntry program (extend base))
                (Clight1Header.objectTagFunction ids) objectValue (.int tag) tagTemporary
                locals temps bodyMemory tagMemory) ∧
            bodyMemory.PreservesExistingBlocks tagMemory)
    : ∃ finalMemory, memory.PreservesExistingBlocks finalMemory ∧ ∀ continuation,
      ∃ traces, ClightSemantics.Steps (clightModel program (extend base))
        (Laws.Clight1FunctionEntry program (extend base))
        (.calling (.internal (ObjectTagNatClight.objectTagNat parameter tagTemporary boxTemporary
          ids.objectTag boxIds.box ids.projection.objectComposite)) [objectValue] continuation memory)
        traces (.returning (.long (taggedWord tag.toNat)) continuation.callContinuation finalMemory) := by
  obtain ⟨locals, temps, bodyMemory, entry⟩ :=
    Laws.GeneratedMain.Clight1Execution.Entry.unary_nonempty program (extend base)
      (ObjectTagNatClight.objectTagNat parameter tagTemporary boxTemporary ids.objectTag
        boxIds.box ids.projection.objectComposite)
      parameter (InlineHeaderClight.objectTagIdentifiers ids).objectPointerType objectValue memory rfl rfl (.pointer _ _)
  have entryPreservation : memory.PreservesExistingBlocks bodyMemory :=
    Memory.functionEntry_preservesExistingBlocks program (extend base) entry
  let argument := Laws.GeneratedMain.Clight1Execution.Parameters.singleton entry rfl readback
  obtain ⟨tagMemory, ⟨tagCallee⟩, tagPreservation⟩ :=
    objectTagCallee bodyMemory locals temps entryPreservation
  obtain ⟨boxMemory, ⟨boxExecution⟩, boxPreservation⟩ :=
    clight1BoxExecution_nonempty program (extend base) boxIds
      (Clight1Literal.widenedUInt32 tag) tagMemory
  obtain ⟨finalMemory, freeLocals, preservation⟩ :=
    Memory.functionEntry_freeLocalsAfterPreservation program (extend base) entry
      (tagPreservation.trans boxPreservation)
  have localAbsent :
      ∀ identifier, identifier ≠ parameter → locals identifier = none := by
    intro identifier distinct
    apply entry.localAbsent
    simpa [ObjectTagNatClight.objectTagNat] using distinct
  let objectTagResolution :=
    ((Laws.globalEnvironment program (extend base) bodyMemory).toProgramGlobalEnvironment
        slice.objectTag.namesNodup).resolveInternal locals ids.objectTag
      (ObjectTagNatClight.objectTagType ids.projection.objectComposite)
      (Clight1Header.objectTagFunction ids) (localAbsent _ objectTag_ne) rfl
      slice.objectTag.objectTagMember
  have boxFunctionType :
      ClightSemantics.functionType
          (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds) =
        ObjectTagNatClight.boxType ids.projection.objectComposite := by
    rw [Clight1.InitializationHeader.boxFunction_type]
    show Clight.CType.function [InitializationHeaderClight.sizeType LP64ClightContext.context]
      (.pointer LP64ClightContext.context.leanObjectType Clight.noAttr)
      Clight.defaultCallingConvention = _
    rw [slice.leanObjectType]
    rfl
  let boxResolution :=
    ((Laws.globalEnvironment program (extend base) tagMemory).toProgramGlobalEnvironment
        slice.objectTag.namesNodup).resolveInternal locals boxIds.box
      (ObjectTagNatClight.boxType ids.projection.objectComposite)
      (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds)
      (localAbsent _ box_ne) boxFunctionType slice.boxMember
  have returnCast :
      (clightModel program (extend base)).cast
          (.long (boxTaggedWord (Clight1Literal.widenedUInt32 tag)))
          (UIntHeaderClight.objectPointer ids.projection.objectComposite)
          (UIntHeaderClight.objectPointer ids.projection.objectComposite) boxMemory =
        some (.long (taggedWord tag.toNat)) := by
    rw [Clight1Literal.boxTaggedWord_widenedUInt32]
    rfl
  have steps :=
    clight1_objectTagNat_steps
      (function :=
        ObjectTagNatClight.objectTagNat parameter tagTemporary boxTemporary ids.objectTag
          boxIds.box ids.projection.objectComposite)
      (tagValue := Value.int tag) (boxArgument := Value.long (Clight1Literal.widenedUInt32 tag))
      (boxedValue := Value.long (boxTaggedWord (Clight1Literal.widenedUInt32 tag)))
      (resultValue := Value.long (taggedWord tag.toNat))
      rfl entry (fun _ => argument.singletonArgument (objectCast bodyMemory)) rfl
      objectTagResolution.evaluation objectTagResolution.findFunction rfl
      (fun continuation => tagCallee.execute _ continuation) rfl boxResolution.evaluation
      boxResolution.findFunction boxFunctionType rfl
      (fun continuation =>
        boxExecution.steps _ boxTemporary locals (temps.set tagTemporary (.int tag))
          continuation)
      returnCast freeLocals
  exact ⟨finalMemory, preservation, fun continuation => ⟨_, steps continuation⟩⟩

/-- The identity function describing the returned tagged payload, without a heap claim. -/
def tagPayload (payload : Nat) : Nat := payload

/-- The exact wrapper preserves an immediate payload below the width of its UInt32 tag read. -/
theorem tagged_computes (program : CheckedProgram) (runtime : Runtime.Interface)
    (slice : Clight1ObjectTagNatSlice program Program.GeneratedMainInlineHeader.identifiers boxIds)
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    (payload : Nat) (fits : payload < UInt32.size) :
    Computes program runtime (ObjectTagNatClight.objectTagNatFunction LP64ClightContext.sourceIdentifier)
      [.long (taggedWord payload)] (.long (taggedWord payload)) := by
  rw [← IsScalarRuntimeLayer.extend_eq_of_includes isScalar]
  intro memory
  have run := whole_run program runtime slice
    (parameter := LP64ClightContext.sourceIdentifier "o")
    (tagTemporary := LP64ClightContext.sourceIdentifier ObjectTagNatClight.tagTemporaryName)
    (boxTemporary := LP64ClightContext.sourceIdentifier ObjectTagNatClight.boxTemporaryName)
    (by exact LP64ClightContext.sourceIdentifier_injective.ne (by decide))
    (by exact LP64ClightContext.sourceIdentifier_injective.ne (by decide))
    (objectValue := .long (taggedWord payload)) (memory := memory) (tag := UInt32.ofNat payload)
    (taggedWord_readback program (extend runtime) _ _) (fun _ => rfl)
    (fun bodyMemory locals temps _ =>
      exists_clight1ObjectTagTaggedCallee program runtime slice.objectTag bodyMemory fits _ locals temps)
  rw [objectTagNatFunction_eq (objectTag := Program.GeneratedMainInlineHeader.identifiers.objectTag)
    (box := boxIds.box) (object := Program.GeneratedMainInlineHeader.identifiers.projection.objectComposite)
    rfl rfl rfl]
  simpa only [UInt32.toNat_ofNat_of_lt' fits] using run

/-- The inline-closure header supplies the complete object-tag slice of this checked input.
The lowered wrapper is checked separately by the call node. -/
theorem input_slice (input : Closing.Input) (inline : input.inlineClosure = true)
    (names : (input.program.input.definitions.map Prod.fst).Nodup) :
    Clight1ObjectTagNatSlice input.program Program.GeneratedMainInlineHeader.identifiers boxIds := by
  have built := input.inlineHeader_build_eq inline
  have sameProgram : input.program = input.programCertificate.lp64_headerCheckedProgram [] built :=
    CheckedProgram.eq_of_input rfl
  have tagSlice : Clight1ObjectTagSlice input.program Program.GeneratedMainInlineHeader.identifiers :=
    sameProgram ▸ clight1ObjectTagSlice_of_certificate input.programCertificate [] built
  obtain ⟨actual, init⟩ := InlineRuntimeHeaderClight.initializationBoundaryCertificate_of_build _ _ _ built
  have idEq : actual.box = boxIds.box := Option.some.inj init.boxIdentifier_eq.symm
  have paramEq : actual.boxParameter = boxIds.boxParameter := Option.some.inj init.boxParameterIdentifier_eq.symm
  have same : Clight1.InitializationHeader.boxFunction LP64ClightContext.context actual = boxFunction := by
    unfold boxFunction Clight1.InitializationHeader.boxFunction InitializationHeaderClight.boxFunction
      InitializationHeaderClight.boxExpression
    rw [paramEq]
  have member := init.boxMember
  rw [idEq, same] at member
  exact ⟨{ tagSlice with namesNodup := names }, input.programCertificate.headerDefinition_mem member, rfl⟩

end CertiLean.Tactic.Header.EnumTag
