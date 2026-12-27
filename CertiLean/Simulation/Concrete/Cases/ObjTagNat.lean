/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Header.Inline.ObjTagNatSteps
public import CertiLean.Simulation.Concrete.Call.Module
public import CertiLean.Simulation.Concrete.Cases.ObjTagSlice

/-!
# `lean_obj_tag_nat` under `function_entry1`

Lean 4.37 compiles `T.ctorIdx` of a type with more than one constructor to the extern
`getObjTagNat` (`lean_obj_tag_nat`, lean.h:768, `return lean_box(lean_obj_tag(o));`).
This module proves that the Clight1 table body of `lean_obj_tag_nat`
(`ObjectTagNatClight.objectTagNatFunction`, the clightgen output of lean.h for it) runs to its
return in the concrete CompCert 3.18 model with the `lean_is_scalar` layer
(`IsScalarRuntimeLayer.extend base`), for every program containing the `lean_obj_tag` slice and
the Clight1 `lean_box` (`Clight1ObjectTagNatSlice`), over every injective naming of its C names
under which `lean_obj_tag`, `lean_box` and `lean_object` name the header's function, the header's
`lean_box` and the `lean_object` structure, on two kinds of argument:

* `exists_clight1ObjectTagNatHeapCallee`: on a heap object at offset zero whose `m_tag` byte
  holds `word`, it returns the tagged word of `word.toNat` (`lean_box` of the tag);
* `exists_clight1ObjectTagNatTaggedCallee`: on the tagged word `2 * payload + 1` of a payload
  below `2^32`, it returns its argument.

In both cases the final memory preserves every block of the entry memory.
`exists_clight1ObjectTagNatCallee` joins the two at the world level: on the target value of a
constructor discriminant (`ObjectTagDiscriminant`) related in a world of the source state, whose
case tag (`Value.caseTag?`, the result of `getObjTagNat` in the source) is `sourceTag`, the body
returns the tagged word of `sourceTag`, which the world relates to `.tagged sourceTag`.

The steps are proved once, in any Clight model, in `clight1_objectTagNat_steps` (the call of
`lean_obj_tag` and then of `lean_box` on its result). `exists_clight1ObjectTagNatExecution` runs
them over any parameter and temporaries for any `lean_obj_tag` callee, with
`clight1BoxExecution_nonempty` for `lean_box`; `exists_clight1ObjectTagNatFunctionExecution` is
that at the table body over a naming, and the two callees above instantiate it with the
`lean_obj_tag` callees of `Simulation.Concrete.Cases.ObjTag`. As there, the only assumption is
the `lean_is_scalar` transition of the adapted header (LCF-027).

`clight1ObjectTagNatSlice_of_certificate` discharges the slice for every LP64 program checked
against the replacement runtime header (`InlineRuntimeHeaderClight.build`), with the `lean_box`
identifier of the LP64 context; certify's naming `LP64ClightContext.sourceIdentifier` satisfies
the naming premises (`LP64ClightContext.sourceIdentifier_injective` and `rfl`).

`Source.Model.objectTag?_eq_some` connects the primitive step to the discriminant relation.
`clightCallRun_objectTagNat` executes the body on the one argument retained in C. It does not, by
itself, establish that a compiled caller selects this body or computes its safe Lean definition.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.Clight1.InternalExecution

/--
The program slice of the Clight1 `lean_obj_tag_nat`: the `lean_obj_tag` slice at `ids`, the
Clight1 `lean_box` at `boxIds` as a definition of the program, and the LP64 `lean_object` type
as the structure of `ids`.
-/
structure Clight1ObjectTagNatSlice
    (program : CheckedProgram) (ids : InlineHeaderClight.Identifiers)
    (boxIds : InitializationHeaderClight.Identifiers) : Prop where
  objectTag : Clight1ObjectTagSlice program ids
  boxMember :
    (boxIds.box,
      .function (.internal
        (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds))) ∈
      program.input.definitions
  leanObjectType :
    LP64ClightContext.context.leanObjectType =
      .struct ids.projection.objectComposite Clight.noAttr

/--
The table body of `lean_obj_tag_nat` over a naming `ident` under which `lean_obj_tag`,
`lean_box` and `lean_object` name `objectTag`, `box` and `object` is `objectTagNat` over those
identifiers.
-/
theorem objectTagNatFunction_eq
    {ident : String → Clight.Ident} {objectTag box object : Clight.Ident}
    (objectTagName : ident "lean_obj_tag" = objectTag) (boxName : ident "lean_box" = box)
    (objectName : ident "lean_object" = object) :
    ObjectTagNatClight.objectTagNatFunction ident =
      ObjectTagNatClight.objectTagNat (ident "o") (ident ObjectTagNatClight.tagTemporaryName)
        (ident ObjectTagNatClight.boxTemporaryName) objectTag box object := by
  simp only [ObjectTagNatClight.objectTagNatFunction, objectTagName, boxName, objectName]

section Clight1ObjectTagNat

open LeanObjectTagClight

/--
The Clight1 `lean_obj_tag_nat` of a slice, over its parameter and temporaries, from the entry
memory: the call of `lean_obj_tag` on `objectValue` runs as `objectTagCallee` and returns
`.int tag` (`tag` below `2^32`), and the run returns the tagged word of `tag.toNat`.
-/
theorem exists_clight1ObjectTagNatExecution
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
    (result : Clight.Ident)
    (callerLocals : ClightSemantics.LocalEnvironment (clightModel program (extend base)))
    (callerTemps : ClightSemantics.TempEnvironment (clightModel program (extend base))) :
    ∃ finalMemory,
      Nonempty
          (RuntimeRefinement.InternalCalleeExecution
            (clightModel program (extend base))
            (Laws.Clight1FunctionEntry program (extend base))
            (ObjectTagNatClight.objectTagNat parameter tagTemporary boxTemporary ids.objectTag
              boxIds.box ids.projection.objectComposite)
            objectValue (.long (taggedWord tag.toNat)) result callerLocals callerTemps memory
            finalMemory) ∧
        memory.PreservesExistingBlocks finalMemory := by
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
  exact
    ⟨finalMemory,
      ⟨{ traces := _
         execute := fun caller continuation => (steps (.call (some result) caller callerLocals
           callerTemps continuation)).trans (.single .returnState) }⟩,
      preservation⟩

/--
The table body of `lean_obj_tag_nat` over a naming: `exists_clight1ObjectTagNatExecution` for
`ObjectTagNatClight.objectTagNatFunction ident`, for every injective naming `ident` of its C names
under which `lean_obj_tag`, `lean_box` and `lean_object` name the slice's `lean_obj_tag`,
`lean_box` and `lean_object` structure (so neither function is named `o`, the parameter).
-/
theorem exists_clight1ObjectTagNatFunctionExecution
    (program : CheckedProgram)
    (base : Runtime.Interface)
    {ids : InlineHeaderClight.Identifiers}
    {boxIds : InitializationHeaderClight.Identifiers}
    (slice : Clight1ObjectTagNatSlice program ids boxIds)
    {ident : String → Clight.Ident}
    (injective : Function.Injective ident)
    (objectTagName : ident "lean_obj_tag" = ids.objectTag)
    (boxName : ident "lean_box" = boxIds.box)
    (objectName : ident "lean_object" = ids.projection.objectComposite)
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
                (Clight1Header.objectTagFunction ids) objectValue (.int tag)
                (ident ObjectTagNatClight.tagTemporaryName) locals temps bodyMemory tagMemory) ∧
            bodyMemory.PreservesExistingBlocks tagMemory)
    (result : Clight.Ident)
    (callerLocals : ClightSemantics.LocalEnvironment (clightModel program (extend base)))
    (callerTemps : ClightSemantics.TempEnvironment (clightModel program (extend base))) :
    ∃ finalMemory,
      Nonempty
          (RuntimeRefinement.InternalCalleeExecution
            (clightModel program (extend base))
            (Laws.Clight1FunctionEntry program (extend base))
            (ObjectTagNatClight.objectTagNatFunction ident) objectValue
            (.long (taggedWord tag.toNat)) result callerLocals callerTemps memory finalMemory) ∧
        memory.PreservesExistingBlocks finalMemory := by
  rw [objectTagNatFunction_eq objectTagName boxName objectName]
  exact exists_clight1ObjectTagNatExecution program base slice
    (by rw [← objectTagName]; exact fun same => absurd (injective same) (by decide))
    (by rw [← boxName]; exact fun same => absurd (injective same) (by decide))
    readback objectCast objectTagCallee result callerLocals callerTemps

/--
The Clight1 `lean_obj_tag_nat` on a heap object: for every program with the slice, every naming
as in `exists_clight1ObjectTagNatFunctionExecution`, and every heap object at offset zero whose
`m_tag` byte holds `word`, the table body returns `lean_box(word)`, the tagged word of
`word.toNat`.
-/
theorem exists_clight1ObjectTagNatHeapCallee
    (program : CheckedProgram)
    (base : Runtime.Interface)
    {ids : InlineHeaderClight.Identifiers}
    {boxIds : InitializationHeaderClight.Identifiers}
    (slice : Clight1ObjectTagNatSlice program ids boxIds)
    {ident : String → Clight.Ident}
    (injective : Function.Injective ident)
    (objectTagName : ident "lean_obj_tag" = ids.objectTag)
    (boxName : ident "lean_box" = boxIds.box)
    (objectName : ident "lean_object" = ids.projection.objectComposite)
    {memory : Memory.State}
    {block : Block}
    {word : UInt32}
    (valid : memory.validBlock block)
    (tagRead :
      Memory.dereference signedIntType memory block (Offset.ofInt 4)
        (.bits .i32 .unsigned 24 8) (.int word))
    (result : Clight.Ident)
    (callerLocals : ClightSemantics.LocalEnvironment (clightModel program (extend base)))
    (callerTemps : ClightSemantics.TempEnvironment (clightModel program (extend base))) :
    ∃ finalMemory,
      Nonempty
          (RuntimeRefinement.InternalCalleeExecution
            (clightModel program (extend base))
            (Laws.Clight1FunctionEntry program (extend base))
            (ObjectTagNatClight.objectTagNatFunction ident) (.pointer block Offset.zero)
            (.long (taggedWord word.toNat)) result callerLocals callerTemps memory
            finalMemory) ∧
        memory.PreservesExistingBlocks finalMemory := by
  refine exists_clight1ObjectTagNatFunctionExecution program base slice injective objectTagName
    boxName objectName
    ((Laws.pointerMemory program (extend base)).pointerAssignmentReadback _ _ block Offset.zero)
    (fun _ => rfl) (fun bodyMemory locals temps entryPreservation => ?_) result callerLocals
    callerTemps
  have read := tagRead_preserved valid entryPreservation tagRead
  rw [← UInt32.ofNat_toNat (x := word)] at read
  have callee :=
    exists_clight1ObjectTagHeapCallee program base slice.objectTag
      (entryPreservation.validBlock valid) read (ident ObjectTagNatClight.tagTemporaryName)
      locals temps
  rwa [UInt32.ofNat_toNat] at callee

/--
The Clight1 `lean_obj_tag_nat` on a tagged scalar: for every program with the slice, every
naming as in `exists_clight1ObjectTagNatFunctionExecution`, every payload below `2^32` and every
memory, the table body returns its argument, the tagged word `2 * payload + 1`.
-/
theorem exists_clight1ObjectTagNatTaggedCallee
    (program : CheckedProgram)
    (base : Runtime.Interface)
    {ids : InlineHeaderClight.Identifiers}
    {boxIds : InitializationHeaderClight.Identifiers}
    (slice : Clight1ObjectTagNatSlice program ids boxIds)
    {ident : String → Clight.Ident}
    (injective : Function.Injective ident)
    (objectTagName : ident "lean_obj_tag" = ids.objectTag)
    (boxName : ident "lean_box" = boxIds.box)
    (objectName : ident "lean_object" = ids.projection.objectComposite)
    {payload : Nat}
    (memory : Memory.State)
    (payload_lt_uint32 : payload < UInt32.size)
    (result : Clight.Ident)
    (callerLocals : ClightSemantics.LocalEnvironment (clightModel program (extend base)))
    (callerTemps : ClightSemantics.TempEnvironment (clightModel program (extend base))) :
    ∃ finalMemory,
      Nonempty
          (RuntimeRefinement.InternalCalleeExecution
            (clightModel program (extend base))
            (Laws.Clight1FunctionEntry program (extend base))
            (ObjectTagNatClight.objectTagNatFunction ident)
            (taggedScalarObjectValue (clightModel program (extend base)) payload)
            (taggedScalarObjectValue (clightModel program (extend base)) payload)
            result callerLocals callerTemps memory finalMemory) ∧
        memory.PreservesExistingBlocks finalMemory := by
  have execution :=
    exists_clight1ObjectTagNatFunctionExecution program base slice injective objectTagName
      boxName objectName (memory := memory) (tag := UInt32.ofNat payload)
      (taggedWord_readback program (extend base) ids _) (fun _ => rfl)
      (fun bodyMemory locals temps _ =>
        exists_clight1ObjectTagTaggedCallee program base slice.objectTag bodyMemory
          payload_lt_uint32 _ locals temps)
      result callerLocals callerTemps
  rwa [UInt32.toNat_ofNat_of_lt' payload_lt_uint32] at execution

/--
The Clight1 `lean_obj_tag_nat` on the target value of a constructor discriminant
(`ObjectTagDiscriminant`) related in the current world, the call of `getObjTagNat` on a source
value whose case tag (`Value.caseTag?`) is `sourceTag`: the table body returns the tagged word of
`sourceTag`, which the world relates to the source result `.tagged sourceTag`, with a final memory
that preserves every block of the entry memory. For a tagged scalar this is
`exists_clight1ObjectTagNatTaggedCallee`; for a heap constructor the `m_tag` read and block
validity come from the world's constructor-heap relation and this is
`exists_clight1ObjectTagNatHeapCallee`. Assumes `IsScalarRuntimeLayer.Call` (LCF-027).
-/
theorem exists_clight1ObjectTagNatCallee
    (program : CheckedProgram)
    (base : Runtime.Interface)
    {ids : InlineHeaderClight.Identifiers}
    {boxIds : InitializationHeaderClight.Identifiers}
    (slice : Clight1ObjectTagNatSlice program ids boxIds)
    {ident : String → Clight.Ident}
    (injective : Function.Injective ident)
    (objectTagName : ident "lean_obj_tag" = ids.objectTag)
    (boxName : ident "lean_box" = boxIds.box)
    (objectName : ident "lean_object" = ids.projection.objectComposite)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop}
    {allocation : BlockAllocation}
    {sourceState : Runtime.State}
    {memory : Memory.State}
    (relation : AllocationStateRelation projectionIds reserved allocation sourceState memory)
    {sourceDiscriminant : Runtime.Value}
    {targetValue : Value}
    (valueRelated : allocation.ValueRelation sourceDiscriminant targetValue)
    (discriminant : ObjectTagDiscriminant sourceState sourceDiscriminant)
    {sourceTag : Nat}
    (tagRead : sourceDiscriminant.caseTag? sourceState = some sourceTag)
    (result : Clight.Ident)
    (callerLocals : ClightSemantics.LocalEnvironment (clightModel program (extend base)))
    (callerTemps : ClightSemantics.TempEnvironment (clightModel program (extend base))) :
    allocation.ValueRelation (.tagged sourceTag) (.long (taggedWord sourceTag)) ∧
      ∃ finalMemory,
        Nonempty
            (RuntimeRefinement.InternalCalleeExecution
              (clightModel program (extend base))
              (Laws.Clight1FunctionEntry program (extend base))
              (ObjectTagNatClight.objectTagNatFunction ident) targetValue
              (.long (taggedWord sourceTag)) result callerLocals callerTemps memory
              finalMemory) ∧
          memory.PreservesExistingBlocks finalMemory := by
  have fits : sourceTag < UInt32.size :=
    (exists_clight1ObjectTagCallee program base slice.objectTag relation valueRelated discriminant
      tagRead result callerLocals callerTemps).1
  refine ⟨⟨.tagged sourceTag (Nat.lt_of_lt_of_le fits (by decide)), trivial⟩, ?_⟩
  have representation := valueRelated.representation
  cases discriminant with
  | tagged payload _ =>
      cases Option.some.inj (show some payload = some sourceTag from tagRead)
      cases representation with
      | tagged _ _ =>
          exact exists_clight1ObjectTagNatTaggedCallee program base slice injective objectTagName
            boxName objectName memory fits result callerLocals callerTemps
  | heap address object lookup objectFields usizeFields scalarBytes constructor =>
      have tag_eq : object.header.tag = sourceTag := by
        simpa [CertiLean.Runtime.Value.caseTag?, lookup] using tagRead
      subst tag_eq
      have layout :=
        (relation.constructors address object objectFields usizeFields scalarBytes lookup
          constructor).layout
      cases representation with
      | heap _ =>
          have callee :=
            exists_clight1ObjectTagNatHeapCallee program base slice injective objectTagName
              boxName objectName layout.validBlock layout.tagRead result callerLocals callerTemps
          rwa [UInt32.toNat_ofNat_of_lt' fits] at callee

end Clight1ObjectTagNat

/--
Every LP64 program checked against the replacement runtime header
(`InlineRuntimeHeaderClight.build`) has the `lean_obj_tag_nat` slice for the generated-main
identifiers and the header's `lean_box`, which the LP64 context names `lean_box`.
-/
theorem clight1ObjectTagNatSlice_of_certificate
    {moduleName : Lean.Name}
    {declarationNames : Array Lean.Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certificate :
      CertiLean.EmitC.Program.Certificate
        moduleName declarationNames output resolved runtimeBoundary
        LP64ClightContext.context header main)
    (importedInitializationFunctions : List String)
    (headerBuilt :
      InlineRuntimeHeaderClight.build
          LP64ClightContext.context importedInitializationFunctions =
        .ok header) :
    ∃ boxIds : InitializationHeaderClight.Identifiers,
      LP64ClightContext.sourceIdentifier "lean_box" = boxIds.box ∧
        Clight1ObjectTagNatSlice
          (certificate.lp64_headerCheckedProgram importedInitializationFunctions headerBuilt)
          Program.GeneratedMainInlineHeader.identifiers boxIds := by
  obtain ⟨boxIds, initialization⟩ :=
    InlineRuntimeHeaderClight.initializationBoundaryCertificate_of_build _ _ _ headerBuilt
  have boxIdentifier :
      LP64ClightContext.context.identifier "lean_box" =
        some (LP64ClightContext.sourceIdentifier "lean_box") :=
    rfl
  exact ⟨boxIds, Option.some.inj (boxIdentifier.symm.trans initialization.boxIdentifier_eq),
    { objectTag := clight1ObjectTagSlice_of_certificate certificate
        importedInitializationFunctions headerBuilt
      boxMember := certificate.headerDefinition_mem initialization.boxMember
      leanObjectType := rfl }⟩

/-- A modeled tag read is exactly a constructor discriminant with that case tag. -/
theorem _root_.CertiLean.Source.Model.objectTag?_eq_some {state : CertiLean.Runtime.State}
    {value : CertiLean.Runtime.Value} {tag : Nat} :
    CertiLean.Source.Model.objectTag? state value = some tag ↔
      ObjectTagDiscriminant state value ∧ value.caseTag? state = some tag := by
  constructor
  · intro h
    cases value with
    | tagged payload =>
      simp only [CertiLean.Source.Model.objectTag?] at h
      split at h
      · cases h
        exact ⟨.tagged _ ‹_›, rfl⟩
      · cases h
    | heap address =>
      simp only [CertiLean.Source.Model.objectTag?] at h
      obtain ⟨object, lookup, h⟩ := Option.bind_eq_some_iff.1 h
      split at h
      · cases h
        exact ⟨.heap address object lookup _ _ _ ‹_›, by
          simp [CertiLean.Runtime.Value.caseTag?, lookup]⟩
      · cases h
    | scalar _ => simp [CertiLean.Source.Model.objectTag?] at h
  · rintro ⟨discriminant, caseTag⟩
    cases discriminant with
    | tagged payload fits =>
      simp only [CertiLean.Runtime.Value.caseTag?, Option.some.injEq] at caseTag
      subst caseTag
      simp [CertiLean.Source.Model.objectTag?, fits]
    | heap address object lookup _ _ _ constructor =>
      simp only [CertiLean.Runtime.Value.caseTag?, lookup, Option.map_some,
        Option.some.injEq] at caseTag
      subst caseTag
      simp [CertiLean.Source.Model.objectTag?, lookup, constructor]

/-- The header body executes on the one kept argument and returns the boxed tag without changing the source state. -/
theorem clightCallRun_objectTagNat
    (program : CheckedProgram)
    (base : Runtime.Interface)
    {ids : InlineHeaderClight.Identifiers}
    {boxIds : InitializationHeaderClight.Identifiers}
    (slice : Clight1ObjectTagNatSlice program ids boxIds)
    {ident : String → Clight.Ident}
    (injective : Function.Injective ident)
    (objectTagName : ident "lean_obj_tag" = ids.objectTag)
    (boxName : ident "lean_box" = boxIds.box)
    (objectName : ident "lean_object" = ids.projection.objectComposite)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    {resultTyped : CertiLean.Runtime.Value → Prop}
    {state : CertiLean.Runtime.State}
    {value : CertiLean.Runtime.Value}
    {tag : Nat}
    (tagged : CertiLean.Source.Model.objectTag? state value = some tag)
    (typed : resultTyped (.tagged tag)) :
    ClightCallRun program (extend base) projectionIds
      (ObjectTagNatClight.objectTagNatFunction ident) resultTyped [value] state state
      (.tagged tag) := by
  intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary relation reservedValid argumentsRelation _casted
  obtain ⟨discriminant, tagRead⟩ := CertiLean.Source.Model.objectTag?_eq_some.1 tagged
  cases argumentsRelation with
  | cons valueRelated rest =>
      cases rest
      obtain ⟨resultRelated, finalMemory, ⟨execution⟩, preservation⟩ :=
        exists_clight1ObjectTagNatCallee program base slice injective objectTagName boxName
          objectName relation valueRelated discriminant tagRead temporary callerLocals callerTemps
      obtain ⟨laterAllocation, extension, _, laterRelation⟩ := relation.preserveTarget preservation
      exact ⟨_, finalMemory, laterAllocation, execution.traces,
        execution.execute caller continuation, extension,
        preservation.preservesReservedBlocks reservedValid, laterRelation,
        resultRelated.transport extension, typed⟩

/-- The unary object-tag call preserves every invariant framed by extension of the allocation
world and preservation of existing target blocks at the unchanged source state. -/
theorem clightCallRunAt_objectTagNat
    (program : CheckedProgram)
    (base : Runtime.Interface)
    {ids : InlineHeaderClight.Identifiers}
    {boxIds : InitializationHeaderClight.Identifiers}
    (slice : Clight1ObjectTagNatSlice program ids boxIds)
    {ident : String → Clight.Ident}
    (injective : Function.Injective ident)
    (objectTagName : ident "lean_obj_tag" = ids.objectTag)
    (boxName : ident "lean_box" = boxIds.box)
    (objectName : ident "lean_object" = ids.projection.objectComposite)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {resultTyped : CertiLean.Runtime.Value → Prop}
    {state : CertiLean.Runtime.State}
    {value : CertiLean.Runtime.Value}
    {tag : Nat}
    (keeps : ∀ ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
      ⦃memory laterMemory : Memory.State⦄,
      AllocationStateRelation projectionIds reserved allocation state memory →
        good allocation state memory → allocation.Extends laterAllocation →
          memory.PreservesExistingBlocks laterMemory → good laterAllocation state laterMemory)
    (tagged : CertiLean.Source.Model.objectTag? state value = some tag)
    (typed : resultTyped (.tagged tag)) :
    ClightCallRunAt good program (extend base) projectionIds
      (ObjectTagNatClight.objectTagNatFunction ident) resultTyped [value] state state
      (.tagged tag) := by
  intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary relation holds reservedValid argumentsRelation _casted
  obtain ⟨discriminant, tagRead⟩ := CertiLean.Source.Model.objectTag?_eq_some.1 tagged
  cases argumentsRelation with
  | cons valueRelated rest =>
      cases rest
      obtain ⟨resultRelated, finalMemory, ⟨execution⟩, preservation⟩ :=
        exists_clight1ObjectTagNatCallee program base slice injective objectTagName boxName
          objectName relation valueRelated discriminant tagRead temporary callerLocals callerTemps
      obtain ⟨laterAllocation, extension, _, laterRelation⟩ := relation.preserveTarget preservation
      exact ⟨_, finalMemory, laterAllocation, execution.traces,
        execution.execute caller continuation, extension,
        preservation.preservesReservedBlocks reservedValid, laterRelation,
        keeps relation holds extension preservation, resultRelated.transport extension, typed⟩

end CertiLean.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer
