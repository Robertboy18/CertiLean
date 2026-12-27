/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Header.Inline.ObjTagNatSteps
public import CertiLean.Runtime.Header.Inline.Original.Box
public import CertiLean.Runtime.Header.Inline.Original.ObjectTag

/-!
# The Clight1 `lean_obj_tag_nat` on an immediate

`lean_obj_tag_nat(o)` of Lean 4.37's `lean.h` returns `lean_box(lean_obj_tag(o))`.

* `ObjectTagNatClight.ImmediateSlice`: the premises in one program: a 64-bit target, the
  `lean_object` type of the context, distinct definition names, the internal `lean_is_scalar` of
  the unmodified header, the Clight1 `lean_unbox`, `lean_obj_tag` and `lean_box` among the
  definitions, and the separation of the `lean_obj_tag` parameter from its three temporaries and
  from `lean_is_scalar` and `lean_unbox`.
* `ImmediateSlice.boxTypeEq`: the Clight1 `lean_box` then has the type `lean_object *(unsigned long)`
  (`boxType`) of the `lean_box` call in `objectTagNat`.
* `immediate_steps`: under an `ImmediateSlice`, the call of the Clight1 `lean_obj_tag_nat`
  (`objectTagNat`) on the tagged word of `payload < 2 ^ 63` returns
  `taggedWord (UInt32.ofNat payload).toNat`, the boxed low 32 bits of the payload, in 31 silent
  steps, for every runtime interface and continuation, and keeps every existing block. It also
  assumes that the parameter of the wrapper differs from the names of its two callees.
-/

@[expose] public section

namespace CertiLean.EmitC.ObjectTagNatClight

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open GeneratedMain

/-- Global definitions and local naming for the original LP64 wrapper and its two subcalls. -/
structure ImmediateSlice (program : CheckedProgram) (context : ToClight.Context)
    (ids : InlineHeaderClight.Identifiers) (boxIds : InitializationHeaderClight.Identifiers)
    (scalarParameter : Clight.Ident) : Prop where
  width : context.target.pointerBits = 64
  objectType : context.leanObjectType = .struct ids.projection.objectComposite Clight.noAttr
  names : (program.input.definitions.map Prod.fst).Nodup
  scalarMember : (ids.isScalar, .function (.internal
    (OriginalScalarClight.function scalarParameter ids.projection.objectComposite))) ∈
    program.input.definitions
  unboxMember : (ids.unbox, .function (.internal (Clight1Header.unboxFunction ids))) ∈
    program.input.definitions
  tagMember : (ids.objectTag, .function (.internal (Clight1Header.objectTagFunction ids))) ∈
    program.input.definitions
  boxMember : (boxIds.box, .function (.internal (Clight1.InitializationHeader.boxFunction
    context boxIds))) ∈ program.input.definitions
  parameterScalar : ids.projection.objectParameter ≠ ids.isScalarTemporary
  parameterPtrTag : ids.projection.objectParameter ≠ ids.pointerTagTemporary
  parameterUnbox : ids.projection.objectParameter ≠ ids.unboxTemporary
  scalarUnshadowed : ids.isScalar ≠ ids.projection.objectParameter
  unboxUnshadowed : ids.unbox ≠ ids.projection.objectParameter

/-- The LP64 box definition has the size-to-object ABI used by both call sites. -/
theorem ImmediateSlice.boxTypeEq {program context ids boxIds scalarParameter}
    (slice : ImmediateSlice program context ids boxIds scalarParameter) :
    ClightSemantics.fundefType (.internal (Clight1.InitializationHeader.boxFunction context boxIds)) =
      boxType ids.projection.objectComposite := by
  change Clight.CType.function [InitializationHeaderClight.sizeType context]
    (ToClight.pointerType context.leanObjectType) _ = _
  simp [InitializationHeaderClight.sizeType, slice.width, slice.objectType, boxType,
    ToClight.pointerType, UIntHeaderClight.objectPointer, ScalarClight.uint64Type]
  rfl

/-- The original `lean_obj_tag_nat` reboxes the low 32 bits of an immediate payload. -/
theorem immediate_steps {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {context : ToClight.Context} {ids : InlineHeaderClight.Identifiers}
    {boxIds : InitializationHeaderClight.Identifiers} {scalarParameter : Clight.Ident}
    (slice : ImmediateSlice program context ids boxIds scalarParameter)
    (parameter tagTemporary boxTemporary : Clight.Ident)
    (tagUnshadowed : ids.objectTag ≠ parameter) (boxUnshadowed : boxIds.box ≠ parameter)
    (payload : Nat) (bound : payload < 2 ^ 63) (initial : Memory.State) :
    ∃ final, initial.PreservesExistingBlocks final ∧ ∀ continuation,
      ClightSemantics.Steps (clightModel program runtime)
        (ClightSemantics.FunctionEntry1 (clightModel program runtime) (allocator program runtime))
        (.calling (.internal (objectTagNat parameter tagTemporary boxTemporary ids.objectTag
          boxIds.box ids.projection.objectComposite)) [.long (Concrete.Runtime.taggedWord payload)]
          continuation initial)
        (List.replicate 31 runtime.emptyTrace)
        (.returning (.long (Concrete.Runtime.taggedWord (UInt32.ofNat payload).toNat))
          continuation.callContinuation final) := by
  let fn := objectTagNat parameter tagTemporary boxTemporary ids.objectTag boxIds.box
    ids.projection.objectComposite
  let word := Concrete.Runtime.taggedWord payload
  let tag := UInt32.ofNat payload
  let widened := Concrete.Runtime.Clight1Literal.widenedUInt32 tag
  have parameters : fn.parameters = [(parameter, ids.projection.objectPointerType)] := rfl
  have variables : fn.variables = [] := rfl
  obtain ⟨locals, temps, bodyMemory, entry⟩ := Laws.functionEntry_nonempty program runtime fn
    [.long word] initial (by simp [parameters, variables])
    (by simp only [parameters, List.mem_singleton]; rintro _ rfl; exact .pointer _ _) rfl
  obtain ⟨_, lookup, load⟩ := entry.singletonParameterDereference parameters rfl
    ((Laws.byValueAssignment program runtime).byValueReadback (.pointer _ _) (fun _ => rfl))
  let resolveTag := (Laws.globalEnvironment program runtime bodyMemory).resolveFunctionMember
    slice.names slice.tagMember locals
    (entry.localAbsent (by simpa [parameters, variables] using tagUnshadowed))
  obtain ⟨tagMemory, tagFrame, tagRun⟩ := Clight1Execution.ObjectTag.objectTag_tagged_steps
    (program := program) (runtime := runtime) ids scalarParameter slice.parameterScalar
    slice.parameterPtrTag slice.parameterUnbox slice.scalarUnshadowed slice.unboxUnshadowed
    slice.names slice.scalarMember slice.unboxMember payload bound bodyMemory
  let resolveBox := (Laws.globalEnvironment program runtime tagMemory).resolveFunctionMember
    slice.names slice.boxMember locals
    (entry.localAbsent (by simpa [parameters, variables] using boxUnshadowed))
  obtain ⟨boxMemory, boxFrame, boxRun⟩ := Clight1.InitializationHeader.box_word_steps
    (program := program) (runtime := runtime) context slice.width boxIds widened tagMemory
  obtain ⟨final, free, frame⟩ := Memory.functionEntry_freeLocalsAfterPreservation program runtime
    entry (tagFrame.trans boxFrame)
  rw [show widened.toNat = tag.toNat from Concrete.Runtime.Clight1Literal.widenedUInt32_toNat _]
    at boxRun
  refine ⟨final, frame, ?_⟩
  exact Concrete.Runtime.IsScalarRuntimeLayer.clight1_objectTagNat_steps
    (function := fn) (tagValue := Value.int tag) (boxArgument := Value.long widened)
    (boxedValue := Value.long (Concrete.Runtime.taggedWord tag.toNat)) rfl entry
    (fun _ => .cons (.lvalue (.local lookup) load) rfl .nil) rfl resolveTag.evaluation
    resolveTag.findFunction rfl (fun _ => (tagRun _).trans (.single .returnState)) rfl
    (fun current => slice.boxTypeEq ▸ resolveBox.evaluation current) resolveBox.findFunction slice.boxTypeEq
    rfl (fun _ => (boxRun _).trans (.single .returnState)) rfl free

end CertiLean.EmitC.ObjectTagNatClight
