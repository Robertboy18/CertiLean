/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Main.Program

/-!
# Concrete generated-main helpers

The concrete Clight1 executions of the helpers generated `main` calls: their entry
states and parameter reads, the inline wrappers, the object-tag helpers and the
projection helpers, also in represented form.
-/

/-!
## Concrete entry for generated-main Clight1 helpers

The allocated Clight1 entry state of the inline helpers used by the exact
generated-main path. The fixed helper declarations have only by-value
parameters and no source locals, so entry follows from the general concrete
allocation and parameter-binding theorem: `unary_nonempty` for a helper with
one parameter (its callers pass the helper, `rfl` for its parameter and
variable lists, and the by-value proof of the parameter type) and
`binary_nonempty` for two distinct parameters, whose instance at
`lean_ctor_get` is `objectGet_nonempty`.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Entry

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC
open LeanCodegen.EmitC.GeneratedMain

/-- Construct entry for a helper with one by-value parameter and no locals. -/
theorem unary_nonempty
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (function : Clight.Function)
    (identifier : Clight.Ident)
    (type : Clight.CType)
    (value : Value)
    (initialMemory : Memory.State)
    (parameters_eq : function.parameters = [(identifier, type)])
    (variables_eq : function.variables = [])
    (byValue : ClightSemantics.ByValueType type) :
    ∃ locals temps bodyMemory,
      Clight1FunctionEntry program runtime function [value]
        initialMemory locals temps bodyMemory := by
  apply functionEntry_nonempty program runtime
  · simp [parameters_eq, variables_eq]
  · intro parameter member
    rw [parameters_eq] at member
    have parameter_eq : parameter = (identifier, type) := by
      simpa using member
    rw [parameter_eq]
    exact byValue
  · rw [parameters_eq]
    change 1 = 1
    rfl

/-- Construct entry for a helper with two distinct by-value parameters. -/
theorem binary_nonempty
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (function : Clight.Function)
    (firstIdentifier secondIdentifier : Clight.Ident)
    (firstType secondType : Clight.CType)
    (firstValue secondValue : Value)
    (initialMemory : Memory.State)
    (parameters_eq :
      function.parameters = [
        (firstIdentifier, firstType),
        (secondIdentifier, secondType)
      ])
    (variables_eq : function.variables = [])
    (identifiers_ne : firstIdentifier ≠ secondIdentifier)
    (firstByValue : ClightSemantics.ByValueType firstType)
    (secondByValue : ClightSemantics.ByValueType secondType) :
    ∃ locals temps bodyMemory,
      Clight1FunctionEntry program runtime function
        [firstValue, secondValue]
        initialMemory locals temps bodyMemory := by
  apply functionEntry_nonempty program runtime
  · simp [parameters_eq, variables_eq, identifiers_ne]
  · intro parameter member
    rw [parameters_eq] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact firstByValue
    · exact secondByValue
  · rw [parameters_eq]
    change 2 = 2
    rfl

/-- Entry exists for the exact `lean_ctor_get` helper. -/
theorem objectGet_nonempty
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (objectValue indexValue : Value)
    (initialMemory : Memory.State) :
    ∃ locals temps bodyMemory,
      Clight1FunctionEntry program runtime
        (Clight1Header.objectGetFunction ids)
        [objectValue, indexValue]
        initialMemory locals temps bodyMemory := by
  apply binary_nonempty program runtime
  · rfl
  · rfl
  · apply Program.GeneratedMainInlineHeader.sourceIdentifier_ne
    decide
  · exact .pointer _ _
  · exact .int _ _ _

end LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Entry

/-!
## Concrete Clight1 inline-wrapper closure

These constructors close the exact source-stage inline wrappers called by
generated `main`. Each nested helper execution is paired with concrete
caller-block preservation, which is sufficient to derive the wrapper's exact
local cleanup.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Inline

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Clight1.InternalExecution
open LeanCodegen.EmitC.GeneratedMain
open LeanCodegen.EmitC.GeneratedMain.Clight1Execution.Inline

/-- Close exact source-stage execution of `lean_unbox_uint32`. -/
theorem unboxUInt32WithCleanup
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    {ids : InlineHeaderClight.Identifiers}
    {objectValue unboxedValue resultValue wordSizeValue : Value}
    {initialMemory bodyMemory callMemory : Memory.State}
    (locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime))
    (temps :
      ClightSemantics.TempEnvironment (clightModel program runtime))
    (entry :
      Clight1FunctionEntry program runtime
        (Clight1Header.unboxUInt32Function ids) [objectValue]
        initialMemory locals temps bodyMemory)
    (wordSizeComparison :
      (clightModel program runtime).binary .equal
          ((clightModel program runtime).sizeValue
            ((clightModel program runtime).sizeOf
              RuntimeHeaderClight.voidPointerType))
          LeanObjectTagClight.uint64Type
          ((clightModel program runtime).intValue (UInt32.ofNat 4))
          LeanObjectTagClight.signedIntType bodyMemory =
        some wordSizeValue)
    (wordSizeTestFalse :
      (clightModel program runtime).boolValue wordSizeValue
          LeanObjectTagClight.signedIntType bodyMemory =
        some false)
    (parameter :
      LocalRead (clightModel program runtime) locals bodyMemory
        ids.projection.objectParameter
        (InlineHeaderClight.objectPointerType ids) objectValue)
    (argumentCast :
      (clightModel program runtime).cast objectValue
          (InlineHeaderClight.objectPointerType ids)
          (InlineHeaderClight.objectPointerType ids) bodyMemory =
        some objectValue)
    (classify :
      (clightModel program runtime).classifyFunction
          (InlineHeaderClight.functionExpression
            ids ids.unbox LeanObjectTagClight.uint64Type).typeOf =
        some
          ([InlineHeaderClight.objectPointerType ids],
            LeanObjectTagClight.uint64Type,
            Clight.defaultCallingConvention))
    (resolution :
      InternalFunctionResolution (clightModel program runtime)
        locals bodyMemory ids.unbox
        (InlineHeaderClight.unaryFunctionType
          ids LeanObjectTagClight.uint64Type)
        (Clight1Header.unboxFunction ids))
    (unbox :
      RuntimeRefinement.InternalCalleeExecution
        (clightModel program runtime)
        (Clight1FunctionEntry program runtime)
        (Clight1Header.unboxFunction ids)
        objectValue unboxedValue ids.secondCallTemporary
        locals temps bodyMemory callMemory)
    (returnCast :
      (clightModel program runtime).cast unboxedValue
          LeanObjectTagClight.uint64Type
          LeanObjectTagClight.uint32Type callMemory =
        some resultValue)
    (unboxPreservation :
      bodyMemory.PreservesExistingBlocks callMemory) :
    ∃ finalMemory,
      Nonempty
          (UnboxUInt32Execution
            (clightModel program runtime)
            (Clight1FunctionEntry program runtime)
            ids objectValue unboxedValue resultValue
            initialMemory bodyMemory callMemory finalMemory) ∧
        initialMemory.PreservesExistingBlocks finalMemory := by
  apply
    executionWithCleanup program runtime entry unboxPreservation
      (fun finalMemory =>
        UnboxUInt32Execution
          (clightModel program runtime)
          (Clight1FunctionEntry program runtime)
          ids objectValue unboxedValue resultValue
          initialMemory bodyMemory callMemory finalMemory)
  intro finalMemory freeLocals
  exact
    UnboxUInt32Execution.of locals temps entry wordSizeComparison
      wordSizeTestFalse parameter argumentCast classify resolution unbox
      returnCast freeLocals

/-- Close exact source-stage execution of `lean_io_result_is_ok`. -/
theorem resultIsOkWithCleanup
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    {ids : InlineHeaderClight.Identifiers}
    {resultObject tagValue comparisonValue resultValue : Value}
    {initialMemory bodyMemory callMemory : Memory.State}
    (locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime))
    (temps :
      ClightSemantics.TempEnvironment (clightModel program runtime))
    (entry :
      Clight1FunctionEntry program runtime
        (Clight1Header.resultIsOkFunction ids) [resultObject]
        initialMemory locals temps bodyMemory)
    (parameter :
      LocalRead (clightModel program runtime) locals bodyMemory
        ids.resultParameter
        (InlineHeaderClight.objectPointerType ids) resultObject)
    (argumentCast :
      (clightModel program runtime).cast resultObject
          (InlineHeaderClight.objectPointerType ids)
          (InlineHeaderClight.objectPointerType ids) bodyMemory =
        some resultObject)
    (classify :
      (clightModel program runtime).classifyFunction
          (InlineHeaderClight.functionExpression
            ids ids.pointerTag LeanObjectTagClight.uint8Type).typeOf =
        some
          ([InlineHeaderClight.objectPointerType ids],
            LeanObjectTagClight.uint8Type,
            Clight.defaultCallingConvention))
    (resolution :
      InternalFunctionResolution (clightModel program runtime)
        locals bodyMemory ids.pointerTag
        (InlineHeaderClight.unaryFunctionType
          ids LeanObjectTagClight.uint8Type)
        (Clight1Header.pointerTagFunction ids))
    (pointerTag :
      RuntimeRefinement.InternalCalleeExecution
        (clightModel program runtime)
        (Clight1FunctionEntry program runtime)
        (Clight1Header.pointerTagFunction ids)
        resultObject tagValue ids.inlineCallTemporary
        locals temps bodyMemory callMemory)
    (comparison :
      (clightModel program runtime).binary .equal tagValue
          LeanObjectTagClight.uint8Type
          ((clightModel program runtime).intValue (UInt32.ofNat 0))
          LeanObjectTagClight.signedIntType callMemory =
        some comparisonValue)
    (returnCast :
      (clightModel program runtime).cast comparisonValue
          LeanObjectTagClight.signedIntType
          InlineHeaderClight.boolType callMemory =
        some resultValue)
    (pointerTagPreservation :
      bodyMemory.PreservesExistingBlocks callMemory) :
    ∃ finalMemory,
      Nonempty
          (ResultIsOkExecution
            (clightModel program runtime)
            (Clight1FunctionEntry program runtime)
            ids resultObject tagValue comparisonValue resultValue
            initialMemory bodyMemory callMemory finalMemory) ∧
        initialMemory.PreservesExistingBlocks finalMemory := by
  apply
    executionWithCleanup program runtime entry
      pointerTagPreservation
      (fun finalMemory =>
        ResultIsOkExecution
          (clightModel program runtime)
          (Clight1FunctionEntry program runtime)
          ids resultObject tagValue comparisonValue resultValue
          initialMemory bodyMemory callMemory finalMemory)
  intro finalMemory freeLocals
  exact
    ResultIsOkExecution.of locals temps entry parameter argumentCast
      classify resolution pointerTag comparison returnCast freeLocals

/-- Close exact source-stage execution of `lean_io_result_get_value`. -/
theorem resultGetValueWithCleanup
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    {ids : InlineHeaderClight.Identifiers}
    {resultObject indexValue payloadValue resultValue : Value}
    {initialMemory bodyMemory callMemory : Memory.State}
    (locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime))
    (temps :
      ClightSemantics.TempEnvironment (clightModel program runtime))
    (entry :
      Clight1FunctionEntry program runtime
        (Clight1Header.resultGetValueFunction ids) [resultObject]
        initialMemory locals temps bodyMemory)
    (parameter :
      LocalRead (clightModel program runtime) locals bodyMemory
        ids.resultParameter
        (InlineHeaderClight.objectPointerType ids) resultObject)
    (argumentCast :
      (clightModel program runtime).cast resultObject
          (InlineHeaderClight.objectPointerType ids)
          (InlineHeaderClight.objectPointerType ids) bodyMemory =
        some resultObject)
    (zeroCast :
      (clightModel program runtime).cast
          ((clightModel program runtime).intValue (UInt32.ofNat 0))
          LeanObjectTagClight.signedIntType
          LeanObjectTagClight.uint32Type bodyMemory =
        some indexValue)
    (classify :
      (clightModel program runtime).classifyFunction
          (InlineHeaderClight.objectGetFunctionExpression ids).typeOf =
        some
          ([InlineHeaderClight.objectPointerType ids,
              LeanObjectTagClight.uint32Type],
            InlineHeaderClight.objectPointerType ids,
            Clight.defaultCallingConvention))
    (resolution :
      InternalFunctionResolution (clightModel program runtime)
        locals bodyMemory ids.projection.objectGet
        (ProjectionHeaderClight.getterFunctionType ids.projection
          (InlineHeaderClight.objectPointerType ids))
        (Clight1Header.objectGetFunction ids))
    (objectGet :
      BinaryInternalCalleeExecution
        (clightModel program runtime)
        (Clight1FunctionEntry program runtime)
        (Clight1Header.objectGetFunction ids)
        resultObject indexValue payloadValue ids.inlineCallTemporary
        locals temps bodyMemory callMemory)
    (returnCast :
      (clightModel program runtime).cast payloadValue
          (InlineHeaderClight.objectPointerType ids)
          (InlineHeaderClight.objectPointerType ids) callMemory =
        some resultValue)
    (objectGetPreservation :
      bodyMemory.PreservesExistingBlocks callMemory) :
    ∃ finalMemory,
      Nonempty
          (ResultGetValueExecution
            (clightModel program runtime)
            (Clight1FunctionEntry program runtime)
            ids resultObject indexValue payloadValue resultValue
            initialMemory bodyMemory callMemory finalMemory) ∧
        initialMemory.PreservesExistingBlocks finalMemory := by
  apply
    executionWithCleanup program runtime entry objectGetPreservation
      (fun finalMemory =>
        ResultGetValueExecution
          (clightModel program runtime)
          (Clight1FunctionEntry program runtime)
          ids resultObject indexValue payloadValue resultValue
          initialMemory bodyMemory callMemory finalMemory)
  intro finalMemory freeLocals
  exact
    ResultGetValueExecution.of locals temps entry parameter
      argumentCast zeroCast classify resolution objectGet returnCast
      freeLocals

end LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Inline

/-!
## Concrete Clight1 object-tag helper closure

The source-stage execution records for Lean's transparent object-tag helpers
keep local cleanup abstract. These constructors derive cleanup from exact
concrete `function_entry1` and return caller-block preservation with each
execution. The adapted `lean_is_scalar` has no body to clean up: its calls
are external transitions (`IsScalarRuntimeLayer`).
-/

namespace LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.ObjectTag

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Clight1.InternalExecution
open LeanCodegen.EmitC.GeneratedMain
open LeanCodegen.EmitC.GeneratedMain.Clight1Execution.ObjectTag

/-- Close exact source-stage execution of `lean_unbox`. -/
theorem unboxWithCleanup
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    {ids : InlineHeaderClight.Identifiers}
    {objectValue resultValue wordValue shiftedValue : Value}
    {initialMemory bodyMemory : Memory.State}
    (locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime))
    (temps :
      ClightSemantics.TempEnvironment (clightModel program runtime))
    (entry :
      Clight1FunctionEntry program runtime
        (Clight1Header.unboxFunction ids) [objectValue]
        initialMemory locals temps bodyMemory)
    (parameter :
      LocalRead (clightModel program runtime) locals bodyMemory
        ids.projection.objectParameter
        (LeanObjectTagClight.objectPointerType
          (InlineHeaderClight.objectTagIdentifiers ids))
        objectValue)
    (pointerCast :
      (clightModel program runtime).cast objectValue
          (LeanObjectTagClight.objectPointerType
            (InlineHeaderClight.objectTagIdentifiers ids))
          LeanObjectTagClight.uint64Type bodyMemory =
        some wordValue)
    (shift :
      (clightModel program runtime).binary .shiftRight wordValue
          LeanObjectTagClight.uint64Type
          ((clightModel program runtime).intValue (UInt32.ofNat 1))
          LeanObjectTagClight.signedIntType bodyMemory =
        some shiftedValue)
    (returnCast :
      (clightModel program runtime).cast shiftedValue
          LeanObjectTagClight.uint64Type
          LeanObjectTagClight.uint64Type bodyMemory =
        some resultValue) :
    ∃ finalMemory,
      Nonempty
          (UnboxExecution
            (clightModel program runtime)
            (Clight1FunctionEntry program runtime)
            ids objectValue resultValue initialMemory bodyMemory
            finalMemory) ∧
        initialMemory.PreservesExistingBlocks finalMemory := by
  apply
    executionWithDirectCleanup program runtime entry
      (fun finalMemory =>
        UnboxExecution
          (clightModel program runtime)
          (Clight1FunctionEntry program runtime)
          ids objectValue resultValue initialMemory bodyMemory
          finalMemory)
  intro finalMemory freeLocals
  exact
    {
      locals := locals
      temps := temps
      wordValue := wordValue
      shiftedValue := shiftedValue
      entry := entry
      parameter := parameter
      pointerCast := pointerCast
      shift := shift
      returnCast := returnCast
      freeLocals := freeLocals
    }

/-- Close exact source-stage execution of `lean_ptr_tag`. -/
theorem pointerTagWithCleanup
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    {ids : InlineHeaderClight.Identifiers}
    {objectValue resultValue loadedValue : Value}
    {block : Block}
    {offset fieldDelta : Offset}
    {fieldBitfield : Bitfield}
    {initialMemory bodyMemory : Memory.State}
    (locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime))
    (temps :
      ClightSemantics.TempEnvironment (clightModel program runtime))
    (entry :
      Clight1FunctionEntry program runtime
        (Clight1Header.pointerTagFunction ids) [objectValue]
        initialMemory locals temps bodyMemory)
    (parameter :
      LocalRead (clightModel program runtime) locals bodyMemory
        ids.projection.objectParameter
        (LeanObjectTagClight.objectPointerType
          (InlineHeaderClight.objectTagIdentifiers ids))
        objectValue)
    (pointerRepresentation :
      objectValue =
        (clightModel program runtime).pointerValue block offset)
    (structByReference :
      (clightModel program runtime).dereference
        (LeanObjectTagClight.objectType
          (InlineHeaderClight.objectTagIdentifiers ids))
        bodyMemory block offset
        (clightModel program runtime).fullBitfield
        ((clightModel program runtime).pointerValue block offset))
    (fieldOffset :
      (clightModel program runtime).structFieldOffset
          ids.projection.objectComposite ids.projection.tagField =
        some (fieldDelta, fieldBitfield))
    (fieldLoad :
      (clightModel program runtime).dereference
        LeanObjectTagClight.signedIntType bodyMemory block
        ((clightModel program runtime).addOffset offset fieldDelta)
        fieldBitfield loadedValue)
    (returnCast :
      (clightModel program runtime).cast loadedValue
          LeanObjectTagClight.signedIntType
          LeanObjectTagClight.uint8Type bodyMemory =
        some resultValue) :
    ∃ finalMemory,
      Nonempty
          (PointerTagExecution
            (clightModel program runtime)
            (Clight1FunctionEntry program runtime)
            ids objectValue resultValue initialMemory bodyMemory
            finalMemory) ∧
        initialMemory.PreservesExistingBlocks finalMemory := by
  apply
    executionWithDirectCleanup program runtime entry
      (fun finalMemory =>
        PointerTagExecution
          (clightModel program runtime)
          (Clight1FunctionEntry program runtime)
          ids objectValue resultValue initialMemory bodyMemory
          finalMemory)
  intro finalMemory freeLocals
  exact
    {
      locals := locals
      temps := temps
      block := block
      offset := offset
      fieldDelta := fieldDelta
      fieldBitfield := fieldBitfield
      loadedValue := loadedValue
      entry := entry
      parameter := parameter
      pointerRepresentation := pointerRepresentation
      structByReference := structByReference
      fieldOffset := fieldOffset
      fieldLoad := fieldLoad
      returnCast := returnCast
      freeLocals := freeLocals
    }

end LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.ObjectTag

/-!
## Concrete generated-main parameter reads

This module turns concrete Clight1 function entry into exact memory-bound
parameter reads. It also supplies assignment-readback witnesses for the three
value forms used by the generated-main helper chain: heap pointers, tagged
pointer-sized words, and `uint32_t` indices.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Parameters

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Clight1.InternalExecution
open LeanCodegen.EmitC.GeneratedMain

/-- Select a concrete singleton-parameter read for execution construction. -/
noncomputable def singleton
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {function : Clight.Function}
    {argument : Value}
    {initialMemory bodyMemory : Memory.State}
    {locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {identifier : Clight.Ident}
    {type : Clight.CType}
    (entry :
      Clight1FunctionEntry program runtime function [argument]
        initialMemory locals temps bodyMemory)
    (parameters_eq : function.parameters = [(identifier, type)])
    (readback :
      ClightSemantics.AssignmentReadback
        (clightModel program runtime) type argument) :
    LocalRead (clightModel program runtime) locals bodyMemory
      identifier type argument :=
  Classical.choice
    (singletonParameterRead_nonempty entry parameters_eq readback)

/-- A selected argument remains readable after every parameter was stored. -/
theorem selected_nonempty
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {function : Clight.Function}
    {arguments : List Value}
    {initialMemory bodyMemory : Memory.State}
    {locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {identifier : Clight.Ident}
    {type : Clight.CType}
    {value : Value}
    (entry :
      Clight1FunctionEntry program runtime function arguments
        initialMemory locals temps bodyMemory)
    (member :
      ClightSemantics.ParameterValueMember
        (model := clightModel program runtime)
        identifier type value function.parameters arguments)
    (readback :
      ClightSemantics.AssignmentReadback
        (clightModel program runtime) type value) :
    Nonempty
      (LocalRead (clightModel program runtime) locals bodyMemory
        identifier type value) := by
  obtain ⟨block, lookup, dereference⟩ :=
    entry.parameterDereference
      (assignmentSeparation program runtime)
      ((functionEntryLocalBlocksInjective program runtime) entry)
      member readback
  exact ⟨⟨block, lookup, dereference⟩⟩

/-- A concrete heap object pointer reads back from an object-pointer local. -/
theorem heapObjectPointerReadback
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (block : Block)
    (offset : Offset) :
    ClightSemantics.AssignmentReadback
      (clightModel program runtime)
      (InlineHeaderClight.objectPointerType ids)
      (.pointer block offset) :=
  (pointerMemory program runtime).pointerAssignmentReadback
    _ _ block offset

/--
A tagged integer word remains canonical when stored in an object-pointer
parameter slot on the pinned LP64 target.
-/
theorem taggedObjectPointerReadback
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (word : UInt64) :
    ClightSemantics.AssignmentReadback
      (clightModel program runtime)
      (InlineHeaderClight.objectPointerType ids)
      (.long word) := by
  apply
    (byValueAssignment program runtime).byValueReadback
      (.pointer _ _)
  intro memory
  exact Scalar.taggedObjectPointerIdentityCast
    program runtime memory word

-- A concrete unsigned 32-bit word reads back from a `uint32_t` local
-- (`LeanObjectTagClight.uint32Type` is `ScalarClight.uint32Type`).
export LeanCodegen.CompCert.V318.Concrete.Runtime.Clight1Literal (uint32Readback)

/-- Select a concrete read of one member of a by-value parameter list. -/
noncomputable def selected
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {function : Clight.Function}
    {arguments : List Value}
    {initialMemory bodyMemory : Memory.State}
    {locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {identifier : Clight.Ident}
    {type : Clight.CType}
    {value : Value}
    (entry :
      Clight1FunctionEntry program runtime function arguments
        initialMemory locals temps bodyMemory)
    (member :
      ClightSemantics.ParameterValueMember
        (model := clightModel program runtime)
        identifier type value function.parameters arguments)
    (readback :
      ClightSemantics.AssignmentReadback
        (clightModel program runtime) type value) :
    LocalRead (clightModel program runtime) locals bodyMemory
      identifier type value :=
  Classical.choice
    (selected_nonempty entry member readback)

/-- Read the first argument of the exact two-argument constructor getter. -/
noncomputable def objectGetObject
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {objectValue indexValue : Value}
    {initialMemory bodyMemory : Memory.State}
    {locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    (entry :
      Clight1FunctionEntry program runtime
        (Clight1Header.objectGetFunction ids)
        [objectValue, indexValue]
        initialMemory locals temps bodyMemory)
    (readback :
      ClightSemantics.AssignmentReadback
        (clightModel program runtime)
        (InlineHeaderClight.objectPointerType ids)
        objectValue) :
    LocalRead (clightModel program runtime) locals bodyMemory
      ids.projection.objectParameter
      (InlineHeaderClight.objectPointerType ids)
      objectValue :=
  selected entry (.head _ _) readback

/-- Read the second argument of the exact two-argument constructor getter. -/
noncomputable def objectGetIndex
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {objectValue indexValue : Value}
    {initialMemory bodyMemory : Memory.State}
    {locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    (entry :
      Clight1FunctionEntry program runtime
        (Clight1Header.objectGetFunction ids)
        [objectValue, indexValue]
        initialMemory locals temps bodyMemory)
    (readback :
      ClightSemantics.AssignmentReadback
        (clightModel program runtime)
        LeanObjectTagClight.uint32Type
        indexValue) :
    LocalRead (clightModel program runtime) locals bodyMemory
      ids.projection.indexParameter
      LeanObjectTagClight.uint32Type
      indexValue :=
  selected entry (.tail _ _ _ (.head _ _)) readback

end LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Parameters

/-!
## Concrete Clight1 projection-helper closure

These constructors close exact source-stage executions of Lean's constructor
projection helpers with concrete local cleanup and caller-block preservation.
The indexed read additionally transports its memory-bound index parameter
across the nested `lean_ctor_obj_cptr` call.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Projection

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Clight1.InternalExecution
open LeanCodegen.EmitC.GeneratedMain
open LeanCodegen.EmitC.GeneratedMain.Clight1Execution.Projection

/-- Close exact source-stage execution of `lean_to_ctor`. -/
theorem toCtorWithCleanup
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    {ids : InlineHeaderClight.Identifiers}
    {objectValue ctorValue : Value}
    {initialMemory bodyMemory : Memory.State}
    (locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime))
    (temps :
      ClightSemantics.TempEnvironment (clightModel program runtime))
    (entry :
      Clight1FunctionEntry program runtime
        (Clight1Header.toCtorFunction ids) [objectValue]
        initialMemory locals temps bodyMemory)
    (parameter :
      LocalRead (clightModel program runtime) locals bodyMemory
        ids.projection.objectParameter
        (ProjectionHeaderClight.objectPointerType ids.projection)
        objectValue)
    (pointerCast :
      (clightModel program runtime).cast objectValue
          (ProjectionHeaderClight.objectPointerType ids.projection)
          (ProjectionHeaderClight.ctorPointerType ids.projection)
          bodyMemory =
        some ctorValue)
    (returnCast :
      (clightModel program runtime).cast ctorValue
          (ProjectionHeaderClight.ctorPointerType ids.projection)
          (ProjectionHeaderClight.ctorPointerType ids.projection)
          bodyMemory =
        some ctorValue) :
    ∃ finalMemory,
      Nonempty
          (ToCtorExecution
            (clightModel program runtime)
            (Clight1FunctionEntry program runtime)
            ids objectValue ctorValue initialMemory bodyMemory
            finalMemory) ∧
        initialMemory.PreservesExistingBlocks finalMemory := by
  apply
    executionWithDirectCleanup program runtime entry
      (fun finalMemory =>
        ToCtorExecution
          (clightModel program runtime)
          (Clight1FunctionEntry program runtime)
          ids objectValue ctorValue initialMemory bodyMemory
          finalMemory)
  intro finalMemory freeLocals
  exact
    {
      locals := locals
      temps := temps
      entry := entry
      parameter := parameter
      pointerCast := pointerCast
      returnCast := returnCast
      freeLocals := freeLocals
    }

/-- Close exact source-stage execution of `lean_ctor_obj_cptr`. -/
theorem objectPointerDataWithCleanup
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    {ids : InlineHeaderClight.Identifiers}
    {objectValue ctorValue fieldValue resultValue : Value}
    {initialMemory bodyMemory callMemory : Memory.State}
    (locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime))
    (temps :
      ClightSemantics.TempEnvironment (clightModel program runtime))
    (entry :
      Clight1FunctionEntry program runtime
        (Clight1Header.objectPointerDataFunction ids) [objectValue]
        initialMemory locals temps bodyMemory)
    (parameter :
      LocalRead (clightModel program runtime) locals bodyMemory
        ids.projection.objectParameter
        (ProjectionHeaderClight.objectPointerType ids.projection)
        objectValue)
    (argumentCast :
      (clightModel program runtime).cast objectValue
          (ProjectionHeaderClight.objectPointerType ids.projection)
          (ProjectionHeaderClight.objectPointerType ids.projection)
          bodyMemory =
        some objectValue)
    (classify :
      (clightModel program runtime).classifyFunction
          (toCtorFunctionExpression ids).typeOf =
        some
          ([ProjectionHeaderClight.objectPointerType ids.projection],
            ProjectionHeaderClight.ctorPointerType ids.projection,
            Clight.defaultCallingConvention))
    (resolution :
      InternalFunctionResolution (clightModel program runtime)
        locals bodyMemory ids.projection.toCtor
        (ProjectionHeaderClight.unaryFunctionType
          (ProjectionHeaderClight.objectPointerType ids.projection)
          (ProjectionHeaderClight.ctorPointerType ids.projection))
        (Clight1Header.toCtorFunction ids))
    (toCtor :
      RuntimeRefinement.InternalCalleeExecution
        (clightModel program runtime)
        (Clight1FunctionEntry program runtime)
        (Clight1Header.toCtorFunction ids)
        objectValue ctorValue ids.projection.callTemporary
        locals temps bodyMemory callMemory)
    (field :
      ProjectionExecution.ObjectPointerDataFieldExecution
        (clightModel program runtime) ids.projection locals
        (temps.set ids.projection.callTemporary ctorValue)
        callMemory ctorValue fieldValue resultValue)
    (toCtorPreservation :
      bodyMemory.PreservesExistingBlocks callMemory) :
    ∃ finalMemory,
      Nonempty
          (ObjectPointerDataExecution
            (clightModel program runtime)
            (Clight1FunctionEntry program runtime)
            ids objectValue ctorValue fieldValue resultValue
            initialMemory bodyMemory callMemory finalMemory) ∧
        initialMemory.PreservesExistingBlocks finalMemory := by
  apply
    executionWithCleanup program runtime entry toCtorPreservation
      (fun finalMemory =>
        ObjectPointerDataExecution
          (clightModel program runtime)
          (Clight1FunctionEntry program runtime)
          ids objectValue ctorValue fieldValue resultValue
          initialMemory bodyMemory callMemory finalMemory)
  intro finalMemory freeLocals
  exact
    ObjectPointerDataExecution.of locals temps entry parameter
      argumentCast classify resolution toCtor field freeLocals

/-- Close exact source-stage execution of `lean_ctor_get`. -/
theorem objectGetWithCleanup
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    {ids : InlineHeaderClight.Identifiers}
    {objectValue indexValue dataPointerValue loadedValue resultValue :
      Value}
    {resultBlock : Block}
    {resultOffset : Offset}
    {initialMemory bodyMemory callMemory : Memory.State}
    (locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime))
    (temps :
      ClightSemantics.TempEnvironment (clightModel program runtime))
    (entry :
      Clight1FunctionEntry program runtime
        (Clight1Header.objectGetFunction ids)
        [objectValue, indexValue]
        initialMemory locals temps bodyMemory)
    (objectParameter :
      LocalRead (clightModel program runtime) locals bodyMemory
        ids.projection.objectParameter
        (ProjectionHeaderClight.objectPointerType ids.projection)
        objectValue)
    (indexParameter :
      LocalRead (clightModel program runtime) locals bodyMemory
        ids.projection.indexParameter
        ProjectionHeaderClight.uint32Type indexValue)
    (argumentCast :
      (clightModel program runtime).cast objectValue
          (ProjectionHeaderClight.objectPointerType ids.projection)
          (ProjectionHeaderClight.objectPointerType ids.projection)
          bodyMemory =
        some objectValue)
    (classify :
      (clightModel program runtime).classifyFunction
          (objectPointerDataFunctionExpression ids).typeOf =
        some
          ([ProjectionHeaderClight.objectPointerType ids.projection],
            ProjectionHeaderClight.objectPointerPointerType
              ids.projection,
            Clight.defaultCallingConvention))
    (resolution :
      InternalFunctionResolution (clightModel program runtime)
        locals bodyMemory ids.projection.objectPointerData
        (ProjectionHeaderClight.unaryFunctionType
          (ProjectionHeaderClight.objectPointerType ids.projection)
          (ProjectionHeaderClight.objectPointerPointerType
            ids.projection))
        (Clight1Header.objectPointerDataFunction ids))
    (objectPointerData :
      RuntimeRefinement.InternalCalleeExecution
        (clightModel program runtime)
        (Clight1FunctionEntry program runtime)
        (Clight1Header.objectPointerDataFunction ids)
        objectValue dataPointerValue ids.projection.callTemporary
        locals temps bodyMemory callMemory)
    (pointerAddition :
      (clightModel program runtime).binary .add dataPointerValue
          (ProjectionHeaderClight.objectPointerPointerType
            ids.projection)
          indexValue ProjectionHeaderClight.uint32Type callMemory =
        some
          ((clightModel program runtime).pointerValue
            resultBlock resultOffset))
    (load :
      (clightModel program runtime).dereference
        (ProjectionHeaderClight.objectPointerType ids.projection)
        callMemory resultBlock resultOffset
        (clightModel program runtime).fullBitfield loadedValue)
    (returnCast :
      (clightModel program runtime).cast loadedValue
          (ProjectionHeaderClight.objectPointerType ids.projection)
          (ProjectionHeaderClight.objectPointerType ids.projection)
          callMemory =
        some resultValue)
    (objectPointerDataPreservation :
      bodyMemory.PreservesExistingBlocks callMemory) :
    ∃ finalMemory,
      Nonempty
          (ObjectGetExecution
            (clightModel program runtime)
            (Clight1FunctionEntry program runtime)
            ids objectValue indexValue dataPointerValue loadedValue
            resultValue initialMemory bodyMemory callMemory
            finalMemory) ∧
        initialMemory.PreservesExistingBlocks finalMemory := by
  let read :
      ObjectReadExecution (clightModel program runtime) ids locals temps
        callMemory dataPointerValue indexValue loadedValue :=
    {
      resultBlock := resultBlock
      resultOffset := resultOffset
      indexParameter :=
        LeanCodegen.CompCert.V318.Concrete.Laws.LocalRead.afterEntryPreservation
          entry indexParameter objectPointerDataPreservation
      pointerAddition := pointerAddition
      load := load
    }
  apply
    executionWithCleanup program runtime entry
      objectPointerDataPreservation
      (fun finalMemory =>
        ObjectGetExecution
          (clightModel program runtime)
          (Clight1FunctionEntry program runtime)
          ids objectValue indexValue dataPointerValue loadedValue
          resultValue initialMemory bodyMemory callMemory
          finalMemory)
  intro finalMemory freeLocals
  exact
    ObjectGetExecution.of locals temps entry objectParameter
      argumentCast classify resolution objectPointerData read
      returnCast freeLocals

end LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Projection

/-!
## Represented Clight1 object-tag helper execution

This module constructs complete source-stage executions of object-tag helpers
directly from the pinned Lean object representation. The caller supplies no
function-entry, local-environment, field-layout, or cleanup witness.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Represented.ObjectTag

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC
open LeanCodegen.EmitC.GeneratedMain
open LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedMain.Representation
open LeanCodegen.CompCert.V318.Concrete.Runtime (taggedWord)

/--
Every represented boxed `UInt32` executes the exact source-stage
`lean_unbox` helper and returns its untagged 64-bit payload.
-/
theorem unboxBoxedUInt32
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    {boxed : Value}
    {initialMemory : Memory.State}
    {value : UInt32}
    (representation :
      BoxedUInt32 boxed initialMemory value) :
    ∃ bodyMemory finalMemory,
      Nonempty
          (Clight1Execution.ObjectTag.UnboxExecution
            (clightModel program runtime)
            (Clight1FunctionEntry program runtime)
            ids boxed (.long (UInt64.ofNat value.toNat))
            initialMemory bodyMemory finalMemory) ∧
        initialMemory.PreservesExistingBlocks finalMemory := by
  unfold BoxedUInt32 at representation
  subst boxed
  obtain ⟨locals, temps, bodyMemory, entry⟩ :=
    Entry.unary_nonempty program runtime (Clight1Header.unboxFunction ids) _ _
      (.long (taggedWord value.toNat)) initialMemory rfl rfl (.pointer _ _)
  let parameter :=
    Parameters.singleton entry rfl
      (Parameters.taggedObjectPointerReadback
        program runtime (taggedWord value.toNat))
  obtain ⟨finalMemory, execution, preservation⟩ :=
    ObjectTag.unboxWithCleanup
      program runtime locals temps entry parameter
      (Scalar.boxedUInt32PointerCast
        program runtime bodyMemory value)
      (Scalar.boxedUInt32Shift
        program runtime bodyMemory value)
      (Scalar.unboxedUInt32LongCast
        program runtime bodyMemory value)
  exact
    ⟨bodyMemory, finalMemory, execution, preservation⟩

/--
Every represented `IO.Result` executes the exact source-stage `lean_ptr_tag`
helper and returns its constructor tag.
-/
theorem pointerTag
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (composites_eq : program.composites = Layout.composites)
    {result : Value}
    {initialMemory : Memory.State}
    {view : IOResultView Value}
    (representation :
      Result ids.projection result initialMemory view) :
    ∃ bodyMemory finalMemory,
      Nonempty
          (Clight1Execution.ObjectTag.PointerTagExecution
            (clightModel program runtime)
            (Clight1FunctionEntry program runtime)
            ids result (.int view.tag)
            initialMemory bodyMemory finalMemory) ∧
        initialMemory.PreservesExistingBlocks finalMemory := by
  obtain ⟨locals, temps, bodyMemory, entry⟩ :=
    Entry.unary_nonempty program runtime (Clight1Header.pointerTagFunction ids) _ _
      result initialMemory rfl rfl (.pointer _ _)
  have entryPreservation :
      initialMemory.PreservesExistingBlocks bodyMemory :=
    Memory.functionEntry_preservesExistingBlocks
      program runtime entry
  have bodyRepresentation :
      Result ids.projection result bodyMemory view :=
    Layout.result_preserved representation entryPreservation
  rcases bodyRepresentation with
    ⟨block, offset, result_eq, _valid, tagRead, _payloadRead,
      _payloadCanonical⟩
  subst result
  let parameter :=
    Parameters.singleton entry rfl
      (Parameters.heapObjectPointerReadback
        program runtime block offset)
  obtain ⟨finalMemory, execution, preservation⟩ :=
    ObjectTag.pointerTagWithCleanup
      program runtime locals temps entry parameter rfl
      (Layout.objectStructByReference
        program runtime bodyMemory block offset)
      (Layout.modelResultTagFieldOffset
        program runtime composites_eq)
      tagRead
      (Scalar.resultTagReturnCast
        program runtime bodyMemory view)
  exact
    ⟨bodyMemory, finalMemory, execution, preservation⟩

end LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Represented.ObjectTag

/-!
## Represented Clight1 constructor-projection execution

This module constructs complete source-stage executions of the constructor
projection helpers directly from concrete heap-pointer representations.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Represented.Projection

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC
open LeanCodegen.EmitC.GeneratedMain

/--
Every concrete heap object pointer executes the exact source-stage
`lean_to_ctor` helper and returns the same pointer at constructor type.
-/
theorem toCtor
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (block : Block)
    (offset : Offset)
    (initialMemory : Memory.State) :
    ∃ bodyMemory finalMemory,
      Nonempty
          (LeanCodegen.EmitC.GeneratedMain.Clight1Execution.Projection.ToCtorExecution
            (clightModel program runtime)
            (Clight1FunctionEntry program runtime)
            ids (.pointer block offset) (.pointer block offset)
            initialMemory bodyMemory finalMemory) ∧
        initialMemory.PreservesExistingBlocks finalMemory := by
  obtain ⟨locals, temps, bodyMemory, entry⟩ :=
    Entry.unary_nonempty program runtime (Clight1Header.toCtorFunction ids) _ _
      (.pointer block offset) initialMemory rfl rfl (.pointer _ _)
  let parameter :=
    Parameters.singleton entry rfl
      (Parameters.heapObjectPointerReadback
        program runtime block offset)
  obtain ⟨finalMemory, execution, preservation⟩ :=
    LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Projection.toCtorWithCleanup
      program runtime locals temps entry parameter
      (Scalar.objectToCtorPointerCast
        program runtime bodyMemory block offset)
      (Scalar.ctorPointerIdentityCast
        program runtime bodyMemory block offset)
  exact
    ⟨bodyMemory, finalMemory, execution, preservation⟩

/--
Every concrete heap object pointer executes the exact source-stage
`lean_ctor_obj_cptr` helper and returns the address of its flexible object
array.
-/
theorem objectPointerData
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (certificate :
      LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate
        program)
    (composites_eq : program.composites = Layout.composites)
    (block : Block)
    (offset : Offset)
    (initialMemory : Memory.State) :
    ∃ bodyMemory callMemory finalMemory,
      Nonempty
          (LeanCodegen.EmitC.GeneratedMain.Clight1Execution.Projection.ObjectPointerDataExecution
            (clightModel program runtime)
            (Clight1FunctionEntry program runtime)
            ids
            (.pointer block offset)
            (.pointer block offset)
            (.pointer block
              (Offset.add offset
                Runtime.Layout.constructorObjectsOffset))
            (.pointer block
              (Offset.add offset
                Runtime.Layout.constructorObjectsOffset))
            initialMemory bodyMemory callMemory finalMemory) ∧
        initialMemory.PreservesExistingBlocks finalMemory := by
  obtain ⟨locals, temps, bodyMemory, entry⟩ :=
    Entry.unary_nonempty program runtime (Clight1Header.objectPointerDataFunction ids) _ _
      (.pointer block offset) initialMemory rfl rfl (.pointer _ _)
  let parameter :=
    Parameters.singleton entry rfl
      (Parameters.heapObjectPointerReadback
        program runtime block offset)
  let resolution :=
    certificate.toCtorResolution runtime entry
  obtain
      ⟨toCtorBodyMemory, callMemory, ⟨toCtorExecution⟩,
        toCtorPreservation⟩ :=
    toCtor program runtime block offset bodyMemory
  let callee :=
    toCtorExecution.callee ids.projection.callTemporary locals temps
  let dataOffset :=
    Offset.add offset
      Runtime.Layout.constructorObjectsOffset
  let field :
      ProjectionExecution.ObjectPointerDataFieldExecution
        (clightModel program runtime) ids.projection locals
        (temps.set ids.projection.callTemporary (.pointer block offset))
        callMemory
        (.pointer block offset)
        (.pointer block dataOffset)
        (.pointer block dataOffset) :=
    {
      ctorBlock := block
      ctorOffset := offset
      fieldDelta :=
        Runtime.Layout.constructorObjectsOffset
      fieldBitfield := .full
      ctorValue_eq := rfl
      structByReference :=
        Layout.ctorStructByReference
          program runtime callMemory block offset
      fieldOffset :=
        Layout.modelCtorObjectsFieldOffset
          program runtime composites_eq
      fieldLoad :=
        Layout.objectArrayByReference
          program runtime callMemory block offset
      returnCast :=
        Layout.objectArrayToPointerCast
          program runtime callMemory block offset
    }
  obtain ⟨finalMemory, execution, preservation⟩ :=
    LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Projection.objectPointerDataWithCleanup
      program runtime locals temps entry parameter
      (Scalar.objectPointerIdentityCast
        program runtime bodyMemory block offset)
      (by rfl)
      resolution callee field toCtorPreservation
  exact
    ⟨bodyMemory, callMemory, finalMemory, execution, preservation⟩

/--
Every represented `IO.Result` executes the exact source-stage
`lean_ctor_get(result, 0)` helper and returns its payload object.
-/
theorem objectGetZero
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (certificate :
      LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate
        program)
    (composites_eq : program.composites = Layout.composites)
    {result : Value}
    {initialMemory : Memory.State}
    {view :
      Runtime.GeneratedMain.Representation.IOResultView Value}
    (representation :
      Runtime.GeneratedMain.Representation.Result
        ids.projection result initialMemory view) :
    ∃ dataPointer bodyMemory callMemory finalMemory,
      Nonempty
          (LeanCodegen.EmitC.GeneratedMain.Clight1Execution.Projection.ObjectGetExecution
            (clightModel program runtime)
            (Clight1FunctionEntry program runtime)
            ids
            result
            (.int (UInt32.ofNat 0))
            dataPointer
            view.payload
            view.payload
            initialMemory bodyMemory callMemory finalMemory) ∧
        initialMemory.PreservesExistingBlocks finalMemory := by
  obtain ⟨locals, temps, bodyMemory, entry⟩ :=
    Entry.objectGet_nonempty
      program runtime result (.int (UInt32.ofNat 0)) initialMemory
  have entryPreservation :
      initialMemory.PreservesExistingBlocks bodyMemory :=
    Memory.functionEntry_preservesExistingBlocks
      program runtime entry
  have bodyRepresentation :
      Runtime.GeneratedMain.Representation.Result
        ids.projection result bodyMemory view :=
    Layout.result_preserved representation entryPreservation
  rcases bodyRepresentation with
    ⟨block, offset, result_eq, valid, _tagRead, payloadRead,
      payloadCanonical⟩
  subst result
  let objectParameter :=
    Parameters.objectGetObject entry
      (Parameters.heapObjectPointerReadback
        program runtime block offset)
  let indexParameter :=
    Parameters.objectGetIndex entry
      (Parameters.uint32Readback
        program runtime (UInt32.ofNat 0))
  let resolution :=
    certificate.objectPointerDataResolution runtime entry
  obtain
      ⟨nestedBodyMemory, nestedCallMemory, callMemory,
        ⟨nestedExecution⟩, objectPointerDataPreservation⟩ :=
    objectPointerData
      program runtime certificate composites_eq block offset bodyMemory
  have objectParameter_ne_temporary :
      ids.projection.objectParameter ≠
        ids.projection.callTemporary := by
    change
      LP64ClightContext.sourceIdentifier "o" ≠
        LP64ClightContext.freshIdentifier 0
    simp [LP64ClightContext.sourceIdentifier,
      LP64ClightContext.freshIdentifier]
  let callee :=
    nestedExecution.callee
      objectParameter_ne_temporary
      ids.projection.callTemporary locals temps
  have payloadReadLater :
      Memory.dereference
        (ProjectionHeaderClight.objectPointerType ids.projection)
        callMemory block
        (Offset.add offset
          Runtime.Layout.constructorObjectsOffset)
        .full view.payload := by
    unfold Memory.dereference at payloadRead ⊢
    rw [← objectPointerDataPreservation.dereferenceLocation
      valid
      (ProjectionHeaderClight.objectPointerType ids.projection)
      (Offset.add offset
        Runtime.Layout.constructorObjectsOffset)
      .full]
    exact payloadRead
  obtain ⟨finalMemory, execution, preservation⟩ :=
    LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Projection.objectGetWithCleanup
      program runtime locals temps entry objectParameter indexParameter
      (Scalar.objectPointerIdentityCast
        program runtime bodyMemory block offset)
      (by rfl)
      resolution callee
      (Layout.objectPointerIndexZero
        program runtime callMemory block offset)
      payloadReadLater
      (Scalar.canonicalObjectPointerIdentityCast
        program runtime callMemory view.payload payloadCanonical)
      objectPointerDataPreservation
  exact
    ⟨.pointer block
        (Offset.add offset
          Runtime.Layout.constructorObjectsOffset),
      bodyMemory, callMemory, finalMemory, execution, preservation⟩

end LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Represented.Projection

/-!
## Represented Clight1 inline-wrapper execution

This module constructs complete source-stage executions of the three
transparent wrappers called directly by generated `main`:

* `lean_unbox_uint32`;
* `lean_io_result_is_ok`;
* `lean_io_result_get_value`.

Each theorem starts from the pinned concrete object representation and the
exact assembled-program certificate. Function entry, global lookup, nested
helper execution, memory preservation, and local cleanup are all constructed
internally.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Represented.Inline

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC
open LeanCodegen.EmitC.GeneratedMain
open LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedMain.Representation
open LeanCodegen.CompCert.V318.Concrete.Runtime (taggedWord)

/--
Every represented boxed `UInt32` executes the exact source-stage
`lean_unbox_uint32` wrapper and returns its payload word.
-/
theorem unboxUInt32
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (certificate :
      LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate
        program)
    {boxed : Value}
    {initialMemory : Memory.State}
    {value : UInt32}
    (representation :
      BoxedUInt32 boxed initialMemory value) :
    ∃ bodyMemory callMemory finalMemory,
      Nonempty
          (LeanCodegen.EmitC.GeneratedMain.Clight1Execution.Inline.UnboxUInt32Execution
            (clightModel program runtime)
            (Clight1FunctionEntry program runtime)
            ids boxed
            (.long (UInt64.ofNat value.toNat))
            (.int value)
            initialMemory bodyMemory callMemory finalMemory) ∧
        initialMemory.PreservesExistingBlocks finalMemory := by
  unfold BoxedUInt32 at representation
  subst boxed
  obtain ⟨locals, temps, bodyMemory, entry⟩ :=
    Entry.unary_nonempty program runtime (Clight1Header.unboxUInt32Function ids) _ _
      (.long (taggedWord value.toNat)) initialMemory rfl rfl (.pointer _ _)
  let parameter :=
    Parameters.singleton entry rfl
      (Parameters.taggedObjectPointerReadback
        program runtime (taggedWord value.toNat))
  let resolution :=
    certificate.unboxResolution runtime entry
  obtain
      ⟨nestedBodyMemory, callMemory, ⟨nestedExecution⟩,
        unboxPreservation⟩ :=
    Represented.ObjectTag.unboxBoxedUInt32
      program runtime
      (initialMemory := bodyMemory)
      (value := value)
      (representation := rfl)
  let callee :=
    nestedExecution.callee
      ids.secondCallTemporary locals temps
  obtain ⟨finalMemory, execution, preservation⟩ :=
    LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Inline.unboxUInt32WithCleanup
      program runtime locals temps entry
      (Scalar.wordSizeComparison program runtime bodyMemory)
      (Scalar.wordSizeTestFalse program runtime bodyMemory)
      parameter
      (Scalar.taggedObjectPointerIdentityCast
        program runtime bodyMemory (taggedWord value.toNat))
      (by rfl)
      resolution callee
      (Scalar.unboxedUInt32ResultCast
        program runtime callMemory value)
      unboxPreservation
  exact
    ⟨bodyMemory, callMemory, finalMemory, execution, preservation⟩

/--
Every represented `IO.Result` executes the exact source-stage
`lean_io_result_is_ok` wrapper and returns the canonical C boolean word.
-/
theorem resultIsOk
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (certificate :
      LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate
        program)
    (composites_eq : program.composites = Layout.composites)
    {result : Value}
    {initialMemory : Memory.State}
    {view : IOResultView Value}
    (representation :
      Result ids.projection result initialMemory view) :
    ∃ bodyMemory callMemory finalMemory,
      Nonempty
          (LeanCodegen.EmitC.GeneratedMain.Clight1Execution.Inline.ResultIsOkExecution
            (clightModel program runtime)
            (Clight1FunctionEntry program runtime)
            ids result
            (.int view.tag)
            (LeanCodegen.CompCert.V318.Concrete.Scalar.valueOfBool view.isOk)
            (LeanCodegen.CompCert.V318.Concrete.Scalar.valueOfBool view.isOk)
            initialMemory bodyMemory callMemory finalMemory) ∧
        initialMemory.PreservesExistingBlocks finalMemory := by
  obtain ⟨locals, temps, bodyMemory, entry⟩ :=
    Entry.unary_nonempty program runtime (Clight1Header.resultIsOkFunction ids) _ _
      result initialMemory rfl rfl (.pointer _ _)
  have entryPreservation :
      initialMemory.PreservesExistingBlocks bodyMemory :=
    Memory.functionEntry_preservesExistingBlocks
      program runtime entry
  have bodyRepresentation :
      Result ids.projection result bodyMemory view :=
    Layout.result_preserved representation entryPreservation
  obtain
      ⟨nestedBodyMemory, callMemory, ⟨nestedExecution⟩,
        pointerTagPreservation⟩ :=
    Represented.ObjectTag.pointerTag
      program runtime composites_eq bodyRepresentation
  rcases bodyRepresentation with
    ⟨block, offset, result_eq, _valid, _tagRead, _payloadRead,
      _payloadCanonical⟩
  subst result
  let parameter :=
    Parameters.singleton entry rfl
      (Parameters.heapObjectPointerReadback
        program runtime block offset)
  let resolution :=
    certificate.pointerTagResolution runtime entry
  let callee :=
    nestedExecution.callee
      ids.inlineCallTemporary locals temps
  obtain ⟨finalMemory, execution, preservation⟩ :=
    LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Inline.resultIsOkWithCleanup
      program runtime locals temps entry parameter
      (Scalar.objectPointerIdentityCast
        program runtime bodyMemory block offset)
      (by rfl)
      resolution callee
      (Scalar.resultTagComparisonValue
        program runtime callMemory view)
      (Scalar.comparisonToBoolCast
        program runtime callMemory view.isOk)
      pointerTagPreservation
  exact
    ⟨bodyMemory, callMemory, finalMemory, execution, preservation⟩

/--
Every represented `IO.Result` executes the exact source-stage
`lean_io_result_get_value` wrapper and returns its payload object.
-/
theorem resultGetValue
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (certificate :
      LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate
        program)
    (composites_eq : program.composites = Layout.composites)
    {result : Value}
    {initialMemory : Memory.State}
    {view : IOResultView Value}
    (representation :
      Result ids.projection result initialMemory view) :
    ∃ bodyMemory callMemory finalMemory,
      Nonempty
          (LeanCodegen.EmitC.GeneratedMain.Clight1Execution.Inline.ResultGetValueExecution
            (clightModel program runtime)
            (Clight1FunctionEntry program runtime)
            ids result
            (.int (UInt32.ofNat 0))
            view.payload
            view.payload
            initialMemory bodyMemory callMemory finalMemory) ∧
        initialMemory.PreservesExistingBlocks finalMemory := by
  obtain ⟨locals, temps, bodyMemory, entry⟩ :=
    Entry.unary_nonempty program runtime (Clight1Header.resultGetValueFunction ids) _ _
      result initialMemory rfl rfl (.pointer _ _)
  have entryPreservation :
      initialMemory.PreservesExistingBlocks bodyMemory :=
    Memory.functionEntry_preservesExistingBlocks
      program runtime entry
  have bodyRepresentation :
      Result ids.projection result bodyMemory view :=
    Layout.result_preserved representation entryPreservation
  obtain
      ⟨dataPointer, nestedBodyMemory, callMemory, nestedFinalMemory,
        ⟨nestedExecution⟩, objectGetPreservation⟩ :=
    Represented.Projection.objectGetZero
      program runtime certificate composites_eq bodyRepresentation
  rcases bodyRepresentation with
    ⟨block, offset, result_eq, _valid, _tagRead, _payloadRead,
      payloadCanonical⟩
  subst result
  let parameter :=
    Parameters.singleton entry rfl
      (Parameters.heapObjectPointerReadback
        program runtime block offset)
  let resolution :=
    certificate.objectGetResolution runtime entry
  have objectParameter_ne_indexParameter :
      ids.projection.objectParameter ≠
        ids.projection.indexParameter := by
    apply Program.GeneratedMainInlineHeader.sourceIdentifier_ne
    decide
  have objectParameter_ne_temporary :
      ids.projection.objectParameter ≠
        ids.projection.callTemporary := by
    change
      LP64ClightContext.sourceIdentifier "o" ≠
        LP64ClightContext.freshIdentifier 0
    simp [LP64ClightContext.sourceIdentifier,
      LP64ClightContext.freshIdentifier]
  have indexParameter_ne_temporary :
      ids.projection.indexParameter ≠
        ids.projection.callTemporary := by
    change
      LP64ClightContext.sourceIdentifier "i" ≠
        LP64ClightContext.freshIdentifier 0
    simp [LP64ClightContext.sourceIdentifier,
      LP64ClightContext.freshIdentifier]
  let callee :=
    nestedExecution.callee
      objectParameter_ne_indexParameter
      objectParameter_ne_temporary
      indexParameter_ne_temporary
      ids.inlineCallTemporary locals temps
  obtain ⟨finalMemory, execution, preservation⟩ :=
    LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Inline.resultGetValueWithCleanup
      program runtime locals temps entry parameter
      (Scalar.objectPointerIdentityCast
        program runtime bodyMemory block offset)
      (Scalar.zeroToUInt32Cast
        program runtime bodyMemory)
      (by rfl)
      resolution callee
      (Scalar.canonicalObjectPointerIdentityCast
        program runtime nestedFinalMemory view.payload payloadCanonical)
      objectGetPreservation
  exact
    ⟨bodyMemory, nestedFinalMemory, finalMemory,
      execution, preservation⟩

end LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Represented.Inline
