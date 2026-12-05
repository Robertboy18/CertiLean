/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Program.InitMem
import LeanCodegen.Runtime.Header.Data
import LeanCodegen.Simulation.Concrete.Inline
import LeanCodegen.Simulation.Concrete.Main.Header
import LeanCodegen.Simulation.Main.Adapter

/-!
# Concrete generated-main programs

The checked LP64 programs around generated `main`: with the reconstructed and with
the exact runtime header, with the entry adapter, and the concrete laws of process
entry, parameters and internal execution.
-/

/-!
## Concrete generated-main parameter laws

This module proves the exact scalar canonicalization and assignment readback
facts for generated `main`'s `argc`, `argv`, and initialization arguments.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Laws

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC

/-- Concrete CompCert laws for generated `main` parameter initialization. -/
theorem generatedMainParameters
    (program : CheckedProgram)
    (runtime : Runtime.Interface) :
    GeneratedMainSimulation.CompCertV318GeneratedMainParameterLaws
      (clightModel program runtime)
      (allocator program runtime) where
  assignmentSeparation :=
    assignmentSeparation program runtime
  entryLocalBlocksInjective :=
    functionEntryLocalBlocksInjective program runtime
  signedZeroCasted := by
    intro memory
    change
      Scalar.cast (Memory.scalarContext program.composites)
          (.int 0)
          EntryAdapter.signedIntType
          EntryAdapter.signedIntType
          memory =
        some (.int 0)
    simp [EntryAdapter.signedIntType, Scalar.cast, classifyCast,
      Word32.cast_i32]
  initializationOneCast := by
    intro memory
    change
      Scalar.cast (Memory.scalarContext program.composites)
          (.int 1)
          EntryAdapter.signedIntType
          ScalarClight.uint8Type
          memory =
        some (.int 1)
    rfl
  initializationOneCasted := by
    intro memory
    change
      Scalar.cast (Memory.scalarContext program.composites)
          (.int 1)
          ScalarClight.uint8Type
          ScalarClight.uint8Type
          memory =
        some (.int 1)
    rfl
  initializationOneAssignmentReadback := by
    exact
      (byValueAssignment program runtime).byValueReadback
        (.int .i8 .unsigned Clight.noAttr)
        (by
          intro memory
          change
            Scalar.cast (Memory.scalarContext program.composites)
                (.int 1)
                ScalarClight.uint8Type
                ScalarClight.uint8Type
                memory =
              some (.int 1)
          rfl)
  signedZeroAssignmentReadback := by
    exact
      (byValueAssignment program runtime).byValueReadback
        (.int .i32 .signed Clight.noAttr)
        (by
          intro memory
          change
            Scalar.cast (Memory.scalarContext program.composites)
                (.int 0)
                EntryAdapter.signedIntType
                EntryAdapter.signedIntType
                memory =
              some (.int 0)
          simp [EntryAdapter.signedIntType, Scalar.cast, classifyCast,
            Word32.cast_i32])
  argvZeroCasted := by
    intro signedness memory
    change
      Scalar.cast (Memory.scalarContext program.composites)
          (.long 0)
          (GeneratedMain.argumentVectorType signedness)
          (GeneratedMain.argumentVectorType signedness)
          memory =
        some (.long 0)
    rfl
  argvZeroAssignmentReadback := by
    intro signedness
    exact
      (byValueAssignment program runtime).byValueReadback
        (.pointer
          (ToClight.pointerType (ToClight.charType signedness))
          Clight.noAttr)
        (by
          intro memory
          change
            Scalar.cast (Memory.scalarContext program.composites)
                (.long 0)
                (GeneratedMain.argumentVectorType signedness)
                (GeneratedMain.argumentVectorType signedness)
                memory =
              some (.long 0)
          rfl)

end LeanCodegen.CompCert.V318.Concrete.Laws

/-!
## Concrete process-entry laws

This module proves the exact function classification, argument casts, and
empty-local cleanup computations used by the verified process adapter.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Laws

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC

/-- Concrete CompCert laws for invoking generated `main` from process entry. -/
theorem processEntry
    (program : CheckedProgram)
    (runtime : Runtime.Interface) :
    GeneratedMainSimulation.CompCertV318ProcessEntryLaws
      (clightModel program runtime) where
  classifyGeneratedMain := by
    intro charSignedness
    rfl
  signedIntSameTypeCast := by
    intro bits memory
    change
      Scalar.cast (Memory.scalarContext program.composites)
          (.int bits)
          EntryAdapter.signedIntType
          EntryAdapter.signedIntType
          memory =
        some (.int bits)
    simp [EntryAdapter.signedIntType, Scalar.cast, classifyCast,
      Word32.cast_i32]
  argvZeroCast := by
    intro charSignedness memory
    change
      Scalar.cast (Memory.scalarContext program.composites)
          (.int 0)
          EntryAdapter.signedIntType
          (GeneratedMain.argumentVectorType charSignedness)
          memory =
        some (.long 0)
    rfl
  wrapperBlocksEmpty := by
    rfl
  freeEmptyWrapperLocals := by
    intro memory
    rfl

end LeanCodegen.CompCert.V318.Concrete.Laws

/-!
## Checked complete programs with the exact generated-main runtime header

This module packages a complete emitted LP64 translation unit whose transparent
generated-main helpers are represented by their pinned internal Clight bodies.
Its checked composite environment contains the Lean object header, constructor
wrapper, and once-cell layout required by those bodies.
-/

namespace LeanCodegen.EmitC.Program

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC
open LeanCodegen.EmitC.GeneratedMain

/--
Construct the concrete checked-program package for the exact generated-main
header and the complete assembled LP64 translation unit.
-/
def Certificate.lp64_headerCheckedProgram
    {moduleName : Lean.Name}
    {declarationNames : Array Lean.Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certificate :
      Certificate moduleName declarationNames output
        resolved runtime LP64ClightContext.context header main)
    (importedInitializationFunctions : List String)
    (headerBuilt :
      InlineRuntimeHeaderClight.build
          LP64ClightContext.context importedInitializationFunctions =
        .ok header) :
    CheckedProgram where
  input := certificate.program
  composites :=
    LeanCodegen.CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.compositeEnvironment
  compositeCheck := by
    have programCompositeTypes_eq :
        certificate.program.compositeTypes =
          header.compositeTypes :=
      Program.assemble_compositeTypes_eq
        LP64ClightContext.context header certificate.clight.lowered
          certificate.strings main certificate.program
          certificate.assemble_eq
    have headerCompositeTypes_eq :
        header.compositeTypes =
          InlineHeaderClight.compositeTypes
              LeanCodegen.CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers ++
            [OnceCellClight.composite
              LP64ClightContext.onceCellIdentifiers] :=
      InlineRuntimeHeaderClight.build_compositeTypes_eq
        LP64ClightContext.context importedInitializationFunctions header
          LP64ClightContext.onceCellIdentifiers
          LeanCodegen.CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers
          LP64ClightContext.onceCellIdentifiers_eq
          LeanCodegen.CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers_eq
          headerBuilt
    rw [programCompositeTypes_eq, headerCompositeTypes_eq]
    exact
      LeanCodegen.CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.build_compositeEnvironment

/--
The checked program that `lp64_headerCheckedProgram` builds from a certificate has the
certificate's program as its input.
-/
@[simp]
theorem Certificate.lp64_headerCheckedProgram_input
    {moduleName : Lean.Name}
    {declarationNames : Array Lean.Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certificate :
      Certificate moduleName declarationNames output
        resolved runtime LP64ClightContext.context header main)
    (importedInitializationFunctions : List String)
    (headerBuilt :
      InlineRuntimeHeaderClight.build
          LP64ClightContext.context importedInitializationFunctions =
        .ok header) :
    (certificate.lp64_headerCheckedProgram
      importedInitializationFunctions headerBuilt).input =
        certificate.program :=
  rfl

end LeanCodegen.EmitC.Program

/-!
## Checked exact-header generated-C entry-adapter programs

This module packages the standard zero-argument process wrapper around the
complete LP64 translation unit whose generated-main helpers retain their exact
internal Clight bodies. The wrapper changes only the global definition list
and main identifier, so the checked exact-header composite environment is
preserved.
-/

namespace LeanCodegen.EmitC.EntryAdapter

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC
open LeanCodegen.EmitC.GeneratedMain

/--
Construct the concrete checked program after prepending the process wrapper to
the exact generated-main-header translation unit.
-/
def Certificate.lp64_headerCheckedProgram
    {moduleName : Lean.Name}
    {declarationNames : Array Lean.Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime LP64ClightContext.context header main}
    (certificate : Certificate executable)
    (importedInitializationFunctions : List String)
    (headerBuilt :
      InlineRuntimeHeaderClight.build
          LP64ClightContext.context importedInitializationFunctions =
        .ok header) :
    CheckedProgram :=
  let assembledChecked :=
    executable.assembled.lp64_headerCheckedProgram
      importedInitializationFunctions headerBuilt
  {
    input := certificate.program
    composites := assembledChecked.composites
    compositeCheck := by
      simpa [Certificate.program, adaptProgram, assembledChecked] using
        assembledChecked.compositeCheck
  }

/--
The checked program that `lp64_headerCheckedProgram` builds from an entry-adapter certificate has
the certificate's program as its input.
-/
@[simp]
theorem Certificate.lp64_headerCheckedProgram_input
    {moduleName : Lean.Name}
    {declarationNames : Array Lean.Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime LP64ClightContext.context header main}
    (certificate : Certificate executable)
    (importedInitializationFunctions : List String)
    (headerBuilt :
      InlineRuntimeHeaderClight.build
          LP64ClightContext.context importedInitializationFunctions =
        .ok header) :
    (certificate.lp64_headerCheckedProgram
      importedInitializationFunctions headerBuilt).input =
        certificate.program :=
  rfl

end LeanCodegen.EmitC.EntryAdapter

/-!
## Assembled program for generated-main Clight1 helpers

This module records the transparent source-stage runtime-header definitions
retained by the complete generated translation unit, together with the
adapted external `lean_is_scalar` declaration. The certificate supplies the
duplicate-free definition invariant and exact function membership needed for
concrete global symbol and function lookup.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.EmittedProgram

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC
open LeanCodegen.EmitC.GeneratedMain

private theorem restoredInternalMember
    {identifier : Clight.Ident}
    {function : Clight.Function}
    (member :
      (identifier, .function (.internal function)) ∈
        InlineHeaderClight.definitions ids) :
    (identifier,
      .function
        (.internal
          (Clight1.RestoreLiftedBindings.function [] function))) ∈
        Clight1Header.inlineDefinitions ids := by
  have restored :=
    Clight1.RestoreLiftedBindings.definition_mem_definitionsWithoutLiftedLocals
      member
  simpa [Clight1Header.inlineDefinitions,
    Clight1.RestoreLiftedBindings.definition,
    Clight1.RestoreLiftedBindings.globDef,
    Clight1.RestoreLiftedBindings.fundef] using restored

private theorem unbox_inlineMember :
    (ids.unbox,
      .function (.internal (Clight1Header.unboxFunction ids))) ∈
        Clight1Header.inlineDefinitions ids := by
  simpa [Clight1Header.unboxFunction,
    Clight1Header.withoutLiftedLocals] using
    restoredInternalMember
      (identifier := ids.unbox)
      (function :=
        LeanObjectTagClight.unboxFunction
          (InlineHeaderClight.objectTagIdentifiers ids))
      (by
        simp [InlineHeaderClight.definitions,
          InlineHeaderClight.objectTagIdentifiers,
          LeanObjectTagClight.definitions])

private theorem pointerTag_inlineMember :
    (ids.pointerTag,
      .function (.internal (Clight1Header.pointerTagFunction ids))) ∈
        Clight1Header.inlineDefinitions ids := by
  simpa [Clight1Header.pointerTagFunction,
    Clight1Header.withoutLiftedLocals] using
    restoredInternalMember
      (identifier := ids.pointerTag)
      (function :=
        LeanObjectTagClight.pointerTagFunction
          (InlineHeaderClight.objectTagIdentifiers ids))
      (by
        simp [InlineHeaderClight.definitions,
          InlineHeaderClight.objectTagIdentifiers,
          LeanObjectTagClight.definitions])

private theorem objectTag_inlineMember :
    (ids.objectTag,
      .function (.internal (Clight1Header.objectTagFunction ids))) ∈
        Clight1Header.inlineDefinitions ids := by
  simpa [Clight1Header.objectTagFunction,
    Clight1Header.withoutLiftedLocals] using
    restoredInternalMember
      (identifier := ids.objectTag)
      (function :=
        LeanObjectTagClight.objectTagFunction
          (InlineHeaderClight.objectTagIdentifiers ids))
      (by
        simp [InlineHeaderClight.definitions,
          InlineHeaderClight.objectTagIdentifiers,
          LeanObjectTagClight.definitions])

private theorem toCtor_inlineMember :
    (ids.projection.toCtor,
      .function (.internal (Clight1Header.toCtorFunction ids))) ∈
        Clight1Header.inlineDefinitions ids := by
  simpa [Clight1Header.toCtorFunction,
    Clight1Header.withoutLiftedLocals] using
    restoredInternalMember
      (identifier := ids.projection.toCtor)
      (function :=
        ProjectionHeaderClight.toCtorFunction ids.projection)
      (by
        simp [InlineHeaderClight.definitions,
          ProjectionHeaderClight.definitions])

private theorem objectPointerData_inlineMember :
    (ids.projection.objectPointerData,
      .function
        (.internal (Clight1Header.objectPointerDataFunction ids))) ∈
        Clight1Header.inlineDefinitions ids := by
  simpa [Clight1Header.objectPointerDataFunction,
    Clight1Header.withoutLiftedLocals] using
    restoredInternalMember
      (identifier := ids.projection.objectPointerData)
      (function :=
        ProjectionHeaderClight.objectPointerDataFunction ids.projection)
      (by
        simp [InlineHeaderClight.definitions,
          ProjectionHeaderClight.definitions])

private theorem objectGet_inlineMember :
    (ids.projection.objectGet,
      .function (.internal (Clight1Header.objectGetFunction ids))) ∈
        Clight1Header.inlineDefinitions ids := by
  simpa [Clight1Header.objectGetFunction,
    Clight1Header.withoutLiftedLocals] using
    restoredInternalMember
      (identifier := ids.projection.objectGet)
      (function :=
        ProjectionHeaderClight.objectGetFunction ids.projection)
      (by
        simp [InlineHeaderClight.definitions,
          ProjectionHeaderClight.definitions])

private theorem unboxUInt32_inlineMember :
    (ids.unboxUInt32,
      .function (.internal (Clight1Header.unboxUInt32Function ids))) ∈
        Clight1Header.inlineDefinitions ids := by
  simpa [Clight1Header.unboxUInt32Function,
    Clight1Header.withoutLiftedLocals] using
    restoredInternalMember
      (identifier := ids.unboxUInt32)
      (function := InlineHeaderClight.unboxUInt32Function ids)
      (by
        simp [InlineHeaderClight.definitions,
          InlineHeaderClight.inlineDefinitions])

private theorem resultIsOk_inlineMember :
    (ids.resultIsOk,
      .function (.internal (Clight1Header.resultIsOkFunction ids))) ∈
        Clight1Header.inlineDefinitions ids := by
  simpa [Clight1Header.resultIsOkFunction,
    Clight1Header.withoutLiftedLocals] using
    restoredInternalMember
      (identifier := ids.resultIsOk)
      (function := InlineHeaderClight.resultIsOkFunction ids)
      (by
        simp [InlineHeaderClight.definitions,
          InlineHeaderClight.inlineDefinitions])

private theorem resultGetValue_inlineMember :
    (ids.resultGetValue,
      .function
        (.internal (Clight1Header.resultGetValueFunction ids))) ∈
        Clight1Header.inlineDefinitions ids := by
  simpa [Clight1Header.resultGetValueFunction,
    Clight1Header.withoutLiftedLocals] using
    restoredInternalMember
      (identifier := ids.resultGetValue)
      (function := InlineHeaderClight.resultGetValueFunction ids)
      (by
        simp [InlineHeaderClight.definitions,
          InlineHeaderClight.inlineDefinitions])

/--
Membership of the transparent helpers and the adapted `lean_is_scalar`
declaration in one checked complete program.
-/
structure Certificate (program : CheckedProgram) : Prop where
  definitionNamesNodup :
    (program.input.definitions.map Prod.fst).Nodup
  isScalarMember :
    (ids.isScalar,
      .function
        (LeanObjectTagClight.isScalarFundef
          (InlineHeaderClight.objectTagIdentifiers ids))) ∈
        program.input.definitions
  unboxMember :
    (ids.unbox,
      .function (.internal (Clight1Header.unboxFunction ids))) ∈
        program.input.definitions
  pointerTagMember :
    (ids.pointerTag,
      .function (.internal (Clight1Header.pointerTagFunction ids))) ∈
        program.input.definitions
  objectTagMember :
    (ids.objectTag,
      .function (.internal (Clight1Header.objectTagFunction ids))) ∈
        program.input.definitions
  toCtorMember :
    (ids.projection.toCtor,
      .function (.internal (Clight1Header.toCtorFunction ids))) ∈
        program.input.definitions
  objectPointerDataMember :
    (ids.projection.objectPointerData,
      .function
        (.internal (Clight1Header.objectPointerDataFunction ids))) ∈
        program.input.definitions
  objectGetMember :
    (ids.projection.objectGet,
      .function (.internal (Clight1Header.objectGetFunction ids))) ∈
        program.input.definitions
  unboxUInt32Member :
    (ids.unboxUInt32,
      .function (.internal (Clight1Header.unboxUInt32Function ids))) ∈
        program.input.definitions
  resultIsOkMember :
    (ids.resultIsOk,
      .function (.internal (Clight1Header.resultIsOkFunction ids))) ∈
        program.input.definitions
  resultGetValueMember :
    (ids.resultGetValue,
      .function
        (.internal (Clight1Header.resultGetValueFunction ids))) ∈
        program.input.definitions

/--
A checked program whose input is the program of a complete LP64 certificate
keeps every transparent source-stage helper definition when the certificate's
header retains the transparent generated-main inline slice at `ids`.
-/
theorem Certificate.ofHeaderBoundary
    {moduleName : Lean.Name}
    {declarationNames : Array Lean.Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certificate :
      LeanCodegen.EmitC.Program.Certificate
        moduleName declarationNames output resolved runtimeBoundary
        LP64ClightContext.context header main)
    {program : CheckedProgram}
    (input_eq : program.input = certificate.program)
    (boundary :
      Clight1Header.HeaderBoundaryCertificate LP64ClightContext.context header
        ids) :
    Certificate program := by
  have member :
      ∀ {definition : Clight.Ident × Clight.GlobDef},
        definition ∈ Clight1Header.inlineDefinitions ids →
          definition ∈ program.input.definitions := by
    intro definition inlineMember
    rw [input_eq]
    exact certificate.headerDefinition_mem
      (boundary.definitionsMember _ inlineMember)
  constructor
  · rw [input_eq]
    exact certificate.definitionNamesNodup
  · exact member (DataRuntimeHeaderClight.isScalar_mem_inlineDefinitions _)
  · exact member unbox_inlineMember
  · exact member pointerTag_inlineMember
  · exact member objectTag_inlineMember
  · exact member toCtor_inlineMember
  · exact member objectPointerData_inlineMember
  · exact member objectGet_inlineMember
  · exact member unboxUInt32_inlineMember
  · exact member resultIsOk_inlineMember
  · exact member resultGetValue_inlineMember

/--
The exact LP64 complete-program constructor retains every transparent
source-stage helper definition.
-/
theorem Certificate.ofProgram
    {moduleName : Lean.Name}
    {declarationNames : Array Lean.Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certificate :
      LeanCodegen.EmitC.Program.Certificate
        moduleName declarationNames output resolved runtimeBoundary
        LP64ClightContext.context header main)
    (importedInitializationFunctions : List String)
    (headerBuilt :
      InlineRuntimeHeaderClight.build
          LP64ClightContext.context importedInitializationFunctions =
        .ok header) :
    Certificate
      (LeanCodegen.EmitC.Program.Certificate.lp64_headerCheckedProgram
        certificate importedInitializationFunctions headerBuilt) :=
  Certificate.ofHeaderBoundary certificate rfl
    (InlineRuntimeHeaderClight.inlineBoundaryCertificate_of_build
      LP64ClightContext.context importedInitializationFunctions header ids
      Program.GeneratedMainInlineHeader.identifiers_eq
      Program.GeneratedMainInlineHeader.pointerBits_eq
      Program.GeneratedMainInlineHeader.leanObjectType_eq
      headerBuilt)

private theorem adaptedDefinitionMember
    {moduleName : Lean.Name}
    {declarationNames : Array Lean.Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtimeBoundary LP64ClightContext.context header main}
    (certificate : EntryAdapter.Certificate executable)
    {definition : Clight.Ident × Clight.GlobDef}
    (member : definition ∈ executable.assembled.program.definitions) :
    definition ∈ certificate.program.definitions := by
  simp only [EntryAdapter.Certificate.program, EntryAdapter.adaptProgram,
    List.mem_cons]
  exact Or.inr member

/--
Prepending the standard process-entry wrapper preserves every exact internal
generated-main helper and the duplicate-free definition invariant.
-/
theorem Certificate.ofEntryAdapter
    {moduleName : Lean.Name}
    {declarationNames : Array Lean.Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtimeBoundary LP64ClightContext.context header main}
    (certificate : EntryAdapter.Certificate executable)
    (importedInitializationFunctions : List String)
    (headerBuilt :
      InlineRuntimeHeaderClight.build
          LP64ClightContext.context importedInitializationFunctions =
        .ok header) :
    Certificate
      (certificate.lp64_headerCheckedProgram
        importedInitializationFunctions headerBuilt) := by
  let assembledCertificate :=
    Certificate.ofProgram executable.assembled
      importedInitializationFunctions headerBuilt
  constructor
  · exact certificate.definitionNamesNodup
  · apply adaptedDefinitionMember certificate
    simpa using assembledCertificate.isScalarMember
  · apply adaptedDefinitionMember certificate
    simpa using assembledCertificate.unboxMember
  · apply adaptedDefinitionMember certificate
    simpa using assembledCertificate.pointerTagMember
  · apply adaptedDefinitionMember certificate
    simpa using assembledCertificate.objectTagMember
  · apply adaptedDefinitionMember certificate
    simpa using assembledCertificate.toCtorMember
  · apply adaptedDefinitionMember certificate
    simpa using assembledCertificate.objectPointerDataMember
  · apply adaptedDefinitionMember certificate
    simpa using assembledCertificate.objectGetMember
  · apply adaptedDefinitionMember certificate
    simpa using assembledCertificate.unboxUInt32Member
  · apply adaptedDefinitionMember certificate
    simpa using assembledCertificate.resultIsOkMember
  · apply adaptedDefinitionMember certificate
    simpa using assembledCertificate.resultGetValueMember

/-- Resolve any certified internal helper in the concrete CompCert model. -/
noncomputable def Certificate.resolveInternal
    {program : CheckedProgram}
    (certificate : Certificate program)
    (runtime : Runtime.Interface)
    {locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {memory : Memory.State}
    {identifier : Clight.Ident}
    {type : Clight.CType}
    {function : Clight.Function}
    (functionType :
      ClightSemantics.functionType function = type)
    (member :
      (identifier, .function (.internal function)) ∈
        program.input.definitions)
    (localAbsent : locals identifier = none) :
    InternalFunctionExecution.Resolution
      (clightModel program runtime) locals memory identifier type
      function :=
  InternalFunctionProgram.resolveInternal
    ((Laws.globalEnvironment program runtime memory).toProgramGlobalEnvironment
      certificate.definitionNamesNodup)
    functionType member locals localAbsent

/-- Resolve `lean_to_ctor` from inside the exact `lean_ctor_obj_cptr` entry. -/
noncomputable def Certificate.toCtorResolution
    {program : CheckedProgram}
    (certificate : Certificate program)
    (runtime : Runtime.Interface)
    {objectValue : Value}
    {initialMemory bodyMemory : Memory.State}
    {locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    (entry :
      LeanCodegen.CompCert.V318.Concrete.Laws.Clight1FunctionEntry
        program runtime
        (Clight1Header.objectPointerDataFunction ids)
        [objectValue] initialMemory locals temps bodyMemory) :
    InternalFunctionExecution.Resolution
      (clightModel program runtime) locals bodyMemory
      ids.projection.toCtor
      (ProjectionHeaderClight.unaryFunctionType
        (ProjectionHeaderClight.objectPointerType ids.projection)
        (ProjectionHeaderClight.ctorPointerType ids.projection))
      (Clight1Header.toCtorFunction ids) := by
  apply certificate.resolveInternal runtime
  · rfl
  · exact certificate.toCtorMember
  · apply entry.localAbsent
    have distinct :
        ids.projection.toCtor ≠ ids.projection.objectParameter := by
      apply Program.GeneratedMainInlineHeader.sourceIdentifier_ne
      decide
    simpa [Clight1Header.objectPointerDataFunction,
      Clight1Header.withoutLiftedLocals,
      ProjectionHeaderClight.objectPointerDataFunction] using distinct

/--
Resolve `lean_ctor_obj_cptr` from inside the exact two-argument
`lean_ctor_get` entry.
-/
noncomputable def Certificate.objectPointerDataResolution
    {program : CheckedProgram}
    (certificate : Certificate program)
    (runtime : Runtime.Interface)
    {objectValue indexValue : Value}
    {initialMemory bodyMemory : Memory.State}
    {locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    (entry :
      LeanCodegen.CompCert.V318.Concrete.Laws.Clight1FunctionEntry
        program runtime
        (Clight1Header.objectGetFunction ids)
        [objectValue, indexValue]
        initialMemory locals temps bodyMemory) :
    InternalFunctionExecution.Resolution
      (clightModel program runtime) locals bodyMemory
      ids.projection.objectPointerData
      (ProjectionHeaderClight.unaryFunctionType
        (ProjectionHeaderClight.objectPointerType ids.projection)
        (ProjectionHeaderClight.objectPointerPointerType ids.projection))
      (Clight1Header.objectPointerDataFunction ids) := by
  apply certificate.resolveInternal runtime
  · rfl
  · exact certificate.objectPointerDataMember
  · apply entry.localAbsent
    have objectDistinct :
        ids.projection.objectPointerData ≠
          ids.projection.objectParameter := by
      apply Program.GeneratedMainInlineHeader.sourceIdentifier_ne
      decide
    have indexDistinct :
        ids.projection.objectPointerData ≠
          ids.projection.indexParameter := by
      apply Program.GeneratedMainInlineHeader.sourceIdentifier_ne
      decide
    simp [Clight1Header.objectGetFunction,
      Clight1Header.withoutLiftedLocals,
      ProjectionHeaderClight.objectGetFunction,
      objectDistinct, indexDistinct]

/--
Resolve `lean_unbox` from inside the exact LP64
`lean_unbox_uint32` wrapper.
-/
noncomputable def Certificate.unboxResolution
    {program : CheckedProgram}
    (certificate : Certificate program)
    (runtime : Runtime.Interface)
    {objectValue : Value}
    {initialMemory bodyMemory : Memory.State}
    {locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    (entry :
      LeanCodegen.CompCert.V318.Concrete.Laws.Clight1FunctionEntry
        program runtime
        (Clight1Header.unboxUInt32Function ids)
        [objectValue] initialMemory locals temps bodyMemory) :
    InternalFunctionExecution.Resolution
      (clightModel program runtime) locals bodyMemory
      ids.unbox
      (InlineHeaderClight.unaryFunctionType
        ids LeanObjectTagClight.uint64Type)
      (Clight1Header.unboxFunction ids) := by
  apply certificate.resolveInternal runtime
  · rfl
  · exact certificate.unboxMember
  · apply entry.localAbsent
    have distinct :
        ids.unbox ≠ ids.projection.objectParameter := by
      apply Program.GeneratedMainInlineHeader.sourceIdentifier_ne
      decide
    simpa [Clight1Header.unboxUInt32Function,
      Clight1Header.withoutLiftedLocals,
      InlineHeaderClight.unboxUInt32Function] using distinct

/--
Resolve `lean_ptr_tag` from inside the exact
`lean_io_result_is_ok` wrapper.
-/
noncomputable def Certificate.pointerTagResolution
    {program : CheckedProgram}
    (certificate : Certificate program)
    (runtime : Runtime.Interface)
    {resultObject : Value}
    {initialMemory bodyMemory : Memory.State}
    {locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    (entry :
      LeanCodegen.CompCert.V318.Concrete.Laws.Clight1FunctionEntry
        program runtime
        (Clight1Header.resultIsOkFunction ids)
        [resultObject] initialMemory locals temps bodyMemory) :
    InternalFunctionExecution.Resolution
      (clightModel program runtime) locals bodyMemory
      ids.pointerTag
      (InlineHeaderClight.unaryFunctionType
        ids LeanObjectTagClight.uint8Type)
      (Clight1Header.pointerTagFunction ids) := by
  apply certificate.resolveInternal runtime
  · rfl
  · exact certificate.pointerTagMember
  · apply entry.localAbsent
    have distinct :
        ids.pointerTag ≠ ids.resultParameter := by
      apply Program.GeneratedMainInlineHeader.sourceIdentifier_ne
      decide
    simpa [Clight1Header.resultIsOkFunction,
      Clight1Header.withoutLiftedLocals,
      InlineHeaderClight.resultIsOkFunction] using distinct

/--
Resolve `lean_ctor_get` from inside the exact
`lean_io_result_get_value` wrapper.
-/
noncomputable def Certificate.objectGetResolution
    {program : CheckedProgram}
    (certificate : Certificate program)
    (runtime : Runtime.Interface)
    {resultObject : Value}
    {initialMemory bodyMemory : Memory.State}
    {locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    (entry :
      LeanCodegen.CompCert.V318.Concrete.Laws.Clight1FunctionEntry
        program runtime
        (Clight1Header.resultGetValueFunction ids)
        [resultObject] initialMemory locals temps bodyMemory) :
    InternalFunctionExecution.Resolution
      (clightModel program runtime) locals bodyMemory
      ids.projection.objectGet
      (ProjectionHeaderClight.getterFunctionType
        ids.projection (InlineHeaderClight.objectPointerType ids))
      (Clight1Header.objectGetFunction ids) := by
  apply certificate.resolveInternal runtime
  · rfl
  · exact certificate.objectGetMember
  · apply entry.localAbsent
    have distinct :
        ids.projection.objectGet ≠ ids.resultParameter := by
      apply Program.GeneratedMainInlineHeader.sourceIdentifier_ne
      decide
    simpa [Clight1Header.resultGetValueFunction,
      Clight1Header.withoutLiftedLocals,
      InlineHeaderClight.resultGetValueFunction] using distinct

end LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.EmittedProgram

/-!
## Concrete generated-main internal execution

This module fixes the concrete LP64 model, allocator, source-identifier
certificate, and function-entry memory laws around execution of the exact
generated `main` body. The program is `lp64_headerCheckedProgram`, checked
against the header of `InlineRuntimeHeaderClight.build`, which defines the
`lean.h` inline helpers generated `main` calls as internal functions and has
the composite environment `GeneratedMainInlineHeader.compositeEnvironment`
that the generated-main body simulation (`Body.exists_execution_returns`)
requires. The remaining body resource is the point supplied by the IR
execution induction.
-/

namespace LeanCodegen.EmitC.EntryAdapter

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC

/--
The exact concrete body-execution obligation left after constructing
generated `main`'s automatic allocation and two parameter stores.
-/
abbrev Certificate.LP64GeneratedMainBodyExecution
    {moduleName : Lean.Name}
    {declarationNames : Array Lean.Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime LP64ClightContext.context header main}
    (certificate : Certificate executable)
    (importedInitializationFunctions : List String)
    (headerBuilt :
      GeneratedMain.InlineRuntimeHeaderClight.build
          LP64ClightContext.context importedInitializationFunctions =
        .ok header)
    (runtimeInterface : Runtime.Interface)
    {generatedMain :
      GeneratedMain.Certificate certificate.occurrence}
    (data :
      GeneratedMainSimulation.InitializationPrefixLoweringData generatedMain)
    (initialMemory : Memory.State) :=
  let program :=
    certificate.lp64_headerCheckedProgram
      importedInitializationFunctions headerBuilt
  let model := clightModel program runtimeInterface
  let localAllocator := allocator program runtimeInterface
  let functionEntry :=
    GeneratedMainSimulation.GeneratedMainFunctionEntryResources.ofMemoryLaws
      data model localAllocator (model.longValue 0) initialMemory
      LP64ClightContext.sourceIdentifiersInjective
      (Concrete.Laws.functionEntry program runtimeInterface)
  GeneratedMainSimulation.GeneratedMainBodyExecutionResources data model
    (ClightSemantics.functionEntry1 model localAllocator)
    (GeneratedMainSimulation.wrapperCallContinuation certificate model)
    functionEntry.allocationResources.locals
    (ClightSemantics.createUndefinedTemps model
      certificate.occurrence.loweredFunction.function.temporaries)
    functionEntry.entryMemory

/--
Package an exact generated-main body execution as a concrete CompCert
internal-function execution. Allocation and parameter initialization are
constructed from the concrete memory model.
-/
noncomputable def Certificate.lp64_internalExecutionResources
    {moduleName : Lean.Name}
    {declarationNames : Array Lean.Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime LP64ClightContext.context header main}
    (certificate : Certificate executable)
    (importedInitializationFunctions : List String)
    (headerBuilt :
      GeneratedMain.InlineRuntimeHeaderClight.build
          LP64ClightContext.context importedInitializationFunctions =
        .ok header)
    (runtimeInterface : Runtime.Interface)
    {generatedMain :
      GeneratedMain.Certificate certificate.occurrence}
    {data :
      GeneratedMainSimulation.InitializationPrefixLoweringData generatedMain}
    (initialMemory : Memory.State)
    (body :
      certificate.LP64GeneratedMainBodyExecution
        importedInitializationFunctions headerBuilt runtimeInterface data
        initialMemory) :
    GeneratedMainSimulation.GeneratedMainInternalExecutionResources data
      (clightModel
        (certificate.lp64_headerCheckedProgram
          importedInitializationFunctions headerBuilt)
        runtimeInterface)
      (allocator
        (certificate.lp64_headerCheckedProgram
          importedInitializationFunctions headerBuilt)
        runtimeInterface)
      (GeneratedMainSimulation.wrapperCallContinuation certificate
        (clightModel
          (certificate.lp64_headerCheckedProgram
            importedInitializationFunctions headerBuilt)
          runtimeInterface))
      ((clightModel
        (certificate.lp64_headerCheckedProgram
          importedInitializationFunctions headerBuilt)
        runtimeInterface).longValue 0)
      initialMemory where
  sourceIdentifiersInjective :=
    LP64ClightContext.sourceIdentifiersInjective
  memoryLaws :=
    Concrete.Laws.functionEntry
      (certificate.lp64_headerCheckedProgram
        importedInitializationFunctions headerBuilt)
      runtimeInterface
  body := body

end LeanCodegen.EmitC.EntryAdapter

/-!
## Concrete execution resources for generated-C process entry

This module fixes the checked LP64 program (`lp64_headerCheckedProgram`,
over the header of `InlineRuntimeHeaderClight.build`), concrete Clight model,
automatic allocator, initial memory, global environment, function
classification, and process-entry computations around the generated-main
execution derived from the IR simulation.

The remaining inputs describe source-specific execution of the exact
generated-main body and its returned 32-bit value.
-/

namespace LeanCodegen.EmitC.EntryAdapter

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC

/--
Assemble all concrete LP64 model laws around one generated-main internal
execution at a constructed initial memory.
-/
noncomputable def Certificate.lp64_adaptedExecutionResources
    {moduleName : Lean.Name}
    {declarationNames : Array Lean.Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {checkedExecutable :
      Program.CheckedExecutableCertificate moduleName
        declarationNames output resolved runtime LP64ClightContext.context
        header main}
    (certificate : Certificate checkedExecutable.executable)
    (importedInitializationFunctions : List String)
    (headerBuilt :
      GeneratedMain.InlineRuntimeHeaderClight.build
          LP64ClightContext.context importedInitializationFunctions =
        .ok header)
    (runtimeInterface : Runtime.Interface)
    {generatedMain :
      GeneratedMain.Certificate certificate.occurrence}
    {data :
      GeneratedMainSimulation.InitializationPrefixLoweringData generatedMain}
    (initialMemory : Memory.State)
    (initialMemory_eq :
      Global.initialMemory certificate.program = some initialMemory)
    (internalExecution :
      GeneratedMainSimulation.GeneratedMainInternalExecutionResources
        data
        (clightModel
          (certificate.lp64_headerCheckedProgram
            importedInitializationFunctions headerBuilt)
          runtimeInterface)
        (allocator
          (certificate.lp64_headerCheckedProgram
            importedInitializationFunctions headerBuilt)
          runtimeInterface)
        (GeneratedMainSimulation.wrapperCallContinuation certificate
          (clightModel
            (certificate.lp64_headerCheckedProgram
              importedInitializationFunctions headerBuilt)
            runtimeInterface))
        ((clightModel
          (certificate.lp64_headerCheckedProgram
            importedInitializationFunctions headerBuilt)
          runtimeInterface).longValue 0)
        initialMemory)
    (resultBits : UInt32)
    (returnedValue_eq :
      internalExecution.body.suffix.returnResult.returnedValue =
        (clightModel
          (certificate.lp64_headerCheckedProgram
            importedInitializationFunctions headerBuilt)
          runtimeInterface).intValue resultBits) :
    GeneratedMainSimulation.AdaptedProgramExecutionResources
      certificate generatedMain data
      (clightModel
        (certificate.lp64_headerCheckedProgram
          importedInitializationFunctions headerBuilt)
        runtimeInterface)
      (allocator
        (certificate.lp64_headerCheckedProgram
          importedInitializationFunctions headerBuilt)
        runtimeInterface)
      initialMemory where
  initialMemory_eq := by
    simpa [clightModel] using initialMemory_eq
  globalLaws := by
    simpa using
      Concrete.Laws.globalEnvironmentAtEveryMemory
        (certificate.lp64_headerCheckedProgram
          importedInitializationFunctions headerBuilt)
        runtimeInterface
  runtimeDeclarationSeparation :=
    checkedExecutable.runtimeDeclarationSeparation
  functionClassification :=
    Concrete.Laws.functionClassification
      (certificate.lp64_headerCheckedProgram
        importedInitializationFunctions headerBuilt)
      runtimeInterface
  processEntryLaws :=
    Concrete.Laws.processEntry
      (certificate.lp64_headerCheckedProgram
        importedInitializationFunctions headerBuilt)
      runtimeInterface
  parameterLaws :=
    Concrete.Laws.generatedMainParameters
      (certificate.lp64_headerCheckedProgram
        importedInitializationFunctions headerBuilt)
      runtimeInterface
  internalExecution := internalExecution
  resultBits := resultBits
  returnedValue_eq := returnedValue_eq

/--
Assemble concrete LP64 process execution directly from the exact generated
`main` body. Source identifiers, automatic allocation, parameter stores, and
the internal-function transition are all constructed by the concrete model.
-/
noncomputable def Certificate.lp64_adaptedExecutionResourcesOfBody
    {moduleName : Lean.Name}
    {declarationNames : Array Lean.Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {checkedExecutable :
      Program.CheckedExecutableCertificate moduleName
        declarationNames output resolved runtime LP64ClightContext.context
        header main}
    (certificate : Certificate checkedExecutable.executable)
    (importedInitializationFunctions : List String)
    (headerBuilt :
      GeneratedMain.InlineRuntimeHeaderClight.build
          LP64ClightContext.context importedInitializationFunctions =
        .ok header)
    (runtimeInterface : Runtime.Interface)
    {generatedMain :
      GeneratedMain.Certificate certificate.occurrence}
    {data :
      GeneratedMainSimulation.InitializationPrefixLoweringData generatedMain}
    (initialMemory : Memory.State)
    (initialMemory_eq :
      Global.initialMemory certificate.program = some initialMemory)
    (body :
      certificate.LP64GeneratedMainBodyExecution
        importedInitializationFunctions headerBuilt runtimeInterface data
        initialMemory)
    (resultBits : UInt32)
    (returnedValue_eq :
      body.suffix.returnResult.returnedValue =
        (clightModel
          (certificate.lp64_headerCheckedProgram
            importedInitializationFunctions headerBuilt)
          runtimeInterface).intValue resultBits) :
    GeneratedMainSimulation.AdaptedProgramExecutionResources
      certificate generatedMain data
      (clightModel
        (certificate.lp64_headerCheckedProgram
          importedInitializationFunctions headerBuilt)
        runtimeInterface)
      (allocator
        (certificate.lp64_headerCheckedProgram
          importedInitializationFunctions headerBuilt)
        runtimeInterface)
      initialMemory :=
  certificate.lp64_adaptedExecutionResources
    importedInitializationFunctions headerBuilt runtimeInterface
    initialMemory initialMemory_eq
    (certificate.lp64_internalExecutionResources
      importedInitializationFunctions headerBuilt runtimeInterface
      initialMemory body)
    resultBits returnedValue_eq

/--
The adapted LP64 program checked against the header of
`InlineRuntimeHeaderClight.build` (`lp64_headerCheckedProgram`) has an
initial memory in the concrete Clight model of every runtime interface.
-/
theorem Certificate.lp64_initialExecutionMemory_exists
    {moduleName : Lean.Name}
    {declarationNames : Array Lean.Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime LP64ClightContext.context header main}
    (certificate : Certificate executable)
    (importedInitializationFunctions : List String)
    (headerBuilt :
      GeneratedMain.InlineRuntimeHeaderClight.build
          LP64ClightContext.context importedInitializationFunctions =
        .ok header)
    (runtimeInterface : Runtime.Interface) :
    ∃ initialMemory,
      (clightModel
        (certificate.lp64_headerCheckedProgram
          importedInitializationFunctions headerBuilt)
        runtimeInterface).initialMemory
          certificate.program =
        some initialMemory := by
  obtain ⟨initialMemory, initialMemory_eq⟩ :=
    certificate.lp64_initialMemory_exists
      importedInitializationFunctions headerBuilt
  exact ⟨initialMemory, by simpa [clightModel] using initialMemory_eq⟩

end LeanCodegen.EmitC.EntryAdapter
