/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Runtime.Header.DataSetters
import CertiLean.Simulation.Concrete.Cases.ObjTagSlice
import CertiLean.Simulation.Concrete.Body.Validate

/-!
# The exclusivity field of a body profile

The `isShared` node of the body validator needs the field `BodyProfile.exclusive`: data
identifiers over the profile's projection identifiers with the header's Clight1
`lean_is_exclusive` chain, the `lean_object` layout of the program at them and distinct
definition names of the program (`ExclusiveChain`). This file proves it for every program and
header below, not for one example:

* `ExclusiveChain.of_certificate`: every program whose composite environment is the one of the
  generated-main inline header and whose definition names are distinct has the chain at the
  generated-main projection identifiers of every header with a `lean_is_exclusive` chain over them;
* `ExclusiveChain.of_dataSetterBuild` and `ExclusiveChain.of_inlineBuild`: so does every header
  built by `DataSetterRuntimeHeaderClight.build` or by `InlineRuntimeHeaderClight.build` (the
  header of the inline-closure configuration) at the LP64 context, for every list of imported
  initializers;
* `BodyProfile.ofExclusive`: the body profile whose only fact is a chain, and
  `BodyProfile.ofExclusive_checkIsShared`: its check accepts every `let c : UInt8 := isShared x`.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.EmitC

/-- Data identifiers whose projection identifiers are `projectionIds`, with the Clight1
`lean_is_exclusive` chain of `header` at them, the `lean_object` layout of `program` at them, and
distinct definition names of `program`: the content of `BodyProfile.exclusive`. -/
def ExclusiveChain (program : CheckedProgram) (projectionIds : ProjectionHeaderClight.Identifiers)
    (header : Program.HeaderBoundary) : Prop :=
  ∃ ids : GeneratedMain.DataRuntimeHeaderClight.Identifiers,
    projectionIds = ids.release.projection ∧
      GeneratedMain.DataRuntimeHeaderClight.ExclusiveBoundaryCertificate
        LP64ClightContext.context header
        (GeneratedMain.DataRuntimeHeaderClight.exclusiveIdentifiers ids) ∧
      program.composites ids.release.projection.objectComposite =
        some (ConcreteTypeLayout.Projection.objectLayout ids.release.projection) ∧
      (program.input.definitions.map Prod.fst).Nodup

/-- Every program whose composite environment is the generated-main inline header's and whose
definition names are distinct has the exclusivity chain at the generated-main projection
identifiers of every header with a `lean_is_exclusive` chain at data identifiers over them. -/
theorem ExclusiveChain.of_certificate {program : CheckedProgram} {header : Program.HeaderBoundary}
    (certified : ∃ ids : GeneratedMain.DataRuntimeHeaderClight.Identifiers,
      GeneratedMain.DataRuntimeHeaderClight.ExclusiveBoundaryCertificate
          LP64ClightContext.context header
          (GeneratedMain.DataRuntimeHeaderClight.exclusiveIdentifiers ids) ∧
        ids.release.projection = Program.GeneratedMainInlineHeader.identifiers.projection)
    (composites : program.composites = Program.GeneratedMainInlineHeader.compositeEnvironment)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup) :
    ExclusiveChain program Program.GeneratedMainInlineHeader.identifiers.projection header := by
  obtain ⟨ids, certificate, projection⟩ := certified
  refine ⟨ids, projection.symm, certificate, ?_, namesNodup⟩
  rw [projection, composites, IsScalarRuntimeLayer.compositeEnvironment_objectComposite]
  simp only [ConcreteTypeLayout.ObjectTag.objectLayout,
    ConcreteTypeLayout.Projection.objectLayout, ProjectionHeaderClight.objectComposite,
    LeanObjectTagClight.objectComposite]
  rfl

/-- Every header built by `DataSetterRuntimeHeaderClight.build` at the LP64 context gives the
exclusivity chain of every program whose composite environment is the generated-main inline
header's and whose definition names are distinct (`ExclusiveChain.of_certificate` with
`DataSetterRuntimeHeaderClight.exclusiveBoundaryCertificate_of_build`). -/
theorem ExclusiveChain.of_dataSetterBuild {program : CheckedProgram}
    {importedInitializationFunctions : List String} {header : Program.HeaderBoundary}
    (built : GeneratedMain.DataSetterRuntimeHeaderClight.build LP64ClightContext.context
      importedInitializationFunctions = .ok header)
    (composites : program.composites = Program.GeneratedMainInlineHeader.compositeEnvironment)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup) :
    ExclusiveChain program Program.GeneratedMainInlineHeader.identifiers.projection header :=
  .of_certificate
    (GeneratedMain.DataSetterRuntimeHeaderClight.exclusiveBoundaryCertificate_of_build
      LP64ClightContext.context importedInitializationFunctions header
      Program.GeneratedMainInlineHeader.identifiers
      Program.GeneratedMainInlineHeader.identifiers_eq
      Program.GeneratedMainInlineHeader.pointerBits_eq
      Program.GeneratedMainInlineHeader.leanObjectType_eq built)
    composites namesNodup

/-- Every header built by `InlineRuntimeHeaderClight.build` at the LP64 context, the header of the
inline-closure configuration, gives the exclusivity chain of every program whose composite
environment is the generated-main inline header's and whose definition names are distinct
(`ExclusiveChain.of_certificate` with `InlineRuntimeHeaderClight.exclusiveBoundaryCertificate_of_build`). -/
theorem ExclusiveChain.of_inlineBuild {program : CheckedProgram}
    {importedInitializationFunctions : List String} {header : Program.HeaderBoundary}
    (built : GeneratedMain.InlineRuntimeHeaderClight.build LP64ClightContext.context
      importedInitializationFunctions = .ok header)
    (composites : program.composites = Program.GeneratedMainInlineHeader.compositeEnvironment)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup) :
    ExclusiveChain program Program.GeneratedMainInlineHeader.identifiers.projection header :=
  .of_certificate
    (GeneratedMain.InlineRuntimeHeaderClight.exclusiveBoundaryCertificate_of_build
      LP64ClightContext.context importedInitializationFunctions header
      Program.GeneratedMainInlineHeader.identifiers
      Program.GeneratedMainInlineHeader.identifiers_eq
      Program.GeneratedMainInlineHeader.pointerBits_eq
      Program.GeneratedMainInlineHeader.leanObjectType_eq built)
    composites namesNodup

/-- The body profile whose only fact is an exclusivity chain, for every program, runtime
interface, projection identifiers, header and primitive set. -/
noncomputable def BodyProfile.ofExclusive {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {header : Program.HeaderBoundary}
    {primitives : Runtime.Primitives} (chain : ExclusiveChain program projectionIds header) :
    BodyProfile program runtime projectionIds header primitives where
  exclusive := some ⟨Classical.choose chain, ⟨Classical.choose_spec chain⟩⟩

/-- The check of `BodyProfile.ofExclusive` accepts every `let c : UInt8 := isShared x`. -/
theorem BodyProfile.ofExclusive_checkIsShared {program : CheckedProgram}
    {runtime : Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {header : Program.HeaderBoundary} {primitives : Runtime.Primitives}
    (chain : ExclusiveChain program projectionIds header) (target value : FVarId) (name : Name) :
    (BodyProfile.ofExclusive (runtime := runtime) (primitives := primitives) chain).checkIsShared
        { fvarId := target, binderName := name, type := ImpureType.uint8,
          value := .isShared value } = true := by
  rfl

end CertiLean.CompCert.V318.Concrete.Runtime
