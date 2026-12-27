/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Cases.ObjTag

/-!
# The `lean_obj_tag` slice of the replacement runtime header

`clight1ObjectTagSlice_of_certificate` discharges
`IsScalarRuntimeLayer.Clight1ObjectTagSlice`, the hypothesis of the Clight1
`lean_obj_tag` callee and of the object-discriminant `cases` routes in
`Simulation.Concrete.Cases.ObjTag`, for every LP64 complete-program
certificate whose header is the replacement runtime header built by
`InlineRuntimeHeaderClight.build`. The definitions come from
`EmittedProgram.Certificate.ofProgram`, the layout from
`compositeEnvironment_objectComposite`, and the separations from the
injectivity of LP64 source and fresh identifiers. `objectTag_identifier` and
`leanObjectType_eq_objectType` are the two LP64 context facts that the
object-discriminant `cases` routes take besides the slice.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer

open CertiLean.CompCert.V318
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain

/--
The concrete layout environment of the replacement runtime header maps the
`lean_object` composite to the checked `lean_object` layout of the
`lean_obj_tag` slice.
-/
theorem compositeEnvironment_objectComposite :
    Program.GeneratedMainInlineHeader.compositeEnvironment
        Program.GeneratedMainInlineHeader.identifiers.projection.objectComposite =
      some (InlineHeaderClight.objectTagIdentifiers
        Program.GeneratedMainInlineHeader.identifiers).objectLayout := by
  simp [Program.GeneratedMainInlineHeader.compositeEnvironment,
    CompositeEnvironment.set,
    Ne.symm Program.GeneratedMainInlineHeader.onceCell_ne_objectComposite,
    Ne.symm Program.GeneratedMainInlineHeader.ctorComposite_ne_objectComposite,
    ConcreteTypeLayout.Projection.objectEnvironment]
  rfl

/--
Every LP64 program checked against the replacement runtime header
(`InlineRuntimeHeaderClight.build`) satisfies the Clight1 `lean_obj_tag` slice
for the generated-main identifiers: the adapted `lean_is_scalar` and the
Clight1 `lean_unbox`, `lean_ptr_tag` and `lean_obj_tag` are definitions of the
program, its definition names are duplicate-free, its composite environment
has the checked `lean_object` layout, and the slice's identifier separations
hold.
-/
theorem clight1ObjectTagSlice_of_certificate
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
    Clight1ObjectTagSlice
      (certificate.lp64_headerCheckedProgram
        importedInitializationFunctions headerBuilt)
      Program.GeneratedMainInlineHeader.identifiers := by
  have members :=
    Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate.ofProgram
      certificate
      importedInitializationFunctions headerBuilt
  exact {
    namesNodup := members.definitionNamesNodup
    isScalarMember := members.isScalarMember
    unboxMember := members.unboxMember
    pointerTagMember := members.pointerTagMember
    objectTagMember := members.objectTagMember
    objectLayout := by
      have composites :
          (certificate.lp64_headerCheckedProgram
              importedInitializationFunctions headerBuilt).composites =
            Program.GeneratedMainInlineHeader.compositeEnvironment := rfl
      rw [composites]
      exact compositeEnvironment_objectComposite
    parameter_ne_isScalarTemporary := by
      show LP64ClightContext.sourceIdentifier "o" ≠
        LP64ClightContext.freshIdentifier 2
      exact LP64ClightContext.sourceIdentifier_ne_freshIdentifier "o" 2
    parameter_ne_pointerTagTemporary := by
      show LP64ClightContext.sourceIdentifier "o" ≠
        LP64ClightContext.freshIdentifier 1
      exact LP64ClightContext.sourceIdentifier_ne_freshIdentifier "o" 1
    parameter_ne_unboxTemporary := by
      show LP64ClightContext.sourceIdentifier "o" ≠
        LP64ClightContext.freshIdentifier 0
      exact LP64ClightContext.sourceIdentifier_ne_freshIdentifier "o" 0
    isScalar_ne_parameter :=
      Program.GeneratedMainInlineHeader.sourceIdentifier_ne (by decide)
    unbox_ne_parameter :=
      Program.GeneratedMainInlineHeader.sourceIdentifier_ne (by decide)
    pointerTag_ne_parameter :=
      Program.GeneratedMainInlineHeader.sourceIdentifier_ne (by decide)
    tagField_ne_referenceCountField :=
      Program.GeneratedMainInlineHeader.sourceIdentifier_ne (by decide)
    tagField_ne_scalarSizeField :=
      Program.GeneratedMainInlineHeader.sourceIdentifier_ne (by decide)
    tagField_ne_otherField :=
      Program.GeneratedMainInlineHeader.sourceIdentifier_ne (by decide) }

/--
The LP64 context resolves `lean_obj_tag` to the generated-main `objectTag`
identifier.
-/
theorem objectTag_identifier :
    LP64ClightContext.context.identifier "lean_obj_tag" =
      some Program.GeneratedMainInlineHeader.identifiers.objectTag :=
  rfl

/--
The LP64 context's `lean_object` type is the object type of the
`lean_obj_tag` header for the generated-main identifiers.
-/
theorem leanObjectType_eq_objectType :
    LP64ClightContext.context.leanObjectType =
      (InlineHeaderClight.objectTagIdentifiers
          Program.GeneratedMainInlineHeader.identifiers).objectType
        :=
  rfl

end CertiLean.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer
