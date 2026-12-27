/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Base.LoweringCases
public import CertiLean.Program.Assemble
public import CertiLean.Runtime.Header.Inline.LinkedByteTag

/-!
# Assembling the original immediate-object header

`OriginalImmediateHeader.extend base ids` adds to the header boundary `base` the `lean_object`
composite and the five internal definitions `OriginalImmediateHeader.definitions ids`
(`lean_is_scalar` of the unmodified header and the Clight1 `lean_unbox`, `lean_ptr_tag`,
`lean_obj_tag` and `lean_dec`), after it removes the external declarations of `base` that these
define at the same Clight type (`Program.HeaderBoundary.withoutDefined`). The wrapper
`lean_obj_tag_nat` is not added: the lowered translation unit defines it.

* `box_identifiers_of_identifiers`: when `identifiers context` resolves to `ids`, the `lean_box`
  identifiers of its release slice are those that `RuntimeHeaderClight.identifiers context`
  resolves.
* `required_mem_of_assemble`: if `base` contains the Clight1 `lean_box` over these identifiers, the
  lowered unit contains `wrapperFunction ids`, and `Program.assemble` succeeds on `extend base ids`,
  then every entry of `ByteTagCaller.required context ids` (the box, the wrapper and the five
  additions) is a definition of the assembled program.
-/

@[expose] public section

namespace CertiLean.EmitC.OriginalImmediateHeader

open CertiLean.CompCert.V318

/-- The original release slice calls the very box selected by the base runtime header. -/
theorem box_identifiers_of_identifiers {context : ToClight.Context} {ids : Identifiers}
    (resolved : identifiers context = .ok ids) :
    RuntimeHeaderClight.identifiers context = .ok ids.release.box := by
  lowering_cases resolved [identifiers] with tag boxing data wrapper tagTemporary boxTemporary
  subst resolved
  lowering_cases hdata [GeneratedMain.DataRuntimeHeaderClight.identifiers]
    with getRc subRc subParameter decRefCold decRef dec ctorRelease objectsLocal isSt isExclusive
  subst hdata
  exact hboxing

/-- Extend a header with the original immediate-object operations. The wrapper stays in the
lowered file, which owns its inherited declaration. -/
def extend (base : Program.HeaderBoundary) (ids : Identifiers) : Program.HeaderBoundary :=
  let additions := definitions ids
  let kept := base.withoutDefined additions
  { kept with
    compositeTypes := ids.tag.projection.composite :: kept.compositeTypes
    definitions := kept.definitions ++ additions }

/-- Assembly preserves the existing box, the five additions, and the wrapper from the lowered
file, all at their exact internal Clight bodies in the same program. -/
theorem required_mem_of_assemble {context : ToClight.Context} {base : Program.HeaderBoundary}
    {ids : Identifiers} {lowered : ToClight.LoweredTranslationUnit}
    {strings : Program.StringGlobalOrder lowered.stringGlobals} {main : Clight.Ident}
    {program : Clight.ProgramInput}
    (boxed : (ids.release.box.box,
      .function (.internal (Clight1.InitializationHeader.boxFunction context ids.release.box))) ∈
      base.definitions)
    (wrapped : (ids.wrapper, .function (.internal (wrapperFunction ids))) ∈ lowered.definitions)
    (assembled : Program.assemble context (extend base ids) lowered strings main = .ok program) :
    ∀ entry ∈ ByteTagCaller.required context ids, entry ∈ program.definitions := by
  intro entry member
  simp only [ByteTagCaller.required, List.mem_cons] at member
  rcases member with rfl | rfl | added
  · apply Program.assemble_headerDefinition_mem _ _ _ _ _ _ _ assembled
    exact List.mem_append_left _ (base.mem_withoutDefined boxed rfl)
  · exact Program.assemble_loweredDefinition_mem _ _ _ _ _ _ wrapped assembled
  · apply Program.assemble_headerDefinition_mem _ _ _ _ _ _ _ assembled
    exact List.mem_append_right _ added

end CertiLean.EmitC.OriginalImmediateHeader
