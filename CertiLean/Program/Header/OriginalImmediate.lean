/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Program.Header.ImmediateAssembly
public import CertiLean.Runtime.Header.Clight1

/-!
# The original immediate-object header

`OriginalImmediateHeader.build context initializers` is the source-stage header boundary of the
header stage `EndToEnd.HeaderStage.originalImmediate`: the Clight1 header `Clight1.RuntimeHeader.build` extended by
`extend` with the internal `lean_is_scalar` of the unmodified header and the Clight1 `lean_unbox`,
`lean_ptr_tag`, `lean_obj_tag` and `lean_dec`.

* `exists_base_of_build`: when `identifiers context = .ok ids`, a successful `build` is
  `extend base ids` for the Clight1 base `base` built from the same initializers, and `base`
  contains the Clight1 `lean_box` over the box identifiers of `ids`.
* `required_mem_of_build`: when `identifiers context = .ok ids`, the lowered unit contains the
  wrapper `wrapperFunction ids` (`lean_obj_tag_nat`) and `Program.assemble` succeeds against the
  built header, every entry of `ByteTagCaller.required context ids` is a definition of the
  assembled program; no separate premise on the box is needed.
-/

@[expose] public section

namespace CertiLean.EmitC.OriginalImmediateHeader

open CertiLean.CompCert.V318

/-- Source-stage header for immediate object tags. Only external declarations matching the
inserted internal definitions at the same ABI lose their public names. An incompatible
declaration stays, so the duplicate-name check rejects that program. -/
def build (context : ToClight.Context) (initializers : List String) :
    ToClight.Result Program.HeaderBoundary := do
  let base ← Clight1.RuntimeHeader.build context initializers
  let ids ← identifiers context
  return extend base ids

/-- A successful construction extends the actual Clight1 base built for these initializers,
which already defines the box named by the resolved identifiers. -/
theorem exists_base_of_build {context : ToClight.Context} {initializers : List String}
    {header : Program.HeaderBoundary} {ids : Identifiers}
    (built : build context initializers = .ok header) (resolved : identifiers context = .ok ids) :
    ∃ base, Clight1.RuntimeHeader.build context initializers = .ok base ∧ header = extend base ids ∧
      (ids.release.box.box, .function (.internal
        (Clight1.InitializationHeader.boxFunction context ids.release.box))) ∈ base.definitions := by
  lowering_cases built [build, resolved] with base
  subst built
  obtain ⟨witness⟩ := Clight1.RuntimeHeader.buildWitness_nonempty _ _ _ hbase
  have boxing := Except.ok.inj (witness.initializationIdentifiers_eq.symm.trans
    (box_identifiers_of_identifiers resolved))
  exact ⟨base, hbase, rfl, boxing ▸ witness.boxMember⟩

/-- A file assembled with the original immediate header inherits its base box, without a
separate membership assumption for it. The lowered file supplies the typed wrapper. -/
theorem required_mem_of_build {context : ToClight.Context} {initializers : List String}
    {header : Program.HeaderBoundary} {ids : Identifiers}
    {lowered : ToClight.LoweredTranslationUnit} {strings : Program.StringGlobalOrder lowered.stringGlobals}
    {main : Clight.Ident} {program : Clight.ProgramInput}
    (built : build context initializers = .ok header) (resolved : identifiers context = .ok ids)
    (wrapped : (ids.wrapper, .function (.internal (wrapperFunction ids))) ∈ lowered.definitions)
    (assembled : Program.assemble context header lowered strings main = .ok program) :
    ∀ entry ∈ ByteTagCaller.required context ids, entry ∈ program.definitions := by
  obtain ⟨base, _, rfl, boxed⟩ := exists_base_of_build built resolved
  exact required_mem_of_assemble boxed wrapped assembled

end CertiLean.EmitC.OriginalImmediateHeader
