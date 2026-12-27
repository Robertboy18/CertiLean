/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Header.Inline.ObjTagNatDefinitions
public import CertiLean.Runtime.Header.Inline.ObjectTagDefinitions
public import CertiLean.Runtime.Header.Inline.Original.Scalar

/-!
# Definitions of the original immediate-object header

The definitions that `OriginalImmediateHeader.extend` adds to the Clight1 header, over the
identifiers `OriginalImmediateHeader.Identifiers` (the inline tag slice, the release slice, the
wrapper `lean_obj_tag_nat` and its two temporaries):

* `identifiers context`: resolves them from `context`;
* `definitions ids`: the internal `lean_is_scalar` of the unmodified header
  (`OriginalScalarClight.function`) and the Clight1 `lean_unbox`, `lean_ptr_tag`, `lean_obj_tag`
  and `lean_dec`; the `lean_box` of the Clight1 header is not among them;
* `wrapperFunction ids`: the Clight1 `lean_obj_tag_nat` (`ObjectTagNatClight.objectTagNat`), which
  is not added to the header but looked up among the definitions of the lowered unit.
-/

@[expose] public section

namespace CertiLean.EmitC.OriginalImmediateHeader

open CertiLean.CompCert.V318 GeneratedMain

/-- The object and release slices, and the wrapper defined by the unit's inherited prototype. -/
structure Identifiers where
  tag : InlineHeaderClight.Identifiers
  release : CtorReleaseHeaderClight.Identifiers
  wrapper : Clight.Ident
  tagTemporary : Clight.Ident
  boxTemporary : Clight.Ident

/-- Resolve the identifiers of the original immediate-object header in `context`: the inline tag
slice (`InlineHeaderClight.identifiers`), the release slice of
`DataRuntimeHeaderClight.identifiers` over it and over `RuntimeHeaderClight.identifiers`, and the
names `lean_obj_tag_nat`, `ObjectTagNatClight.tagTemporaryName` and
`ObjectTagNatClight.boxTemporaryName`. It fails when one of these resolutions fails. -/
def identifiers (context : ToClight.Context) : ToClight.Result Identifiers := do
  let tag ← InlineHeaderClight.identifiers context
  let boxing ← RuntimeHeaderClight.identifiers context
  let data ← DataRuntimeHeaderClight.identifiers context tag boxing
  let resolve := InlineHeaderClight.resolveIdentifier context
  return ⟨tag, data.release, ← resolve Surface.HeaderFunction.objectTagNat.symbol,
    ← resolve ObjectTagNatClight.tagTemporaryName, ← resolve ObjectTagNatClight.boxTemporaryName⟩

/-- Private definitions supplementing the Clight1 header. Its existing `lean_box` stays in place. -/
def definitions (ids : Identifiers) : List (Clight.Ident × Clight.GlobDef) := [
  (ids.tag.isScalar, .function (.internal (OriginalScalarClight.function
    ids.tag.projection.objectParameter ids.tag.projection.objectComposite))),
  (ids.tag.unbox, .function (.internal (Clight1Header.unboxFunction ids.tag))),
  (ids.tag.pointerTag, .function (.internal (Clight1Header.pointerTagFunction ids.tag))),
  (ids.tag.objectTag, .function (.internal (Clight1Header.objectTagFunction ids.tag))),
  (ids.release.dec, .function (.internal (DataRuntimeHeaderClight.decFunction ids.release)))
]

/-- The definition to look up in the lowered unit, not another definition to inject. -/
def wrapperFunction (ids : Identifiers) : Clight.Function :=
  ObjectTagNatClight.objectTagNat ids.tag.projection.objectParameter ids.tagTemporary
    ids.boxTemporary ids.tag.objectTag ids.release.box.box ids.tag.projection.objectComposite

end CertiLean.EmitC.OriginalImmediateHeader
