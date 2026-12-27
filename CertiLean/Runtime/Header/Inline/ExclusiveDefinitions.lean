/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Header.IsShared

/-!
# The Clight1 bodies of the exclusivity helpers

The exclusivity identifiers at the release slice's `lean_object` layout (`exclusiveIdentifiers`)
and the Clight1 forms (`Clight1Header.withoutLiftedLocals`) of the post-`SimplLocals` bodies of
`lean_internal_get_rc`, `lean_is_st` and `lean_is_exclusive` that `IsSharedHeaderClight` pins:
`exclusiveGetRcFunction`, `isStFunction` and `isExclusiveFunction`, and their three header
definitions `exclusiveDefinitions`. None of the three helpers has a source local.

`InlineRuntimeHeaderClight.build` and `DataRuntimeHeaderClight.build` both define these bodies,
so they sit in this module, below both builds. The facts about them (`exclusiveGetRcFunction_eq`,
`exclusiveDefinitions_mem_definitions`, `ExclusiveBoundaryCertificate.of_members`) are in
`DataRuntimeHeaderClight`.
-/

@[expose] public section

namespace CertiLean.EmitC.GeneratedMain.DataRuntimeHeaderClight

open CertiLean.CompCert.V318
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain

/--
The exclusivity identifiers at the release slice's `lean_object` layout,
object parameter and call temporaries: `callTemporary` is the release slice's
first temporary and `secondCallTemporary` its second.
-/
def exclusiveIdentifiers (ids : Identifiers) :
    IsSharedHeaderClight.Identifiers where
  objectComposite := ids.release.projection.objectComposite
  referenceCountField := ids.release.projection.referenceCountField
  scalarSizeField := ids.release.projection.scalarSizeField
  otherField := ids.release.projection.otherField
  tagField := ids.release.projection.tagField
  objectParameter := ids.release.projection.objectParameter
  getRc := ids.release.getRc
  isSt := ids.isSt
  isExclusive := ids.isExclusive
  callTemporary := ids.release.projection.callTemporary
  secondCallTemporary := ids.release.secondCallTemporary

/-- Clight1 `lean_internal_get_rc` as pinned by the exclusivity fixture. -/
def exclusiveGetRcFunction
    (ids : IsSharedHeaderClight.Identifiers) : Clight.Function :=
  Clight1Header.withoutLiftedLocals (IsSharedHeaderClight.getRcFunction ids)

/-- Clight1 `lean_is_st`. -/
def isStFunction
    (ids : IsSharedHeaderClight.Identifiers) : Clight.Function :=
  Clight1Header.withoutLiftedLocals (IsSharedHeaderClight.isStFunction ids)

/-- Clight1 `lean_is_exclusive`. -/
def isExclusiveFunction
    (ids : IsSharedHeaderClight.Identifiers) : Clight.Function :=
  Clight1Header.withoutLiftedLocals
    (IsSharedHeaderClight.isExclusiveFunction ids)

/--
The three internal definitions of the exclusivity chain: `lean_internal_get_rc`, `lean_is_st` and
`lean_is_exclusive`, at the identifiers `ids`.
-/
def exclusiveDefinitions (ids : IsSharedHeaderClight.Identifiers) :
    List (Clight.Ident × Clight.GlobDef) := [
  (ids.getRc, .function (.internal (exclusiveGetRcFunction ids))),
  (ids.isSt, .function (.internal (isStFunction ids))),
  (ids.isExclusive, .function (.internal (isExclusiveFunction ids)))
]

end CertiLean.EmitC.GeneratedMain.DataRuntimeHeaderClight
