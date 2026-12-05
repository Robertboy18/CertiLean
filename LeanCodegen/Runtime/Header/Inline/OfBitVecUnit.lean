/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Runtime.Header.Inline.DecDefinitions
import LeanCodegen.Runtime.Header.Inline.OfNatDefinitions

/-!
# The lowered definitions of the `UIntN.ofBitVec` calls

`ofBitVecUnit context` lists the definitions that a lowered unit calling `lean_uintN_of_nat_mk`
(lean.h:2156, :2194, :2231, :2269 and :2315, the C of `UInt8.ofBitVec`, …, `USize.ofBitVec`)
needs in the context `context`, for all five kinds of `Kind.all`. There are four parts:

* the adapted `lean_is_scalar` (`AdaptedHeader.isScalarFundef`), as `ToClight.ofNatDefinitions`
  defines it;
* the table bodies of `lean_uintN_of_nat` (`OfNatClight.definitions`);
* the table bodies of `lean_uintN_of_nat_mk` (`OfNatClight.ofBitVecDefinitions`);
* an internal `lean_dec`: `DataRuntimeHeaderClight.decFunction`
  (Runtime/Header/Inline/DecDefinitions.lean),
  the body that the header of `Config.lp64InlineClosure` defines (`DataRuntimeHeaderClight.definitions`).

The LP64 header declares `lean_dec` external. `EndToEnd.lp64OfBitVecUnit_defined` checks in the
kernel that this unit defines exactly that one LP64 header declaration, at its parameter types,
return type and calling convention (`Program.definesDeclaration`, under `declarationTypeBEq`). So
the unit assembles against `Program.HeaderBoundary.withoutDefined` of the LP64 header, and the
external `lean_dec_ref` stays the header's.

Scope: the OfBitVec development models lean.h:2156's sequence (the borrowed conversion, then
`lean_dec`, then the scalar) and restricts itself to tagged inputs below `2^63`, with no claim for
the heap-backed decrement case. This module only builds the definitions and proves nothing about
their execution. `ToClight.lowerTranslationUnit` adds the bodies of the kinds a unit declares, and
the internal `lean_dec` (`ToClight.ofBitVecUnitDefinitions`); no certify verdict selects them yet
(`Closing.ContractSelection`, whose `ofBitVec` selection holds no kind).
-/

namespace LeanCodegen.EmitC.OfNatClight

open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC.GeneratedMain

/-- The definitions of a lowered unit that calls the five `lean_uintN_of_nat_mk` functions, in the
context `context`, in this order:

* the adapted `lean_is_scalar`;
* the five bodies of `lean_uintN_of_nat` (`definitions`);
* the five bodies of `lean_uintN_of_nat_mk` (`ofBitVecDefinitions`);
* the internal `lean_dec` (`DataRuntimeHeaderClight.decFunction`), over the identifiers of
  `DataRuntimeHeaderClight.identifiers`.

It fails when `context` lacks one of their identifiers. -/
def ofBitVecUnit (context : ToClight.Context) :
    ToClight.Result (List (Clight.Ident × Clight.GlobDef)) := do
  let isScalar ← UIntHeaderClight.identifierIn context NatCompareClight.isScalarName
  let ofNatBodies ← definitions.mapM (UIntHeaderClight.headerDefinition context)
  let mkBodies ← ofBitVecDefinitions.mapM (UIntHeaderClight.headerDefinition context)
  let inlineIds ← InlineHeaderClight.identifiers context
  let initializationIds ← RuntimeHeaderClight.identifiers context
  let ids ← DataRuntimeHeaderClight.identifiers context inlineIds initializationIds
  pure ((isScalar,
      .function (AdaptedHeader.isScalarFundef (ToClight.pointerType context.leanObjectType))) ::
    ofNatBodies ++ mkBodies ++
      [(ids.release.dec, .function (.internal (DataRuntimeHeaderClight.decFunction ids.release)))])

end LeanCodegen.EmitC.OfNatClight
