/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Header.Projection
public import CertiLean.ToClight.Call.Field

/-!
# Generated constructor projections

This module isolates the deterministic compiler boundary shared by
object, machine-word, and scalar constructor projections:

* the exact two-argument prototype from the pinned runtime header;
* the reconstructed-header identifier selected by each projection;
* checked lowering of the selected global function designator;
* setup-free lowering of the captured object and emitted index or offset.

The internal getter execution, destination assignment, and recursive source
simulation are proved in later modules.
-/

@[expose] public section

namespace CertiLean.EmitC.Projection

open Lean
open CertiLean.CompCert.V318
open CertiLean.EmitC.RuntimeRefinement
open ProjectionHeaderClight

/-- Checked Clight formal parameters from pinned `lean/lean.h`. -/
def clightParameters
    (ids : Identifiers) : List Clight.CType :=
  [ids.objectPointerType, uint32Type]

/-- Reconstructed-header identifier selected by one scalar projection. -/
def scalarIdentifier
    (ids : Identifiers) :
    Correspondence.ScalarFieldType → Clight.Ident
  | .float => ids.floatGet
  | .float32 => ids.float32Get
  | .uint8 => ids.uint8Get
  | .uint16 => ids.uint16Get
  | .uint32 => ids.uint32Get
  | .uint64 => ids.uint64Get

/-- Checked function type shared by one projection result. -/
def functionType
    (ids : Identifiers)
    (result : Clight.CType) : Clight.CType :=
  getterFunctionType ids result

/-- Clight designator of `lean_ctor_get`. -/
def objectFunctionExpression
    (ids : Identifiers) : Clight.Expr :=
  .variable ids.objectGet
    (functionType ids ids.objectPointerType)

/-- Clight designator of `lean_ctor_get_usize`. -/
def usizeFunctionExpression
    (ids : Identifiers) : Clight.Expr :=
  .variable ids.usizeGet
    (functionType ids uint64Type)

/-- Clight designator selected by one scalar projection. -/
def scalarFunctionExpression
    (ids : Identifiers)
    (type : Correspondence.ScalarFieldType) : Clight.Expr :=
  .variable (scalarIdentifier ids type)
    (functionType ids (ScalarSetHeaderClight.clightValueType type))

end CertiLean.EmitC.Projection
