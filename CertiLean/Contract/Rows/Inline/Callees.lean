/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Rows.Nat.ArithRun

/-!
# The functions of `lean.h` that many bodies call, and the fields that they access

The definitions of `lean_is_scalar`, `lean_unbox` and `lean_box` at the names of the generated C, as
the codes of the inline functions (`Code.callees`) list them, and the places of structure fields
(`Field`), as `Code.fields` lists them.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Tactic.Header.NatArithRun (lp64InitializationIds)

/-- `lean_object *`. -/
abbrev objectPointer : Clight.CType := Contract.NatComparison.objectPointer

/-- `lean_is_scalar`, whose body the model replaces by an external function. -/
def isScalar : Clight.Ident × Clight.GlobDef :=
  (LP64ClightContext.sourceIdentifier NatCompareClight.isScalarName,
    .function (AdaptedHeader.isScalarFundef objectPointer))

/-- `size_t lean_unbox(lean_object * o) { return (size_t)(o) >> 1; }`. -/
def unbox : Clight.Ident × Clight.GlobDef :=
  (LP64ClightContext.sourceIdentifier NatCompareClight.unboxName, NatArithRun.unboxDefinition true)

/-- `lean_object * lean_box(size_t n) { return (lean_object*)(((size_t)(n) << 1) | 1); }`. -/
def box : Clight.Ident × Clight.GlobDef :=
  (lp64InitializationIds.box, .function (.internal
    (Clight1.InitializationHeader.boxFunction LP64ClightContext.context lp64InitializationIds)))

/-- A field of a structure of `lean.h` and its place: a byte offset and, for a bit field, the
bits. -/
structure Field where
  /-- The name of the structure. -/
  struct : Clight.Ident
  /-- The name of the field. -/
  name : Clight.Ident
  /-- The byte offset. -/
  offset : Int
  /-- The bits, for a bit field. -/
  bits : Bitfield := .full

/-- The structures have the field at its place. -/
abbrev Field.At (field : Field) (composites : CompositeEnvironment) : Prop :=
  FieldLayout.structFieldOffset composites field.struct field.name =
    some (Offset.ofInt field.offset, field.bits)

end CertiLean.Tactic.Header.Inline
