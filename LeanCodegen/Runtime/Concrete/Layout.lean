/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Runtime.Header.ObjTag
import LeanCodegen.Runtime.Header.Projection
import LeanCodegen.ToClight.LP64

/-!
# Concrete runtime layouts

The LP64 byte offsets of `lean_object` and `lean_ctor_object` and the CompCert
layouts of the runtime composites declared by the reconstructed header. The
projection header's `lean_object` and `lean_ctor_object` composites are those of
`ToClight.Objects` when their identifiers name the same C names, and the layout
environment of the LP64 object composites gives them the layouts `objectLayout`
and `ctorLayout` that the header proofs use.
-/

/-!
## Pinned LP64 Lean object offsets

These are the byte offsets used by Lean 4.35.0's `lean_object` and
`lean_ctor_object` layouts. They are kept in one low-level module so the
general heap relation and the generated-main specialization use
the same arithmetic.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime.Layout

open LeanCodegen.CompCert.V318.Concrete

/-- Offset of the packed `m_cs_sz`, `m_other`, and `m_tag` carrier. -/
def packedHeaderOffset : Offset :=
  Offset.ofInt 4

/-- Offset of the first constructor object field. -/
def constructorObjectsOffset : Offset :=
  Offset.ofInt 8

/-- Pointer-sized byte offset of constructor object field `index`. -/
def constructorObjectFieldOffset (index : Nat) : Offset :=
  Offset.ofInt (Int.ofNat (8 + 8 * index))

end LeanCodegen.CompCert.V318.Concrete.Runtime.Layout

/-!
## Concrete layouts of generated runtime composites

This module connects the exact reconstructed Lean 4.35.0 runtime composites
to the executable CompCert 3.18 layout mirror. The equalities here expose the
sizes and alignments used by generated field accesses, pointer arithmetic, and
by-copy operations.
-/

namespace LeanCodegen.EmitC.ConcreteTypeLayout

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete

namespace OnceCell

open OnceCellClight

/-- Checked CompCert layout of the pinned `lean_once_cell_t` structure. -/
def layout (ids : Identifiers) : Composite where
  kind := .struct
  members := (composite ids).members
  attr := Clight.noAttr
  size := 8
  alignment := 4
  rank := 0

end OnceCell

namespace ObjectTag

open LeanObjectTagClight

/-- Checked CompCert layout of the pinned `lean_object` header. -/
def objectLayout (ids : Identifiers) : Composite where
  kind := .struct
  members := (objectComposite ids).members
  attr := Clight.noAttr
  size := 8
  alignment := 4
  rank := 0

end ObjectTag

namespace Projection

open ProjectionHeaderClight

/-- Checked base-object layout reused by the constructor composite. -/
def objectLayout (ids : Identifiers) : Composite where
  kind := .struct
  members := (objectComposite ids).members
  attr := Clight.noAttr
  size := 8
  alignment := 4
  rank := 0

/-- Checked CompCert layout of the pinned constructor wrapper. -/
def ctorLayout (ids : Identifiers) : Composite where
  kind := .struct
  members := (ctorComposite ids).members
  attr := Clight.noAttr
  size := 8
  alignment := 8
  rank := 1

def objectEnvironment (ids : Identifiers) : CompositeEnvironment :=
  CompositeEnvironment.set CompositeEnvironment.empty
    ids.objectComposite (objectLayout ids)

theorem objectComposite_layout (ids : Identifiers) :
    compositeOfDefinition CompositeEnvironment.empty
        (objectComposite ids) =
      .ok (objectLayout ids) := by
  rfl

theorem ctorComposite_layout
    (ids : Identifiers)
    (hdistinct : ids.ctorComposite ≠ ids.objectComposite) :
    compositeOfDefinition (objectEnvironment ids)
        (ctorComposite ids) =
      .ok (ctorLayout ids) := by
  simp [compositeOfDefinition, objectEnvironment,
    CompositeEnvironment.set, hdistinct, ctorComposite, objectType,
    objectArrayType, objectPointerType, completeMembers, completeType,
    alignOfComposite, memberIsPadding, memberType,
    LeanCodegen.CompCert.V318.Concrete.alignOf, sizeOfComposite, sizeOfStruct,
    bitSizeOfStruct, nextField, bitAlignmentOf, bitSizeOf,
    LeanCodegen.CompCert.V318.Concrete.sizeOf, align, bytesOfBits,
    alignAttribute, Clight.noAttr, rankOfMembers, rankOfType, objectLayout,
    ctorLayout]
  decide


/--
With identifiers that name `lean_object` and its members by the identifiers of their C names under
`identifier`, the projection header's `lean_object` composite is `ToClight.Objects.objectComposite`.
-/
theorem objectComposite_eq_objects (identifier : String → Clight.Ident) (ids : Identifiers)
    (object : ids.objectComposite = identifier "lean_object")
    (referenceCount : ids.referenceCountField = identifier "m_rc")
    (scalarSize : ids.scalarSizeField = identifier "m_cs_sz")
    (other : ids.otherField = identifier "m_other")
    (tag : ids.tagField = identifier "m_tag") :
    objectComposite ids = ToClight.Objects.objectComposite identifier := by
  cases ids
  subst object referenceCount scalarSize other tag
  rfl

/--
With identifiers that name `lean_object`, `lean_ctor_object` and the members of
`lean_ctor_object` by the identifiers of their C names under `identifier`, the projection header's
`lean_ctor_object` composite is `ToClight.Objects.ctorComposite`.
-/
theorem ctorComposite_eq_objects (identifier : String → Clight.Ident) (ids : Identifiers)
    (object : ids.objectComposite = identifier "lean_object")
    (ctor : ids.ctorComposite = identifier "lean_ctor_object")
    (header : ids.headerField = identifier "m_header")
    (objects : ids.objectsField = identifier "m_objs") :
    ctorComposite ids = ToClight.Objects.ctorComposite identifier := by
  cases ids
  subst object ctor header objects
  rfl

/--
CompCert's layout functions accept the LP64 object composites of `ToClight.Objects`, and their
environment gives `lean_object` the layout `objectLayout ids` of any projection identifiers that
name `lean_object` and its members by their LP64 identifiers.
-/
theorem lp64ObjectsEnvironment_object (ids : Identifiers)
    (object : ids.objectComposite = LP64ClightContext.sourceIdentifier "lean_object")
    (referenceCount : ids.referenceCountField = LP64ClightContext.sourceIdentifier "m_rc")
    (scalarSize : ids.scalarSizeField = LP64ClightContext.sourceIdentifier "m_cs_sz")
    (other : ids.otherField = LP64ClightContext.sourceIdentifier "m_other")
    (tag : ids.tagField = LP64ClightContext.sourceIdentifier "m_tag") :
    ∃ environment,
      ToClight.Objects.environment? LP64ClightContext.sourceIdentifier = some environment ∧
        environment ids.objectComposite = some (objectLayout ids) := by
  have layout :
      ((ToClight.Objects.environment? LP64ClightContext.sourceIdentifier).bind fun environment =>
          environment (LP64ClightContext.sourceIdentifier "lean_object")).map
        (fun composite => (composite.size, composite.alignment, composite.rank)) =
        some (8, 4, 0) := by
    decide +kernel
  cases built : ToClight.Objects.environment? LP64ClightContext.sourceIdentifier with
  | none =>
      rw [built] at layout
      cases layout
  | some environment =>
      rw [built] at layout
      cases lookup : environment (LP64ClightContext.sourceIdentifier "lean_object") with
      | none =>
          simp only [Option.bind_some, lookup, Option.map_none] at layout
          cases layout
      | some composite =>
          simp only [Option.bind_some, lookup, Option.map_some, Option.some.injEq,
            Prod.mk.injEq] at layout
          obtain ⟨size, alignment, rank⟩ := layout
          obtain ⟨definition, member, name, kind, members, attr⟩ :=
            ToClight.Objects.environment?_lookup _ built lookup
          have definition_eq := ToClight.Objects.eq_objectComposite_of_mem _
            LP64ClightContext.sourceIdentifier_injective member name
          subst definition_eq
          refine ⟨environment, rfl, ?_⟩
          rw [object, lookup, objectLayout,
            objectComposite_eq_objects _ ids object referenceCount scalarSize other tag]
          cases composite
          subst size alignment rank kind members attr
          rfl

/--
CompCert's layout functions accept the LP64 object composites of `ToClight.Objects`, and their
environment gives `lean_ctor_object` the layout `ctorLayout ids` of any projection identifiers that
name `lean_object`, `lean_ctor_object` and the members of `lean_ctor_object` by their LP64
identifiers.
-/
theorem lp64ObjectsEnvironment_ctor (ids : Identifiers)
    (object : ids.objectComposite = LP64ClightContext.sourceIdentifier "lean_object")
    (ctor : ids.ctorComposite = LP64ClightContext.sourceIdentifier "lean_ctor_object")
    (header : ids.headerField = LP64ClightContext.sourceIdentifier "m_header")
    (objects : ids.objectsField = LP64ClightContext.sourceIdentifier "m_objs") :
    ∃ environment,
      ToClight.Objects.environment? LP64ClightContext.sourceIdentifier = some environment ∧
        environment ids.ctorComposite = some (ctorLayout ids) := by
  have layout :
      ((ToClight.Objects.environment? LP64ClightContext.sourceIdentifier).bind fun environment =>
          environment (LP64ClightContext.sourceIdentifier "lean_ctor_object")).map
        (fun composite => (composite.size, composite.alignment, composite.rank)) =
        some (8, 8, 1) := by
    decide +kernel
  cases built : ToClight.Objects.environment? LP64ClightContext.sourceIdentifier with
  | none =>
      rw [built] at layout
      cases layout
  | some environment =>
      rw [built] at layout
      cases lookup : environment (LP64ClightContext.sourceIdentifier "lean_ctor_object") with
      | none =>
          simp only [Option.bind_some, lookup, Option.map_none] at layout
          cases layout
      | some composite =>
          simp only [Option.bind_some, lookup, Option.map_some, Option.some.injEq,
            Prod.mk.injEq] at layout
          obtain ⟨size, alignment, rank⟩ := layout
          obtain ⟨definition, member, name, kind, members, attr⟩ :=
            ToClight.Objects.environment?_lookup _ built lookup
          have definition_eq := ToClight.Objects.eq_ctorComposite_of_mem _
            LP64ClightContext.sourceIdentifier_injective member name
          subst definition_eq
          refine ⟨environment, rfl, ?_⟩
          rw [ctor, lookup, ctorLayout,
            ctorComposite_eq_objects _ ids object ctor header objects]
          cases composite
          subst size alignment rank kind members attr
          rfl

end Projection

end LeanCodegen.EmitC.ConcreteTypeLayout
