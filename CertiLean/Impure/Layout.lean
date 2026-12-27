/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Impure.Ready
public import Lean.Compiler.LCNF.ToImpureType

/-!
# Constructor layouts and an executable layout checker

`CtorLayoutReady` states the facts required of a constructor layout `CtorLayout` computed
by `Lean.Compiler.LCNF.ToImpureType`: every field is within its storage region
(`CtorFieldReady`; an object field has an object type, a scalar field has the byte width of
its type), the object fields are numbered `0, …, size - 1` and the `usize` fields
`size, …, size + usize - 1` in field order, the scalar byte ranges are pairwise disjoint,
and the scalar widths add up to `ssize`.

`checkCtorLayout` decides `CtorLayoutReady` and returns a proof or the first condition that
fails. `validateCtorLayout` is its Boolean result, and `validateCtorLayout_sound` shows that
`true` implies `CtorLayoutReady`. This module proves soundness only, not that every ready
layout is accepted.

`noneInfo` and `someInfo` are the constructor information of `Option.none` and `Option.some`,
which the recorded examples and the simulation of an `Option` argument share.
-/

@[expose] public section

namespace CertiLean

open Lean
open Lean.Compiler.LCNF

/-- The impure types of an object field: `obj`, `tagged` or `tobj`. -/
def ObjectFieldType (type : Expr) : Prop :=
  type = ImpureType.object ∨
    type = ImpureType.tagged ∨
    type = ImpureType.tobject

/--
The bounds and representation facts required of one field of a constructor layout: an
object field has an index below `size` and an object type, a `usize` field an index in
`[size, size + usize)`, and a scalar field the byte width of its type and a byte range
within `ssize`.
Spilled fields live in separate objects; this single-object checker does not certify them.
-/
def CtorFieldReady (info : CtorInfo) : CtorFieldInfo → Prop
  | .erased | .void => True
  | .spilled .. => False
  | .object index type =>
      index < info.size ∧ ObjectFieldType type
  | .usize index =>
      info.size ≤ index ∧ index < info.size + info.usize
  | .scalar size offset type =>
      scalarByteWidth? type = some size ∧
        offset + size ≤ info.ssize

/-- The indices of the object fields, in field order. -/
def objectFieldIndices : List CtorFieldInfo → List Nat
  | [] => []
  | .object index _ :: fields => index :: objectFieldIndices fields
  | _ :: fields => objectFieldIndices fields

/-- The indices of the `usize` fields, in field order. -/
def usizeFieldIndices : List CtorFieldInfo → List Nat
  | [] => []
  | .usize index :: fields => index :: usizeFieldIndices fields
  | _ :: fields => usizeFieldIndices fields

/-- The byte ranges `(offset, size)` of the scalar fields, in field order. -/
def scalarFieldRanges : List CtorFieldInfo → List (Nat × Nat)
  | [] => []
  | .scalar size offset _ :: fields =>
      (offset, size) :: scalarFieldRanges fields
  | _ :: fields => scalarFieldRanges fields

/-- The sum of the scalar field widths. -/
def scalarFieldBytes : List CtorFieldInfo → Nat
  | [] => 0
  | .scalar size _ _ :: fields => size + scalarFieldBytes fields
  | _ :: fields => scalarFieldBytes fields

/-- Two byte ranges `(offset, size)` do not overlap. -/
def ScalarRangesDisjoint (left right : Nat × Nat) : Prop :=
  left.1 + left.2 ≤ right.1 ∨ right.1 + right.2 ≤ left.1

/-- The `usize` field indices `size, …, size + usize - 1`. -/
def expectedUSizeIndices (info : CtorInfo) : List Nat :=
  (List.range info.usize).map fun index => info.size + index

/-- The facts required of a constructor layout computed by `ToImpureType`. -/
structure CtorLayoutReady (layout : CtorLayout) : Prop where
  fields :
    Every (CtorFieldReady layout.ctorInfo) layout.fieldInfo.toList
  objectIndices :
    objectFieldIndices layout.fieldInfo.toList =
      List.range layout.ctorInfo.size
  usizeIndices :
    usizeFieldIndices layout.fieldInfo.toList =
      expectedUSizeIndices layout.ctorInfo
  scalarDisjoint :
    (scalarFieldRanges layout.fieldInfo.toList).Pairwise
      ScalarRangesDisjoint
  scalarSize :
    scalarFieldBytes layout.fieldInfo.toList = layout.ctorInfo.ssize

/-- Why `checkCtorLayout` rejected a layout. -/
inductive LayoutCheckError where
  | unsupportedSpilledField
  | invalidObjectIndex
  | invalidObjectType
  | invalidUSizeIndex
  | invalidScalarWidth
  | invalidScalarBound
  | invalidObjectIndices
  | invalidUSizeIndices
  | overlappingScalarRanges
  | invalidScalarSize

private def requireLayoutProof (error : LayoutCheckError)
    (proposition : Prop) [Decidable proposition] :
    Except LayoutCheckError (PLift proposition) :=
  if h : proposition then
    .ok ⟨h⟩
  else
    .error error

private def checkObjectFieldType (type : Expr) :
    Except LayoutCheckError (PLift (ObjectFieldType type)) :=
  match type with
  | .const name [] =>
      if hobject : name = `obj then
        .ok ⟨by subst name; exact Or.inl rfl⟩
      else if htagged : name = `tagged then
        .ok ⟨by subst name; exact Or.inr (Or.inl rfl)⟩
      else if htobject : name = `tobj then
        .ok ⟨by subst name; exact Or.inr (Or.inr rfl)⟩
      else
        .error .invalidObjectType
  | _ => .error .invalidObjectType

/-- Decide `CtorFieldReady` for one field. -/
@[no_expose] def checkCtorField (info : CtorInfo) :
    (field : CtorFieldInfo) →
      Except LayoutCheckError (PLift (CtorFieldReady info field))
  | .erased => .ok ⟨trivial⟩
  | .void => .ok ⟨trivial⟩
  | .spilled .. => .error .unsupportedSpilledField
  | .object index type => do
      let ⟨hindex⟩ ←
        requireLayoutProof .invalidObjectIndex (index < info.size)
      let ⟨htype⟩ ← checkObjectFieldType type
      return ⟨hindex, htype⟩
  | .usize index => do
      let ⟨hbase⟩ ←
        requireLayoutProof .invalidUSizeIndex (info.size ≤ index)
      let ⟨hbound⟩ ←
        requireLayoutProof .invalidUSizeIndex
          (index < info.size + info.usize)
      return ⟨hbase, hbound⟩
  | .scalar size offset type => do
      let ⟨hwidth⟩ ←
        requireLayoutProof .invalidScalarWidth
          (scalarByteWidth? type = some size)
      let ⟨hbound⟩ ←
        requireLayoutProof .invalidScalarBound
          (offset + size ≤ info.ssize)
      return ⟨hwidth, hbound⟩

/-- Decide `CtorFieldReady` for every field of a list. -/
@[no_expose] def checkCtorFields (info : CtorInfo) :
    (fields : List CtorFieldInfo) →
      Except LayoutCheckError
        (PLift (Every (CtorFieldReady info) fields))
  | [] => .ok ⟨trivial⟩
  | field :: fields => do
      let ⟨hfield⟩ ← checkCtorField info field
      let ⟨hfields⟩ ← checkCtorFields info fields
      return ⟨hfield, hfields⟩

private instance (left right : Nat × Nat) :
    Decidable (ScalarRangesDisjoint left right) := by
  unfold ScalarRangesDisjoint
  infer_instance

/-- Decide `CtorLayoutReady`, returning a proof or the first condition that fails. -/
@[no_expose] def checkCtorLayout (layout : CtorLayout) :
    Except LayoutCheckError (PLift (CtorLayoutReady layout)) := do
  let fields := layout.fieldInfo.toList
  let ⟨hfields⟩ ← checkCtorFields layout.ctorInfo fields
  let ⟨hobjects⟩ ←
    requireLayoutProof .invalidObjectIndices
      (objectFieldIndices fields = List.range layout.ctorInfo.size)
  let ⟨husizes⟩ ←
    requireLayoutProof .invalidUSizeIndices
      (usizeFieldIndices fields = expectedUSizeIndices layout.ctorInfo)
  let ⟨hscalars⟩ ←
    requireLayoutProof .overlappingScalarRanges
      ((scalarFieldRanges fields).Pairwise ScalarRangesDisjoint)
  let ⟨hsize⟩ ←
    requireLayoutProof .invalidScalarSize
      (scalarFieldBytes fields = layout.ctorInfo.ssize)
  return ⟨{
    fields := hfields
    objectIndices := hobjects
    usizeIndices := husizes
    scalarDisjoint := hscalars
    scalarSize := hsize
  }⟩

/-- Whether `checkCtorLayout` accepts the layout. -/
def validateCtorLayout (layout : CtorLayout) : Bool :=
  match checkCtorLayout layout with
  | .ok _ => true
  | .error _ => false

/-- A layout accepted by `validateCtorLayout` satisfies `CtorLayoutReady`. -/
theorem validateCtorLayout_sound {layout : CtorLayout}
    (hvalid : validateCtorLayout layout = true) :
    CtorLayoutReady layout := by
  cases hcheck : checkCtorLayout layout with
  | error error =>
      simp [validateCtorLayout, hcheck] at hvalid
  | ok certificate =>
      exact certificate.down

/-! ## The constructors of `Option` -/

/-- The constructor information of `Option.none`: tag 0, no fields. -/
def noneInfo : CtorInfo where
  name := ``Option.none
  cidx := 0
  size := 0
  usize := 0
  ssize := 0

/-- The constructor information of `Option.some`: tag 1, one object field. -/
def someInfo : CtorInfo where
  name := ``Option.some
  cidx := 1
  size := 1
  usize := 0
  ssize := 0

end CertiLean

/- Realized here, once, for the modules that use them (each would otherwise realize its own copy): the equation
lemmas of the definitions below (`eq_<n>`, with the `else_eq` lemmas of their `_sparseCasesOn_<n>` definitions). -/
attribute [local simp] CertiLean.someInfo
