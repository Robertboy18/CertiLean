/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.ShapedValidate

/-!
# The check of an object `cases` on a discriminant of any heap object shape

`checkObjectCases` (`Body/ShapedValidate.lean`) accepts an object `cases` whose discriminant has a
constructor shape or a tree shape in the shape context. This module states the check of an object
`cases` whose discriminant has any shape other than `live`: the discriminants whose tag read
`lean_obj_tag` runs from the header relation of every heap object
(`ObjectTagCalleeRuns.of_shapeHeaders`, `Contract/ShapedHeaders.lean`).

* `claimsObject shapes x`: the shape context claims a shape other than `live` for `x`;
  `claimsObject_sound` gives that shape.
* `checkObjectCasesHeaders directContext shapes x`: `x` has an object type in the emitter's context
  and `claimsObject shapes x`; `checkObjectCasesHeaders_sound` gives the type and the shape, in the
  form of the premises of the `objectTag` constructor of `CountedShapedReadyOn` at the claims
  `(· ≠ .live)`.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.EmitC
open CertiLean.Simulation.Concrete.Heap (ObjectShape ShapeContext ShapeImplies)

/-- `claimsObject shapes x`: the shape context claims a shape other than `live` for `x`. -/
def claimsObject (shapes : ShapeContext) (localId : FVarId) : Bool :=
  match shapes localId with
  | some .live => false
  | some _ => true
  | none => false

/-- `claimsObject` is sound: if `claimsObject shapes localId` holds, then `shapes localId` implies
`some claimed` for a shape `claimed` other than `live` (the claimed shape itself). -/
theorem claimsObject_sound {shapes : ShapeContext} {localId : FVarId}
    (claims : claimsObject shapes localId = true) :
    ∃ claimed : ObjectShape, claimed ≠ .live ∧
      ShapeImplies (shapes localId) (some claimed) = true := by
  unfold claimsObject at claims
  cases shape : shapes localId with
  | none => simp [shape] at claims
  | some claimed =>
      refine ⟨claimed, fun live => ?_, ShapeImplies.refl _⟩
      subst live
      simp [shape] at claims

/-- The check of an object `cases` on `discriminant` at any heap object shape: the discriminant has
an object type in the emitter's context `directContext`, and `shapes` claims a shape other than
`live` for it. -/
def checkObjectCasesHeaders (directContext : Direct.Context) (shapes : ShapeContext)
    (discriminant : FVarId) : Bool :=
  (directContext.localType discriminant).any Direct.isObjectType &&
    claimsObject shapes discriminant

/-- `checkObjectCasesHeaders` is sound: if it holds, the local `discriminant` has a type
`discriminantType` in `directContext` that is an object type (`Direct.isObjectType`), and
`shapes discriminant` implies `some claimed` for a shape `claimed` other than `live`. -/
theorem checkObjectCasesHeaders_sound {directContext : Direct.Context} {shapes : ShapeContext}
    {discriminant : FVarId}
    (checked : checkObjectCasesHeaders directContext shapes discriminant = true) :
    ∃ (discriminantType : Expr) (claimed : ObjectShape),
      directContext.localType discriminant = some discriminantType ∧
        Direct.isObjectType discriminantType = true ∧ claimed ≠ .live ∧
        ShapeImplies (shapes discriminant) (some claimed) = true := by
  unfold checkObjectCasesHeaders at checked
  simp only [Bool.and_eq_true, Option.any_eq_true] at checked
  obtain ⟨⟨type, lookup, objectType⟩, claims⟩ := checked
  obtain ⟨claimed, notLive, shape⟩ := claimsObject_sound claims
  exact ⟨type, claimed, lookup, objectType, notLive, shape⟩

end CertiLean.CompCert.V318.Concrete.Runtime
