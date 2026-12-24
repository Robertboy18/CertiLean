/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Body.ShapedValidate
import CertiLean.EndToEnd.Body.Search
import CertiLean.EndToEnd.Body.Profile
import CertiLeanExamples.CallChain.Mid

/-!
# Tests of the validator of bodies with object `cases` on boxes and calls

`leaf` (`CertiLeanExamples.CallChain.Leaf`) boxes its `UInt8` parameter into `_x.2` and returns
`Option.some _x.2`; `mid` (`CertiLeanExamples.CallChain.Mid`) returns `_x.5 := leaf x.4`. The signature
`chainSignature` claims `live` for `_x.2`, the shape of `Option.some` (`someShape`) for the
result of `leaf` and for `_x.5`, and `someShape` for the results of `leaf` and `mid`.

* `chainModule_checked`: one kernel evaluation of `Heap.checkModule` checks the module
  `chainDeclarations` under `chainSignature`;
* `chainCalls globals`: the shaped calls (`ShapedCalls`) of `chainDeclarations` over the top-half
  primitives, from `Heap.closedCall_callsShaped` with the concrete literal and box relations and
  no primitive calls;
* `leafShapedReady`: one kernel evaluation of `BodyModule.validateShaped` certifies the body of
  `leaf` (`ShapedBodyReady`): the box `let`, whose destination is claimed `live`, and the
  constructor `let` preserve the shape invariant;
* `midShapedReady`: with `chainCalls globals`, one kernel evaluation certifies the body of `mid`:
  the argument of the call fits the parameter shapes of `leaf`, and the result shape of `leaf`
  implies the claim for `_x.5`.

Rejections: the validator computes `false` for the call of `mid` without shaped calls, for a claim
of the `Option.none` layout alone for `_x.5`, and for a constructor claim for the box `_x.2`.
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Simulation.Concrete.Heap (ShapeContext ObjectShape ShapeSignature)
open CertiLean.EndToEnd.CallChain

namespace CertiLeanTest.Body.ShapedCall

/-- The shape of an `Option.some` value. -/
def someShape : ObjectShape :=
  .constructor [.ofInfo someInfo]

/-- The shape context of `leaf`: `_x.2` is live and the result `_x.3` is an `Option.some`. -/
def leafShapes : ShapeContext := fun localId =>
  if localId == uniqFVarId 3 then some someShape
  else if localId == boxLet.fvarId then some .live
  else none

/-- The shape context of `mid`: the result `_x.5` of the call of `leaf` is an `Option.some`. -/
def midShapes : ShapeContext := fun localId =>
  if localId == leafCallLet.fvarId then some someShape else none

/-- The shape signature of `chainDeclarations`: `leafShapes` and `midShapes`, and `someShape` for
the results of `leaf` and `mid`. -/
def chainSignature : ShapeSignature where
  locals name :=
    if name == `CertiLean.EndToEnd.CallChain.leaf then leafShapes
    else if name == `CertiLean.EndToEnd.CallChain.mid then midShapes
    else fun _ => none
  result name :=
    if name == `CertiLean.EndToEnd.CallChain.leaf || name == `CertiLean.EndToEnd.CallChain.mid
    then some someShape
    else none

/-- One kernel evaluation of the shape checker checks the bodies of `leaf` and `mid`. -/
theorem chainModule_checked :
    CertiLean.Simulation.Concrete.Heap.checkModule chainDeclarations chainSignature = true := by
  validate_rfl

/-- **Shaped calls of `chainDeclarations`.** Over the top-half primitives with the partial
applications of `globals`, the closed calls of `chainDeclarations` are shaped under
`chainSignature`: the literal and box primitives are the concrete relations, there are no
primitive calls, and the module is checked (`chainModule_checked`). -/
def chainCalls (globals : GlobalInfo) :
    ShapedCalls chainDeclarations (Source.Model.prims.withPartialApply globals) where
  signature := chainSignature
  callsShaped :=
    CertiLean.Simulation.Concrete.Heap.closedCall_callsShaped
      (fun _ _ _ _ evaluation => evaluation)
      { box := fun _ _ _ _ _ evaluation => evaluation
        unbox := fun _ _ _ _ _ evaluation => evaluation }
      (CertiLean.Simulation.Concrete.Heap.CallsShaped.prim fun name member =>
        Option.isNone_iff_eq_none.1 (List.all_eq_true.1
          (show Source.primNames.all (fun name => (chainSignature.result name).isNone) = true by
            decide +kernel) name member))
      (CertiLean.Simulation.Concrete.Heap.checkModule_sound chainModule_checked)

/-- The profile of the body of `leaf`: the LP64 header with the scalar-boxing and constructor
layers, the box refinement and little-endian byte order. -/
noncomputable abbrev leafProfile {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (boxing : ScalarBoxingRuntimeLayer.Includes runtime)
    (constructor : ConstructorRuntimeLayer.Includes runtime checked projectionIds)
    {primitives : CertiLean.Runtime.Primitives}
    (boxingRefinement : CertiLean.Runtime.BoxingRefinement primitives)
    (littleEndian : primitives.byteOrder = .little) :
    BodyProfile checked runtime projectionIds EndToEnd.Config.lp64Facts.header primitives :=
  BodyProfile.withLP64Header
    { scalarBoxingLayer := some ⟨boxing⟩, constructorLayer := some ⟨constructor⟩,
      boxing := some ⟨boxingRefinement⟩, littleEndian := some ⟨littleEndian⟩ }

/-- The call table of the body of `mid`: the generated function of `leaf`. -/
noncomputable abbrev midModule : BodyModule checked functions :=
  { targets := [CallTarget.ofLookup `CertiLean.EndToEnd.CallChain.leaf leafIdentifier
      leafLowered.function (by simp [functions]) lookup_leaf
      (definitionNamesNodup_of programCertificate checked_input)] }

/-- **The body of `leaf` is certified on the states of its shape invariant.** For every runtime
with the scalar-boxing and constructor layers, module, little-endian primitives with the concrete
box relation and Clight functions, one kernel evaluation of the validator gives
`ShapedBodyReady` of `leaf`'s body under `leafShapes`. -/
theorem leafShapedReady {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (boxing : ScalarBoxingRuntimeLayer.Includes runtime)
    (constructor : ConstructorRuntimeLayer.Includes runtime checked projectionIds)
    {P : List (Decl .impure)} {primitives : CertiLean.Runtime.Primitives}
    (boxingRefinement : CertiLean.Runtime.BoxingRefinement primitives)
    (littleEndian : primitives.byteOrder = .little)
    {functions : Name → Option Clight.Function} :
    ShapedBodyReady programCertificate checked runtime projectionIds P primitives functions
      (leafCallee runtime) leafShapes (EndToEnd.boxSomeCode boxLet) := by
  apply BodyModule.validateShaped_sound
    (profile := leafProfile boxing constructor boxingRefinement littleEndian)
    (module := ({} : BodyModule checked functions)) (layer := none) (calls := none)
    (.value (.value (.body .leaf)))
  validate_rfl

/-- A constructor claim for the box `_x.2` is rejected: a box is `live`, not a constructor
value. -/
example {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (boxing : ScalarBoxingRuntimeLayer.Includes runtime)
    (constructor : ConstructorRuntimeLayer.Includes runtime checked projectionIds)
    {P : List (Decl .impure)} {primitives : CertiLean.Runtime.Primitives}
    (boxingRefinement : CertiLean.Runtime.BoxingRefinement primitives)
    (littleEndian : primitives.byteOrder = .little)
    {functions : Name → Option Clight.Function} :
    BodyModule.validateShaped (leafProfile boxing constructor boxingRefinement littleEndian)
      ({} : BodyModule checked functions) none
      (fun localId => if localId == boxLet.fvarId then some someShape else none) P none
      (leafCallee runtime) (.value (.value (.body .leaf))) (EndToEnd.boxSomeCode boxLet) =
        false := by
  validate_rfl

/-- **The body of `mid` is certified on the states of its shape invariant.** For every runtime,
projection identifiers and partial applications `globals` of the top-half primitives, with the
shaped calls `chainCalls globals`, one kernel evaluation of the validator gives `ShapedBodyReady`
of `mid`'s body under `midShapes`. -/
theorem midShapedReady {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {globals : GlobalInfo} :
    ShapedBodyReady programCertificate checked runtime projectionIds chainDeclarations
      (Source.Model.prims.withPartialApply globals) functions (midCallee runtime) midShapes
      midCode := by
  apply BodyModule.validateShaped_sound
    (profile :=
      ({} : BodyProfile checked runtime projectionIds EndToEnd.Config.lp64Facts.header
        (Source.Model.prims.withPartialApply globals)))
    (module := midModule) (layer := none) (calls := some (chainCalls globals))
    (.call 0 (.body .leaf))
  validate_rfl

/-- Without shaped calls, the call witness of `mid` is rejected. -/
example {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {globals : GlobalInfo} :
    BodyModule.validateShaped
      ({} : BodyProfile checked runtime projectionIds EndToEnd.Config.lp64Facts.header
        (Source.Model.prims.withPartialApply globals))
      midModule none midShapes chainDeclarations none (midCallee runtime)
      (.call 0 (.body .leaf)) midCode = false := by
  validate_rfl

/-- A claim of the `Option.none` layout alone for `_x.5` is rejected: the result shape of `leaf`,
the layout of `Option.some`, does not imply it. -/
example {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {globals : GlobalInfo} :
    BodyModule.validateShaped
      ({} : BodyProfile checked runtime projectionIds EndToEnd.Config.lp64Facts.header
        (Source.Model.prims.withPartialApply globals))
      midModule none
      (fun localId =>
        if localId == leafCallLet.fvarId then some (.constructor [.ofInfo noneInfo]) else none)
      chainDeclarations (some (chainCalls globals)) (midCallee runtime)
      (.call 0 (.body .leaf)) midCode = false := by
  validate_rfl

end CertiLeanTest.Body.ShapedCall
