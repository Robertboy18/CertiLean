/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegenTest.Body.ShapedCall
import LeanCodegen.Tactic.Axioms

/-!
# Tests of the validators on persistent reference-count instructions

`leafIncCode persistent` is the body of `leaf` (`EndToEnd.CallChain.Leaf`) with an `inc` of the
box `_x.2` after its `let`, and `leafDecCode` is the body with a persistent `dec` of `_x.2`
there. The emitter writes no C for a persistent `inc` or `dec` (`Lean.Compiler.LCNF.EmitC`), and
the source step of either leaves the state unchanged.

* `body_ready` proves `CalleeBodyReady` of `leafIncCode true` with the profile of `leaf`
  (`ShapedCall.leafProfile`), and of `leafDecCode` over `primitives.withConcreteReferenceEffects`
  with the decrement contract `withConcreteReferenceEffects_refines primitives` in the profile;
* `leafIncShapedReady` and `leafDecShapedReady`: one kernel evaluation of
  `BodyModule.validateShaped` gives `ShapedBodyReady` of both bodies under
  `ShapedCall.leafShapes`.

Rejections: the validators compute `false` for a nonpersistent `inc` and for a persistent `dec`
without the decrement contract in the profile, and `body_ready` leaves the nonpersistent `inc` as
its open goal.

`leafIncReadyAtStatics`: at a call table whose ground statics are a one-entry table, the
validator certifies `leafIncCode true` at that table (`CalleeBodyReadyAt … false` of the table),
and it rejects a `read` node at the `let` of `box x.1`.

The counted check `BodyModule.checkAt … true` takes the nonpersistent `inc` of `leafIncCode false`
when the profile has `counts` (the reference-count runtime layer and the header certificate of the
increment declarations), which gives `CalleeBodyReadyAt … true`; it computes `false` without
`counts` and for an `inc` by `0x10001`.
-/

open Lean Lean.Compiler.LCNF
open LeanCodegen LeanCodegen.CompCert.V318 LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EndToEnd.CallChain
open LeanCodegen.EndToEnd (someLet)
open LeanCodegenTest.Body.ShapedCall (leafShapes leafProfile)

namespace LeanCodegenTest.Body.RefCount

/-- The body of `leaf` with an `inc` of the box `_x.2`, persistent if `persistent`, after the
`let` of `_x.2`. -/
abbrev leafIncCode (persistent : Bool) : Code .impure :=
  .let boxLet (.inc boxLet.fvarId 1 true persistent (.let someLet (.return (uniqFVarId 3))))

/-- The body of `leaf` with a persistent `dec` of the box `_x.2` after the `let` of `_x.2`. -/
abbrev leafDecCode : Code .impure :=
  .let boxLet (.dec boxLet.fvarId 1 true true none (.let someLet (.return (uniqFVarId 3))))

/-- The profile of `leaf` over `primitives.withConcreteReferenceEffects`, with the decrement
contract `withConcreteReferenceEffects_refines primitives`. -/
noncomputable abbrev leafDecProfile {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (boxing : ScalarBoxingRuntimeLayer.Includes runtime)
    (constructor : ConstructorRuntimeLayer.Includes runtime checked projectionIds)
    {primitives : LeanCodegen.Runtime.Primitives}
    (boxingRefinement :
      LeanCodegen.Runtime.BoxingRefinement primitives.withConcreteReferenceEffects)
    (littleEndian : primitives.withConcreteReferenceEffects.byteOrder = .little) :
    BodyProfile checked runtime projectionIds EndToEnd.Config.lp64Facts.header
      primitives.withConcreteReferenceEffects :=
  { leafProfile boxing constructor boxingRefinement littleEndian with
    decrement := some ⟨LeanCodegen.Runtime.withConcreteReferenceEffects_refines primitives⟩ }

/--
info: body_ready: 4 nodes, 0 holes
value (rc (value (leaf)))
-/
#guard_msgs in
example {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (boxing : ScalarBoxingRuntimeLayer.Includes runtime)
    (constructor : ConstructorRuntimeLayer.Includes runtime checked projectionIds)
    {P : List (Decl .impure)} {primitives : LeanCodegen.Runtime.Primitives}
    (boxingRefinement : LeanCodegen.Runtime.BoxingRefinement primitives)
    (littleEndian : primitives.byteOrder = .little)
    {functions : Name → Option Clight.Function} :
    CalleeBodyReady programCertificate checked runtime projectionIds P primitives functions
      (leafCallee runtime) (leafIncCode true) := by
  body_ready? leafProfile boxing constructor boxingRefinement littleEndian

/--
info: body_ready: 4 nodes, 0 holes
value (rc (value (leaf)))
-/
#guard_msgs in
example {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (boxing : ScalarBoxingRuntimeLayer.Includes runtime)
    (constructor : ConstructorRuntimeLayer.Includes runtime checked projectionIds)
    {P : List (Decl .impure)} {primitives : LeanCodegen.Runtime.Primitives}
    (boxingRefinement :
      LeanCodegen.Runtime.BoxingRefinement primitives.withConcreteReferenceEffects)
    (littleEndian : primitives.withConcreteReferenceEffects.byteOrder = .little)
    {functions : Name → Option Clight.Function} :
    CalleeBodyReady programCertificate checked runtime projectionIds P
      primitives.withConcreteReferenceEffects functions (leafCallee runtime) leafDecCode := by
  body_ready? leafDecProfile boxing constructor boxingRefinement littleEndian

/-- The validator rejects a nonpersistent `inc`. -/
example {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (boxing : ScalarBoxingRuntimeLayer.Includes runtime)
    (constructor : ConstructorRuntimeLayer.Includes runtime checked projectionIds)
    {P : List (Decl .impure)} {primitives : LeanCodegen.Runtime.Primitives}
    (boxingRefinement : LeanCodegen.Runtime.BoxingRefinement primitives)
    (littleEndian : primitives.byteOrder = .little)
    {functions : Name → Option Clight.Function} :
    BodyModule.validate (leafProfile boxing constructor boxingRefinement littleEndian)
      ({} : BodyModule checked functions) P (leafCallee runtime) (.value (.rc (.value .leaf)))
      (leafIncCode false) = false := by
  validate_rfl

/-- `body_ready` leaves the nonpersistent `inc` as its open goal. -/
example {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (boxing : ScalarBoxingRuntimeLayer.Includes runtime)
    (constructor : ConstructorRuntimeLayer.Includes runtime checked projectionIds)
    {P : List (Decl .impure)} {primitives : LeanCodegen.Runtime.Primitives}
    (boxingRefinement : LeanCodegen.Runtime.BoxingRefinement primitives)
    (littleEndian : primitives.byteOrder = .little)
    {functions : Name → Option Clight.Function}
    (ready :
      CalleeBodyReady programCertificate checked runtime projectionIds P primitives functions
        (leafCallee runtime)
        (.inc boxLet.fvarId 1 true false (.let someLet (.return (uniqFVarId 3))))) :
    CalleeBodyReady programCertificate checked runtime projectionIds P primitives functions
      (leafCallee runtime) (leafIncCode false) := by
  body_ready leafProfile boxing constructor boxingRefinement littleEndian
  case hole1 => exact ready

/-- The counted check (`BodyModule.checkAt` at `counted = true`) takes the nonpersistent `inc`
when the profile has `counts`, and `BodyModule.checkAt_sound` gives the counted certificate
`CalleeBodyReadyAt … true` of the body. -/
example {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (boxing : ScalarBoxingRuntimeLayer.Includes runtime)
    (constructor : ConstructorRuntimeLayer.Includes runtime checked projectionIds)
    {P : List (Decl .impure)} {primitives : LeanCodegen.Runtime.Primitives}
    (boxingRefinement : LeanCodegen.Runtime.BoxingRefinement primitives)
    (littleEndian : primitives.byteOrder = .little)
    (counts :
      RefCountRuntimeLayer.Includes runtime ∧
        Nonempty
          (OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
            EndToEnd.Config.lp64Facts.header))
    {functions : Name → Option Clight.Function} :
    CalleeBodyReadyAt programCertificate checked runtime projectionIds P primitives functions
      (leafCallee runtime) true [] (leafIncCode false) :=
  BodyModule.checkAt_sound
    (profile :=
      { leafProfile boxing constructor boxingRefinement littleEndian with
        counts := some ⟨counts⟩ })
    (module := ({} : BodyModule checked functions)) (.value (.rc (.value .leaf)))
    (leafIncCode false) (fun _ member => by simp [BodyWitness.holes] at member) (by validate_rfl)

/-- **The validator at a table of ground statics.** For every runtime with the scalar-boxing and
constructor layers, little-endian primitives with the concrete box relation and Clight functions,
one kernel evaluation of `BodyModule.validate` under the profile of `leaf`, at the call table with
no target whose ground statics are the one-entry table of `closed` and the identifier of
`lp_closed`, gives `CalleeBodyReadyAt … false` of `leafIncCode true` at that table
(`BodyModule.validate_sound`, whose table is `module.statics`). -/
theorem leafIncReadyAtStatics {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (boxing : ScalarBoxingRuntimeLayer.Includes runtime)
    (constructor : ConstructorRuntimeLayer.Includes runtime checked projectionIds)
    {P : List (Decl .impure)} {primitives : LeanCodegen.Runtime.Primitives}
    (boxingRefinement : LeanCodegen.Runtime.BoxingRefinement primitives)
    (littleEndian : primitives.byteOrder = .little)
    {functions : Name → Option Clight.Function} :
    CalleeBodyReadyAt programCertificate checked runtime projectionIds P primitives functions
      (leafCallee runtime) false [(`closed, LP64ClightContext.sourceIdentifier "lp_closed")]
      (leafIncCode true) := by
  apply BodyModule.validate_sound
    (profile := leafProfile boxing constructor boxingRefinement littleEndian)
    (module := ({ statics := [(`closed, LP64ClightContext.sourceIdentifier "lp_closed")] } :
      BodyModule checked functions))
    (witness := .value (.rc (.value .leaf)))
  validate_rfl

/-- The validator rejects a `read` node at the `let` of `box x.1`, which is not a read of a
constant, at the same table of ground statics. -/
example {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (boxing : ScalarBoxingRuntimeLayer.Includes runtime)
    (constructor : ConstructorRuntimeLayer.Includes runtime checked projectionIds)
    {P : List (Decl .impure)} {primitives : LeanCodegen.Runtime.Primitives}
    (boxingRefinement : LeanCodegen.Runtime.BoxingRefinement primitives)
    (littleEndian : primitives.byteOrder = .little)
    {functions : Name → Option Clight.Function} :
    BodyModule.validate (leafProfile boxing constructor boxingRefinement littleEndian)
      ({ statics := [(`closed, LP64ClightContext.sourceIdentifier "lp_closed")] } :
        BodyModule checked functions)
      P (leafCallee runtime) (.read (.rc (.value .leaf))) (leafIncCode true) = false := by
  validate_rfl

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms leafIncReadyAtStatics

/-- The counted check rejects the nonpersistent `inc` without `counts` in the profile. -/
example {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (boxing : ScalarBoxingRuntimeLayer.Includes runtime)
    (constructor : ConstructorRuntimeLayer.Includes runtime checked projectionIds)
    {P : List (Decl .impure)} {primitives : LeanCodegen.Runtime.Primitives}
    (boxingRefinement : LeanCodegen.Runtime.BoxingRefinement primitives)
    (littleEndian : primitives.byteOrder = .little)
    {functions : Name → Option Clight.Function} :
    BodyModule.checkAt (leafProfile boxing constructor boxingRefinement littleEndian)
      ({} : BodyModule checked functions) P (leafCallee runtime) true (.value (.rc (.value .leaf)))
      (leafIncCode false) = false := by
  validate_rfl

/-- The counted check rejects a nonpersistent `inc` by more than `LEAN_RC_INC_MAX = 0x10000`. -/
example {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (boxing : ScalarBoxingRuntimeLayer.Includes runtime)
    (constructor : ConstructorRuntimeLayer.Includes runtime checked projectionIds)
    {P : List (Decl .impure)} {primitives : LeanCodegen.Runtime.Primitives}
    (boxingRefinement : LeanCodegen.Runtime.BoxingRefinement primitives)
    (littleEndian : primitives.byteOrder = .little)
    (counts :
      RefCountRuntimeLayer.Includes runtime ∧
        Nonempty
          (OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
            EndToEnd.Config.lp64Facts.header))
    {functions : Name → Option Clight.Function} :
    BodyModule.checkAt
      { leafProfile boxing constructor boxingRefinement littleEndian with
        counts := some ⟨counts⟩ }
      ({} : BodyModule checked functions) P (leafCallee runtime) true (.value (.rc (.value .leaf)))
      (.let boxLet (.inc boxLet.fvarId 0x10001 true false (.let ctorLet (.return leafResultId)))) =
      false := by
  validate_rfl

/-- The validator rejects a persistent `dec` without the decrement contract in the profile. -/
example {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (boxing : ScalarBoxingRuntimeLayer.Includes runtime)
    (constructor : ConstructorRuntimeLayer.Includes runtime checked projectionIds)
    {P : List (Decl .impure)} {primitives : LeanCodegen.Runtime.Primitives}
    (boxingRefinement : LeanCodegen.Runtime.BoxingRefinement primitives)
    (littleEndian : primitives.byteOrder = .little)
    {functions : Name → Option Clight.Function} :
    BodyModule.validate (leafProfile boxing constructor boxingRefinement littleEndian)
      ({} : BodyModule checked functions) P (leafCallee runtime) (.value (.rc (.value .leaf)))
      leafDecCode = false := by
  validate_rfl

/-- **A persistent `inc` keeps the shape invariant of `leaf`.** For every runtime with the
scalar-boxing and constructor layers, module, little-endian primitives with the concrete box
relation and Clight functions, one kernel evaluation of `BodyModule.validateShaped` gives
`ShapedBodyReady` of `leafIncCode true` under `leafShapes`. -/
theorem leafIncShapedReady {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (boxing : ScalarBoxingRuntimeLayer.Includes runtime)
    (constructor : ConstructorRuntimeLayer.Includes runtime checked projectionIds)
    {P : List (Decl .impure)} {primitives : LeanCodegen.Runtime.Primitives}
    (boxingRefinement : LeanCodegen.Runtime.BoxingRefinement primitives)
    (littleEndian : primitives.byteOrder = .little)
    {functions : Name → Option Clight.Function} :
    ShapedBodyReady programCertificate checked runtime projectionIds P primitives functions
      (leafCallee runtime) leafShapes (leafIncCode true) := by
  apply BodyModule.validateShaped_sound
    (profile := leafProfile boxing constructor boxingRefinement littleEndian)
    (module := ({} : BodyModule checked functions)) (layer := none) (calls := none)
    (.value (.rc (.value (.body .leaf))))
  validate_rfl

/-- **A persistent `dec` keeps the shape invariant of `leaf`.** For every runtime with the
scalar-boxing and constructor layers, module, primitives `primitives.withConcreteReferenceEffects`
that are little-endian with the concrete box relation, and Clight functions, one kernel
evaluation of `BodyModule.validateShaped` with the decrement contract
`withConcreteReferenceEffects_refines primitives` gives `ShapedBodyReady` of `leafDecCode` under
`leafShapes`. -/
theorem leafDecShapedReady {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (boxing : ScalarBoxingRuntimeLayer.Includes runtime)
    (constructor : ConstructorRuntimeLayer.Includes runtime checked projectionIds)
    {P : List (Decl .impure)} {primitives : LeanCodegen.Runtime.Primitives}
    (boxingRefinement :
      LeanCodegen.Runtime.BoxingRefinement primitives.withConcreteReferenceEffects)
    (littleEndian : primitives.withConcreteReferenceEffects.byteOrder = .little)
    {functions : Name → Option Clight.Function} :
    ShapedBodyReady programCertificate checked runtime projectionIds P
      primitives.withConcreteReferenceEffects functions (leafCallee runtime) leafShapes
      leafDecCode := by
  apply BodyModule.validateShaped_sound
    (profile := leafDecProfile boxing constructor boxingRefinement littleEndian)
    (module := ({} : BodyModule checked functions)) (layer := none) (calls := none)
    (.value (.rc (.value (.body .leaf))))
  validate_rfl

/-- The shaped validator rejects a persistent `dec` without the decrement contract. -/
example {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (boxing : ScalarBoxingRuntimeLayer.Includes runtime)
    (constructor : ConstructorRuntimeLayer.Includes runtime checked projectionIds)
    {P : List (Decl .impure)} {primitives : LeanCodegen.Runtime.Primitives}
    (boxingRefinement : LeanCodegen.Runtime.BoxingRefinement primitives)
    (littleEndian : primitives.byteOrder = .little)
    {functions : Name → Option Clight.Function} :
    BodyModule.validateShaped (leafProfile boxing constructor boxingRefinement littleEndian)
      ({} : BodyModule checked functions) none leafShapes P none (leafCallee runtime)
      (.value (.rc (.value (.body .leaf)))) leafDecCode = false := by
  validate_rfl

end LeanCodegenTest.Body.RefCount
