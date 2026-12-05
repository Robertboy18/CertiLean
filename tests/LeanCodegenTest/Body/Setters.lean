/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Body.Search
import LeanCodegen.Tactic.Body.Profile
import LeanCodegenTest.Body.ShapedCall

/-!
# Tests of the validator on a constructor followed by scalar setters

`leafSetterCode` is the body of `leaf` (`EndToEnd.CallChain.Leaf`) whose constructor
`Option.some _x.2` has one byte of scalar data (`scalarSomeInfo`) and is followed by the scalar
setter `sset _x.3[1, 0] : u8 := x.1` before the `return`.

* Over the fixed runtime `EndToEnd.dispatcher checked` and the top-half primitives, `body_ready`
  proves `CalleeBodyReady` of `leafSetterCode` with the concrete profile `BodyProfile.dispatcher`,
  whose scalar-set layer is the one of the runtime and whose setter routes are those of the LP64
  header (`ScalarSetters.ofBuild`): the constructor and its setters are one `setters` node.
* For every runtime with the scalar-boxing, constructor and scalar-set layers, the same with the
  profile of `leaf` (`ShapedCall.leafProfile`) and the scalar-set layer.

Rejections: without the scalar-set layer in the profile the validator computes `false` for the
`setters` witness, and `body_ready` leaves the setter as its open goal.
-/

open Lean Lean.Compiler.LCNF
open LeanCodegen LeanCodegen.CompCert.V318 LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EndToEnd.CallChain
open LeanCodegen.EndToEnd (someLet)
open LeanCodegenTest.Body.ShapedCall (leafProfile)

namespace LeanCodegenTest.Body.Setters

/-- The constructor information of `Option.some` with one object field and one byte of scalar
data. -/
abbrev scalarSomeInfo : CtorInfo :=
  { someInfo with ssize := 1 }

/-- The `let` of `Option.some _x.2` with one byte of scalar data. -/
abbrev setterCtorLet : LetDecl .impure :=
  { someLet with value := .ctor scalarSomeInfo #[.fvar boxLet.fvarId] }

/-- The setter `sset _x.3[1, 0] : u8 := x.1` of the byte of scalar data of `_x.3`, then the
`return` of `_x.3`. -/
abbrev setterCode : Code .impure :=
  .sset (uniqFVarId 3) 1 0 (uniqFVarId 1) (.const ``UInt8 []) (.return (uniqFVarId 3))

/-- The body of `leaf` with one byte of scalar data in its constructor, set to `x.1` by
`setterCode`. -/
abbrev leafSetterCode : Code .impure :=
  .let boxLet (.let setterCtorLet setterCode)

/--
info: body_ready: 3 nodes, 0 holes
value (setters (leaf))
-/
#guard_msgs in
example {globals : GlobalInfo} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function} :
    CalleeBodyReady programCertificate checked (EndToEnd.dispatcher checked) EndToEnd.dispatcherIds P
      (Source.Model.prims.withPartialApply globals) functions
      (leafCallee (EndToEnd.dispatcher checked)) leafSetterCode := by
  body_ready? BodyProfile.dispatcher checked globals

example {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (boxing : ScalarBoxingRuntimeLayer.Includes runtime)
    (constructor : ConstructorRuntimeLayer.Includes runtime checked projectionIds)
    (setterLayer : ScalarSetRuntimeLayer.Includes runtime checked)
    {P : List (Decl .impure)} {primitives : LeanCodegen.Runtime.Primitives}
    (boxingRefinement : LeanCodegen.Runtime.BoxingRefinement primitives)
    (littleEndian : primitives.byteOrder = .little)
    {functions : Name → Option Clight.Function} :
    CalleeBodyReady programCertificate checked runtime projectionIds P primitives functions
      (leafCallee runtime) leafSetterCode := by
  body_ready
    { leafProfile boxing constructor boxingRefinement littleEndian with
      setterLayer := some ⟨setterLayer⟩ }

/-- Without the scalar-set layer the validator rejects the `setters` witness. -/
example {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (boxing : ScalarBoxingRuntimeLayer.Includes runtime)
    (constructor : ConstructorRuntimeLayer.Includes runtime checked projectionIds)
    {P : List (Decl .impure)} {primitives : LeanCodegen.Runtime.Primitives}
    (boxingRefinement : LeanCodegen.Runtime.BoxingRefinement primitives)
    (littleEndian : primitives.byteOrder = .little)
    {functions : Name → Option Clight.Function} :
    BodyModule.validate (leafProfile boxing constructor boxingRefinement littleEndian)
      ({} : BodyModule checked functions) P (leafCallee runtime) (.value (.setters .leaf))
      leafSetterCode = false := by
  validate_rfl

/-- Without the scalar-set layer `body_ready` leaves the setter as its open goal. -/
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
        (leafCallee runtime) setterCode) :
    CalleeBodyReady programCertificate checked runtime projectionIds P primitives functions
      (leafCallee runtime) leafSetterCode := by
  body_ready leafProfile boxing constructor boxingRefinement littleEndian
  case hole1 => exact ready

end LeanCodegenTest.Body.Setters
