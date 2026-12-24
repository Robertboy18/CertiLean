/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Body.Profile

/-!
# Tests of the `objectSet` and `setTag` nodes of the body validator

The node `BodyWitness.objectSet` takes `oset x[i] := y` in a counted body, when the profile has
the constructor layer (`BodyProfile.constructorLayer`) and the header's `lean_ctor_set`
declaration (`BodyProfile.setterHeader`). The node `BodyWitness.setTag` takes `setTag x c` in a
counted body, when the profile has the scalar-setter layer (`BodyProfile.setterLayer`) and the
header's `lean_ctor_set_tag` declaration (`BodyProfile.setTagHeader`). The profile of certify
(`BodyProfile.header`) has all four, for every certified program, every import list and every
global table:

* `objectSet_ready`, `setTag_ready`: the checks accept the statement, and `CalleeBodyReadyWith`
  of the counted body follows from that of the rest;
* rejections: the checks are `false` in an uncounted body, under the empty profile, and on a body
  of another shape.
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

namespace CertiLeanTest.Body.ConstructorUpdate

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {header : Program.HeaderBoundary} {main : Clight.Ident}
  {certified :
    Program.Certificate moduleName declarationNames output resolved runtimeBoundary
      LP64ClightContext.context header main}
  {imports : List String}
  {headerBuilt :
    GeneratedMain.InlineRuntimeHeaderClight.build LP64ClightContext.context imports = .ok header}
  {globals : GlobalInfo} {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
  {callee :
    GeneratedCallee (certified.lp64_headerCheckedProgram imports headerBuilt)
      (DataRuntime EndToEnd.dispatcherBase
        (certified.lp64_headerCheckedProgram imports headerBuilt)
        Program.GeneratedMainInlineHeader.identifiers.projection)}

/-- `oset x[1] := y; next`. -/
def objectSetCode (next : Code .impure) : Code .impure :=
  .oset ⟨`x⟩ 1 (.fvar ⟨`y⟩) next

/-- The profile of certify passes the check of the node. -/
theorem header_checkObjectSet :
    (BodyProfile.header certified imports headerBuilt globals).checkObjectSet = true :=
  rfl

/-- The step of the node: `CalleeBodyReadyWith` of the counted body from that of the rest. -/
theorem objectSet_ready
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {tails : Bool} {next : Code .impure}
    (rest :
      CalleeBodyReadyWith certified _ _ Program.GeneratedMainInlineHeader.identifiers.projection P
        (Source.Model.prims.withPartialApply globals) functions callee.toJoinedCallee true
        pointers cells tails false next) :
    CalleeBodyReadyWith certified _ _ Program.GeneratedMainInlineHeader.identifiers.projection P
      (Source.Model.prims.withPartialApply globals) functions callee.toJoinedCallee true
      pointers cells tails false (objectSetCode next) :=
  BodyProfile.checkObjectSet_sound
    (profile := BodyProfile.header certified imports headerBuilt globals)
    rfl header_checkObjectSet rest

/-- The counted check of the profile of certify accepts the `oset`, before a hole for the
rest. -/
example (next : Code .impure) :
    BodyModule.checkAt (BodyProfile.header certified imports headerBuilt globals)
      ({} : BodyModule _ functions) P callee true (.objectSet .hole)
      (objectSetCode next) = true := by
  validate_rfl

/-- An `oset` in an uncounted body stays rejected. -/
example (next : Code .impure) :
    BodyModule.checkAt (BodyProfile.header certified imports headerBuilt globals)
      ({} : BodyModule _ functions) P callee false (.objectSet .hole)
      (objectSetCode next) = false := by
  validate_rfl

/-- Without the constructor layer and the setter header the `oset` stays rejected. -/
example {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {runtimeHeader : Program.HeaderBoundary}
    {primitives : CertiLean.Runtime.Primitives} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function} {callee : GeneratedCallee program runtime}
    (next : Code .impure) :
    BodyModule.checkAt
      ({} : BodyProfile program runtime projectionIds runtimeHeader primitives)
      ({} : BodyModule program functions) P callee true (.objectSet .hole)
      (objectSetCode next) = false := by
  validate_rfl

/-- The node rejects a body that is not an `oset`. -/
example :
    BodyModule.checkAt (BodyProfile.header certified imports headerBuilt globals)
      ({} : BodyModule _ functions) P callee true (.objectSet .hole) (.return ⟨`x⟩) = false := by
  validate_rfl

/-- `setTag x 1; next`. -/
def setTagCode (next : Code .impure) : Code .impure :=
  .setTag ⟨`x⟩ 1 next

/-- The profile of certify passes the check of the `setTag` node. -/
theorem header_checkSetTag :
    (BodyProfile.header certified imports headerBuilt globals).checkSetTag = true :=
  rfl

/-- The step of the `setTag` node: `CalleeBodyReadyWith` of the counted body from that of the
rest. -/
theorem setTag_ready
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {tails : Bool} {next : Code .impure}
    (rest :
      CalleeBodyReadyWith certified _ _ Program.GeneratedMainInlineHeader.identifiers.projection P
        (Source.Model.prims.withPartialApply globals) functions callee.toJoinedCallee true
        pointers cells tails false next) :
    CalleeBodyReadyWith certified _ _ Program.GeneratedMainInlineHeader.identifiers.projection P
      (Source.Model.prims.withPartialApply globals) functions callee.toJoinedCallee true
      pointers cells tails false (setTagCode next) :=
  BodyProfile.checkSetTag_sound
    (profile := BodyProfile.header certified imports headerBuilt globals)
    rfl header_checkSetTag rest

/-- The counted check of the profile of certify accepts the `setTag`, before a hole for the
rest. -/
example (next : Code .impure) :
    BodyModule.checkAt (BodyProfile.header certified imports headerBuilt globals)
      ({} : BodyModule _ functions) P callee true (.setTag .hole) (setTagCode next) = true := by
  validate_rfl

/-- A `setTag` in an uncounted body stays rejected. -/
example (next : Code .impure) :
    BodyModule.checkAt (BodyProfile.header certified imports headerBuilt globals)
      ({} : BodyModule _ functions) P callee false (.setTag .hole) (setTagCode next) = false := by
  validate_rfl

/-- Without the scalar-setter layer and the tag header the `setTag` stays rejected. -/
example {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {runtimeHeader : Program.HeaderBoundary}
    {primitives : CertiLean.Runtime.Primitives} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function} {callee : GeneratedCallee program runtime}
    (next : Code .impure) :
    BodyModule.checkAt
      ({} : BodyProfile program runtime projectionIds runtimeHeader primitives)
      ({} : BodyModule program functions) P callee true (.setTag .hole) (setTagCode next) =
        false := by
  validate_rfl

/-- The `setTag` node rejects an `oset`. -/
example (next : Code .impure) :
    BodyModule.checkAt (BodyProfile.header certified imports headerBuilt globals)
      ({} : BodyModule _ functions) P callee true (.setTag .hole) (objectSetCode next) = false := by
  validate_rfl

end CertiLeanTest.Body.ConstructorUpdate
