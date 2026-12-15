/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Body.Counted
import CertiLean.EndToEnd.FieldOf.Field
import CertiLeanTest.Body.Shaped

/-!
# Tests of certified bodies that begin with counted reference-count instructions

`fieldIncCode` is the body of `field` (`EndToEnd.FieldOf.Field`) after a nonpersistent
`inc p.1` of its `obj` parameter, and `fieldPersistentCode` the body after a persistent `inc p.1`
and a persistent `dec p.1`.

* `headerOwnership`: every header built by `InlineRuntimeHeaderClight.build`, among them the
  LP64 inline-closure header of `FieldOf.programCertificate`, declares `lean_inc`, `lean_inc_ref`,
  `lean_inc_n` and `lean_inc_ref_n` (`OwnershipHeaderClight.HeaderBoundaryCertificate`), from four
  external boundary certificates of its build.
* `fieldIncReady`: for every runtime `RefCountRuntimeLayer.extend runtime`, `CountedBodyReady` of
  `fieldIncCode` at headroom `1` and every floor, from that header certificate, the reference-count
  rules of the extended runtime and the certificate `fieldReady` of the body.
* `fieldInc_counted`: `CountedBodyReady.countedFramedLocatedRecursive` applied to
  `fieldIncReady`, with the empty call relation (the body calls nothing).
* `getOr0IncReady`: `inc o.1` before the object `cases` of `getOr0` (`Body.Shaped.getOr0Ready`),
  over the data runtime layers of `Body.Shaped.headerRuntime`: a counted increment before a
  `ShapedBodyReady` body.
* `fieldPersistentReady`: `CountedBodyReady` of `fieldPersistentCode` at every headroom and floor.
* `incDecReady`: for every callee and certified body `code`, the headroom and floor accounting of
  `inc x 2; dec x; code` (`lean_dec_ref`): headroom `2`, and `0 < floor x`.
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Simulation.Concrete.Heap

namespace CertiLeanTest.Body.Counted

/-- Every header built by `InlineRuntimeHeaderClight.build` declares the four increment functions
`lean_inc`, `lean_inc_ref`, `lean_inc_n` and `lean_inc_ref_n` as external functions with their
exact types. -/
theorem headerOwnership {imports : List String} {header : Program.HeaderBoundary}
    (built : GeneratedMain.InlineRuntimeHeaderClight.build LP64ClightContext.context imports =
      .ok header) :
    Nonempty
      (OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context header) := by
  obtain ⟨inc⟩ :=
    GeneratedMain.InlineRuntimeHeaderClight.externalBoundaryCertificate_of_build
      LP64ClightContext.context imports _
      (OwnershipHeaderClight.incSpec LP64ClightContext.context)
      (GeneratedMain.InlineRuntimeHeaderClight.mem_externalSpecs
        (OwnershipHeaderClight.incSpec_mem_externalSpecs LP64ClightContext.context) rfl)
      built
  obtain ⟨incRef⟩ :=
    GeneratedMain.InlineRuntimeHeaderClight.externalBoundaryCertificate_of_build
      LP64ClightContext.context imports _
      (OwnershipHeaderClight.incRefSpec LP64ClightContext.context)
      (GeneratedMain.InlineRuntimeHeaderClight.mem_externalSpecs
        (OwnershipHeaderClight.incRefSpec_mem_externalSpecs LP64ClightContext.context) rfl)
      built
  obtain ⟨incN⟩ :=
    GeneratedMain.InlineRuntimeHeaderClight.externalBoundaryCertificate_of_build
      LP64ClightContext.context imports _
      (OwnershipHeaderClight.incNSpec LP64ClightContext.context)
      (GeneratedMain.InlineRuntimeHeaderClight.mem_externalSpecs
        (OwnershipHeaderClight.incNSpec_mem_externalSpecs LP64ClightContext.context) rfl)
      built
  obtain ⟨incRefN⟩ :=
    GeneratedMain.InlineRuntimeHeaderClight.externalBoundaryCertificate_of_build
      LP64ClightContext.context imports _
      (OwnershipHeaderClight.incRefNSpec LP64ClightContext.context)
      (GeneratedMain.InlineRuntimeHeaderClight.mem_externalSpecs
        (OwnershipHeaderClight.incRefNSpec_mem_externalSpecs LP64ClightContext.context) rfl)
      built
  exact ⟨{
    incIdentifier := inc.identifier
    incRefIdentifier := incRef.identifier
    incNIdentifier := incN.identifier
    incRefNIdentifier := incRefN.identifier
    incIdentifier_eq := inc.identifier_eq
    incRefIdentifier_eq := incRef.identifier_eq
    incNIdentifier_eq := incN.identifier_eq
    incRefNIdentifier_eq := incRefN.identifier_eq
    incMember := inc.member
    incRefMember := incRef.member
    incNMember := incN.member
    incRefNMember := incRefN.member
  }⟩

/-- The body of `field` after a nonpersistent checked `inc p.1` of its `obj` parameter. -/
abbrev fieldIncCode : Code .impure :=
  .inc (uniqFVarId 1) 1 true false EndToEnd.FieldOf.fieldCode

/-- **A counted increment before the body of `field`.** For every runtime
`RefCountRuntimeLayer.extend runtime`, module `P`, primitive set whose unbox steps are concrete
unbox steps, map `functions`, shapes and floor, `fieldIncCode` is `CountedBodyReady` at headroom
`1` for the generated callee of `field`. -/
theorem fieldIncReady
    {runtime : Concrete.Runtime.Interface}
    {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives}
    (boxingRefinement : CertiLean.Runtime.BoxingRefinement primitives)
    {functions : Name → Option Clight.Function}
    {shapes : ShapeContext} {floor : FVarId → Nat} :
    CountedBodyReady EndToEnd.FieldOf.programCertificate EndToEnd.FieldOf.checked
      (RefCountRuntimeLayer.extend runtime)
      Concrete.Program.GeneratedMainInlineHeader.identifiers.projection P primitives functions
      (EndToEnd.FieldOf.fieldCallee (RefCountRuntimeLayer.extend runtime)) shapes false 1 floor
      fieldIncCode := by
  obtain ⟨header⟩ := headerOwnership EndToEnd.lp64InlineClosureHeader_eq
  exact .inc (headroom := 0) (count := 1) (RefCountRuntimeLayer.includes_extend runtime) header
    (by decide)
    (.ready (EndToEnd.FieldOf.fieldReady boxingRefinement))

/-- **The counted simulation of `fieldIncCode`.** `CountedBodyReady.countedFramedLocatedRecursive`
of `fieldIncReady`, with the empty call relation: a `CountedFramedLocatedRecursive` simulation at
headroom `1` and the fact `HeapInvariant shapes ∧ CountsAbove floor`, at every entry locals (the
certified body is `CalleeBodyReady`, so no allocation premise). -/
theorem fieldInc_counted
    {runtime : Concrete.Runtime.Interface}
    {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives}
    (boxingRefinement : CertiLean.Runtime.BoxingRefinement primitives)
    {functions : Name → Option Clight.Function}
    {shapes : ShapeContext} {floor : FVarId → Nat}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation
        (clightModel EndToEnd.FieldOf.checked (RefCountRuntimeLayer.extend runtime))}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel EndToEnd.FieldOf.checked (RefCountRuntimeLayer.extend runtime))}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult :
      ExecResult (Runtime.model { primitives with call := fun _ _ _ _ _ => False })} :
    CountedFramedLocatedRecursive EndToEnd.FieldOf.checked (RefCountRuntimeLayer.extend runtime)
      { primitives with call := fun _ _ _ _ _ => False }
      Concrete.Program.GeneratedMainInlineHeader.identifiers.projection
      (EndToEnd.FieldOf.fieldCallee (RefCountRuntimeLayer.extend runtime)).directContext
      (EndToEnd.FieldOf.fieldCallee (RefCountRuntimeLayer.extend runtime)).lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      EndToEnd.FieldOf.fieldDeclaration.type sourceJoins sourceResult 1
      (fun source => HeapInvariant shapes source ∧ CountsAbove floor source) fieldIncCode :=
  CountedBodyReady.countedFramedLocatedRecursive (P := P) (functions := functions)
    EndToEnd.FieldOf.checked_input rfl (fun _ _ _ _ _ never => never.elim)
    (fun _ _ _ _ _ never => never.2.elim) (fun _ _ _ _ _ never => never.2.elim)
    (fieldIncReady boxingRefinement)
    (.increment
      (EndToEnd.FieldOf.fieldCallee (RefCountRuntimeLayer.extend runtime)).returnTypesReady)
    nofun

/-- The body of `field` after a persistent `inc p.1` and a persistent `dec p.1`. -/
abbrev fieldPersistentCode : Code .impure :=
  .inc (uniqFVarId 1) 1 true true (.dec (uniqFVarId 1) 1 true true none EndToEnd.FieldOf.fieldCode)

/-- Persistent instructions change neither the headroom nor the floor: `fieldPersistentCode` is
`CountedBodyReady` at every headroom and floor, when the decrement and deletion steps of the
primitives are the concrete relations. -/
theorem fieldPersistentReady
    {runtime : Concrete.Runtime.Interface}
    {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives}
    (boxingRefinement : CertiLean.Runtime.BoxingRefinement primitives)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    {functions : Name → Option Clight.Function}
    {shapes : ShapeContext} {headroom : Nat} {floor : FVarId → Nat} :
    CountedBodyReady EndToEnd.FieldOf.programCertificate EndToEnd.FieldOf.checked runtime
      Concrete.Program.GeneratedMainInlineHeader.identifiers.projection P primitives functions
      (EndToEnd.FieldOf.fieldCallee _) shapes false headroom floor fieldPersistentCode :=
  .persistentInc
    (.persistentDec decrementRefinement (.ready (EndToEnd.FieldOf.fieldReady boxingRefinement)))

/-- The accounting of `inc x 2; dec x; code` before a certified body `code` of any callee: the
increment uses headroom `2`, and the decrement (`lean_dec_ref`) needs `0 < floor x`, with `code`
at the floor `fun y => floor y - 1`. -/
theorem incDecReady
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {ids : CtorReleaseHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
    {callee : GeneratedCallee program runtime} {shapes : ShapeContext} {floor : FVarId → Nat}
    {objectId : FVarId} {code : Code .impure}
    (includes : RefCountRuntimeLayer.Includes runtime)
    (header :
      OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (release :
      GeneratedMain.DataRuntimeHeaderClight.ReleaseBoundaryCertificate
        LP64ClightContext.context runtimeHeader ids)
    (objectLayout :
      program.composites ids.projection.objectComposite =
        some (ConcreteTypeLayout.Projection.objectLayout ids.projection))
    (positive : 0 < floor objectId)
    (ready :
      CalleeBodyReady certified program runtime ids.projection P primitives functions callee
        code) :
    CountedBodyReady certified program runtime ids.projection P primitives functions callee
      shapes false 2 floor (.inc objectId 2 true false (.dec objectId 1 false false none code)) :=
  .inc (headroom := 0) (count := 2) includes header (by decide)
    (.dec decrementRefinement release rfl objectLayout positive (.ready ready))

section

open CertiLeanTest.Body.Shaped (headerProgram headerRuntime getOr0Shapes getOr0Ready)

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

/-- **A counted increment before an object `cases`.** For every LP64 program checked against the
replacement runtime header, over the data runtime layers over `EndToEnd.dispatcherBase`, with the
top-half primitives, for every generated callee with the emitter context of the recorded `getOr0`
and every floor, `inc o.1; ⟨getOr0's body⟩` is `CountedBodyReady` at headroom `1` and the shapes
`getOr0Shapes`: the increment of the parameter, then the `ShapedBodyReady` body `getOr0Ready`. -/
theorem getOr0IncReady
    {callee :
      GeneratedCallee (headerProgram certified imports headerBuilt)
        (headerRuntime (headerProgram certified imports headerBuilt))}
    (context_eq : callee.directContext = EndToEnd.GetOr0.getOr0.certified.input.directContext)
    {floor : FVarId → Nat} :
    CountedBodyReady certified (headerProgram certified imports headerBuilt)
      (headerRuntime (headerProgram certified imports headerBuilt))
      Program.GeneratedMainInlineHeader.identifiers.projection P
      (Source.Model.prims.withPartialApply globals) functions callee getOr0Shapes true 1 floor
      (.inc EndToEnd.GetOr0.parameter.fvarId 1 true false EndToEnd.GetOr0.code) := by
  obtain ⟨ownership⟩ := headerOwnership headerBuilt
  exact .inc (headroom := 0) (count := 1) (DataRuntimeIncludes.dataRuntime _ _ _).refCount
    ownership (by decide) (.shaped (getOr0Ready context_eq))

end

end CertiLeanTest.Body.Counted
