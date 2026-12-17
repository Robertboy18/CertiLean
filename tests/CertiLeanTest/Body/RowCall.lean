/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Runtime.Contract.CalleeProfile
import CertiLean.EndToEnd.CallChain.Mid
import CertiLean.Tactic.Body.Uniform

/-!
# Tests of the node `rowCall` of the body validator

The body of `mid` calls `leaf`. In the module `[mid]`, without `leaf`, the call is a call of a row
of a table of callees (`EndToEnd.CalleeRow`): the table of the one row of `leaf`. Over the
primitives of the source model with the typed calls of the table
(`EndToEnd.CalleeRow.withCalls`) and the profile whose field `rowResults` is
`EndToEnd.CalleeRow.moduleResultTyped`, one kernel evaluation of `BodyModule.validate` on the
witness `rowCall 0 leaf` certifies the body (`BodyModule.validate_sound`, through
`BodyModule.checkRowCall_sound` and the body constructor `CalleeBodyReadyWith.rowCall`).

Rejections: the node `call` (a call of a declaration of the module) rejects the same body in the
module `[mid]`, and the node `rowCall` rejects it in the module `[leaf, mid]`, where `leaf` is a
declaration of the module. The body is one example; the theorems it instantiates hold for every
program.
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EndToEnd.CallChain

namespace CertiLeanTest.Body.RowCallTests

/-- The table of the one row of `leaf`. -/
noncomputable abbrev leafTable : List EndToEnd.CalleeRow :=
  [⟨leafDeclaration, EndToEnd.boxSomeCode boxLet, leafLowered.function⟩]

/-- The primitives of the source model with the typed calls of the table of `leaf`. -/
noncomputable abbrev rowPrimitives : CertiLean.Runtime.Primitives :=
  EndToEnd.CalleeRow.withCalls [leafDeclaration] leafTable Source.Model.prims

/-- No call of the primitives of the source model names the row of `leaf`. -/
theorem leaf_named :
    ∀ name arguments state finalState result,
      Source.Model.prims.call name arguments state finalState result →
        EndToEnd.CalleeRow.find leafTable name = none := by
  intro name _ _ _ _ call
  have primitive := Source.Model.Prim.mem_primNames call
  cases named : (leafDeclaration.name == name)
  · simp [EndToEnd.CalleeRow.find, List.find?, named]
  · rw [← beq_iff_eq.1 named, leafDeclaration_name] at primitive
    exact absurd primitive (by decide)

/-- The profile with the result types of the table of `leaf` (`rowResults`). -/
noncomputable def rowProfile (runtime : Concrete.Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (runtimeHeader : Program.HeaderBoundary) :
    BodyProfile checked runtime projectionIds runtimeHeader rowPrimitives where
  rowResults :=
    some ⟨leafTable.map EndToEnd.CalleeRow.decl,
      ⟨EndToEnd.CalleeRow.moduleResultTyped leaf_named (fun row member => by
        rcases List.mem_singleton.1 member with rfl
        rw [leafDeclaration_name]
        decide)⟩⟩

/-- The call table of the body of `mid`: the target `leaf`. -/
noncomputable abbrev rowModule : BodyModule checked functions :=
  { targets := [CallTarget.ofLookup `CertiLean.EndToEnd.CallChain.leaf leafIdentifier
      leafLowered.function (by simp [functions]) lookup_leaf
      (definitionNamesNodup_of programCertificate checked_input)] }

/-- `rowProfile` agrees with itself at every two runtimes, projection identifiers and headers:
its one fact is the result types of the table. -/
theorem rowProfile_agree (runtime₁ runtime₂ : Concrete.Runtime.Interface)
    (projectionIds₁ projectionIds₂ : ProjectionHeaderClight.Identifiers)
    (runtimeHeader₁ runtimeHeader₂ : Program.HeaderBoundary) :
    (rowProfile runtime₁ projectionIds₁ runtimeHeader₁).Agree
      (rowProfile runtime₂ projectionIds₂ runtimeHeader₂) := by
  constructor <;> rfl

/-- The dispatcher runtime of the program of `mid`, where the kernel evaluates the validator. -/
noncomputable abbrev dispatcherRuntime : Concrete.Runtime.Interface := EndToEnd.dispatcher checked

/-- The body of `mid` passes the validator on the witness `rowCall 0 leaf` in the module `[mid]`
under `rowProfile` at the dispatcher runtime: one kernel evaluation. -/
theorem mid_rowCall_validAtDispatcher :
    rowModule.validate (rowProfile dispatcherRuntime EndToEnd.dispatcherIds
        EndToEnd.Config.lp64Facts.header) [midDeclaration]
      (midCallee dispatcherRuntime) (.rowCall 0 .leaf) midCode = true := by
  decide +kernel

/-- The body of `mid` passes the validator on the witness `rowCall 0 leaf` in the module `[mid]`
under `rowProfile`, at every runtime, projection identifiers and header
(`mid_rowCall_validAtDispatcher` and `BodyModule.validate_congr`). -/
theorem mid_rowCall_valid (runtime : Concrete.Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (runtimeHeader : Program.HeaderBoundary) :
    rowModule.validate (rowProfile runtime projectionIds runtimeHeader) [midDeclaration]
      (midCallee runtime) (.rowCall 0 .leaf) midCode = true :=
  (BodyModule.validate_congr (callee₂ := midCallee dispatcherRuntime)
    (rowProfile_agree runtime dispatcherRuntime projectionIds EndToEnd.dispatcherIds runtimeHeader
      EndToEnd.Config.lp64Facts.header) rowModule [midDeclaration] rfl rfl (.rowCall 0 .leaf)
      midCode).trans mid_rowCall_validAtDispatcher

/-- **The body of `mid` is certified through the node `rowCall`.** In the module `[mid]` over the
primitives with the typed calls of the table of `leaf`, the body of `mid` is certified
(`CalleeBodyReady`) at every runtime and projection identifiers. -/
theorem mid_rowCall_ready (runtime : Concrete.Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) :
    CalleeBodyReady programCertificate checked runtime projectionIds [midDeclaration]
      rowPrimitives functions (midCallee runtime) midCode :=
  BodyModule.validate_sound
    (mid_rowCall_valid runtime projectionIds EndToEnd.Config.lp64Facts.header)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms mid_rowCall_ready

/- The search of `body_ready` finds the witness `rowCall 0 leaf` from the profile's field
`rowResults`. -/
/-- info: body_ready: 2 nodes, 0 holes
rowCall 0 (leaf) -/
#guard_msgs in
example (runtime : Concrete.Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers) :
    CalleeBodyReady programCertificate checked runtime projectionIds [midDeclaration]
      rowPrimitives functions (midCallee runtime) midCode := by
  body_ready? (rowProfile runtime projectionIds EndToEnd.Config.lp64Facts.header) using rowModule

/-- The empty profile over the primitives of the source model, moved to the primitives with the
typed calls of the table of `leaf` (`BodyProfile.withRows`). -/
noncomputable def rowsProfile (runtime : Concrete.Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (runtimeHeader : Program.HeaderBoundary) :
    BodyProfile checked runtime projectionIds runtimeHeader rowPrimitives :=
  BodyProfile.withRows {} [leafDeclaration] leafTable leaf_named (fun row member => by
    rcases List.mem_singleton.1 member with rfl
    rw [leafDeclaration_name]
    decide)

/- The search of `body_ready` certifies the body of `mid` over `rowsProfile`. -/
/-- info: body_ready: 2 nodes, 0 holes
rowCall 0 (leaf) -/
#guard_msgs in
example (runtime : Concrete.Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers) :
    CalleeBodyReady programCertificate checked runtime projectionIds [midDeclaration]
      rowPrimitives functions (midCallee runtime) midCode := by
  body_ready? (rowsProfile runtime projectionIds EndToEnd.Config.lp64Facts.header) using rowModule

/-- The node `call` rejects the body of `mid` in the module `[mid]`: `leaf` is no declaration of
the module. -/
theorem mid_call_rejected :
    rowModule.validate (rowProfile dispatcherRuntime EndToEnd.dispatcherIds
        EndToEnd.Config.lp64Facts.header) [midDeclaration]
      (midCallee dispatcherRuntime) (.call 0 .leaf) midCode = false := by
  decide +kernel

/-- The node `rowCall` rejects the body of `mid` in the module `[leaf, mid]`: `leaf` is a
declaration of the module. -/
theorem mid_rowCall_rejected :
    rowModule.validate (rowProfile dispatcherRuntime EndToEnd.dispatcherIds
        EndToEnd.Config.lp64Facts.header) chainDeclarations
      (midCallee dispatcherRuntime) (.rowCall 0 .leaf) midCode = false := by
  decide +kernel

end CertiLeanTest.Body.RowCallTests
