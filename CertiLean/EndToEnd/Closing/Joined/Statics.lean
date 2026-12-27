/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Ground
public import CertiLean.EndToEnd.Closing.Joined.Calls
public import CertiLean.Simulation.Concrete.Jump.Reads

/-!
# Bodies with join points, calls and closed static reads

The join route with call `let`s (`Closing.Input.CalleeEntryReady.joinCallsRefine_linked`) takes
the full applications of other functions that a call table accepts. This module adds the closed
static reads `let x := g` of a table of statics (`BodyModule.checkScalarGroundReadAt` or `BodyModule.checkGroundReadAt`). A read is
true only in the caller worlds that place the table, so the claim is `StaticCallRefinesAt`, under
the premise `StaticValues.PlacedAt` of the caller world.

* `Closing.Input.joinStaticCheck profile module`: the `let` check of the route, the call check
  `joinCallCheck profile module` or the closed static read checks of the statics of `module`;
* `Closing.Input.CalleeEntryReady.joinStaticsRefineAt`: for an input whose `CalleeEntryReady`
  holds, header links, a profile and a call table with statics that pass `staticTableCheck`, if
  the body has the facts `JoinStepsBody` with the `let`s of `joinStaticCheck` and the arities
  `lineArity input.directContext`, the Clight function `input.function` refines the body over the
  table from every caller world that places it (`StaticCallRefinesAt`);
* `Closing.Input.CalleeEntryReady.joinStaticsRefineAt_profile`: the same at a profile at the
  header of the input that has the header certificates of the specialized boxing helpers and of
  `lean_ctor_set`.

Compiler IR → C refinement under the premise `StaticValues.PlacedAt` of the caller world, for every
declaration, profile, call table and value of the statics.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement

namespace Closing.Input

variable {input : Input}

variable (input) in
/-- The `let` check of the join route with calls and closed static reads over the profile
`profile` and the call table `module`: the call check `joinCallCheck profile module`, or the
closed static read checks of the statics of `module` in the generated function `input.function`
under the emitter context of the declaration (`BodyModule.checkScalarGroundReadAt` or
`BodyModule.checkGroundReadAt`). -/
noncomputable def joinStaticCheck {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {runtimeHeader : Program.HeaderBoundary}
    {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
    (profile : BodyProfile input.program runtime projectionIds runtimeHeader primitives)
    (module : BodyModule input.program functions) (declaration : LetDecl .impure) : Bool :=
  input.joinCallCheck profile module declaration ||
    (module.checkScalarGroundReadAt input.directContext input.function declaration ||
      module.checkGroundReadAt input.directContext input.function declaration)

/--
**A body with join points, calls and closed static reads refines under its closed calls from
every caller world that places its statics (compiler IR → C refinement under the premise
`StaticValues.PlacedAt` of the caller world).**

For an input whose `CalleeEntryReady` holds, a list `links` of extern names with Clight functions
(`Header.ExternLink`), a profile `profile` at the runtime of the closed theorems
`EndToEnd.dispatcher input.program` with the top-half primitives with the partial applications at
the arities of the declaration, and a call table `module` over the lookup of `links` whose statics
pass `staticTableCheck` and are no names of `links` (`apart`): if the body has the facts
`JoinStepsBody` with the `let`s of `joinStaticCheck profile module` and the arities
`lineArity input.directContext`, and the header of the input has the certificates of the
specialized boxing helpers (`scalarBoxHeader`) and of `lean_ctor_set` (`setterHeader`), then for
every source value of each name of the statics, the Clight function `input.function` refines the
body over the statics with those values from every caller world that places them at the
signatures of the context of the declaration (`StaticCallRefinesAt`). The call `let`s step by
`JoinCallStep.stepRecursive` at the primitives that read the statics
(`JoinCallStep.withWarmCells`), whose closed calls refine over the lookup of `links`
(`CalleeEntryReady.callsRefine_links`); the reads step by
`FramedLocatedRecursiveUnder.scalarGroundReadLet_of_check` or
`FramedLocatedRecursiveUnder.groundReadLet_of_check` at every root that extends the caller's
world, where the statics are placed (`CalleeEntryReady.joinStepsCallRunWarm`). For every
declaration, profile, call table and value of the statics.
-/
theorem CalleeEntryReady.joinStaticsRefineAt (ready : input.CalleeEntryReady)
    {links : List (Name × Clight.Function)}
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {runtimeHeader : Program.HeaderBoundary}
    (profile :
      BodyProfile input.program (dispatcher input.program) dispatcherIds runtimeHeader
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration])))
    (module : BodyModule input.program (fun name => links.lookup name))
    (checked : input.staticTableCheck module.statics = true)
    (apart : (module.statics.all fun entry => (links.lookup entry.1).isNone) = true)
    (body :
      input.JoinStepsBody (input.joinStaticCheck profile module) (lineArity input.directContext))
    (scalarBoxHeader :
      ∀ type : Correspondence.ScalarBoxingType,
        Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate
          LP64ClightContext.context input.header type)
    (setterHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context input.header)
    (value : Name → SourceValue) :
    StaticCallRefinesAt input.program input.directContext ⟨module.statics, value⟩ input.function
      input.declaration input.code := by
  obtain ⟨own, externs⟩ := of_staticTableCheck checked
  have refined := ready.callsRefine_links linked
    (dispatcher input.program) dispatcherIds
    (primitives := (Source.Model.prims.withPartialApply
      (GlobalInfo.ofDecls [input.declaration])).withWarmCells
        (StaticValues.mk module.statics value).stored)
    fun name arguments state finalState result isLinked call => by
      have unplaced : (StaticValues.mk module.statics value).stored name = none := by
        cases found : (StaticValues.mk module.statics value).stored name with
        | none => rfl
        | some _ =>
          obtain ⟨identifier, member⟩ := StaticValues.exists_mem_of_stored
            (show ((StaticValues.mk module.statics value).stored name).isSome = true by
              rw [found]; rfl)
          have unlinked := List.all_eq_true.mp apart _ member
          rw [Option.isNone_iff_eq_none] at unlinked
          rw [unlinked] at isLinked
          cases isLinked
      rw [CertiLean.Runtime.Primitives.withWarmCells_call_other unplaced] at call
      exact call
  intro arguments state entryState result bodyState typed bound execution reserved allocation
    memory argumentValues caller callerLocals callerTemps continuation temporary relation
    reservedValid placed related casted
  exact ready.joinStepsCallRunWarm body
    (extraStep := fun declaration =>
      JoinCallStep input.program
          ((Source.Model.prims.withPartialApply
            (GlobalInfo.ofDecls [input.declaration])).withWarmCells
              (StaticValues.mk module.statics value).stored)
          input.directContext input.function (fun name => links.lookup name) [input.declaration]
          declaration ∨
        module.checkScalarGroundReadAt input.directContext input.function declaration = true ∨
        module.checkGroundReadAt input.directContext input.function declaration = true)
    (fun declaration accepted => by
      rcases Bool.or_eq_true_iff.mp accepted with call | read
      · exact .inl ((JoinCallStep.check_sound call).withWarmCells
          fun name found info cName required => by
            obtain ⟨identifier, member⟩ := StaticValues.exists_mem_of_stored found
            exact externs _ member info cName required)
      · rcases Bool.or_eq_true_iff.mp read with scalar | object
        · exact .inr (.inl scalar)
        · exact .inr (.inr object))
    (fun declaration step => by
      refine .inl ?_
      rcases step with call | read | read
      · exact call.fap
      · obtain ⟨name, _, _, _, _, _, valueShape, _, _, notCurrent, -⟩ :=
          BodyModule.checkScalarGroundReadAt_elim read
        exact ⟨name, #[], valueShape, fun same => beq_eq_false_iff_ne.mp notCurrent same.symm⟩
      · obtain ⟨name, _, _, _, valueShape, _, notCurrent, -⟩ :=
          BodyModule.checkGroundReadAt_elim read
        exact ⟨name, #[], valueShape, fun same => beq_eq_false_iff_ne.mp notCurrent same.symm⟩)
    (contextCoversGlobals_of_functionArity rfl)
    (runtime := dispatcher input.program) (projectionIds := dispatcherIds)
    (primitives := (Source.Model.prims.withWarmCells
      (StaticValues.mk module.statics value).stored).closeCalls [input.declaration])
    (warm := (StaticValues.mk module.statics value).PlacedAt input.directContext
      input.program.input)
    (fun _ _ _ _ evaluation => evaluation)
    (dataRuntimeIncludes_dispatcher input.program).scalarBoxing
    (dataRuntimeIncludes_dispatcher input.program).constructor scalarBoxHeader setterHeader
    { box := fun _ _ _ _ _ evaluation => evaluation
      unbox := fun _ _ _ _ _ evaluation => evaluation } rfl
    (fun _ _ _ placedWorld _ _ extension declaration step preserves => by
      rcases step with call | read | read
      · exact JoinCallStep.stepRecursive (fun _ _ _ _ _ closed => closed) refined call preserves
      · intro _ _ _ _ nextRecursive
        exact FramedLocatedRecursiveUnder.scalarGroundReadLet_of_check read
            (placedWorld.transport extension (Memory.State.PreservesReservedBlocks.refl _ _))
            (by
              intro entry member _ _ _ _ call
              obtain ⟨name, identifier⟩ := entry
              rcases Source.closedCall_cases call with prim | ⟨d, dMember, named, -⟩
              · exact CertiLean.Runtime.Primitives.withWarmCells_call_eq
                  (StaticValues.stored_of_mem member) prim
              · rw [List.mem_singleton] at dMember
                subst dMember
                exact absurd named.symm (own _ member))
            preserves nextRecursive
      · intro _ _ _ _ nextRecursive
        exact FramedLocatedRecursiveUnder.groundReadLet_of_check read
            (placedWorld.transport extension (Memory.State.PreservesReservedBlocks.refl _ _))
            (by
              intro entry member _ _ _ _ call
              obtain ⟨name, identifier⟩ := entry
              rcases Source.closedCall_cases call with prim | ⟨d, dMember, named, -⟩
              · exact CertiLean.Runtime.Primitives.withWarmCells_call_eq
                  (StaticValues.stored_of_mem member) prim
              · rw [List.mem_singleton] at dMember
                subst dMember
                exact absurd named.symm (own _ member))
            preserves nextRecursive)
    typed bound execution reserved allocation memory argumentValues caller callerLocals
    callerTemps continuation temporary relation placed reservedValid related casted

/-- `CalleeEntryReady.joinStaticsRefineAt` at a profile at the header of the input, with the
header certificates of the specialized boxing helpers and of `lean_ctor_set` from the profile:
the form certify uses, whose kernel decides that the profile has both. -/
theorem CalleeEntryReady.joinStaticsRefineAt_profile (ready : input.CalleeEntryReady)
    {links : List (Name × Clight.Function)}
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (profile :
      BodyProfile input.program (dispatcher input.program) dispatcherIds input.header
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration])))
    (module : BodyModule input.program (fun name => links.lookup name))
    (checked : input.staticTableCheck module.statics = true)
    (apart : (module.statics.all fun entry => (links.lookup entry.1).isNone) = true)
    (body :
      input.JoinStepsBody (input.joinStaticCheck profile module) (lineArity input.directContext))
    (boxes : profile.scalarBoxHeader.isSome = true)
    (setter : profile.setterHeader.isSome = true) (value : Name → SourceValue) :
    StaticCallRefinesAt input.program input.directContext ⟨module.statics, value⟩ input.function
      input.declaration input.code :=
  ready.joinStaticsRefineAt linked profile module checked apart body
    (fun type => Classical.choice ((profile.scalarBoxHeader.get boxes).down type))
    (Classical.choice (profile.setterHeader.get setter).down) value

/-- A joined-static refinement at an object-only table gives ground-call refinement at
any assignment of source addresses. This uses the existing ground/warm primitive equivalence
and retains the linked-call, static-table, placement and header premises. -/
theorem CalleeEntryReady.joinGroundRefines_profile (ready : input.CalleeEntryReady)
    {links : List (Name × Clight.Function)}
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (profile :
      BodyProfile input.program (dispatcher input.program) dispatcherIds input.header
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration])))
    (module : BodyModule input.program (fun name => links.lookup name))
    (checked : input.groundTableCheck module.statics = true)
    (apart : (module.statics.all fun entry => (links.lookup entry.1).isNone) = true)
    (body :
      input.JoinStepsBody (input.joinStaticCheck profile module) (lineArity input.directContext))
    (boxes : profile.scalarBoxHeader.isSome = true)
    (setter : profile.setterHeader.isSome = true) (address : Name → SourceAddress) :
    GroundCallRefines input.program ⟨module.statics, address⟩ input.function input.declaration
      input.code := by
  obtain ⟨statics, objects⟩ := objects_of_groundTableCheck checked
  apply groundCallRefines_iff.mpr
  exact (ready.joinStaticsRefineAt_profile linked profile module statics apart body boxes setter
    (fun name => .heap (address name))).staticCallRefines objects

end Closing.Input

end CertiLean.EndToEnd
