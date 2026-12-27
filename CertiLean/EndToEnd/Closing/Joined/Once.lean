/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Joined.Calls
public import CertiLean.EndToEnd.Closing.Once.Cold
public import CertiLean.Simulation.Concrete.Jump.Reads

/-!
# Bodies with join points, calls and once reads

The join route with call `let`s (`Closing.Input.CalleeEntryReady.joinCallsRefine_linked`) takes
the full applications of other functions that a call table accepts. This module adds the once
reads `let x := c` of the once targets of the call table (`BodyModule.checkOnceReadAt`). A read
takes the warm path only in the caller worlds whose once cells are filled, so the claim is
`OnceCallRefines`, under the premise `OnceStatics.Warm` of the caller world.

* `Closing.Input.joinOnceCheck profile module`: the `let` check of the route, the call check
  `joinCallCheck profile module` or the once read check of a once target of `module`;
* `Closing.Input.onceCallRefines_of_callRunWarm`: `OnceCallRefines` from a call run under the
  premise that the cells are warm and the reserved blocks valid (`ClightCallRunWarm`);
* `Closing.Input.CalleeEntryReady.joinOncesRefine`: for an input whose `CalleeEntryReady` holds,
  header links, a profile and a call table whose once cells pass `onceCellsCheck`, if the body has
  the facts `JoinStepsBody` with the `let`s of `joinOnceCheck` and the arities
  `lineArity input.directContext`, the Clight function `input.function` refines the body over the
  once cells from every caller world in which they are warm (`OnceCallRefines`);
* `Closing.Input.CalleeEntryReady.joinOncesRefine_profile`: the same at a profile at the header
  of the input that has the header certificates of the specialized boxing helpers and of
  `lean_ctor_set`.

Compiler IR → C refinement under the premise `OnceStatics.Warm` of the caller world, for every declaration,
profile, call table and value of the once cells of its IR types.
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
/-- The `let` check of the join route with calls and once reads over the profile `profile` and
the call table `module`: the call check `joinCallCheck profile module`, or the once read check of
a once target of `module` in the generated function `input.function` under the emitter context of
the declaration (`BodyModule.checkOnceReadAt`). -/
noncomputable def joinOnceCheck {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {runtimeHeader : Program.HeaderBoundary}
    {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
    (profile : BodyProfile input.program runtime projectionIds runtimeHeader primitives)
    (module : BodyModule input.program functions) (declaration : LetDecl .impure) : Bool :=
  input.joinCallCheck profile module declaration ||
    (List.range module.onces.length).any fun index =>
      module.checkOnceReadAt input.directContext input.function index declaration

/-- `OnceCallRefines` from a call run under a caller-world premise: if every terminating run of
`code` at the primitives that read the warm cells of `statics` with the calls of `declaration`
closed gives a `ClightCallRunWarm` of `function` from every caller world in which the cells of
`statics` are warm and the `reserved` blocks are valid, then `function` refines `code` over
`statics`. For every program, table, function, declaration and body. -/
theorem onceCallRefines_of_callRunWarm {program : CheckedProgram} {statics : OnceStatics}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    (run : ∀ arguments state entryState result bodyState,
      ParametersTyped declaration.params.toList arguments →
      bindParams
          (CertiLean.Runtime.model
            ((Source.Model.prims.withWarmCells statics.stored).closeCalls [declaration]))
          declaration.params.toList arguments (Source.Model.enter state) = some entryState →
      Exec
          (CertiLean.Runtime.model
            ((Source.Model.prims.withWarmCells statics.stored).closeCalls [declaration]))
          .empty entryState code (.returned result bodyState) →
      ClightCallRunWarm (fun reserved allocation memory =>
          statics.Warm program.input reserved allocation memory ∧
            ∀ block, reserved block → memory.validBlock block)
        program (dispatcher program) dispatcherIds function
        (GeneratedValueType · declaration.type) arguments state
        (Source.Model.leave state bodyState) result) :
    OnceCallRefines program statics function declaration code := by
  intro arguments state entryState result bodyState typed bound execution reserved allocation
    memory argumentValues caller callerLocals callerTemps continuation temporary relation
    reservedValid warm related casted
  exact run arguments state entryState result bodyState typed bound execution reserved allocation
    memory argumentValues caller callerLocals callerTemps continuation temporary relation
    ⟨warm, reservedValid⟩ reservedValid related casted

/--
**A body with join points, calls and once reads refines under its closed calls from every caller
world whose once cells are warm (compiler IR → C refinement under the premise `OnceStatics.Warm` of the caller
world).**

For an input whose `CalleeEntryReady` holds, a list `links` of extern names with Clight functions
(`Header.ExternLink`), a profile `profile` at the runtime of the closed theorems
`EndToEnd.dispatcher input.program` with the top-half primitives with the partial applications at
the arities of the declaration, and a call table `module` over the lookup of `links` whose once
cells pass `onceCellsCheck` and are no names of `links` (`apart`): if the body has the facts
`JoinStepsBody` with the `let`s of `joinOnceCheck profile module` and the arities
`lineArity input.directContext`, and the header of the input has the certificates of the
specialized boxing helpers (`scalarBoxHeader`) and of `lean_ctor_set` (`setterHeader`), then for
all source values `value` whose value at the name of each cell has the IR type of the cell, the
Clight function `input.function` refines the body over the slots and cells of `module.cells` with
those values (`OnceCallRefines`). The call `let`s step by `JoinCallStep.stepRecursive` at the
primitives that read the warm cells (`JoinCallStep.withWarmCells`), whose closed calls refine over
the lookup of `links` (`CalleeEntryReady.callsRefine_warmLinks`); the once reads step by
`FramedLocatedRecursiveUnder.onceReadLet_of_check` at every root that extends the caller's world,
where each cell is filled (`RootFrame.OnceFilled.of_warm`) and each read returns its stored value
(`Primitives.withWarmCells_call_eq`). For every declaration, profile, call table and value.
-/
theorem CalleeEntryReady.joinOncesRefine (ready : input.CalleeEntryReady)
    {links : List (Name × Clight.Function)}
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {runtimeHeader : Program.HeaderBoundary}
    (profile :
      BodyProfile input.program (dispatcher input.program) dispatcherIds runtimeHeader
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration])))
    (module : BodyModule input.program (fun name => links.lookup name))
    (checked : input.onceCellsCheck module.cells = true)
    (apart : (module.cells.all fun entry => (links.lookup entry.1).isNone) = true)
    (body :
      input.JoinStepsBody (input.joinOnceCheck profile module) (lineArity input.directContext))
    (scalarBoxHeader :
      ∀ type : Correspondence.ScalarBoxingType,
        Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate
          LP64ClightContext.context input.header type)
    (setterHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context input.header)
    (value : Name → SourceValue)
    (valueTyped : ∀ entry ∈ module.cells, GeneratedValueType (value entry.1) entry.2.1) :
    OnceCallRefines input.program ⟨module.cells.map fun entry => (entry.1, entry.2.2), value⟩
      input.function input.declaration input.code := by
  have entryIn : ∀ target ∈ module.onces, target.entry ∈ module.cells := fun target member =>
    List.mem_map_of_mem (f := OnceTarget.entry) member
  generalize module.cells = cells at entryIn checked apart valueTyped ⊢
  obtain ⟨notOwn, externs⟩ := of_onceCellsCheck checked
  have cellOf : ∀ target ∈ module.onces,
      (target.name, target.slot, target.cell) ∈
        (OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2)) value).cells :=
    fun target member =>
    List.mem_map_of_mem (f := fun entry => (entry.1, entry.2.2)) (entryIn target member)
  have entryOf : ∀ other,
      ((OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2)) value).stored
        other).isSome = true → ∃ entry ∈ cells, entry.1 = other := fun other stored => by
    obtain ⟨_, _, member⟩ := OnceStatics.exists_mem_of_stored stored
    obtain ⟨entry, entryMember, same⟩ := List.mem_map.mp member
    exact ⟨entry, entryMember, congrArg Prod.fst same⟩
  have refined := ready.callsRefine_warmLinks linked (dispatcher input.program) dispatcherIds
    (cells := cells.map fun entry => (entry.1, entry.2.2)) value
    (by rw [List.all_map]; exact apart)
  have valueTyped' : ∀ entry ∈ cells, GeneratedValueType
      ((OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2)) value).value entry.1)
        entry.2.1 := valueTyped
  generalize OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2)) value = statics
    at cellOf entryOf refined valueTyped' ⊢
  refine onceCallRefines_of_callRunWarm fun arguments state entryState result bodyState typed
    bound execution => ?_
  exact ready.joinStepsCallRunWarm body
    (extraStep := fun declaration =>
      JoinCallStep input.program
          ((Source.Model.prims.withPartialApply
            (GlobalInfo.ofDecls [input.declaration])).withWarmCells
              (statics).stored)
          input.directContext input.function (fun name => links.lookup name) [input.declaration]
          declaration ∨
        ∃ index, module.checkOnceReadAt input.directContext input.function index declaration =
          true)
    (fun declaration accepted => by
      rcases Bool.or_eq_true_iff.mp accepted with call | read
      · exact .inl ((JoinCallStep.check_sound call).withWarmCells
          fun name found info cName required => by
            obtain ⟨entry, member, rfl⟩ := entryOf name found
            exact externs _ member info cName required)
      · obtain ⟨index, -, read⟩ := List.any_eq_true.mp read
        exact .inr ⟨index, read⟩)
    (fun declaration step => by
      refine .inl ?_
      rcases step with call | ⟨index, read⟩
      · exact call.fap
      · obtain ⟨target, _, _, valueShape, _, notCurrent, -⟩ :=
          BodyModule.checkOnceReadAt_elim read
        exact ⟨target.name, #[], valueShape,
          fun same => beq_eq_false_iff_ne.mp notCurrent same.symm⟩)
    (contextCoversGlobals_of_functionArity rfl)
    (runtime := dispatcher input.program) (projectionIds := dispatcherIds)
    (primitives := (Source.Model.prims.withWarmCells
      (statics).stored).closeCalls
        [input.declaration])
    (warm := fun reserved allocation memory =>
      (statics).Warm
          input.program.input reserved allocation memory ∧
        ∀ block, reserved block → memory.validBlock block)
    (fun _ _ _ _ evaluation => evaluation)
    (dataRuntimeIncludes_dispatcher input.program).scalarBoxing
    (dataRuntimeIncludes_dispatcher input.program).constructor scalarBoxHeader setterHeader
    { box := fun _ _ _ _ _ evaluation => evaluation
      unbox := fun _ _ _ _ _ evaluation => evaluation } rfl
    (fun _ _ _ warmWorld _ _ extension declaration step preserves => by
      rcases step with call | ⟨index, read⟩
      · exact JoinCallStep.stepRecursive (fun _ _ _ _ _ closed => closed) refined call preserves
      · intro _ _ _ _ nextRecursive
        exact FramedLocatedRecursiveUnder.onceReadLet_of_check read
            (Program.Certificate.definitionNamesNodup input.programCertificate)
            (fun target member => valueTyped' _ (entryIn target member))
            (fun target member => by
              obtain ⟨_, initSymbol⟩ :=
                Global.ofDefinitions_findSymbol_of_name_mem input.program.input.publicNames
                  input.program.input.definitions _ target.initDefined
              exact RootFrame.OnceFilled.of_warm
                (warmWorld.1.transport extension (Memory.State.PreservesReservedBlocks.refl _ _))
                (cellOf target member) warmWorld.2 initSymbol)
            (fun target member _ _ _ _ call => by
              rcases Source.closedCall_cases call with prim | ⟨d, dMember, named, -⟩
              · exact CertiLean.Runtime.Primitives.withWarmCells_call_eq
                  (OnceStatics.stored_of_mem (cellOf target member)) prim
              · rw [List.mem_singleton] at dMember
                subst dMember
                exact absurd named.symm
                  (notOwn _ (entryIn target member)))
            preserves nextRecursive)
    typed bound execution

/-- `CalleeEntryReady.joinOncesRefine` at a profile at the header of the input, with the header
certificates of the specialized boxing helpers and of `lean_ctor_set` from the profile: the form
certify uses, whose kernel decides that the profile has both. -/
theorem CalleeEntryReady.joinOncesRefine_profile (ready : input.CalleeEntryReady)
    {links : List (Name × Clight.Function)}
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (profile :
      BodyProfile input.program (dispatcher input.program) dispatcherIds input.header
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration])))
    (module : BodyModule input.program (fun name => links.lookup name))
    (checked : input.onceCellsCheck module.cells = true)
    (apart : (module.cells.all fun entry => (links.lookup entry.1).isNone) = true)
    (body :
      input.JoinStepsBody (input.joinOnceCheck profile module) (lineArity input.directContext))
    (boxes : profile.scalarBoxHeader.isSome = true)
    (setter : profile.setterHeader.isSome = true) (value : Name → SourceValue)
    (valueTyped : ∀ entry ∈ module.cells, GeneratedValueType (value entry.1) entry.2.1) :
    OnceCallRefines input.program ⟨module.cells.map fun entry => (entry.1, entry.2.2), value⟩
      input.function input.declaration input.code :=
  ready.joinOncesRefine linked profile module checked apart body
    (fun type => Classical.choice ((profile.scalarBoxHeader.get boxes).down type))
    (Classical.choice (profile.setterHeader.get setter).down) value valueTyped

end Closing.Input

end CertiLean.EndToEnd
