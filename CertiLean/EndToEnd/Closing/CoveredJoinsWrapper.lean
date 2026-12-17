/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Closing.CoveredWrapper
import CertiLean.EndToEnd.Closing.CoveredJoinsEntry
import CertiLean.EndToEnd.Closing.CoveredScalarJoinsEntry
import CertiLean.Simulation.Concrete.Closure.SpineEntry

/-!
# The call of a body whose object `cases` arms may declare reset blocks, from a caller state

A wrapper `let y := m params; return y` whose callee `m` passes the joins check
(`checkCoveredJoinsOn`, or `checkScalarJoinsOn`, which also takes scalar field reads before the join
points and the reset blocks, both at field layouts: `checkJoinsMember`) calls `m` from its own
state, not from a placed heap image. The joins fact at the entry of `m` then comes from the caller:
its locals and object fields are constructor values (`ConstructorsTagged`), and its arguments are
constructor values with the shapes and fields shapes the check assumes at the parameters of `m`.

The main results:
* `JoinsFact.callEntry`: binding the parameters of a call from a `ConstructorsTagged` caller state
  on constructor values of the assumed shapes gives `JoinsFact` with no selected arm, for every
  parameters, layouts and caller state; `FieldShapes.callEntry`: the same for the fields shapes of
  the field layouts of the parameters;
* `Closing.Input.joinsMemberCallReturn`: at the inline-closure header, a closed call of a joined
  callee whose body passes `checkCoveredJoins`, from such a caller state, is a
  `CountedClightCallReturn` of its generated function, for all programs;
* `Closing.Input.scalarJoinsMemberCallReturn`: the same for a callee whose body passes
  `checkScalarJoinsOn` at field layouts, as a `CountedClightCallReturnAt` at `ScalarHeapReady` of
  the caller state, for all programs;
* `Closing.Input.joinsWrapperRefines`: a wrapper whose body calls such a callee on owned
  arguments of the assumed shapes has the claim `CoveredJoinsPresentEntryRefines`, from the C
  arguments at its parameters that are not void, for all programs;
* `CoveredJoinsEntryRefinesAt.allArguments`: that claim gives `CoveredJoinsEntryRefines`, the claim
  at all the arguments, for a function with one C parameter per parameter that is not void;
* `checkJoinsMember`, `checkJoinsWrapper` and `joinsLayoutsLinked`: the Bool checks of the member
  body, of the wrapper body and of the argument layouts, with `checkJoinsWrapper_sound` and `joinsLayoutsLinked_sound`;
* `Closing.Input.joinsWrapperRefines_of_check`: the claim of the wrapper from these checks, with
  the call check `BodyModule.coveredCallAt` over the joins member, for all programs;
* `Closing.Input.coveredJoinsWrapperRefines`: the claim of a wrapper input of a joins member over
  the members it calls, from the covered signatures of the members, for all programs.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap

variable {primitives : Runtime.Primitives}

/-- **The joins fact at the entry of a call from a caller state, for all programs.** Binding
parameters `params` with distinct names (`distinct`), which `context` types at their LCNF types
(`types`), to arguments of those types (`typed`) in the frame `Source.Model.enter state` of a
`ConstructorsTagged` caller state `state` (`binding`), where the arguments are constructor values
(`argumentsTagged`) and the argument at each parameter `x` with `layoutsOf x = some layouts` has the
shape `constructor layouts` in the heap of `state` (`shaped`), gives a state where the covered fact
of `owned` at every frame gives `JoinsFact` with no selected arm: `ConstructorsTagged` by
`ConstructorsTagged.callEntry`, `ObjectLocalsBoxed` from the typed bound state
(`SourceStateTyped.of_bindParams`), the shapes from `shaped` at the parameters and no other bound
local, as binding keeps the heap of the caller. -/
theorem JoinsFact.callEntry {context : Direct.Context} {params : List (Param .impure)}
    {owned : List FVarId} {layoutsOf : FVarId → Option (List ConstructorLayout)}
    {arguments : List CertiLean.Runtime.Value} {state entryState : CertiLean.Runtime.State}
    (distinct : (params.map (·.fvarId.name)).Nodup)
    (types : ∀ parameter ∈ params, context.localType parameter.fvarId = some parameter.type)
    (typed : ParametersTyped params arguments)
    (tagged : ConstructorsTagged state)
    (argumentsTagged : ∀ argument ∈ arguments, ObjectTagDiscriminant state argument)
    (shaped :
      ∀ parameter argument, (parameter, argument) ∈ params.zip arguments →
        ∀ layouts, layoutsOf parameter.fvarId = some layouts →
          ObjectShape.Holds state.heap (.constructor layouts) argument)
    (binding :
      CertiLean.bindParams (Runtime.model primitives) params arguments
        (Source.Model.enter state) = some entryState)
    {frame : List CertiLean.Runtime.Value} (covered : CoveredFact frame owned entryState) :
    JoinsFact context primitives frame owned layoutsOf [] entryState where
  covered := covered
  tagged := ConstructorsTagged.callEntry tagged argumentsTagged entryState binding
  boxed :=
    SourceStateTyped.objectLocalsBoxed
      (SourceStateTyped.of_bindParams types typed (SourceStateTyped.enter context _) binding)
  shapes := by
    intro x layouts some_eq value read
    rw [(CertiLean.Runtime.State.heap_next_of_bindParams binding).1]
    by_cases named : ∃ parameter ∈ params, parameter.fvarId.name = x.name
    · obtain ⟨parameter, member, name_eq⟩ := named
      have x_eq : parameter.fvarId = x := by
        show FVarId.mk parameter.fvarId.name = FVarId.mk x.name
        rw [name_eq]
      subst x_eq
      obtain ⟨argument, zipMember⟩ :=
        exists_mem_zip_of_length_eq (bindParams_length_eq_of_some binding) member
      rw [bindParams_read_of_mem_zip distinct binding zipMember] at read
      cases read
      exact shaped parameter _ zipMember layouts some_eq
    · rw [bindParams_read_of_forall_ne binding
        (fun parameter member same => named ⟨parameter, member, same⟩)] at read
      simp [Source.Model.enter, CertiLean.Runtime.State.read] at read
  chosen := by simp

/-- **The field shapes at the entry of a call from a caller state, for all programs.** Binding
parameters `params` with distinct names (`distinct`) to arguments in the frame
`Source.Model.enter state` of a caller state `state` (`binding`), where the argument at each
parameter `x` with `fieldLayoutsOf x = some positions` has the shape `fields positions` in the heap
of `state` (`shaped`), gives `FieldShapes fieldLayoutsOf` of the bound state: binding keeps the
heap of the caller, each parameter reads its argument (`bindParams_read_of_mem_zip`) and no other
local is bound. -/
theorem FieldShapes.callEntry {params : List (Param .impure)}
    {fieldLayoutsOf : FVarId → Option (List (Nat × List ConstructorLayout))}
    {arguments : List CertiLean.Runtime.Value} {state entryState : CertiLean.Runtime.State}
    (distinct : (params.map (·.fvarId.name)).Nodup)
    (shaped :
      ∀ parameter argument, (parameter, argument) ∈ params.zip arguments →
        ∀ positions, fieldLayoutsOf parameter.fvarId = some positions →
          ObjectShape.Holds state.heap (.fields positions) argument)
    (binding :
      CertiLean.bindParams (Runtime.model primitives) params arguments
        (Source.Model.enter state) = some entryState) :
    FieldShapes fieldLayoutsOf entryState := by
  intro x positions some_eq value read
  rw [(CertiLean.Runtime.State.heap_next_of_bindParams binding).1]
  by_cases named : ∃ parameter ∈ params, parameter.fvarId.name = x.name
  · obtain ⟨parameter, member, name_eq⟩ := named
    have x_eq : parameter.fvarId = x := by
      show FVarId.mk parameter.fvarId.name = FVarId.mk x.name
      rw [name_eq]
    subst x_eq
    obtain ⟨argument, zipMember⟩ :=
      exists_mem_zip_of_length_eq (bindParams_length_eq_of_some binding) member
    rw [bindParams_read_of_mem_zip distinct binding zipMember] at read
    cases read
    exact shaped parameter _ zipMember positions some_eq
  · rw [bindParams_read_of_forall_ne binding
      (fun parameter member same => named ⟨parameter, member, same⟩)] at read
    simp [Source.Model.enter, CertiLean.Runtime.State.read] at read

section WrapperCall

variable {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}

/-- **The call of a wrapper `let y := f ids; return y` from the runs of its callee, over any call
table, from caller worlds with a premise.** For a generated callee whose body is a non-tail call
`let` of the function `function` that the call table `functions` gives the name `f` (`callLet`,
`lookup`), on owned locals `ids`, and the return of its local `y`, entered at the covered fact and
a fact `keeps` where every call of `f` on the values of the arguments is a counted run of
`function` from the caller worlds, states and memories of a premise `extra` (`run`), which the
setup of the arguments keeps (`extraPreserve`), and where every caller world of `premise` with the
allocation state relation gives `extra` at the entry of the body (`extraEntry`): every execution of
the body from the bound entry state is a `CountedClightCallReturnAt premise` of the generated
function of the callee from the arguments that its C function takes, the entries of the arguments
at the parameters that are not void (`nonvoidEntries`), for every parameter list.
`CountedClightCallReturnAt.entries_of_countedReturnRecursive` of the call
step `coveredCallLetRecursiveOfRunAt`, with no fact after the call, before the return of `y`
(`LocatedEntryRelation.countedReturnRecursive`); the callee of `f` may be any generated function,
also one whose body has join points. -/
theorem lower_callReturnOfRun {functions : Name → Option Clight.Function}
    {keeps : CertiLean.Runtime.State → Prop}
    {premise : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (callee : GeneratedCallee program runtime)
    {headroom finalHeadroom cost : Nat} {frame : List CertiLean.Runtime.Value}
    {owned consumed kept : List FVarId} {declaration : LetDecl .impure} {resultId : FVarId}
    {params : List (Param .impure)} {type : Expr} {function : Clight.Function}
    {ids : List FVarId}
    (code_eq : callee.code = .let declaration (.return resultId))
    (callLet :
      CallLet program callee.directContext callee.lowered.function functions declaration)
    (notTail :
      Direct.isTailCall callee.directContext (.let declaration (.return resultId)) = false)
    (lookup : functions callLet.name = some function)
    (arguments_eq : callLet.arguments.toList = ids.map fun id => (.fvar id : Arg .impure))
    (parameterTypes : CallParameterTypes callee.directContext callLet.arguments.toList params)
    (resultTyped :
      ∀ result, GeneratedValueType result type → GeneratedValueType result declaration.type)
    (consumed_eq : CertiLean.Runtime.ownedArguments (params.map (·.borrow)) ids = consumed)
    (ownedIds : ∀ id ∈ ids, id ∈ owned)
    (reorder : owned.Perm (consumed ++ kept))
    (returnReady :
      ReturnTypeReadiness.ReturnReady callee.directContext callee.declaration.type resultId)
    (le : finalHeadroom ≤ headroom) (extraPreserve : KeepsPreserveTarget extra)
    (run :
      ∀ {state finalState : CertiLean.Runtime.State} {values : List CertiLean.Runtime.Value}
        {result : CertiLean.Runtime.Value} {callerFrame : List CertiLean.Runtime.Value},
        CoveredFact frame owned state → keeps state →
        EvalArgs (Runtime.model primitives) state callLet.arguments.toList values →
        ParametersTyped params values →
        CertiLean.Source.Ownership.Invariant.Entry
            (CertiLean.Runtime.ownedArguments (params.map (·.borrow)) values ++ callerFrame)
            state state →
        (∀ address, CertiLean.Runtime.Value.heap address ∈ values →
          (state.heap address).isSome) →
        primitives.call callLet.name values state finalState result →
        (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
          CountedClightCallRunAboveTo (fun _ _ _ => True) extra (fun _ _ _ => True) program
            runtime projectionIds function (GeneratedValueType · type) (headroom + cost) headroom
            values state finalState result)
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
    (typed : ParametersTyped callee.declaration.params.toList arguments)
    (bound :
      bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (entryFact : CoveredFact frame owned entryState) (entryKeeps : keeps entryState)
    (extraEntry :
      ∀ (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State),
        premise reserved allocation memory →
        AllocationStateRelation projectionIds reserved allocation state memory →
        ∀ entryAllocation entryMemory, allocation.Extends entryAllocation →
          memory.PreservesExistingBlocks entryMemory → extra entryAllocation entryState entryMemory)
    (execution :
      Exec (Runtime.model primitives) .empty entryState callee.code
        (.returned value bodyState)) :
    CountedClightCallReturnAt premise program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type) (headroom + cost) finalHeadroom
      (nonvoidEntries callee.declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) value :=
  CountedClightCallReturnAt.entries_of_countedReturnRecursive callee
    (fact := fun state => CoveredFact frame owned state ∧ keeps state)
    (fun _ _ _ _ _ _ _ _ => by
      rw [code_eq]
      exact LocatedEntryRelation.coveredCallLetRecursiveOfRunAt (nextFact := fun _ => True)
        (nextExtra := fun _ _ _ => True) (fun _ _ => trivial) (extraPreserve := extraPreserve)
        (extraStore := fun _ _ _ _ _ _ _ _ _ => trivial) callLet notTail lookup arguments_eq
        parameterTypes resultTyped consumed_eq ownedIds reorder run (fun _ _ _ _ _ => trivial)
        ((LocatedEntryRelation.countedReturnRecursive resultId returnReady le).append_entryPremises
          [fun _ _ _ => True]))
    extraEntry bound
    (SourceStateTyped.of_bindParams callee.parameterTypes typed
      (SourceStateTyped.enter callee.directContext state) bound)
    ⟨entryFact, entryKeeps⟩ execution

end WrapperCall

section WrapperCheck

attribute [local instance high] CertiLean.EmitC.Utf8.FVarId.bytesBEq

/-- The layouts check of the arguments `ids` of a call of a callee with parameters `params`: the
argument at each parameter `x` with `layoutsOf x = some layouts` has `layoutsTop` layouts
`layouts`, for layouts of every type with decidable equality (the constructor layouts of object
shapes, the field layouts of fields shapes). -/
def joinsLayoutsLinked {α : Type} [DecidableEq α] (params : List (Param .impure))
    (layoutsOf layoutsTop : FVarId → Option α) (ids : List FVarId) : Bool :=
  (params.zip ids).all fun pair =>
    match layoutsOf pair.1.fvarId with
    | none => true
    | some layouts => decide (layoutsTop pair.2 = some layouts)

/-- The check of the body of a joins member on the owned locals `owned` with no selected arm:
`checkScalarJoinsOn … true … arms`, which also takes scalar field reads before the join points
and the reset blocks (with the arms of a join point when `arms` holds), when `scalar` holds, and
otherwise `checkCoveredJoinsOn` with `resetCalls = true` and `whole = true`; both at the field
layouts `fieldLayoutsOf`, and at no field layouts they are `checkScalarJoinsWith` and
`checkCoveredJoins`. -/
def checkJoinsMember (scalar : Bool) (context : Direct.Context)
    (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat))
    (budget : Nat) (shaped : List FVarId) (layoutsOf : FVarId → Option (List ConstructorLayout))
    (fieldLayoutsOf : FVarId → Option (List (Nat × List ConstructorLayout)))
    (owned : List FVarId) (fuel : Nat) (code : Code .impure) (arms : Bool := false) : Bool :=
  bif scalar then
    checkScalarJoinsOn context call true budget shaped layoutsOf fieldLayoutsOf owned [] fuel code
      arms
  else checkCoveredJoinsOn context call true true budget shaped layoutsOf fieldLayoutsOf owned []
    fuel code

/-- The check of a wrapper body `let y := f ids; return y` on the owned locals `owned`: the call
check `call` accepts the `let` with the locals `ids`, every local of `ids` is owned, the owned
arguments of the call can be consumed from `owned` (`CertiLean.Runtime.consumeOwned`) and
`linked` accepts `ids`. The locals are compared by the UTF-8 bytes of their names. -/
def checkJoinsWrapper
    (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat))
    (owned : List FVarId) (linked : List FVarId → Bool) : Code .impure → Bool
  | .let declaration (.return resultId) =>
      match call declaration (.return resultId) with
      | some (flags, ids, _) =>
          ids.all (fun id => owned.elem id) &&
            match CertiLean.Runtime.consumeOwned
                (CertiLean.Runtime.ownedArguments flags ids) owned with
            | some _ => linked ids
            | none => false
      | none => false
  | _ => false

/-- `joinsLayoutsLinked` accepts every list of arguments when the parameters have no layouts, for
all parameters, layouts of the arguments and arguments. -/
theorem joinsLayoutsLinked_none {α : Type} [DecidableEq α] {params : List (Param .impure)}
    {layoutsTop : FVarId → Option α} {ids : List FVarId} :
    joinsLayoutsLinked params (fun _ => none) layoutsTop ids = true := by
  simp [joinsLayoutsLinked]

/-- **What `joinsLayoutsLinked` accepts, for all parameters and layouts.** -/
theorem joinsLayoutsLinked_sound {α : Type} [DecidableEq α] {params : List (Param .impure)}
    {layoutsOf layoutsTop : FVarId → Option α} {ids : List FVarId}
    (checked : joinsLayoutsLinked params layoutsOf layoutsTop ids = true) :
    ∀ parameter id, (parameter, id) ∈ params.zip ids →
      ∀ layouts, layoutsOf parameter.fvarId = some layouts → layoutsTop id = some layouts := by
  intro parameter id mem layouts found
  have accepted := List.all_eq_true.mp checked _ mem
  simp only [found] at accepted
  exact of_decide_eq_true accepted

/-- **What `checkJoinsWrapper` accepts, for every call check and body.** A body that passes
`checkJoinsWrapper call owned linked` is `let y := f ids; return y`, where `call` returns the
borrow flags `flags`, the locals `ids` and a cost for the `let`, every local of `ids` is in
`owned`, `owned` is a permutation of the owned arguments of the call and the locals `kept` left
(`CertiLean.Runtime.consumeOwned_perm`), and `linked` accepts `ids`. -/
theorem checkJoinsWrapper_sound
    {call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)}
    {owned : List FVarId} {linked : List FVarId → Bool} {code : Code .impure}
    (checked : checkJoinsWrapper call owned linked code = true) :
    ∃ (declaration : LetDecl .impure) (resultId : FVarId) (flags : List Bool)
      (ids : List FVarId) (cost : Nat) (kept : List FVarId),
      code = .let declaration (.return resultId) ∧
        call declaration (.return resultId) = some (flags, ids, cost) ∧
        (∀ id ∈ ids, id ∈ owned) ∧
        owned.Perm (CertiLean.Runtime.ownedArguments flags ids ++ kept) ∧
        linked ids = true := by
  unfold checkJoinsWrapper at checked
  split at checked
  · rename_i declaration resultId
    split at checked
    · rename_i flags ids cost found
      simp only [Bool.and_eq_true, List.all_eq_true] at checked
      obtain ⟨owned_ids, consumed⟩ := checked
      split at consumed
      · rename_i kept consume
        exact ⟨declaration, resultId, flags, ids, cost, kept, rfl, found,
          fun id mem => List.elem_iff.mp (owned_ids id mem),
          CertiLean.Runtime.consumeOwned_perm consume, consumed⟩
      · cases consumed
    · cases checked
  · cases checked

end WrapperCheck

/-- The claim of the covered route with reset blocks at the parameters of `declaration`
(`CoveredJoinsPresentEntryRefines`) gives the claim at all the arguments
(`CoveredJoinsEntryRefines`) when `function` has one C parameter per parameter of `declaration`
that is not void (`filtered`): arguments cast to the C parameters are then as many as the
parameters, so no parameter is void and `nonvoidEntries` keeps every argument
(`CoveredJoinsEntryRefinesAt.of_nonvoid`). -/
theorem CoveredJoinsEntryRefinesAt.allArguments {program : CheckedProgram}
    {runtime : Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)} {declaration : Decl .impure} {function : Clight.Function}
    {cost : Nat} {layoutsOf : FVarId → Option (List ConstructorLayout)}
    {fieldLayoutsOf : FVarId → Option (List (Nat × List ConstructorLayout))}
    (filtered :
      (declaration.params.toList.filter fun parameter => !parameter.type.isVoid).length =
        function.parameters.length)
    (claim :
      CoveredJoinsPresentEntryRefines program runtime projectionIds primitives P declaration
        function cost layoutsOf fieldLayoutsOf) :
    CoveredJoinsEntryRefines program runtime projectionIds primitives P declaration function cost
      layoutsOf fieldLayoutsOf := by
  intro inputs initialMemory headroom room typed fits fieldsFit argumentShapes argumentFields
    unshared casted
  have castedLength :
      (function.parameters.map Prod.snd).length = (inputs.targets initialMemory).length :=
    casted.length_eq
  have all :
      (declaration.params.toList.filter fun parameter => !parameter.type.isVoid).length =
        declaration.params.toList.length := by
    rw [filtered, typed.length_eq]
    simpa [ImageArguments.targets, ImageArguments.sources] using castedLength
  exact CoveredJoinsEntryRefinesAt.of_nonvoid
    (fun parameter member => by
      simpa using List.length_filter_eq_length_iff.1 all parameter member)
    claim inputs initialMemory room typed fits fieldsFit argumentShapes argumentFields unshared
    casted

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.Simulation.Concrete.Heap

namespace Closing.Input

/--
**The call of a body that passes the joins check, from a caller state, at the certify input
header.** For an input evaluated with the inline-closure header (`inline`), a covered module `P`
with distinct names, a joined callee in `P` with the base context of the input, a member of the
function section with a non-boxed entry, whose body passes
`checkCoveredJoinsOn` with `resetCalls = true` and `whole = true` at the field layouts
`fieldLayoutsOf` (`checkCoveredJoins` at no field layouts) at its owned parameters with no selected
arm within `budget` and whose name no modeled extern takes: every closed call of `P` of the name of
the callee on arguments of its parameter types (`typed`), from a state at `Entry` for the owned
arguments and a frame, in the heap scope, whose locals and object fields are constructor values
(`tagged`), on constructor arguments (`argumentsTagged`) that have the shapes `layoutsOf` gives
their parameters in the caller's heap (`argumentShapes`) and the fields shapes of the field layouts
`fieldLayoutsOf` gives them (`argumentFields`), is a `CountedClightCallReturn` of the generated
function of the callee from `headroom + budget` to `headroom`, for every headroom with
`1 + (headroom + budget) < 2 ^ 31`, for all programs. `CoveredModule.joinsCallReturn` with
`CoveredJoinsReady.of_checkOn` and the entry facts from `JoinsFact.callEntry` and
`FieldShapes.callEntry`, at the header facts of `coveredJoinsModuleRefines`, from all the arguments
(`CountedClightCallReturn.of_entries`).
-/
theorem joinsMemberCallReturn (input : Input) (inline : input.inlineClosure = true)
    {P : List (Decl .impure)}
    {signatures : Name → Option (CountedSignature input.programCertificate
      (input.headerProgram inline) (input.headerRuntime inline))}
    (module :
      CoveredModule Program.GeneratedMainInlineHeader.identifiers.projection
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) P signatures)
    (nodup : (P.map (·.name)).Nodup)
    (callee : JoinedCallee (input.headerProgram inline) (input.headerRuntime inline))
    (baseContext_eq : callee.baseContext = input.resolved.context input.runtime)
    (mem : callee.declaration ∈ P)
    (member :
      EmittedFunctionSectionMember input.resolved input.runtime callee.declaration
        callee.placement)
    (notBoxed :
      ¬((input.resolved.context input.runtime).closureMaxArgs < callee.declaration.params.size ∧
        member.info.boxedName = true))
    {call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)}
    (calls : CoveredCallsChecked callee.directContext callee.lowered.function signatures call)
    {fuel budget : Nat} {shaped : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)}
    {fieldLayoutsOf : FVarId → Option (List (Nat × List ConstructorLayout))}
    (checked :
      checkCoveredJoinsOn callee.directContext call true true budget shaped layoutsOf
        fieldLayoutsOf
        (CertiLean.Runtime.ownedArguments (callee.declaration.params.toList.map (·.borrow))
          (callee.declaration.params.toList.map (·.fvarId))) [] fuel callee.code = true)
    (notExtern : callee.declaration.name ∉ Source.primNames)
    {arguments frame : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (closed :
      Source.closedCall
        (rt := CertiLean.Runtime.model
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P))) P
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)).call
        Source.Model.enter Source.Model.leave callee.declaration.name arguments state finalState
        result)
    (typed : ParametersTyped callee.declaration.params.toList arguments)
    (entry :
      CertiLean.Source.Ownership.Invariant.Entry
        (CertiLean.Runtime.ownedArguments (callee.declaration.params.toList.map (·.borrow))
          arguments ++ frame) state state)
    (scope :
      CertiLean.Source.Ownership.Invariant.ChildrenPresent state ∧ state.CascadeHeap)
    (tagged : ConstructorsTagged state)
    (argumentsTagged : ∀ argument ∈ arguments, ObjectTagDiscriminant state argument)
    (argumentShapes :
      ∀ parameter argument, (parameter, argument) ∈ callee.declaration.params.toList.zip
          arguments →
        ∀ layouts, layoutsOf parameter.fvarId = some layouts →
          ObjectShape.Holds state.heap (.constructor layouts) argument)
    (argumentFields :
      ∀ parameter argument, (parameter, argument) ∈ callee.declaration.params.toList.zip
          arguments →
        ∀ positions, fieldLayoutsOf parameter.fvarId = some positions →
          ObjectShape.Holds state.heap (.fields positions) argument)
    (headroom : Nat) (bounded : 1 + (headroom + budget) < 2 ^ 31) :
    CountedClightCallReturn (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection callee.lowered.function
      (GeneratedValueType · callee.declaration.type) (headroom + budget) headroom arguments state
      finalState result := by
  obtain ⟨includes, decrementRefinement, ⟨incrementHeader⟩, ⟨decrementHeader⟩, lets, literals,
      constructors⟩ :=
    BodyProfile.facts_of_covered
      (BodyProfile.header_covered input.programCertificate [] (input.inlineHeader_build_eq inline)
        (GlobalInfo.ofDecls P))
  obtain ⟨ids, projection, certificate, objectLayout, namesNodup⟩ :=
    ExclusiveChain.of_inlineBuild (program := input.headerProgram inline)
      (input.inlineHeader_build_eq inline) rfl input.programCertificate.definitionNamesNodup
  have directContext_eq :
      callee.directContext = {
        input.resolved.context input.runtime with
        currentFunction := callee.declaration.name
        currentParameters := callee.declaration.params } := by
    rw [callee.context_eq, baseContext_eq]
  have tagHeader :
      Nonempty
        (SetTagHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context input.header) :=
    GeneratedMain.InlineRuntimeHeaderClight.externalBoundaryCertificate_of_build _ _ _
      (SetTagHeaderClight.spec _)
      (GeneratedMain.InlineRuntimeHeaderClight.mem_externalSpecs (by mem_by_index) (by decide))
      (input.inlineHeader_build_eq inline)
  obtain ⟨tagHeader⟩ := tagHeader
  obtain ⟨header⟩ := lets.2.2.2.2
  obtain ⟨objectSetHeader⟩ := constructors.2.1
  obtain ⟨setters⟩ := constructors.2.2.2.1
  have module' :
      CoveredModule ids.release.projection
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) P signatures :=
    projection ▸ module
  have constructors' :
      ConstructorRuntimeLayer.Includes (input.headerRuntime inline) (input.headerProgram inline)
          ids.release.projection ∧ _ :=
    ⟨projection ▸ constructors.1, constructors.2⟩
  rw [projection]
  refine CountedClightCallReturn.of_entries typed.length_eq callee.parameters_length fun _ => ?_
  exact module'.joinsCallReturn
    (extra := fun state => (∀ frame,
      CoveredFact frame
          (CertiLean.Runtime.ownedArguments (callee.declaration.params.toList.map (·.borrow))
            (callee.declaration.params.toList.map (·.fvarId))) state →
        JoinsFact callee.directContext
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) frame
          (CertiLean.Runtime.ownedArguments (callee.declaration.params.toList.map (·.borrow))
            (callee.declaration.params.toList.map (·.fvarId))) layoutsOf [] state) ∧
        FieldShapes fieldLayoutsOf state)
    callee baseContext_eq
    (ObjectTagLayer.header input.programCertificate [] (input.inlineHeader_build_eq inline)
      (DataRuntimeIncludes.dataRuntime _ _ _).isScalar)
    (fun _ inP named => Source.eq_of_mem_of_name_eq nodup inP mem named)
    (fun _ _ _ _ primitive => notExtern (Source.Model.Prim.mem_primNames primitive))
    projection.symm lets.2.1 lets.2.2.1 includes decrementRefinement
    certificate objectLayout namesNodup incrementHeader decrementHeader
    ⟨module.input_eq, directContext_eq, callee.functionNames⟩ header constructors'.1
    constructors.2.2.1 objectSetHeader tagHeader setters constructors.2.2.2.2
    (.ofCertifiedPresent
      (root := ⟨callee.declaration.params.toList.filter fun parameter =>
        !parameter.type.isVoid, callee.code⟩)
      input.valid.translationUnit.envelope.functionSection member notBoxed rfl)
    (resetCalls := true)
    (fun frame finalHeadroom =>
      CoveredJoinsReady.of_checkOn includes decrementRefinement incrementHeader decrementHeader
        ⟨projection.symm, lets.2⟩ ⟨⟨_, directContext_eq⟩, literals⟩ constructors' calls
        finalHeadroom (whole := true)
        (fun _ held => ⟨(held.2.1 frame held.1).scalarJoinsFact, held.2.2⟩)
        callee.returnTypesReady checked)
    (fun _ _ _ _ _ _ run =>
      Source.Model.prims_closeCallsAt_callImages (GlobalInfo.ofDecls P) P 3 run)
    (fun _ => CertiLean.Runtime.CallContract.around module'.coveredCallRuns.contract
      (Source.Model.prims_closeCallsAt_frameOut (GlobalInfo.ofDecls P) P))
    closed typed entry scope
    (fun _ binding =>
      ⟨fun _ covered =>
        JoinsFact.callEntry callee.parametersNodup callee.parameterTypes typed tagged
          argumentsTagged argumentShapes binding covered,
        FieldShapes.callEntry callee.parametersNodup argumentFields binding⟩)
    headroom bounded

/--
**The call of a body that passes the scalar joins check, from a caller state, at the certify input
header.** As `joinsMemberCallReturn`, for a joined callee whose body passes
`checkScalarJoinsOn … resetCalls … fieldLayoutsOf` (scalar field reads before its join points and
its reset blocks, at the field layouts `fieldLayoutsOf`) at its owned parameters with no selected
arm within `budget`: every closed call of `P` of the name of the callee at the premises of
`joinsMemberCallReturn` (with the fields shapes `argumentFields` of the arguments at the field
layouts of their parameters) is a `CountedClightCallReturnAt`
of the generated function of the callee from `headroom + budget` to `headroom`, from every caller
world whose memory has `ScalarHeapReady` at the caller state, for all programs.
`CoveredModule.scalarJoinsCallReturnWith` with `checkScalarJoinsOn_sound`, the header facts of
`inlineHeaderFacts` and the entry facts from `JoinsFact.callEntry` and `FieldShapes.callEntry`, at
every parameter list: the call at the non-void entries of `arguments` is one at all of them
(`CountedClightCallReturnAt.allArguments`).
-/
theorem scalarJoinsMemberCallReturn (input : Input) (inline : input.inlineClosure = true)
    {P : List (Decl .impure)}
    {signatures : Name → Option (CountedSignature input.programCertificate
      (input.headerProgram inline) (input.headerRuntime inline))}
    (module :
      CoveredModule Program.GeneratedMainInlineHeader.identifiers.projection
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) P signatures)
    (nodup : (P.map (·.name)).Nodup)
    (callee : JoinedCallee (input.headerProgram inline) (input.headerRuntime inline))
    (baseContext_eq : callee.baseContext = input.resolved.context input.runtime)
    (mem : callee.declaration ∈ P)
    (member :
      EmittedFunctionSectionMember input.resolved input.runtime callee.declaration
        callee.placement)
    (notBoxed :
      ¬((input.resolved.context input.runtime).closureMaxArgs < callee.declaration.params.size ∧
        member.info.boxedName = true))
    {call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)}
    (calls : CoveredCallsChecked callee.directContext callee.lowered.function signatures call)
    {resetCalls arms : Bool} {fuel budget : Nat} {shaped : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)}
    {fieldLayoutsOf : FVarId → Option (List (Nat × List ConstructorLayout))}
    (checked :
      checkScalarJoinsOn callee.directContext call resetCalls budget shaped layoutsOf
        fieldLayoutsOf
        (CertiLean.Runtime.ownedArguments (callee.declaration.params.toList.map (·.borrow))
          (callee.declaration.params.toList.map (·.fvarId))) [] fuel callee.code arms = true)
    (notExtern : callee.declaration.name ∉ Source.primNames)
    {arguments frame : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (closed :
      Source.closedCall
        (rt := CertiLean.Runtime.model
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P))) P
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)).call
        Source.Model.enter Source.Model.leave callee.declaration.name arguments state finalState
        result)
    (typed : ParametersTyped callee.declaration.params.toList arguments)
    (entry :
      CertiLean.Source.Ownership.Invariant.Entry
        (CertiLean.Runtime.ownedArguments (callee.declaration.params.toList.map (·.borrow))
          arguments ++ frame) state state)
    (scope :
      CertiLean.Source.Ownership.Invariant.ChildrenPresent state ∧ state.CascadeHeap)
    (tagged : ConstructorsTagged state)
    (argumentsTagged : ∀ argument ∈ arguments, ObjectTagDiscriminant state argument)
    (argumentShapes :
      ∀ parameter argument, (parameter, argument) ∈ callee.declaration.params.toList.zip
          arguments →
        ∀ layouts, layoutsOf parameter.fvarId = some layouts →
          ObjectShape.Holds state.heap (.constructor layouts) argument)
    (argumentFields :
      ∀ parameter argument, (parameter, argument) ∈ callee.declaration.params.toList.zip
          arguments →
        ∀ positions, fieldLayoutsOf parameter.fvarId = some positions →
          ObjectShape.Holds state.heap (.fields positions) argument)
    (headroom : Nat) (bounded : 1 + (headroom + budget) < 2 ^ 31) :
    CountedClightCallReturnAt (fun _ allocation memory => ScalarHeapReady allocation state memory)
      (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection callee.lowered.function
      (GeneratedValueType · callee.declaration.type) (headroom + budget) headroom arguments state
      finalState result := by
  obtain ⟨ids, projection, includes, decrementRefinement, ⟨incrementHeader⟩, ⟨decrementHeader⟩,
      lets, literals, constructors, certificate, objectLayout, namesNodup, ⟨tagHeader⟩⟩ :=
    inlineHeaderFacts input inline P
  have directContext_eq :
      callee.directContext = {
        input.resolved.context input.runtime with
        currentFunction := callee.declaration.name
        currentParameters := callee.declaration.params } := by
    rw [callee.context_eq, baseContext_eq]
  obtain ⟨header⟩ := lets.2.2.2.2
  obtain ⟨objectSetHeader⟩ := constructors.2.1
  obtain ⟨setters⟩ := constructors.2.2.2.1
  have module' :
      CoveredModule ids.release.projection
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) P signatures :=
    projection ▸ module
  have deleteHeader :
      Nonempty
        (DeleteHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context input.header) :=
    GeneratedMain.InlineRuntimeHeaderClight.externalBoundaryCertificate_of_build _ _ _
      (DeleteHeaderClight.spec _)
      (GeneratedMain.InlineRuntimeHeaderClight.mem_externalSpecs (by mem_by_index) (by decide))
      (input.inlineHeader_build_eq inline)
  rw [projection]
  refine CountedClightCallReturnAt.allArguments typed.length_eq callee.parameters_length ?_
  exact module'.scalarJoinsCallReturnWith
    (extra := fun state => (∀ frame,
      CoveredFact frame
          (CertiLean.Runtime.ownedArguments (callee.declaration.params.toList.map (·.borrow))
            (callee.declaration.params.toList.map (·.fvarId))) state →
        JoinsFact callee.directContext
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) frame
          (CertiLean.Runtime.ownedArguments (callee.declaration.params.toList.map (·.borrow))
            (callee.declaration.params.toList.map (·.fvarId))) layoutsOf [] state) ∧
        FieldShapes fieldLayoutsOf state)
    callee baseContext_eq
    (ObjectTagLayer.header input.programCertificate [] (input.inlineHeader_build_eq inline)
      (DataRuntimeIncludes.dataRuntime _ _ _).isScalar)
    (fun _ inP named => Source.eq_of_mem_of_name_eq nodup inP mem named)
    (fun _ _ _ _ primitive => notExtern (Source.Model.Prim.mem_primNames primitive))
    ⟨⟨includes, incrementHeader, decrementHeader, certificate, objectLayout, namesNodup,
        tagHeader, GetterMembers.ofProgram input.programCertificate []
          (input.inlineHeader_build_eq inline)⟩,
      lets.1, lets.2.1, lets.2.2.1, header, constructors.1, constructors.2.2.1, objectSetHeader,
      setters⟩
    decrementRefinement ⟨module.input_eq, directContext_eq, callee.functionNames⟩
    constructors.2.2.2.2
    (.ofCertifiedPresent
      (root := ⟨callee.declaration.params.toList.filter fun parameter =>
        !parameter.type.isVoid, callee.code⟩)
      input.valid.translationUnit.envelope.functionSection member notBoxed rfl)
    (fun frame finalHeadroom =>
      checkScalarJoinsOn_sound includes decrementRefinement incrementHeader decrementHeader
        lets ⟨⟨_, directContext_eq⟩, literals⟩ constructors calls finalHeadroom
        (fun _ => deleteHeader)
        (fun _ held => ⟨(held.2.1 frame held.1).scalarJoinsFact, held.2.2⟩)
        callee.returnTypesReady checked)
    ⟨fun _ _ _ _ _ _ run =>
      Source.Model.prims_closeCallsAt_callImages (GlobalInfo.ofDecls P) P 3 run,
      fun _ => CertiLean.Runtime.CallContract.around module'.coveredCallRuns.contract
        (Source.Model.prims_closeCallsAt_frameOut (GlobalInfo.ofDecls P) P)⟩
    closed typed entry scope
    (fun _ binding =>
      ⟨fun _ covered =>
        JoinsFact.callEntry callee.parametersNodup callee.parameterTypes typed tagged
          argumentsTagged argumentShapes binding covered,
        FieldShapes.callEntry callee.parametersNodup argumentFields binding⟩)
    headroom bounded

/-- **The runs of the calls of a joins member from a wrapper, for all programs.** At the premises
of `joinsMemberCallReturn` for the callee `callee` of the module `P` and a headroom with
`1 + (headroom + budget) < 2 ^ 31`: every closed call of `P` of the name of `callee`, made by a
call `let` on the locals `ids` (`arguments_eq`) from a state with the covered fact and
`JoinsFact` at the shapes `layoutsTop` of the caller's locals, where the local `y` at each
parameter `x` with `layoutsOf x = some layouts` has `layoutsTop y = some layouts` (`linked`), with
`FieldShapes` at the field layouts `fieldLayoutsTop` of the caller's locals, where the local `y` at
each parameter `x` with `fieldLayoutsOf x = some positions` has `fieldLayoutsTop y = some
positions` (`fieldsLinked`), keeps the caller's reads and is a counted run of the generated
function of `callee` from `headroom + budget` to `headroom`, from the caller worlds and memories
where, when the member check is the scalar one (`scalar`), `ScalarHeapReady` holds. The arguments
are constructor values by `ConstructorsTagged.locals` and have their shapes by `JoinsFact.shapes`
and their fields shapes by `FieldShapes` (`linkedHolds`, for both); the run is
`joinsMemberCallReturn`, or `scalarJoinsMemberCallReturn` through
`CountedClightCallReturnAt.callRunAboveTo` when `scalar` holds. -/
theorem joinsMemberRun (input : Input) (inline : input.inlineClosure = true)
    {P : List (Decl .impure)}
    {signatures : Name → Option (CountedSignature input.programCertificate
      (input.headerProgram inline) (input.headerRuntime inline))}
    (module :
      CoveredModule Program.GeneratedMainInlineHeader.identifiers.projection
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) P signatures)
    (nodup : (P.map (·.name)).Nodup)
    (callee : JoinedCallee (input.headerProgram inline) (input.headerRuntime inline))
    (baseContext_eq : callee.baseContext = input.resolved.context input.runtime)
    (mem : callee.declaration ∈ P)
    (member :
      EmittedFunctionSectionMember input.resolved input.runtime callee.declaration
        callee.placement)
    (notBoxed :
      ¬((input.resolved.context input.runtime).closureMaxArgs < callee.declaration.params.size ∧
        member.info.boxedName = true))
    {call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)}
    (calls : CoveredCallsChecked callee.directContext callee.lowered.function signatures call)
    {scalar arms : Bool} {fuel budget : Nat} {shaped : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)}
    {fieldLayoutsOf : FVarId → Option (List (Nat × List ConstructorLayout))}
    (checked :
      checkJoinsMember scalar callee.directContext call budget shaped layoutsOf fieldLayoutsOf
        (CertiLean.Runtime.ownedArguments (callee.declaration.params.toList.map (·.borrow))
          (callee.declaration.params.toList.map (·.fvarId))) fuel callee.code arms = true)
    (notExtern : callee.declaration.name ∉ Source.primNames)
    {context : Direct.Context} {frame : List CertiLean.Runtime.Value} {owned : List FVarId}
    {layoutsTop : FVarId → Option (List ConstructorLayout)} {arguments : List (Arg .impure)}
    {ids : List FVarId} (arguments_eq : arguments = ids.map fun id => (.fvar id : Arg .impure))
    (linked :
      ∀ parameter id, (parameter, id) ∈ callee.declaration.params.toList.zip ids →
        ∀ layouts, layoutsOf parameter.fvarId = some layouts → layoutsTop id = some layouts)
    {fieldLayoutsTop : FVarId → Option (List (Nat × List ConstructorLayout))}
    (fieldsLinked :
      ∀ parameter id, (parameter, id) ∈ callee.declaration.params.toList.zip ids →
        ∀ positions, fieldLayoutsOf parameter.fvarId = some positions →
          fieldLayoutsTop id = some positions)
    {headroom : Nat} (bounded : 1 + (headroom + budget) < 2 ^ 31) {name : Name}
    (named : name = callee.declaration.name) :
    ∀ {state finalState : CertiLean.Runtime.State} {values : List CertiLean.Runtime.Value}
      {result : CertiLean.Runtime.Value} {callerFrame : List CertiLean.Runtime.Value},
      CoveredFact frame owned state →
      JoinsFact context (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) frame owned
        layoutsTop [] state →
      FieldShapes fieldLayoutsTop state →
      EvalArgs
          (CertiLean.Runtime.model
            { Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P) with
              call := Source.closedCall
                (rt := CertiLean.Runtime.model
                  (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P))) P
                (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)).call
                Source.Model.enter Source.Model.leave })
          state arguments values →
      ParametersTyped callee.declaration.params.toList values →
      CertiLean.Source.Ownership.Invariant.Entry
          (CertiLean.Runtime.ownedArguments (callee.declaration.params.toList.map (·.borrow))
            values ++ callerFrame)
          state state →
      (∀ address, CertiLean.Runtime.Value.heap address ∈ values →
        (state.heap address).isSome) →
      Source.closedCall
          (rt := CertiLean.Runtime.model
            (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P))) P
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)).call
          Source.Model.enter Source.Model.leave name values state finalState result →
      (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
        CountedClightCallRunAboveTo (fun _ _ _ => True)
          (fun allocation sourceState memory =>
            scalar = true → ScalarHeapReady allocation sourceState memory)
          (fun _ _ _ => True) (input.headerProgram inline) (input.headerRuntime inline)
          Program.GeneratedMainInlineHeader.identifiers.projection callee.lowered.function
          (GeneratedValueType · callee.declaration.type) (headroom + budget) headroom values
          state finalState result := by
  intro state finalState values result callerFrame holds joins fields evaluation typed entry _
    closed
  subst named
  have argumentsTagged : ∀ value ∈ values, ObjectTagDiscriminant state value := by
    intro value inValues
    rw [arguments_eq] at evaluation
    obtain ⟨_, _, read⟩ := read_of_mem_evalArgs evaluation value inValues
    exact joins.tagged.locals read
  -- A fact `holds` of the values of the caller's locals at the data `ofLocal` they have holds of
  -- the arguments at the data `ofParameter` of their parameters, when each argument local has the
  -- data of its parameter.
  have linkedHolds : ∀ {α : Type} {holds : α → CertiLean.Runtime.Value → Prop}
      {ofParameter ofLocal : FVarId → Option α},
      (∀ parameter id, (parameter, id) ∈ callee.declaration.params.toList.zip ids →
        ∀ data, ofParameter parameter.fvarId = some data → ofLocal id = some data) →
      (∀ ⦃x : FVarId⦄ ⦃data : α⦄, ofLocal x = some data →
        ∀ ⦃value : CertiLean.Runtime.Value⦄, state.read x = some value → holds data value) →
      ∀ parameter value, (parameter, value) ∈ callee.declaration.params.toList.zip values →
        ∀ data, ofParameter parameter.fvarId = some data → holds data value := by
    intro _ _ _ _ linkedData held parameter value zipped data found
    obtain ⟨argument, argumentZipped, argumentEvaluation⟩ :=
      evaluation.exists_arg_of_mem_zip zipped
    rw [arguments_eq, List.zip_map_right, List.mem_map] at argumentZipped
    obtain ⟨⟨_, id⟩, idZipped, pair_eq⟩ := argumentZipped
    simp only [Prod.map, Prod.mk.injEq] at pair_eq
    obtain ⟨rfl, rfl⟩ := pair_eq
    exact held (linkedData _ _ idZipped data found) (EvalArg.fvar_read argumentEvaluation)
  have argumentShapes :
      ∀ parameter value, (parameter, value) ∈ callee.declaration.params.toList.zip values →
        ∀ layouts, layoutsOf parameter.fvarId = some layouts →
          ObjectShape.Holds state.heap (.constructor layouts) value :=
    linkedHolds (holds := fun layouts => ObjectShape.Holds state.heap (.constructor layouts))
      linked joins.shapes
  have argumentFields :
      ∀ parameter value, (parameter, value) ∈ callee.declaration.params.toList.zip values →
        ∀ positions, fieldLayoutsOf parameter.fvarId = some positions →
          ObjectShape.Holds state.heap (.fields positions) value :=
    linkedHolds (holds := fun positions => ObjectShape.Holds state.heap (.fields positions))
      fieldsLinked fields
  refine ⟨?_, ?_⟩
  · rcases Source.closedCall_cases closed with primitive | ⟨_, _, _, _, _, _, _, _, _, rfl⟩
    · exact absurd (Source.Model.Prim.mem_primNames primitive) notExtern
    · intro _
      rfl
  cases scalar with
  | false =>
    intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
      temporary aboveAt relation counts _
    exact CountedClightCallRunAt.above (above := fun _ _ _ => True)
      (CountedClightCallRunAt.true_iff.2
        (CountedClightCallReturn.callRun
          (joinsMemberCallReturn input inline module nodup callee baseContext_eq mem member
            notBoxed calls checked notExtern closed typed entry holds.2 joins.tagged
            argumentsTagged argumentShapes argumentFields headroom bounded)))
      reserved allocation memory argumentValues caller callerLocals callerTemps continuation
      temporary aboveAt relation counts trivial
  | true =>
    exact CountedClightCallReturnAt.callRunAboveTo (fun _ _ _ _ _ ready => ready rfl)
      (scalarJoinsMemberCallReturn input inline module nodup callee baseContext_eq mem member
        notBoxed calls (resetCalls := true) checked notExtern closed typed entry holds.2
        joins.tagged argumentsTagged argumentShapes argumentFields headroom bounded)

/-- **The call of a wrapper `let y := f ids; return y` of a joins member, from a caller state, for
all programs.** At the premises of `joinsMemberCallReturn` for the member `callee` of `P`, a
generated callee `top` in `P` with distinct parameter names, whose name no modeled extern takes,
whose body is a non-tail call `let` of the name of `callee` (`named`) on owned parameters `ids`
over a call table that gives the generated function of `callee` (`lookup`), with the return of
its local `y`, and where the local at each parameter `x` of `callee` with
`layoutsOf x = some layouts` has `layoutsTop` the same layouts (`linked`) and the local at each
parameter `x` with `fieldLayoutsOf x = some positions` has `fieldLayoutsTop` the same field
layouts (`fieldsLinked`): every closed call of `P` of the name of `top` on typed arguments from a
state at `Entry`, in the heap scope, whose bound entry state with the covered fact has `JoinsFact`
at `layoutsTop` (`entryJoins`: from a tagged caller by `JoinsFact.callEntry`, at the top level by
`JoinsFact.of_imageArguments`), whose bound entry state has `FieldShapes` at `fieldLayoutsTop`
(`entryFields`) and, when `scalar` holds, `ScalarHeapReady` at every world and memory of the entry
that extend a caller world of `premise` with the allocation state relation (`entryScalar`), is a
`CountedClightCallReturnAt premise` of the generated function of `top` from `headroom + budget` to
`headroom`, from the entries of the arguments at the parameters of `top` that are not void
(`nonvoidEntries`), the arguments of its C function. `lower_callReturnOfRun` at the facts
`JoinsFact` of `layoutsTop` and `FieldShapes` of `fieldLayoutsTop` and the entry premise
`ScalarHeapReady` when `scalar` holds, which the setup of the arguments keeps
(`ScalarHeapReady.keepsPreserveTarget`), with the runs of `joinsMemberRun`. -/
theorem joinsWrapperCallReturn (input : Input) (inline : input.inlineClosure = true)
    {P : List (Decl .impure)}
    {signatures : Name → Option (CountedSignature input.programCertificate
      (input.headerProgram inline) (input.headerRuntime inline))}
    (module :
      CoveredModule Program.GeneratedMainInlineHeader.identifiers.projection
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) P signatures)
    (nodup : (P.map (·.name)).Nodup)
    (callee : JoinedCallee (input.headerProgram inline) (input.headerRuntime inline))
    (baseContext_eq : callee.baseContext = input.resolved.context input.runtime)
    (mem : callee.declaration ∈ P)
    (member :
      EmittedFunctionSectionMember input.resolved input.runtime callee.declaration
        callee.placement)
    (notBoxed :
      ¬((input.resolved.context input.runtime).closureMaxArgs < callee.declaration.params.size ∧
        member.info.boxedName = true))
    {call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)}
    (calls : CoveredCallsChecked callee.directContext callee.lowered.function signatures call)
    {scalar arms : Bool} {fuel budget : Nat} {shaped : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)}
    {fieldLayoutsOf : FVarId → Option (List (Nat × List ConstructorLayout))}
    (checked :
      checkJoinsMember scalar callee.directContext call budget shaped layoutsOf fieldLayoutsOf
        (CertiLean.Runtime.ownedArguments (callee.declaration.params.toList.map (·.borrow))
          (callee.declaration.params.toList.map (·.fvarId))) fuel callee.code arms = true)
    (notExtern : callee.declaration.name ∉ Source.primNames)
    (top : GeneratedCallee (input.headerProgram inline) (input.headerRuntime inline))
    (topMem : top.declaration ∈ P) (topExtern : top.declaration.name ∉ Source.primNames)
    (distinct : (top.declaration.params.toList.map (·.fvarId.name)).Nodup)
    {functions : Name → Option Clight.Function} {declaration : LetDecl .impure}
    {resultId : FVarId} {ids consumed kept : List FVarId}
    (code_eq : top.code = .let declaration (.return resultId))
    (callLet :
      CallLet (input.headerProgram inline) top.directContext top.lowered.function functions
        declaration)
    (notTail : Direct.isTailCall top.directContext (.let declaration (.return resultId)) = false)
    (lookup : functions callLet.name = some callee.lowered.function)
    (named : callLet.name = callee.declaration.name)
    (arguments_eq : callLet.arguments.toList = ids.map fun id => (.fvar id : Arg .impure))
    (parameterTypes :
      CallParameterTypes top.directContext callLet.arguments.toList
        callee.declaration.params.toList)
    (resultTyped :
      ∀ result, GeneratedValueType result callee.declaration.type →
        GeneratedValueType result declaration.type)
    (consumed_eq :
      CertiLean.Runtime.ownedArguments (callee.declaration.params.toList.map (·.borrow)) ids =
        consumed)
    (ownedIds :
      ∀ id ∈ ids, id ∈ CertiLean.Runtime.ownedArguments
        (top.declaration.params.toList.map (·.borrow))
        (top.declaration.params.toList.map (·.fvarId)))
    (reorder :
      (CertiLean.Runtime.ownedArguments (top.declaration.params.toList.map (·.borrow))
        (top.declaration.params.toList.map (·.fvarId))).Perm (consumed ++ kept))
    (returnReady :
      ReturnTypeReadiness.ReturnReady top.directContext top.declaration.type resultId)
    {layoutsTop : FVarId → Option (List ConstructorLayout)}
    (linked :
      ∀ parameter id, (parameter, id) ∈ callee.declaration.params.toList.zip ids →
        ∀ layouts, layoutsOf parameter.fvarId = some layouts → layoutsTop id = some layouts)
    {fieldLayoutsTop : FVarId → Option (List (Nat × List ConstructorLayout))}
    (fieldsLinked :
      ∀ parameter id, (parameter, id) ∈ callee.declaration.params.toList.zip ids →
        ∀ positions, fieldLayoutsOf parameter.fvarId = some positions →
          fieldLayoutsTop id = some positions)
    {arguments frame : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (closed :
      Source.closedCall
        (rt := CertiLean.Runtime.model
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P))) P
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)).call
        Source.Model.enter Source.Model.leave top.declaration.name arguments state finalState
        result)
    (typed : ParametersTyped top.declaration.params.toList arguments)
    (entry :
      CertiLean.Source.Ownership.Invariant.Entry
        (CertiLean.Runtime.ownedArguments (top.declaration.params.toList.map (·.borrow))
          arguments ++ frame) state state)
    (scope :
      CertiLean.Source.Ownership.Invariant.ChildrenPresent state ∧ state.CascadeHeap)
    (entryJoins :
      ∀ entryState,
        bindParams
            (CertiLean.Runtime.model
              (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)))
            top.declaration.params.toList arguments (Source.Model.enter state) =
          some entryState →
        CoveredFact frame
            (CertiLean.Runtime.ownedArguments (top.declaration.params.toList.map (·.borrow))
              (top.declaration.params.toList.map (·.fvarId))) entryState →
          JoinsFact top.directContext
            (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) frame
            (CertiLean.Runtime.ownedArguments (top.declaration.params.toList.map (·.borrow))
              (top.declaration.params.toList.map (·.fvarId))) layoutsTop [] entryState)
    (entryFields :
      ∀ entryState,
        bindParams
            (CertiLean.Runtime.model
              (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)))
            top.declaration.params.toList arguments (Source.Model.enter state) =
          some entryState →
        FieldShapes fieldLayoutsTop entryState)
    {premise : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    (entryScalar :
      scalar = true → ∀ entryState,
        bindParams
            (CertiLean.Runtime.model
              (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)))
            top.declaration.params.toList arguments (Source.Model.enter state) =
          some entryState →
        ∀ (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State),
          premise reserved allocation memory →
          AllocationStateRelation Program.GeneratedMainInlineHeader.identifiers.projection
            reserved allocation state memory →
          ∀ entryAllocation entryMemory, allocation.Extends entryAllocation →
            memory.PreservesExistingBlocks entryMemory →
            ScalarHeapReady entryAllocation entryState entryMemory)
    (headroom : Nat) (bounded : 1 + (headroom + budget) < 2 ^ 31) :
    CountedClightCallReturnAt premise (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection top.lowered.function
      (GeneratedValueType · top.declaration.type) (headroom + budget) headroom
      (nonvoidEntries top.declaration.params.toList arguments) state finalState result := by
  rcases Source.closedCall_cases closed with primitive | ⟨d, inP, name_eq, body, value, entryState,
    bodyState, binding, execution, rfl⟩
  · exact absurd (Source.Model.Prim.mem_primNames primitive) topExtern
  obtain rfl := Source.eq_of_mem_of_name_eq nodup inP topMem name_eq
  have body_code : DeclValue.code body = .code top.code := value.symm.trans top.value
  injection body_code with body_eq
  subst body_eq
  have bindingWithCall :
      bindParams
          (CertiLean.Runtime.model
            { Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P) with
              call :=
                Source.closedCall
                  (rt := CertiLean.Runtime.model
                    (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P))) P
                  (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)).call
                  Source.Model.enter Source.Model.leave })
          top.declaration.params.toList arguments (Source.Model.enter state) =
        some entryState :=
    (Source.bindParams_withCall
      (rt := CertiLean.Runtime.model
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)))
      (Source.closedCall
        (rt := CertiLean.Runtime.model
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P))) P
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)).call
        Source.Model.enter Source.Model.leave) _ _ _).trans binding
  have covered := CoveredFact.bindParams distinct bindingWithCall entry scope
  exact lower_callReturnOfRun top
    (keeps := fun state =>
      JoinsFact top.directContext
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) frame
          (CertiLean.Runtime.ownedArguments (top.declaration.params.toList.map (·.borrow))
            (top.declaration.params.toList.map (·.fvarId))) layoutsTop [] state ∧
        FieldShapes fieldLayoutsTop state)
    (extra := fun allocation sourceState memory =>
      scalar = true → ScalarHeapReady allocation sourceState memory)
    code_eq callLet notTail lookup arguments_eq parameterTypes resultTyped consumed_eq ownedIds
    reorder returnReady (Nat.le_refl _)
    (fun relation extension preservation ready scalar_eq =>
      ScalarHeapReady.keepsPreserveTarget relation extension preservation (ready scalar_eq))
    (fun holds keeps evaluation typed' entry' allocated called =>
      joinsMemberRun input inline module nodup callee baseContext_eq mem member notBoxed
        calls checked notExtern arguments_eq linked fieldsLinked bounded named holds keeps.1
        keeps.2 evaluation typed' entry' allocated called)
    typed bindingWithCall covered
    ⟨entryJoins entryState binding covered, entryFields entryState binding⟩
    (fun reserved allocation memory holds relation entryAllocation entryMemory extension
        preservation scalar_eq =>
      entryScalar scalar_eq entryState binding reserved allocation memory holds relation
        entryAllocation entryMemory extension preservation)
    execution

/-- **The covered claim of a wrapper of a joins member, for all programs (claim level 1).** At the
premises of `joinsWrapperCallReturn`, the wrapper `top` has the claim
`CoveredJoinsPresentEntryRefines` in `P` at the cost `budget`, the shapes `layoutsTop` and the field
layouts `fieldLayoutsTop` of its parameters, from the C arguments at its parameters that are not
void, for every parameter list (`CoveredJoinsEntryRefinesAt.allArguments` gives the claim at all of
them): on arguments placed by a heap image, `HeapBoundary.of_imageArguments` gives the caller
world and `CountedClightCallReturnAt.returning` runs `joinsWrapperCallReturn` there, at the premise
`ScalarHeapReady` of the caller world when `scalar` holds. The entry facts are
`JoinsFact.of_imageArguments` and `FieldShapes.of_imageArguments`; the scalar heap fact reaches the
entry of the wrapper by `ScalarHeapReady.of_bindParams`, and holds at the caller world by the last
conjunct of `HeapBoundary.of_imageArguments`. -/
theorem joinsWrapperRefines (input : Input) (inline : input.inlineClosure = true)
    {P : List (Decl .impure)}
    {signatures : Name → Option (CountedSignature input.programCertificate
      (input.headerProgram inline) (input.headerRuntime inline))}
    (module :
      CoveredModule Program.GeneratedMainInlineHeader.identifiers.projection
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) P signatures)
    (nodup : (P.map (·.name)).Nodup)
    (callee : JoinedCallee (input.headerProgram inline) (input.headerRuntime inline))
    (baseContext_eq : callee.baseContext = input.resolved.context input.runtime)
    (mem : callee.declaration ∈ P)
    (member :
      EmittedFunctionSectionMember input.resolved input.runtime callee.declaration
        callee.placement)
    (notBoxed :
      ¬((input.resolved.context input.runtime).closureMaxArgs < callee.declaration.params.size ∧
        member.info.boxedName = true))
    {call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)}
    (calls : CoveredCallsChecked callee.directContext callee.lowered.function signatures call)
    {scalar arms : Bool} {fuel budget : Nat} {shaped : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)}
    {fieldLayoutsOf : FVarId → Option (List (Nat × List ConstructorLayout))}
    (checked :
      checkJoinsMember scalar callee.directContext call budget shaped layoutsOf fieldLayoutsOf
        (CertiLean.Runtime.ownedArguments (callee.declaration.params.toList.map (·.borrow))
          (callee.declaration.params.toList.map (·.fvarId))) fuel callee.code arms = true)
    (notExtern : callee.declaration.name ∉ Source.primNames)
    (top : GeneratedCallee (input.headerProgram inline) (input.headerRuntime inline))
    (topMem : top.declaration ∈ P) (topExtern : top.declaration.name ∉ Source.primNames)
    (distinct : (top.declaration.params.toList.map (·.fvarId.name)).Nodup)
    {functions : Name → Option Clight.Function} {declaration : LetDecl .impure}
    {resultId : FVarId} {ids consumed kept : List FVarId}
    (code_eq : top.code = .let declaration (.return resultId))
    (callLet :
      CallLet (input.headerProgram inline) top.directContext top.lowered.function functions
        declaration)
    (notTail : Direct.isTailCall top.directContext (.let declaration (.return resultId)) = false)
    (lookup : functions callLet.name = some callee.lowered.function)
    (named : callLet.name = callee.declaration.name)
    (arguments_eq : callLet.arguments.toList = ids.map fun id => (.fvar id : Arg .impure))
    (parameterTypes :
      CallParameterTypes top.directContext callLet.arguments.toList
        callee.declaration.params.toList)
    (resultTyped :
      ∀ result, GeneratedValueType result callee.declaration.type →
        GeneratedValueType result declaration.type)
    (consumed_eq :
      CertiLean.Runtime.ownedArguments (callee.declaration.params.toList.map (·.borrow)) ids =
        consumed)
    (ownedIds :
      ∀ id ∈ ids, id ∈ CertiLean.Runtime.ownedArguments
        (top.declaration.params.toList.map (·.borrow))
        (top.declaration.params.toList.map (·.fvarId)))
    (reorder :
      (CertiLean.Runtime.ownedArguments (top.declaration.params.toList.map (·.borrow))
        (top.declaration.params.toList.map (·.fvarId))).Perm (consumed ++ kept))
    (returnReady :
      ReturnTypeReadiness.ReturnReady top.directContext top.declaration.type resultId)
    {layoutsTop : FVarId → Option (List ConstructorLayout)}
    (linked :
      ∀ parameter id, (parameter, id) ∈ callee.declaration.params.toList.zip ids →
        ∀ layouts, layoutsOf parameter.fvarId = some layouts → layoutsTop id = some layouts)
    {fieldLayoutsTop : FVarId → Option (List (Nat × List ConstructorLayout))}
    (fieldsLinked :
      ∀ parameter id, (parameter, id) ∈ callee.declaration.params.toList.zip ids →
        ∀ positions, fieldLayoutsOf parameter.fvarId = some positions →
          fieldLayoutsTop id = some positions) :
    CoveredJoinsPresentEntryRefines (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection
      (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) P top.declaration
      top.lowered.function budget layoutsTop fieldLayoutsTop := by
  intro inputs initialMemory headroom room typed fits fieldsFit shapedInputs fieldInputs unshared
    casted
  obtain ⟨allocation, boundary, related, scalarHeap⟩ :=
    HeapBoundary.of_imageArguments Program.GeneratedMainInlineHeader.identifiers.projection inputs
      initialMemory room
  refine ⟨allocation, boundary, fun closed _ isCall => ?_⟩
  exact (joinsWrapperCallReturn
      (premise := fun _ allocation memory =>
        scalar = true → ScalarHeapReady allocation inputs.image.source memory)
      input inline module nodup callee baseContext_eq mem member notBoxed
      calls checked notExtern top topMem topExtern distinct code_eq callLet notTail
      lookup named arguments_eq parameterTypes resultTyped consumed_eq ownedIds reorder
      returnReady linked fieldsLinked (frame := []) closed typed
      (by rw [List.append_nil]; exact inputs.entry unshared)
      ⟨HeapImage.source_childrenPresent inputs.wellFormed, HeapImage.source_cascadeHeap _⟩
      (fun _ binding covered =>
        JoinsFact.of_imageArguments inputs distinct top.parameterTypes typed fits fieldsFit
          shapedInputs binding covered)
      (fun _ binding => FieldShapes.of_imageArguments inputs distinct fieldInputs binding)
      (fun scalar_eq _ binding _ _ _ holds relation _ _ extension preservation =>
        ScalarHeapReady.of_bindParams (holds scalar_eq) relation binding extension preservation)
      headroom room).returning isCall boundary.relation boundary.counts
    (fun _ held => by
      obtain ⟨_, _, lookup⟩ := held
      first | cases lookup | simp [HeapImage.noLocals] at lookup)
    (fun _ => scalarHeap)
    (related.presentEntries (fun parameter => parameter.type.isVoid) top.declaration.params.toList)
    casted

/-- **The covered claim of a wrapper of a joins member from the wrapper check, at the
inline-closure header.** The premises of `joinsWrapperRefines` up to the wrapper callee `top`,
where the body of `top` passes `checkJoinsWrapper` on its owned parameters with the call check of
a call table `wrapperModule` over the joins member alone and the layouts checks
`joinsLayoutsLinked` of its parameters at the layouts and at the field layouts, and the call
table gives the name of the member its generated function (`functions_eq`): the call `let` of
the wrapper, its name, arguments, types and owned locals come from `BodyModule.coveredCallAt_sound`
and `checkJoinsWrapper_sound`, its return readiness from the return types of `top`, for all
programs. -/
theorem joinsWrapperRefines_of_check (input : Input) (inline : input.inlineClosure = true)
    {P : List (Decl .impure)}
    {signatures : Name → Option (CountedSignature input.programCertificate
      (input.headerProgram inline) (input.headerRuntime inline))}
    (module :
      CoveredModule Program.GeneratedMainInlineHeader.identifiers.projection
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) P signatures)
    (nodup : (P.map (·.name)).Nodup)
    (callee : JoinedCallee (input.headerProgram inline) (input.headerRuntime inline))
    (baseContext_eq : callee.baseContext = input.resolved.context input.runtime)
    (mem : callee.declaration ∈ P)
    (member :
      EmittedFunctionSectionMember input.resolved input.runtime callee.declaration
        callee.placement)
    (notBoxed :
      ¬((input.resolved.context input.runtime).closureMaxArgs < callee.declaration.params.size ∧
        member.info.boxedName = true))
    {call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)}
    (calls : CoveredCallsChecked callee.directContext callee.lowered.function signatures call)
    {scalar arms : Bool} {fuel budget : Nat} {shaped : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)}
    {fieldLayoutsOf : FVarId → Option (List (Nat × List ConstructorLayout))}
    (checked :
      checkJoinsMember scalar callee.directContext call budget shaped layoutsOf fieldLayoutsOf
        (CertiLean.Runtime.ownedArguments (callee.declaration.params.toList.map (·.borrow))
          (callee.declaration.params.toList.map (·.fvarId))) fuel callee.code arms = true)
    (notExtern : callee.declaration.name ∉ Source.primNames)
    (top : GeneratedCallee (input.headerProgram inline) (input.headerRuntime inline))
    (topMem : top.declaration ∈ P) (topExtern : top.declaration.name ∉ Source.primNames)
    (distinct : (top.declaration.params.toList.map (·.fvarId.name)).Nodup)
    {functions : Name → Option Clight.Function}
    (callProfile : BodyProfile (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection input.header
      (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)))
    (wrapperModule : BodyModule (input.headerProgram inline) functions) (costs : Name → Nat)
    (functions_eq : functions callee.declaration.name = some callee.lowered.function)
    {layoutsTop : FVarId → Option (List ConstructorLayout)}
    {fieldLayoutsTop : FVarId → Option (List (Nat × List ConstructorLayout))}
    (wrapperChecked :
      checkJoinsWrapper
        (wrapperModule.coveredCallAt callProfile [callee.declaration] top.directContext
          top.lowered.function costs)
        (CertiLean.Runtime.ownedArguments (top.declaration.params.toList.map (·.borrow))
          (top.declaration.params.toList.map (·.fvarId)))
        (fun ids => joinsLayoutsLinked callee.declaration.params.toList layoutsOf layoutsTop ids &&
          joinsLayoutsLinked callee.declaration.params.toList fieldLayoutsOf fieldLayoutsTop ids)
        top.code = true) :
    CoveredJoinsPresentEntryRefines (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection
      (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) P top.declaration
      top.lowered.function budget layoutsTop fieldLayoutsTop := by
  obtain ⟨declaration, resultId, flags, ids, cost, kept, code_eq, found, ownedIds, reorder,
    linked⟩ := checkJoinsWrapper_sound wrapperChecked
  simp only [Bool.and_eq_true] at linked
  obtain ⟨linked, fieldsLinked⟩ := linked
  obtain ⟨callLet, d, d_mem, d_named, notTail, arguments_eq, parameterTypes, resultTyped,
    flags_eq, -, -⟩ := BodyModule.coveredCallAt_sound found
  obtain rfl := List.mem_singleton.mp d_mem
  subst flags_eq
  have returnReady :
      ReturnTypeReadiness.ReturnReady top.directContext top.declaration.type resultId := by
    have ready := top.returnTypesReady
    rw [code_eq] at ready
    cases ready with
    | letDecl next =>
      cases next with
      | «return» returnReady => exact returnReady
  exact joinsWrapperRefines input inline module nodup callee baseContext_eq mem member notBoxed
    calls checked notExtern top topMem topExtern distinct code_eq callLet notTail
    (d_named ▸ functions_eq) d_named.symm arguments_eq parameterTypes resultTyped
    rfl ownedIds reorder returnReady
    (joinsLayoutsLinked_sound linked) (joinsLayoutsLinked_sound fieldsLinked)

/-- **The covered claim of a wrapper of a joins member, at the inline-closure header, for all
programs.** The input `input` is a wrapper whose generated callee `top` (`declaration_eq`) has a
body that passes `checkJoinsWrapper` with the call check of the call table `wrapperModule`, which
gives the name of the joins member its function (`functions_eq`), over the joins member alone, and
the layouts checks `joinsLayoutsLinked` of the member's parameters at `layoutsOf` and `layoutsTop`
and at the field layouts `fieldLayoutsOf` and `fieldLayoutsTop`;
the joins member `joinsMember` has a joined callee `member` with its declaration and the base
context of the input, in the function section with a non-boxed entry, whose
body passes `checkJoinsMember` (`checkCoveredJoinsOn` at the field layouts `fieldLayoutsOf`, or
`checkScalarJoinsWith … true` when `scalar` holds) with the call check `BodyModule.coveredCallAt`
of `module` over the members `members`, within `budget`; the members are checked as in
`coveredCasesWrapperRefines`. Then the wrapper has the claim `CoveredJoinsPresentEntryRefines` at
`budget`, `layoutsTop` and `fieldLayoutsTop` in the module of the joins member, the input and
the members: the members' covered signatures (`CoveredModule.exists_of_header`) with the input
and the joins member in front (`CoveredModule.cons`), the call check of the member
(`BodyModule.coveredCallsCheckedAt`) and `joinsWrapperRefines_of_check`. -/
theorem coveredJoinsWrapperRefines (input : Input) (inline : input.inlineClosure = true)
    {members : List Input} (joinsMember : Input)
    (callProfile : BodyProfile (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection input.header
      (Source.Model.prims.withPartialApply
        (GlobalInfo.ofDecls
          (joinsMember.declaration :: input.declaration :: members.map Input.declaration))))
    (module : BodyModule (input.headerProgram inline) (moduleFunctions members))
    {wrapperFunctions : Name → Option Clight.Function}
    (wrapperModule : BodyModule (input.headerProgram inline) wrapperFunctions)
    (costs : Name → Nat)
    (callees : ∀ member ∈ members, ∃ callee : GeneratedCallee (input.headerProgram inline)
        (input.headerRuntime inline),
      callee.declaration = member.declaration ∧
        callee.baseContext = input.resolved.context input.runtime ∧
        moduleFunctions members member.declaration.name = some callee.lowered.function ∧
        ∃ fuel budget, budget ≤ costs member.declaration.name ∧
          checkCoveredBody callee.directContext
            (module.coveredCall callProfile (members.map Input.declaration) callee costs)
            fuel budget (CertiLean.Runtime.ownedArguments
              (member.declaration.params.toList.map (·.borrow))
              (member.declaration.params.toList.map (·.fvarId))) callee.code = true)
    (member : JoinedCallee (input.headerProgram inline) (input.headerRuntime inline))
    (memberDeclaration : member.declaration = joinsMember.declaration)
    (memberBase : member.baseContext = input.resolved.context input.runtime)
    (memberSection :
      EmittedFunctionSectionMember input.resolved input.runtime member.declaration
        member.placement)
    (notBoxed :
      ¬((input.resolved.context input.runtime).closureMaxArgs < member.declaration.params.size ∧
        memberSection.info.boxedName = true))
    {scalar arms : Bool} {memberFuel budget : Nat} {shaped : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)}
    {fieldLayoutsOf : FVarId → Option (List (Nat × List ConstructorLayout))}
    (memberChecked :
      checkJoinsMember scalar member.directContext
        (module.coveredCallAt callProfile (members.map Input.declaration) member.directContext
          member.lowered.function costs) budget shaped layoutsOf fieldLayoutsOf
        (CertiLean.Runtime.ownedArguments (member.declaration.params.toList.map (·.borrow))
          (member.declaration.params.toList.map (·.fvarId))) memberFuel member.code arms = true)
    (top : GeneratedCallee (input.headerProgram inline) (input.headerRuntime inline))
    (declaration_eq : top.declaration = input.declaration)
    (functions_eq : wrapperFunctions member.declaration.name = some member.lowered.function)
    {layoutsTop : FVarId → Option (List ConstructorLayout)}
    {fieldLayoutsTop : FVarId → Option (List (Nat × List ConstructorLayout))}
    (wrapperChecked :
      checkJoinsWrapper
        (wrapperModule.coveredCallAt callProfile [member.declaration] top.directContext
          top.lowered.function costs)
        (CertiLean.Runtime.ownedArguments (top.declaration.params.toList.map (·.borrow))
          (top.declaration.params.toList.map (·.fvarId)))
        (fun ids => joinsLayoutsLinked member.declaration.params.toList layoutsOf layoutsTop ids &&
          joinsLayoutsLinked member.declaration.params.toList fieldLayoutsOf fieldLayoutsTop ids)
        top.code = true)
    (notExtern : ∀ x ∈ joinsMember :: input :: members, x.declaration.name ∉ Source.primNames)
    (nodup : ((joinsMember :: input :: members).map (·.declaration.name)).Nodup)
    (distinct : ∀ x ∈ joinsMember :: input :: members,
      (x.declaration.params.toList.map (·.fvarId.name)).Nodup) :
    CoveredJoinsPresentEntryRefines (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection
      (Source.Model.prims.withPartialApply
        (GlobalInfo.ofDecls
          (joinsMember.declaration :: input.declaration :: members.map Input.declaration)))
      (joinsMember.declaration :: input.declaration :: members.map Input.declaration)
      top.declaration top.lowered.function budget layoutsTop fieldLayoutsTop := by
  have nodupP : ((joinsMember.declaration :: input.declaration ::
      members.map Input.declaration).map (·.name)).Nodup := by
    rw [List.map_cons, List.map_cons, List.map_map]; exact nodup
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at nodup
  obtain ⟨⟨-, memberMembers⟩, inputMembers, membersNodup⟩ := nodup
  obtain ⟨signatures, covered, named, onlyMembers⟩ := CoveredModule.exists_of_header
    (P := members.map Input.declaration) input.programCertificate []
    (input.inlineHeader_build_eq inline)
    (GlobalInfo.ofDecls
      (joinsMember.declaration :: input.declaration :: members.map Input.declaration))
    callProfile module costs
    (fun d mem => by
      obtain ⟨x, inMembers, rfl⟩ := List.mem_map.mp mem
      exact callees x inMembers)
    (by rw [List.map_map]; exact membersNodup)
    (fun _ _ lookup => moduleFunctions_mapped lookup)
    (fun _ _ _ _ _ call d mem same => by
      obtain ⟨x, inMembers, rfl⟩ := List.mem_map.mp mem
      exact notExtern x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ inMembers))
        (same ▸ Source.Model.Prim.mem_primNames call))
    (fun d mem => by
      obtain ⟨x, inMembers, rfl⟩ := List.mem_map.mp mem
      exact distinct x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ inMembers)))
  have notMember : ∀ n : Name, n ∉ members.map (·.declaration.name) →
      ∀ name signature, signatures name = some signature → n ≠ name := by
    intro n absent name signature some_eq same
    obtain ⟨⟨d, mem, d_named⟩, -⟩ := onlyMembers name signature some_eq
    obtain ⟨x, inMembers, rfl⟩ := List.mem_map.mp mem
    exact absent (List.mem_map.mpr ⟨x, inMembers, d_named.trans same.symm⟩)
  have covers : ∀ name function, moduleFunctions members name = some function →
      CountedSignature.functions signatures name = some function := by
    intro name function lookup
    obtain ⟨d, mem, rfl⟩ := moduleFunctions_mapped lookup
    obtain ⟨signature, signature_eq, -, -, functions_eq⟩ := named d mem
    unfold CountedSignature.functions
    rw [signature_eq]
    exact congrArg some (Option.some.inj (functions_eq.symm.trans lookup))
  have calls : CoveredCallsChecked member.directContext member.lowered.function signatures
      (module.coveredCallAt callProfile (members.map Input.declaration) member.directContext
        member.lowered.function costs) :=
    BodyModule.coveredCallsCheckedAt covers covered.declaration_eq
      (fun name signature some_eq => (onlyMembers name signature some_eq).2)
  exact joinsWrapperRefines_of_check input inline
    ((covered.cons input.declaration (notMember _ inputMembers)).cons joinsMember.declaration
      (notMember _ memberMembers))
    nodupP member memberBase (by rw [memberDeclaration]; exact List.mem_cons_self ..)
    memberSection notBoxed calls memberChecked
    (by rw [memberDeclaration]; exact notExtern joinsMember (List.mem_cons_self ..)) top
    (by rw [declaration_eq]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
    (by rw [declaration_eq]
        exact notExtern input (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    (by rw [declaration_eq]
        exact distinct input (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    callProfile wrapperModule costs functions_eq wrapperChecked

end Closing.Input

end CertiLean.EndToEnd
