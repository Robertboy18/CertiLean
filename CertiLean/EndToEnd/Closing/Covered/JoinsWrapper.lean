/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Closing.Covered.Wrapper
import CertiLean.EndToEnd.Closing.Covered.JoinsEntry
import CertiLean.EndToEnd.Closing.Covered.ScalarJoinsEntry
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
* `Closing.Input.scalarJoinsMemberCallReturnAt`: the same for a callee whose body passes
  `checkScalarJoinsOn` at field layouts, as a `CountedClightCallReturnAt` at `ScalarHeapReady` of
  the caller state, at the entries of the arguments at the parameters that are not void, for all
  programs;
* `CoveredJoinsEntryRefinesAt.allArguments`: the claim `CoveredJoinsPresentEntryRefines` of a
  wrapper, from the C arguments at its parameters that are not void, gives
  `CoveredJoinsEntryRefines`, the claim at all the arguments, for a function with one C parameter
  per parameter that is not void;
* `checkJoinsMember`, `checkJoinsWrapper` and `joinsLayoutsLinked`: the Bool checks of the member
  body, of the wrapper body and of the argument layouts, with `checkJoinsWrapper_sound` and
  `joinsLayoutsLinked_sound`.

The claim of a wrapper of such a callee is in
`CertiLean/EndToEnd/Closing/Covered/JoinsPresentWrapper.lean`.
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

/-- The check of a wrapper body `let y := f ids; return y` on the owned locals `owned` and the
borrowed locals `borrowed` (none by default): the call check `call` accepts the `let` with the
locals `ids`, every local of `ids` is owned or borrowed, the owned arguments of the call can be
consumed from `owned` (`CertiLean.Runtime.consumeOwned`) and `linked` accepts `ids`. The locals
are compared by the UTF-8 bytes of their names. -/
def checkJoinsWrapper
    (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat))
    (owned : List FVarId) (linked : List FVarId → Bool) (code : Code .impure)
    (borrowed : List FVarId := []) : Bool :=
  match code with
  | .let declaration (.return resultId) =>
      match call declaration (.return resultId) with
      | some (flags, ids, _) =>
          ids.all (fun id => owned.elem id || borrowed.elem id) &&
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

/-- **What `checkJoinsWrapper` accepts, for every call check, body and borrowed locals.** A body
that passes `checkJoinsWrapper call owned linked code borrowed` is `let y := f ids; return y`, where
`call` returns the borrow flags `flags`, the locals `ids` and a cost for the `let`, every local of
`ids` is in `owned` or in `borrowed`, `owned` is a permutation of the owned arguments of the call
and the locals `kept` left (`CertiLean.Runtime.consumeOwned_perm`), and `linked` accepts `ids`. -/
theorem checkJoinsWrapper_sound
    {call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)}
    {owned : List FVarId} {linked : List FVarId → Bool} {code : Code .impure}
    {borrowed : List FVarId}
    (checked : checkJoinsWrapper call owned linked code borrowed = true) :
    ∃ (declaration : LetDecl .impure) (resultId : FVarId) (flags : List Bool)
      (ids : List FVarId) (cost : Nat) (kept : List FVarId),
      code = .let declaration (.return resultId) ∧
        call declaration (.return resultId) = some (flags, ids, cost) ∧
        (∀ id ∈ ids, id ∈ owned ∨ id ∈ borrowed) ∧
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
          fun id mem => by simpa only [Bool.or_eq_true, List.elem_iff] using owned_ids id mem,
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

/-- `joinsMemberCallReturn` at the entries of the arguments at the parameters that are not void,
for every parameter list. -/
theorem joinsMemberCallReturnAt (input : Input) (inline : input.inlineClosure = true)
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
      (GeneratedValueType · callee.declaration.type) (headroom + budget) headroom
      (nonvoidEntries callee.declaration.params.toList arguments) state finalState result := by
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

/-- **The call of a body that passes the scalar joins check, from a caller state, at the certify
input header.** As `joinsMemberCallReturnAt`, for a joined callee whose body passes
`checkScalarJoinsOn … resetCalls … fieldLayoutsOf` (scalar field reads before its join points and
its reset blocks, at the field layouts `fieldLayoutsOf`) at its owned parameters with no selected
arm within `budget`, with the fields shapes `argumentFields` of the arguments at the field layouts
of their parameters: every closed call of `P` of the name of the callee is a
`CountedClightCallReturnAt` of the generated function of the callee from `headroom + budget` to
`headroom` at the entries of the arguments at the parameters that are not void, from every caller
world whose memory has `ScalarHeapReady` at the caller state, for every parameter list and all
programs. -/
theorem scalarJoinsMemberCallReturnAt (input : Input) (inline : input.inlineClosure = true)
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
      (GeneratedValueType · callee.declaration.type) (headroom + budget) headroom
      (nonvoidEntries callee.declaration.params.toList arguments) state finalState result := by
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
`FieldShapes.callEntry`, at the header facts of `coveredJoinsModuleRefinesAt`, from all the
arguments (`joinsMemberCallReturnAt`, `CountedClightCallReturn.of_entries`).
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
      finalState result :=
  CountedClightCallReturn.of_entries typed.length_eq callee.parameters_length fun _ =>
    joinsMemberCallReturnAt input inline module nodup callee baseContext_eq mem member notBoxed
      calls checked notExtern closed typed entry scope tagged argumentsTagged argumentShapes
      argumentFields headroom bounded

end Closing.Input

end CertiLean.EndToEnd
