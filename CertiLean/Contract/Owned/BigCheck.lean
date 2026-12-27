/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Marked.Drops
public import CertiLean.Simulation.Contract.OwnedBigRun

import all Lean.Compiler.LCNF.Basic

/-!
# Checks of runs of owned locals beside big numbers

The tests behind the routes `OwnedBigReady` of a body that runs with the locals `bigs` bound to big
numbers (`State.DropsBig bigs`):

* `bigParamArguments drops bigs parameters arguments`: the local arguments at the parameters
  named in `drops` are in `bigs`; their values are `State.BigParams` in a state with
  `State.DropsBig bigs` (`bigParams_of_bigParamArguments`);
* `bigCallArguments P bigs name arguments`: at every declaration of `P` named `name` with a body,
  each local argument that binds a parameter (in the order of `List.zip`) whose name a local that
  the body drops or passes to a call of `P` has is in `bigs`;
* `countedBigArguments_of_bigCallArguments`: in a state with `State.DropsBig bigs`, the values of
  such arguments are `countedBigArguments P name`, the precondition of the calls of a module with
  checked drops (`CallsRefineOn`). Unlike `countedBigArguments_of_dropsBig`, it asks no big number
  of a local that binds a parameter that the callee neither drops nor passes to a call of `P`,
  such as an owned list that the callee keeps in its result;
* `ownedBigArguments P bigsOf name values state`: the precondition of the calls of a module whose
  bodies release owned locals beside big numbers: big numbers at the parameters of `bigsOf name`
  and `ArgumentsReady` values at the owned parameters outside them; a primitive has none
  (`ownedBigArguments_of_not_member`);
* `ownedBigEntry`: at the entry of a callee bound to such arguments, its owned parameters outside
  `bigs` are `OwnedLocalsReady` with no borrowed local and `State.DropsBig bigs` holds, the entry
  fact of `OwnedBigReady`;
* `movedArguments owned arguments`: arguments that are locals taken out of `owned`, each once; on
  `OwnedLocalsReady` owned locals their values are `ArgumentsReady`
  (`argumentsReady_of_movedArguments`, from `count_le_of_movedArguments`), and so are the values
  at the owned positions of a call (`evalArgs_ownedArguments`);
* `ownedCallArguments P owners bigsOf bigs owned name arguments`: the test of the arguments of a
  call of a member named in `owners`, which releases owned locals beside the big numbers of
  `bigsOf`, or of another member with checked drops (`bigCallArguments`); such arguments are calls
  of the precondition `ownedBigDropsArguments P owners bigsOf`
  (`ownedBigDropsArguments_of_ownedCallArguments`);
* `ownedBigProjectionLet owned borrowed declaration`: the test of a `let y := x.i` of a field of
  an owned or borrowed local in an object type (`ownedBigProjectionLet_sound`);
* `checkOwnedBigIncOn context contract moduleCall boxes projects run bigs spare fuel owned
  borrowed code`: the test of a body by the constructors of `OwnedBigReadyWith`, with the tests
  `contract` of contract `let`s, `moduleCall owned` of `let y := f xs; return y` on the owned
  locals `owned`, `run spare` of the other bodies at the room `spare` left, the boxed scalars of
  `boxedScalarLet` when `boxes` holds, the projections of `ownedBigProjectionLet` when `projects`
  holds and increments of owned or borrowed locals by at most `spare` counts in all;
* `checkOwnedBigOn context contract moduleCall boxes projects run bigs fuel owned borrowed code`:
  `checkOwnedBigIncOn` with no room for increments;
* `checkOwnedBigIncOn_sound_within`: a body with a property `R` that passes to its rest and arms
  that it accepts with room `spare ≤ budget` is `OwnedBigReadyWith` at every run class at the
  headroom `headroom + spare`, when the three tests are sound (`run` on the bodies with `R`) at
  every headroom up to `headroom + budget`, the profile has the header of `lean_box` when `boxes`
  holds, the projection identifiers, certificate and composites are those of the generated-main
  inline header when `projects` holds, and the profile has the ownership header, the target is
  LP64 and the extra fact is kept by increments when `0 < budget`;
* `checkOwnedBigOn_sound_within`: the same at `checkOwnedBigOn`, at one headroom;
* `checkOwnedBigWith context contract moduleCall boxes run bigs fuel owned borrowed code`:
  `checkOwnedBigOn` with no projections;
* `checkOwnedBigIncOn_of_false`, `checkOwnedBigOn_of_false`: `checkOwnedBigIncOn` and
  `checkOwnedBigOn` with projections accept every body that they accept without them;
* `checkOwnedBigOn_eq_incOn`: `checkOwnedBigOn` at the run test `run 0` is `checkOwnedBigIncOn`
  at the run test `run` with no room for increments;
* `checkOwnedBig context contract moduleCall run bigs fuel owned borrowed code`:
  `checkOwnedBigWith` at a module test that does not look at the owned locals and no boxed
  scalars;
* `checkOwnedBig_sound_within`: a body with a property `R` that passes to its rest and arms that
  it accepts is `OwnedBigReady`, when the three tests are sound (`run` on the bodies with `R`);
* `checkOwnedBig_sound`: the same at every body, when the three tests are sound;
* `CallsRefineOn.mono`: calls that refine from a precondition refine from every stronger one;
* `OwnedBigReady.callReturn_of_ownedCallArguments`: a `let y := f xs; return y` of a module call
  whose arguments `ownedCallArguments` accepts is `OwnedBigReadyWith` at every run class, from the
  refinement of the calls of the module from `ownedBigDropsArguments P owners bigsOf`;
* `OwnedBigReady.callReturn_of_bigCallArguments`: a `let y := f xs; return y` of a module call
  whose arguments `bigCallArguments` accepts is `OwnedBigReady`, from the refinement of the calls
  of the module from `countedBigArguments P`: the soundness of `moduleCall` at one declaration;
* `OwnedBigReady.run_of_checkRun`: a body that `BodyProfile.checkRun` accepts at no global or once
  reads is `OwnedBigReady`, when the caller passes `globalsAbsent`: the soundness of `run` at one
  body.
* `checkOwnedBigOn_sound_checkRun`: a body whose returns have the representation of its result
  type and that `checkOwnedBigOn` accepts with the run test of `BodyProfile.checkRun` at some
  witness of a list is `OwnedBigReady`, when the other two tests are sound;
  `checkOwnedBig_sound_checkRun` is its instance at `checkOwnedBig`.

All hold for every program.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/-- `bigParamArguments drops bigs parameters arguments`: each local argument of `arguments` that
binds a parameter of `parameters` (in the order of `List.zip`) whose name a local of `drops` has
is in `bigs`. An erased argument and an argument at a parameter that `drops` does not name
pass. -/
def bigParamArguments (drops bigs : List FVarId) (parameters : List (Param .impure))
    (arguments : List (Arg .impure)) : Bool :=
  (parameters.zip arguments).all fun pair =>
    !(drops.any fun objectId => decide (objectId.name = pair.1.fvarId.name)) ||
      match pair.2 with
      | .fvar fvarId => bigs.contains fvarId
      | _ => true

/-- **Arguments that pass `bigParamArguments` are `State.BigParams`.** In a state with
`State.DropsBig bigs`, the values (`EvalArgs`) of arguments that pass
`bigParamArguments drops bigs parameters` are `State.BigParams` at `drops` and `parameters`: the
value at a parameter that `drops` names is the value of an erased argument, which is no heap
address, or of a local of `bigs`, which reads a big number (`EvalArgs.exists_getElem?`). -/
theorem bigParams_of_bigParamArguments {drops bigs : List FVarId}
    {parameters : List (Param .impure)} {arguments : List (Arg .impure)}
    (checked : bigParamArguments drops bigs parameters arguments = true)
    {primitives : CertiLean.Runtime.Primitives} {source : CertiLean.Runtime.State}
    {values : List CertiLean.Runtime.Value} (big : source.DropsBig bigs)
    (evaluated : EvalArgs (CertiLean.Runtime.model primitives) source arguments values) :
    source.BigParams drops parameters values := by
  intro ⟨parameter, value⟩ found named address heap
  obtain ⟨index, found⟩ := List.mem_iff_getElem?.1 found
  rw [List.getElem?_zip_eq_some] at found
  obtain ⟨argument, argument_eq, evaluation⟩ := evaluated.exists_getElem? found.2
  have atPair := List.all_eq_true.1 checked (parameter, argument)
    (List.mem_iff_getElem?.2 ⟨index, List.getElem?_zip_eq_some.2 ⟨found.1, argument_eq⟩⟩)
  have dropped :
      (drops.any fun objectId => decide (objectId.name = parameter.fvarId.name)) = true := by
    obtain ⟨objectId, objectId_mem, objectId_name⟩ := named
    exact List.any_eq_true.2 ⟨objectId, objectId_mem, decide_eq_true objectId_name⟩
  cases argument with
  | erased =>
      rw [evaluation.erased_value] at heap
      cases heap
  | fvar fvarId =>
      simp only [dropped, Bool.not_true, Bool.false_or] at atPair
      subst heap
      exact big (List.contains_iff_mem.1 atPair) evaluation.fvar_read
  | type _ pure => cases pure

/-- `bigCallArguments P bigs name arguments`: at every declaration of `P` named `name` with a body
`code`, each local argument of `arguments` that binds a parameter (in the order of `List.zip`)
whose name a local of `countedDecIds code ++ countedCallIds P code` has is in `bigs`
(`bigParamArguments`). An erased argument and an argument at a parameter that `code` neither drops
nor passes to a call of `P` pass. -/
def bigCallArguments (P : List (Decl .impure)) (bigs : List FVarId) (name : Name)
    (arguments : Array (Arg .impure)) : Bool :=
  P.all fun d =>
    decide (d.name ≠ name) ||
      match d.value with
      | .code code =>
          bigParamArguments (countedDecIds code ++ countedCallIds P code) bigs d.params.toList
            arguments.toList
      | _ => true

/-- **Arguments that pass `bigCallArguments` are calls of `countedBigArguments P`.** In a state with
`State.DropsBig bigs`, the values (`EvalArgs`) of arguments that pass
`bigCallArguments P bigs name` are `countedBigArguments P name`: at every declaration named `name`
they are `State.BigParams` (`bigParams_of_bigParamArguments`). -/
theorem countedBigArguments_of_bigCallArguments {P : List (Decl .impure)}
    {bigs : List FVarId} {name : Name} {arguments : Array (Arg .impure)}
    (checked : bigCallArguments P bigs name arguments = true)
    {primitives : CertiLean.Runtime.Primitives} {source : CertiLean.Runtime.State}
    {values : List CertiLean.Runtime.Value} (big : source.DropsBig bigs)
    (evaluated :
      EvalArgs (CertiLean.Runtime.model primitives) source arguments.toList values) :
    countedBigArguments P name values source := by
  intro d member same code value_eq
  have atDeclaration := List.all_eq_true.1 checked d member
  rw [value_eq] at atDeclaration
  simp only [same, ne_eq, not_true_eq_false, decide_false, Bool.false_or] at atDeclaration
  exact bigParams_of_bigParamArguments atDeclaration big evaluated

/-- `ownedBigArguments P bigsOf name values state`: the precondition of the calls of the module
`P` whose bodies release owned locals beside big numbers: for every declaration of `P` named
`name` with a body, the arguments `values` are `State.BigParams` in `state` at the parameters of
`bigsOf name`, and the arguments at the owned parameters outside `bigsOf name` are
`ArgumentsReady` in `state`. A name that no declaration of `P` has (a primitive) has no
precondition. -/
def ownedBigArguments (P : List (Decl .impure)) (bigsOf : Name → List FVarId) (name : Name)
    (values : List CertiLean.Runtime.Value) (state : CertiLean.Runtime.State) : Prop :=
  ∀ d ∈ P, d.name = name → ∀ code, d.value = .code code →
    state.BigParams (bigsOf name) d.params.toList values ∧
      CertiLean.Runtime.ArgumentsReady
        (CertiLean.Runtime.ownedArguments
          (d.params.toList.map fun param => param.borrow || (bigsOf name).contains param.fvarId)
          values)
        state

/-- A name that no declaration of `P` has has no precondition (`ownedBigArguments P bigsOf`). -/
theorem ownedBigArguments_of_not_member {P : List (Decl .impure)} {bigsOf : Name → List FVarId}
    {name : Name} (unnamed : (P.any fun d => d.name == name) = false)
    (values : List CertiLean.Runtime.Value) (state : CertiLean.Runtime.State) :
    ownedBigArguments P bigsOf name values state := fun d member same => by
  have := List.any_eq_false.mp unnamed d member
  simp [same] at this

/-- The owned parameters outside `bigs` are the parameters at the owned positions of the borrow
flags that also mark the parameters of `bigs` (`ownedArguments`). -/
theorem filter_ownedArguments {bigs : List FVarId} :
    ∀ {params : List (Param .impure)},
      (CertiLean.Runtime.ownedArguments (params.map (·.borrow))
          (params.map (·.fvarId))).filter (fun fvarId => !bigs.contains fvarId) =
        CertiLean.Runtime.ownedArguments
          (params.map fun param => param.borrow || bigs.contains param.fvarId)
          (params.map (·.fvarId))
  | [] => rfl
  | param :: params => by
      have rest := filter_ownedArguments (bigs := bigs) (params := params)
      unfold CertiLean.Runtime.ownedArguments at rest ⊢
      cases borrow : param.borrow <;> cases big : bigs.contains param.fvarId <;>
        simp only [List.map_cons, List.zip_cons_cons, List.filterMap_cons, borrow, big,
          Bool.false_or, Bool.true_or, Bool.false_eq_true, ↓reduceIte, List.filter_cons,
          Bool.not_true, Bool.not_false, rest]

/-- **The entry of a member called at `ownedBigArguments`.** Binding parameters with distinct
names to arguments that are `State.BigParams bigs` and whose values at the owned parameters
outside `bigs` are `ArgumentsReady` in `state`, in the fresh frame `Source.Model.enter state`,
gives `OwnedLocalsReady` of the owned parameters outside `bigs` with no borrowed local and
`State.DropsBig bigs`: the binding keeps the heap and the frontier, and each parameter reads its
argument (`filterMap_ownedArguments`). -/
theorem ownedBigEntry {primitives : CertiLean.Runtime.Primitives}
    {params : List (Param .impure)} {bigs : List FVarId}
    {values : List CertiLean.Runtime.Value} {state entryState : CertiLean.Runtime.State}
    (distinct : (params.map (·.fvarId.name)).Nodup)
    (bound :
      bindParams (CertiLean.Runtime.model primitives) params values
        (Source.Model.enter state) = some entryState)
    (big : state.BigParams bigs params values)
    (ready :
      CertiLean.Runtime.ArgumentsReady
        (CertiLean.Runtime.ownedArguments
          (params.map fun param => param.borrow || bigs.contains param.fvarId) values) state) :
    CertiLean.Runtime.OwnedLocalsReady
        ((CertiLean.Runtime.ownedArguments (params.map (·.borrow))
          (params.map (·.fvarId))).filter fun fvarId => !bigs.contains fvarId) [] entryState ∧
      entryState.DropsBig bigs := by
  obtain ⟨heap_eq, next_eq⟩ := CertiLean.Runtime.State.heap_next_of_bindParams bound
  have reads := filterMap_ownedArguments (read := entryState.read)
    (params := params.map fun param =>
      { param with borrow := param.borrow || bigs.contains param.fvarId })
    (arguments := values) (by rw [List.length_map]; exact bindParams_length_eq_of_some bound)
    (fun parameter value member => by
      rw [List.zip_map_left] at member
      obtain ⟨⟨original, originalValue⟩, found, same⟩ := List.mem_map.1 member
      cases same
      have read := bindParams_read_of_mem_zip distinct bound found
      exact read)
  simp only [List.map_map, Function.comp_def] at reads
  refine ⟨CertiLean.Runtime.OwnedLocalsReady.of_arguments ?_,
    (CertiLean.Runtime.State.DropsBig.of_enter_bindParams bound ready.2.1 big).2⟩
  rw [filter_ownedArguments, reads]
  exact ready.of_heap_eq heap_eq next_eq

/-- The values of the arguments at the owned positions of the borrow flags `flags` are the values
at those positions (`ownedArguments`). -/
theorem evalArgs_ownedArguments {rt : RuntimeModel} {state : rt.State}
    {arguments : List (Arg .impure)} {values : List rt.Value}
    (evaluated : EvalArgs rt state arguments values) :
    ∀ flags : List Bool,
      EvalArgs rt state (CertiLean.Runtime.ownedArguments flags arguments)
        (CertiLean.Runtime.ownedArguments flags values) := by
  induction evaluated with
  | nil =>
      intro flags
      cases flags <;> exact .nil
  | cons evaluation _ rest =>
      intro flags
      cases flags with
      | nil => exact .nil
      | cons borrow flags =>
          have tail := rest flags
          unfold CertiLean.Runtime.ownedArguments at tail ⊢
          cases borrow <;>
            simp only [List.zip_cons_cons, List.filterMap_cons, Bool.false_eq_true, ↓reduceIte]
          · exact .cons evaluation tail
          · exact tail

/-- `movedArguments owned arguments`: the arguments `arguments` are locals of `owned`, each taken
out of `owned` once (`List.erase`), in order. -/
def movedArguments : List FVarId → List (Arg .impure) → Bool
  | _, [] => true
  | owned, .fvar fvarId :: arguments =>
      owned.contains fvarId && movedArguments (owned.erase fvarId) arguments
  | _, _ :: _ => false

/-- The values of arguments that pass `movedArguments owned` name each value at most as often as
the values that the locals `owned` read (`List.perm_cons_erase`). -/
theorem count_le_of_movedArguments {rt : RuntimeModel} [inst : BEq rt.Value]
    {state : rt.State} {arguments : List (Arg .impure)} {values : List rt.Value}
    (evaluated : EvalArgs rt state arguments values) :
    ∀ {owned : List FVarId}, movedArguments owned arguments = true →
      ∀ value, values.count value ≤ (owned.filterMap (rt.read state)).count value := by
  induction evaluated with
  | nil => exact fun _ _ => Nat.zero_le _
  | cons evaluation _ rest =>
      intro owned checked value
      cases evaluation with
      | erased => simp [movedArguments] at checked
      | fvar read =>
          simp only [movedArguments, Bool.and_eq_true] at checked
          have member := List.contains_iff_mem.1 checked.1
          rw [((List.perm_cons_erase member).filterMap (rt.read state)).count_eq value,
            List.filterMap_cons_some read, List.count_cons, List.count_cons]
          exact Nat.add_le_add_right (rest checked.2 value) _

/-- **Arguments moved out of owned locals are ready.** On owned locals `owned` that are
`OwnedLocalsReady`, the values (`EvalArgs`) of arguments that pass `movedArguments owned` are
`ArgumentsReady`: they name each value at most as often as the owned locals
(`count_le_of_movedArguments`, `ReleaseReady.sub`). -/
theorem argumentsReady_of_movedArguments {primitives : CertiLean.Runtime.Primitives}
    {state : CertiLean.Runtime.State} {owned borrowed : List FVarId}
    {arguments : List (Arg .impure)} {values : List CertiLean.Runtime.Value}
    (checked : movedArguments owned arguments = true)
    (ready : CertiLean.Runtime.OwnedLocalsReady owned borrowed state)
    (evaluated : EvalArgs (CertiLean.Runtime.model primitives) state arguments values) :
    CertiLean.Runtime.ArgumentsReady values state :=
  ⟨CertiLean.Runtime.ReleaseReady.sub ready.1
      (count_le_of_movedArguments (rt := CertiLean.Runtime.model primitives)
        (inst := (instBEqOfDecidableEq : BEq CertiLean.Runtime.Value)) evaluated checked),
    ready.2.1, ready.2.2.1, ready.2.2.2.1⟩

/-- `ownedCallArguments P owners bigsOf bigs owned name arguments`: the arguments of a call of
`name` from a body on the owned locals `owned` beside the big numbers of `bigs`. When `owners`
names `name`, at every declaration of `P` named `name` the local arguments at the parameters of
`bigsOf name` are in `bigs` (`bigParamArguments`) and the arguments at the owned parameters
outside `bigsOf name` are locals moved out of `owned` (`movedArguments`); otherwise the arguments
pass `bigCallArguments P bigs name`. -/
def ownedCallArguments (P : List (Decl .impure)) (owners : List Name)
    (bigsOf : Name → List FVarId) (bigs owned : List FVarId) (name : Name)
    (arguments : Array (Arg .impure)) : Bool :=
  if owners.any fun owner => decide (owner = name) then
    P.all fun d =>
      decide (d.name ≠ name) ||
        bigParamArguments (bigsOf name) bigs d.params.toList arguments.toList &&
          movedArguments owned
            (CertiLean.Runtime.ownedArguments
              (d.params.toList.map fun param =>
                param.borrow || (bigsOf name).contains param.fvarId)
              arguments.toList)
  else bigCallArguments P bigs name arguments

/-- `ownedBigDropsArguments P owners bigsOf name values state`: the precondition of the calls of a
module `P` whose members named in `owners` release owned locals beside the big numbers of
`bigsOf` and whose other members have checked drops: `ownedBigArguments P bigsOf` at the names of
`owners` and `countedBigArguments P` at the others. -/
def ownedBigDropsArguments (P : List (Decl .impure)) (owners : List Name)
    (bigsOf : Name → List FVarId) (name : Name) (values : List CertiLean.Runtime.Value)
    (state : CertiLean.Runtime.State) : Prop :=
  (name ∈ owners → ownedBigArguments P bigsOf name values state) ∧
    (name ∉ owners → countedBigArguments P name values state)

/-- **Arguments that pass `ownedCallArguments` are calls of `ownedBigDropsArguments`.** On owned
locals `owned` that are `OwnedLocalsReady` in a state with `State.DropsBig bigs`, the values
(`EvalArgs`) of arguments that pass `ownedCallArguments P owners bigsOf bigs owned name` are
`ownedBigDropsArguments P owners bigsOf name`: `bigParams_of_bigParamArguments` and
`argumentsReady_of_movedArguments` at a name of `owners`, and
`countedBigArguments_of_bigCallArguments` at the others. -/
theorem ownedBigDropsArguments_of_ownedCallArguments {P : List (Decl .impure)}
    {owners : List Name} {bigsOf : Name → List FVarId} {bigs owned borrowed : List FVarId}
    {name : Name} {arguments : Array (Arg .impure)}
    (checked : ownedCallArguments P owners bigsOf bigs owned name arguments = true)
    {primitives : CertiLean.Runtime.Primitives} {source : CertiLean.Runtime.State}
    {values : List CertiLean.Runtime.Value}
    (ready : CertiLean.Runtime.OwnedLocalsReady owned borrowed source)
    (big : source.DropsBig bigs)
    (evaluated :
      EvalArgs (CertiLean.Runtime.model primitives) source arguments.toList values) :
    ownedBigDropsArguments P owners bigsOf name values source := by
  unfold ownedCallArguments at checked
  split at checked
  · rename_i named
    obtain ⟨owner, member, same⟩ := List.any_eq_true.1 named
    have same := of_decide_eq_true same
    subst same
    refine ⟨fun _ d declared dname _ _ => ?_, fun outside => absurd member outside⟩
    have atDeclaration := List.all_eq_true.1 checked d declared
    simp only [dname, ne_eq, not_true_eq_false, decide_false, Bool.false_or,
      Bool.and_eq_true] at atDeclaration
    exact ⟨bigParams_of_bigParamArguments atDeclaration.1 big evaluated,
      argumentsReady_of_movedArguments atDeclaration.2 ready
        (evalArgs_ownedArguments evaluated _)⟩
  · rename_i unnamed
    exact ⟨fun member => absurd (List.any_eq_true.2 ⟨name, member, by simp⟩) unnamed,
      fun _ => countedBigArguments_of_bigCallArguments checked big evaluated⟩

section Checker

open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}

/-- `ownedBigProjectionLet owned borrowed declaration`: `declaration` is `let y := x.i` (`oproj`)
of a field of an owned or borrowed local `x`, in an object type. -/
def ownedBigProjectionLet (owned borrowed : List FVarId) (declaration : LetDecl .impure) : Bool :=
  match declaration.value with
  | .oproj _ objectId =>
      (owned.contains objectId || borrowed.contains objectId) &&
        Direct.isObjectType declaration.type
  | _ => false

/-- Soundness of `ownedBigProjectionLet`: the `let` projects a field of an owned or borrowed
local, in an object type. -/
theorem ownedBigProjectionLet_sound {owned borrowed : List FVarId}
    {declaration : LetDecl .impure}
    (checked : ownedBigProjectionLet owned borrowed declaration = true) :
    ∃ index objectId, declaration.value = .oproj index objectId ∧
      Direct.isObjectType declaration.type = true ∧ (objectId ∈ owned ∨ objectId ∈ borrowed) := by
  unfold ownedBigProjectionLet at checked
  split at checked
  · rename_i index objectId valueShape
    simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at checked
    exact ⟨index, objectId, valueShape, checked.2, checked.1⟩
  · cases checked

/-- `ownedBigFieldLet declaration`: `declaration` is `let y := x.i` (`oproj`) of a field of a
local, in an object type. -/
def ownedBigFieldLet (declaration : LetDecl .impure) : Bool :=
  match declaration.value with
  | .oproj _ _ => Direct.isObjectType declaration.type
  | _ => false

/-- Soundness of `ownedBigFieldLet`: the `let` projects a field of a local, in an object type. -/
theorem ownedBigFieldLet_sound {declaration : LetDecl .impure}
    (checked : ownedBigFieldLet declaration = true) :
    ∃ index objectId, declaration.value = .oproj index objectId ∧
      Direct.isObjectType declaration.type = true := by
  unfold ownedBigFieldLet at checked
  split at checked
  · rename_i index objectId valueShape
    exact ⟨index, objectId, valueShape, checked⟩
  · cases checked

/-- `checkOwnedBigIncOn context contract moduleCall boxes projects run bigs spare fuel owned
borrowed code`: within `fuel` steps, `code` is `let y := f xs; return y` of a `let` that
`moduleCall owned` accepts, a `let` that `contract` accepts, of a `Nat` literal or (when `boxes`)
of a value that lowers to `lean_box(index)` (`boxedScalarLet`), to a local named by no owned or
borrowed local, before an accepted body, (when `projects`) a `let y := x.i` of a field of an
owned or borrowed local `x` in an object type (`ownedBigProjectionLet`), to a local named by no
owned local and no local of `bigs`, before a body accepted with `y` borrowed, (when `projects`)
a `let y := x.i` of a field of any other local `x` in an object type (`ownedBigFieldLet`), to a
local named by no owned or borrowed local and no local of `bigs`, before a body accepted on the
same locals, a nonpersistent `dec x 1 c false none` of the owned local `x` heading `owned` before
a body accepted on the other owned locals and no borrowed local, or of a local `x` of `bigs`
before a body accepted on the same locals, or of another owned local `x` outside `bigs` before a
body accepted on the owned locals without one copy of `x` and no borrowed local, a nonpersistent
`inc x n c false` of an owned or borrowed local `x` with `0 < n`, `n ≤ spare` and `n ≤ 0x10000`
before a body accepted at `spare - n` with `n` more owned copies of `x`, a `cases` on a `UInt8`
local whose alternatives emit no join points and are accepted on the same locals, or a body that
`run spare` accepts at the room `spare` left. The increments that the `inc` branch of this check
takes on a path total at most `spare` counts. A body that `run spare` accepts may hold more
increments (at `spare` 0 too): bounding them is the obligation of `run`, the premise `runSound` of
`checkOwnedBigIncOn_sound_within`. -/
def checkOwnedBigIncOn (context : Direct.Context)
    (contract : LetDecl .impure → Code .impure → Bool)
    (moduleCall : List FVarId → LetDecl .impure → Bool) (boxes projects : Bool)
    (run : Nat → List FVarId → List FVarId → Code .impure → Bool) (bigs : List FVarId) :
    Nat → Nat → List FVarId → List FVarId → Code .impure → Bool
  | spare, fuel + 1, owned, borrowed, .let declaration next =>
      ((match next with
          | .return fvarId => fvarId == declaration.fvarId && moduleCall owned declaration
          | _ => false) ||
        (contract declaration next || JoinBodyReady.naturalValue declaration ||
              boxes && boxedScalarLet declaration) &&
            owned.all (fun other => other.name != declaration.fvarId.name) &&
            borrowed.all (fun other => other.name != declaration.fvarId.name) &&
            checkOwnedBigIncOn context contract moduleCall boxes projects run bigs spare fuel
              owned borrowed next ||
        projects && ownedBigProjectionLet owned borrowed declaration &&
            owned.all (fun other => other.name != declaration.fvarId.name) &&
            bigs.all (fun other => other.name != declaration.fvarId.name) &&
            checkOwnedBigIncOn context contract moduleCall boxes projects run bigs spare fuel
              owned (declaration.fvarId :: borrowed) next ||
        projects && !ownedBigProjectionLet owned borrowed declaration &&
            ownedBigFieldLet declaration &&
            owned.all (fun other => other.name != declaration.fvarId.name) &&
            borrowed.all (fun other => other.name != declaration.fvarId.name) &&
            bigs.all (fun other => other.name != declaration.fvarId.name) &&
            checkOwnedBigIncOn context contract moduleCall boxes projects run bigs spare fuel
              owned borrowed next) ||
        run spare owned borrowed (.let declaration next)
  | spare, fuel + 1, owned, borrowed, .dec objectId count check persistent objects next =>
      (!persistent && count == 1 && objects.isNone &&
          ((match owned with
              | head :: rest =>
                  head == objectId &&
                    checkOwnedBigIncOn context contract moduleCall boxes projects run bigs spare
                      fuel rest [] next
              | [] => false) ||
            bigs.contains objectId &&
              checkOwnedBigIncOn context contract moduleCall boxes projects run bigs spare fuel
                owned borrowed next ||
            owned.head? != some objectId && !bigs.contains objectId && owned.contains objectId &&
              checkOwnedBigIncOn context contract moduleCall boxes projects run bigs spare fuel
                (owned.erase objectId) [] next)) ||
        run spare owned borrowed (.dec objectId count check persistent objects next)
  | spare, fuel + 1, owned, borrowed, .inc objectId count check persistent next =>
      (!persistent && 0 < count && count ≤ spare && count ≤ 0x10000 &&
          (owned.contains objectId || borrowed.contains objectId) &&
          checkOwnedBigIncOn context contract moduleCall boxes projects run bigs (spare - count)
            fuel (List.replicate count objectId ++ owned) borrowed next) ||
        run spare owned borrowed (.inc objectId count check persistent next)
  | spare, fuel + 1, owned, borrowed,
      .cases (.mk typeName resultType discriminant ⟨alternatives⟩) =>
      ((match context.localType discriminant with
          | some type =>
              match SemanticBridge.caseAlternativesUseSwitch alternatives with
              | true =>
                  match Direct.ofImpureType? type with
                  | some .uint8 => true
                  | _ => false
              | false => isConstType ``UInt8 type
          | none => false) &&
          alternatives.all fun alternative =>
            (match Direct.emitJoinPoints context alternative.getCode with
              | .ok [] => true
              | _ => false) &&
              checkOwnedBigIncOn context contract moduleCall boxes projects run bigs spare fuel
                owned borrowed alternative.getCode) ||
        run spare owned borrowed (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))
  | spare, _, owned, borrowed, code => run spare owned borrowed code

/-- `checkOwnedBigOn context contract moduleCall boxes projects run bigs fuel owned borrowed
code`: `checkOwnedBigIncOn` with no room for increments (`spare` 0): within
`fuel` steps, `code` is `let y := f xs; return y` of a `let` that `moduleCall owned` accepts, a
`let` that `contract` accepts, of a `Nat` literal or (when `boxes`) of a value that lowers to
`lean_box(index)` (`boxedScalarLet`), to a local named by no owned or borrowed local, before an
accepted body, (when `projects`) a `let y := x.i` of a field of an owned or borrowed local `x` in
an object type (`ownedBigProjectionLet`), to a local named by no owned local and no local of
`bigs`, before a body accepted with `y` borrowed, (when `projects`) a `let y := x.i` of a field of
any other local `x` in an object type (`ownedBigFieldLet`), to a local named by no owned or
borrowed local and no local of `bigs`, before a body accepted on the same locals, a nonpersistent
`dec x 1 c false none` of the owned local `x` heading `owned` before a body accepted on the other
owned locals and no borrowed local, or of a local `x` of `bigs` before a body accepted on the same
locals, or of another owned local `x` outside `bigs` before a body accepted on the owned locals
without one copy of `x` and no borrowed local, a `cases` on a `UInt8` local whose alternatives emit
no join points and are accepted on the same locals, or a body that `run` accepts. So the `inc`
branch of the check takes no `inc`; a body that `run` accepts may hold increments: bounding them is
the obligation of `run`, the premise `runSound` of `checkOwnedBigIncOn_sound_within`. -/
def checkOwnedBigOn (context : Direct.Context)
    (contract : LetDecl .impure → Code .impure → Bool)
    (moduleCall : List FVarId → LetDecl .impure → Bool) (boxes projects : Bool)
    (run : List FVarId → List FVarId → Code .impure → Bool) (bigs : List FVarId) :
    Nat → List FVarId → List FVarId → Code .impure → Bool :=
  checkOwnedBigIncOn context contract moduleCall boxes projects (fun _ => run) bigs 0

/-- `checkOwnedBigWith context contract moduleCall boxes run bigs fuel owned borrowed code`:
within `fuel` steps, `code` is `let y := f xs; return y` of a `let` that `moduleCall owned`
accepts, a `let` that `contract` accepts, of a `Nat` literal or (when `boxes`) of a value that
lowers to `lean_box(index)` (`boxedScalarLet`), to a local named by no owned or borrowed local,
before an accepted body, a nonpersistent `dec x 1 c false none` of the owned local `x` heading
`owned` before a body accepted on the other owned locals and no borrowed local, or of a local `x` of
`bigs` before a body accepted on the same locals, or of another owned local `x` outside `bigs`
before a body accepted on the owned locals without one copy of `x` and no borrowed local, a `cases`
on a `UInt8` local whose alternatives emit no join points and are accepted on the same locals, or a
body that `run` accepts: `checkOwnedBigOn` with no projections. -/
def checkOwnedBigWith (context : Direct.Context)
    (contract : LetDecl .impure → Code .impure → Bool)
    (moduleCall : List FVarId → LetDecl .impure → Bool) (boxes : Bool)
    (run : List FVarId → List FVarId → Code .impure → Bool) (bigs : List FVarId) :
    Nat → List FVarId → List FVarId → Code .impure → Bool :=
  checkOwnedBigOn context contract moduleCall boxes false run bigs

/-- `checkOwnedBigIncOn` with field projections accepts every body that it accepts without them,
at every room for increments. -/
theorem checkOwnedBigIncOn_of_false {context : Direct.Context}
    {contract : LetDecl .impure → Code .impure → Bool}
    {moduleCall : List FVarId → LetDecl .impure → Bool} {boxes : Bool} (projects : Bool)
    {run : Nat → List FVarId → List FVarId → Code .impure → Bool} {bigs : List FVarId} :
    ∀ {spare fuel : Nat} {owned borrowed : List FVarId} {code : Code .impure},
      checkOwnedBigIncOn context contract moduleCall boxes false run bigs spare fuel owned borrowed
          code = true →
        checkOwnedBigIncOn context contract moduleCall boxes projects run bigs spare fuel owned
          borrowed code = true
  | _, 0, _, _, _, checked => checked
  | spare, fuel + 1, owned, borrowed, code, checked => by
      have step := fun {spare : Nat} =>
        @checkOwnedBigIncOn_of_false context contract moduleCall boxes projects run bigs spare fuel
      cases code with
      | «let» declaration next =>
          simp only [checkOwnedBigIncOn, Bool.false_and, Bool.or_false, Bool.or_eq_true,
            Bool.and_eq_true] at checked ⊢
          rcases checked with (call | ⟨front, nextChecked⟩) | tail
          · exact Or.inl (Or.inl (Or.inl (Or.inl call)))
          · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨front, step nextChecked⟩)))
          · exact Or.inr tail
      | dec objectId count check persistent objects next =>
          cases owned with
          | nil =>
              simp only [checkOwnedBigIncOn, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true]
                at checked ⊢
              rcases checked with ⟨front, ⟨big, nextChecked⟩ | ⟨other, nextChecked⟩⟩ | tail
              · exact Or.inl ⟨front, Or.inl ⟨big, step nextChecked⟩⟩
              · exact Or.inl ⟨front, Or.inr ⟨other, step nextChecked⟩⟩
              · exact Or.inr tail
          | cons head rest =>
              simp only [checkOwnedBigIncOn, Bool.or_eq_true, Bool.and_eq_true] at checked ⊢
              rcases checked with
                ⟨front, (⟨same, nextChecked⟩ | ⟨big, nextChecked⟩) | ⟨other, nextChecked⟩⟩ | tail
              · exact Or.inl ⟨front, Or.inl (Or.inl ⟨same, step nextChecked⟩)⟩
              · exact Or.inl ⟨front, Or.inl (Or.inr ⟨big, step nextChecked⟩)⟩
              · exact Or.inl ⟨front, Or.inr ⟨other, step nextChecked⟩⟩
              · exact Or.inr tail
      | inc objectId count check persistent next =>
          simp only [checkOwnedBigIncOn, Bool.or_eq_true, Bool.and_eq_true] at checked ⊢
          rcases checked with ⟨front, nextChecked⟩ | tail
          · exact Or.inl ⟨front, step nextChecked⟩
          · exact Or.inr tail
      | cases cases =>
          rcases cases with ⟨typeName, resultType, discriminant, ⟨alternatives⟩⟩
          simp only [checkOwnedBigIncOn, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true]
            at checked ⊢
          rcases checked with ⟨typed, accepted⟩ | tail
          · exact Or.inl ⟨typed, fun alternative member =>
              ⟨(accepted alternative member).1, step (accepted alternative member).2⟩⟩
          · exact Or.inr tail
      | _ => exact checked

/-- `checkOwnedBigOn` with field projections accepts every body that it accepts without them:
`checkOwnedBigIncOn_of_false` with no room for increments. -/
theorem checkOwnedBigOn_of_false {context : Direct.Context}
    {contract : LetDecl .impure → Code .impure → Bool}
    {moduleCall : List FVarId → LetDecl .impure → Bool} {boxes : Bool} (projects : Bool)
    {run : List FVarId → List FVarId → Code .impure → Bool} {bigs : List FVarId} :
    ∀ {fuel : Nat} {owned borrowed : List FVarId} {code : Code .impure},
      checkOwnedBigOn context contract moduleCall boxes false run bigs fuel owned borrowed code =
          true →
        checkOwnedBigOn context contract moduleCall boxes projects run bigs fuel owned borrowed
          code = true :=
  fun checked => checkOwnedBigIncOn_of_false projects (spare := 0) checked

/-- `checkOwnedBigOn` at the run test `run 0` is `checkOwnedBigIncOn` at the run test `run` with no
room for increments: with no room the check reads its run test only at the room `0` (an `inc`
needs `0 < n ≤ 0`). It holds for every run test, fuel, owned and borrowed locals and body. -/
theorem checkOwnedBigOn_eq_incOn {context : Direct.Context}
    {contract : LetDecl .impure → Code .impure → Bool}
    {moduleCall : List FVarId → LetDecl .impure → Bool} {boxes projects : Bool}
    (run : Nat → List FVarId → List FVarId → Code .impure → Bool) (bigs : List FVarId) :
    ∀ (fuel : Nat) (owned borrowed : List FVarId) (code : Code .impure),
      checkOwnedBigOn context contract moduleCall boxes projects (run 0) bigs fuel owned borrowed
          code =
        checkOwnedBigIncOn context contract moduleCall boxes projects run bigs 0 fuel owned
          borrowed code
  | 0, _, _, _ => rfl
  | fuel + 1, owned, borrowed, code => by
      have step := checkOwnedBigOn_eq_incOn (context := context) (contract := contract)
        (moduleCall := moduleCall) (boxes := boxes) (projects := projects) run bigs fuel
      simp only [checkOwnedBigOn] at step ⊢
      cases code with
      | «let» declaration next => simp only [checkOwnedBigIncOn, step]
      | dec objectId count check persistent objects next =>
          cases owned <;> simp only [checkOwnedBigIncOn, step]
      | inc objectId count check persistent next =>
          simp only [checkOwnedBigIncOn, Nat.zero_sub, step]
      | cases cases =>
          rcases cases with ⟨typeName, resultType, discriminant, ⟨alternatives⟩⟩
          simp only [checkOwnedBigIncOn, step]
      | _ => rfl

/-- `checkOwnedBig context contract moduleCall run bigs fuel owned borrowed code`: within `fuel`
steps, `code` is `let y := f xs; return y` of a `let` that `moduleCall` accepts, a `let` that
`contract` accepts or of a `Nat` literal, to a local named by no owned or borrowed local, before
an accepted body, a nonpersistent `dec x 1 c false none` of the owned local `x` heading `owned`
before a body accepted on the other owned locals and no borrowed local, or of a local `x` of `bigs`
before a body accepted on the same locals, or of another owned local `x` outside `bigs` before a
body accepted on the owned locals without one copy of `x` and no borrowed local, a `cases` on a
`UInt8` local whose alternatives emit no join points and are accepted on the same locals, or a body
that `run` accepts: `checkOwnedBigWith` at a module test that does not look at the owned locals and
no boxed scalars. -/
def checkOwnedBig (context : Direct.Context)
    (contract : LetDecl .impure → Code .impure → Bool)
    (moduleCall : LetDecl .impure → Bool)
    (run : List FVarId → List FVarId → Code .impure → Bool) (bigs : List FVarId) :
    Nat → List FVarId → List FVarId → Code .impure → Bool :=
  checkOwnedBigWith context contract (fun _ => moduleCall) false run bigs

/-- Soundness of `checkOwnedBigIncOn` at a run class `Run`, within a property `R` of bodies that
passes from a `let`, a `dec` and (when `0 < budget`) an `inc` to the rest and from a `cases` to its
arms (`letNext`, `decNext`, `incNext`, `armsNext`): a body with `R` that it accepts with room
`spare ≤ budget` for increments is `OwnedBigReadyWith` at `Run` at the headroom
`headroom + spare`, when for every `spare ≤ budget` `run spare` is sound at `headroom + spare` on
the bodies with `R` (`runSound`), every `let y := f xs; return y` of a `let` that
`moduleCall owned` accepts is ready on the owned locals `owned` (`moduleCallSound`) and the calls
refine (`calls`), the profile has the header of `lean_box` when `boxes` holds (`boxHeader`), the
projection identifiers are those of the generated-main inline header and the program has the
generated-main certificate and composites when `projects` holds (`projectsReady`), the profile has
the ownership header, the target is LP64 and `extra` is kept by increments when `0 < budget`
(`increments`), and the other premises of `checkOwnedBig_sound` hold. An increment is
`OwnedBigReadyWith.increment` at `headroom + (spare - n) + n`; a projection `let` is
`OwnedBigReadyWith.projection` or `OwnedBigReadyWith.untrackedProjection`; a decrement of an owned
local that does not head the owned locals is `OwnedBigReadyWith.decOwned` after
`OwnedBigReadyWith.perm` (`List.perm_cons_erase`). -/
theorem checkOwnedBigIncOn_sound_within
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
    {returnType : Expr} {caller : Clight.Function} {finalHeadroom : Nat}
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
    {extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {bigs : List FVarId} {Run : Nat → List FVarId → List FVarId → Code .impure → Prop}
    {headroom budget : Nat}
    {contract : LetDecl .impure → Code .impure → Bool}
    {moduleCall : List FVarId → LetDecl .impure → Bool} {boxes projects : Bool}
    {run : Nat → List FVarId → List FVarId → Code .impure → Bool}
    {R : Code .impure → Prop}
    (letNext : ∀ declaration next, R (.let declaration next) → R next)
    (decNext : ∀ objectId count check persistent objects next,
      R (.dec objectId count check persistent objects next) → R next)
    (armsNext : ∀ typeName resultType discriminant alternatives,
      R (.cases (.mk typeName resultType discriminant ⟨alternatives⟩)) →
        ∀ alternative ∈ alternatives, R alternative.getCode)
    (incNext : 0 < budget → ∀ objectId count check persistent next,
      R (.inc objectId count check persistent next) → R next)
    (runSound : ∀ spare, spare ≤ budget → ∀ owned borrowed code, R code →
      run spare owned borrowed code = true →
        OwnedBigReadyWith certified program runtime projectionIds primitives directContext
          returnType caller finalHeadroom P functions extra bigs Run (headroom + spare) owned
          borrowed code)
    (moduleCallSound : ∀ spare, spare ≤ budget → ∀ owned borrowed declaration,
      moduleCall owned declaration = true →
        OwnedBigReadyWith certified program runtime projectionIds primitives directContext
          returnType caller finalHeadroom P functions extra bigs Run (headroom + spare) owned
          borrowed (.let declaration (.return declaration.fvarId)))
    {base :
      Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (calls : ∀ spare, spare ≤ budget → ∀ owned borrowed,
      CallsRefineAt (WithCounts (headroom + spare) fun allocation state memory =>
          (CertiLean.Runtime.OwnedLocalsReady owned borrowed state ∧ state.DropsBig bigs) ∧
            extra allocation state memory)
        program runtime projectionIds P functions base)
    (contractLet : ∀ declaration next, contract declaration next = true →
      ∃ call : ContractLet program directContext caller functions P primitives declaration next,
        ∀ arguments state finalState result,
          primitives.call call.target.name arguments state finalState result →
            base call.target.name arguments state finalState result)
    (literals :
      (∃ functionDeclaration : Decl .impure, directContext = {
          resolved.context runtimeBoundary with
          currentFunction := functionDeclaration.name
          currentParameters := functionDeclaration.params }) ∧
        CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64 ∧
        Nonempty
          (Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context
            runtimeHeader))
    (decrements :
      RefCountRuntimeLayer.Includes runtime ∧
        CertiLean.Runtime.DecrementRefinement primitives ∧
        Nonempty
          (OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
            runtimeHeader))
    (ties :
      ∃ ghost : MpzGhost,
        ∀ {allocation : BlockAllocation} {source : CertiLean.Runtime.State}
          {memory : Memory.State},
          extra allocation source memory → ghost.headed.Ties allocation source.heap memory)
    (boxHeader :
      boxes = true →
        Nonempty
          (Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader))
    (projectsReady :
      projects = true →
        projectionIds = Program.GeneratedMainInlineHeader.identifiers.projection ∧
          Nonempty (GeneratedMain.Clight1Execution.EmittedProgram.Certificate program) ∧
          program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (increments : 0 < budget →
      Nonempty
          (OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
            runtimeHeader) ∧
        directContext.target = Surface.TargetModel.lp64 ∧ KeepsIncrementZero extra) :
    ∀ {spare fuel : Nat} {owned borrowed : List FVarId} {code : Code .impure}, spare ≤ budget →
      R code →
        checkOwnedBigIncOn directContext contract moduleCall boxes projects run bigs spare fuel
            owned borrowed code = true →
          OwnedBigReadyWith certified program runtime projectionIds primitives directContext
            returnType caller finalHeadroom P functions extra bigs Run (headroom + spare) owned
            borrowed code
  | _, 0, owned, borrowed, code, le, holds, checked => by
      exact runSound _ le _ _ _ holds (by simpa [checkOwnedBigIncOn] using checked)
  | spare, fuel + 1, owned, borrowed, code, le, holds, checked => by
      cases code with
      | «let» declaration next =>
          simp only [checkOwnedBigIncOn, Bool.or_eq_true, Bool.and_eq_true] at checked
          rcases checked with
            (((call | ⟨⟨⟨(accepted | natural) | ⟨boxed, boxedValue⟩, fresh⟩, freshBorrowed⟩,
              nextChecked⟩) |
              ⟨⟨⟨⟨projected, projection⟩, freshOwned⟩, freshBigs⟩, nextChecked⟩) |
              ⟨⟨⟨⟨⟨⟨fielded, _⟩, field⟩, freshOwned⟩, freshBorrowed⟩, freshBigs⟩,
                nextChecked⟩) | tail
          · split at call
            · rename_i fvarId
              simp only [Bool.and_eq_true, beq_iff_eq] at call
              obtain ⟨same, accepted⟩ := call
              subst same
              exact moduleCallSound _ le owned borrowed declaration accepted
            · cases call
          · obtain ⟨call, contained⟩ := contractLet declaration next accepted
            exact .contractLet call
              (fun arguments state finalState result typed =>
                calls _ le owned borrowed _ arguments state finalState result
                  ⟨typed.1, contained arguments state finalState result typed.2⟩)
              (fun other member => by
                have differs := List.all_eq_true.mp fresh other member
                simpa using differs)
              (fun other member => by
                have differs := List.all_eq_true.mp freshBorrowed other member
                simpa using differs)
              (checkOwnedBigIncOn_sound_within letNext decNext armsNext incNext runSound
                moduleCallSound calls contractLet literals decrements ties boxHeader projectsReady
                increments le (letNext _ _ holds) nextChecked)
          · obtain ⟨⟨functionDeclaration, directContext_eq⟩, literalRefinement, ⟨literalHeader⟩⟩ :=
              id literals
            obtain ⟨_, valueShape, range, objectType⟩ := JoinBodyReady.naturalValue_sound natural
            exact .natural directContext_eq literalHeader literalRefinement valueShape range
              objectType
              (fun other member => by
                have differs := List.all_eq_true.mp fresh other member
                simpa using differs)
              (fun other member => by
                have differs := List.all_eq_true.mp freshBorrowed other member
                simpa using differs)
              (checkOwnedBigIncOn_sound_within letNext decNext armsNext incNext runSound
                moduleCallSound calls contractLet literals decrements ties boxHeader projectsReady
                increments le (letNext _ _ holds) nextChecked)
          · obtain ⟨⟨functionDeclaration, directContext_eq⟩, literalRefinement, _⟩ := id literals
            obtain ⟨header⟩ := boxHeader boxed
            obtain ⟨⟨index, valueShape, fit⟩, objectType⟩ := boxedScalarLet_sound boxedValue
            exact .boxedScalar directContext_eq header literalRefinement valueShape fit objectType
              (fun other member => by
                have differs := List.all_eq_true.mp fresh other member
                simpa using differs)
              (fun other member => by
                have differs := List.all_eq_true.mp freshBorrowed other member
                simpa using differs)
              (checkOwnedBigIncOn_sound_within letNext decNext armsNext incNext runSound
                moduleCallSound calls contractLet literals decrements ties boxHeader projectsReady
                increments le (letNext _ _ holds) nextChecked)
          · obtain ⟨projectionIds_eq, ⟨certificate⟩, composites_eq⟩ := projectsReady projected
            obtain ⟨index, objectId, valueShape, objectType, source⟩ :=
              ownedBigProjectionLet_sound projection
            exact .projection projectionIds_eq certificate composites_eq valueShape objectType
              source
              (fun other member => by
                have differs := List.all_eq_true.mp freshOwned other member
                simpa using differs)
              (fun other member => by
                have differs := List.all_eq_true.mp freshBigs other member
                simpa using differs)
              (checkOwnedBigIncOn_sound_within letNext decNext armsNext incNext runSound
                moduleCallSound calls contractLet literals decrements ties boxHeader projectsReady
                increments le (letNext _ _ holds) nextChecked)
          · obtain ⟨projectionIds_eq, ⟨certificate⟩, composites_eq⟩ := projectsReady fielded
            obtain ⟨index, objectId, valueShape, objectType⟩ := ownedBigFieldLet_sound field
            exact .untrackedProjection projectionIds_eq certificate composites_eq valueShape
              objectType
              (fun other member => by
                have differs := List.all_eq_true.mp freshOwned other member
                simpa using differs)
              (fun other member => by
                have differs := List.all_eq_true.mp freshBorrowed other member
                simpa using differs)
              (fun other member => by
                have differs := List.all_eq_true.mp freshBigs other member
                simpa using differs)
              (checkOwnedBigIncOn_sound_within letNext decNext armsNext incNext runSound
                moduleCallSound calls contractLet literals decrements ties boxHeader projectsReady
                increments le (letNext _ _ holds) nextChecked)
          · exact runSound _ le _ _ _ holds tail
      | dec objectId count check persistent objects next =>
          cases persistent with
          | true =>
              simp only [checkOwnedBigIncOn, Bool.not_true, Bool.false_and,
                Bool.false_or] at checked
              exact runSound _ le _ _ _ holds checked
          | false =>
              simp only [checkOwnedBigIncOn, Bool.not_false, Bool.true_and, Bool.or_eq_true,
                Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at checked
              rcases checked with
                ⟨⟨one, none_eq⟩, (headed | ⟨member, nextChecked⟩) |
                  ⟨⟨⟨_, _⟩, contained⟩, nextChecked⟩⟩ | tail
              · subst one
                subst none_eq
                obtain ⟨includes, decrementRefinement, ⟨header⟩⟩ := id decrements
                cases owned with
                | nil => cases headed
                | cons head rest =>
                    simp only [Bool.and_eq_true, beq_iff_eq] at headed
                    obtain ⟨same, nextChecked⟩ := headed
                    subst same
                    exact .decOwned includes decrementRefinement header
                      (checkOwnedBigIncOn_sound_within letNext decNext armsNext incNext runSound
                        moduleCallSound calls contractLet literals decrements ties boxHeader
                        projectsReady increments le (decNext _ _ _ _ _ _ holds) nextChecked)
              · subst one
                subst none_eq
                obtain ⟨includes, decrementRefinement, ⟨header⟩⟩ := id decrements
                obtain ⟨ghost, ghostTies⟩ := id ties
                exact .decBig includes decrementRefinement header (List.contains_iff_mem.1 member)
                  ghostTies
                  (checkOwnedBigIncOn_sound_within letNext decNext armsNext incNext runSound
                    moduleCallSound calls contractLet literals decrements ties boxHeader
                    projectsReady increments le (decNext _ _ _ _ _ _ holds) nextChecked)
              · subst one
                subst none_eq
                obtain ⟨includes, decrementRefinement, ⟨header⟩⟩ := id decrements
                exact .perm (List.perm_cons_erase (List.contains_iff_mem.1 contained))
                  (.decOwned includes decrementRefinement header
                    (checkOwnedBigIncOn_sound_within letNext decNext armsNext incNext runSound
                      moduleCallSound calls contractLet literals decrements ties boxHeader
                      projectsReady increments le (decNext _ _ _ _ _ _ holds) nextChecked))
              · exact runSound _ le _ _ _ holds tail
      | inc objectId count check persistent next =>
          cases persistent with
          | true =>
              simp only [checkOwnedBigIncOn, Bool.not_true, Bool.false_and, Bool.false_or]
                at checked
              exact runSound _ le _ _ _ holds checked
          | false =>
              simp only [checkOwnedBigIncOn, Bool.not_false, Bool.true_and, Bool.or_eq_true,
                Bool.and_eq_true, decide_eq_true_eq] at checked
              rcases checked with ⟨⟨⟨⟨positive, fits⟩, small⟩, source⟩, nextChecked⟩ | tail
              · obtain ⟨⟨header⟩, directTarget, extraIncrement⟩ := increments (by omega)
                rw [show headroom + spare = headroom + (spare - count) + count by omega]
                exact .increment (id decrements).1 header directTarget small
                  (source.imp List.contains_iff_mem.1 List.contains_iff_mem.1) extraIncrement
                  (checkOwnedBigIncOn_sound_within letNext decNext armsNext incNext runSound
                    moduleCallSound calls contractLet literals decrements ties boxHeader
                    projectsReady increments (Nat.le_trans (Nat.sub_le _ _) le)
                    (incNext (by omega) _ _ _ _ _ holds) nextChecked)
              · exact runSound _ le _ _ _ holds tail
      | cases cases =>
          obtain ⟨typeName, resultType, discriminant, ⟨alternatives⟩⟩ := cases
          simp only [checkOwnedBigIncOn, Bool.or_eq_true, Bool.and_eq_true,
            List.all_eq_true] at checked
          rcases checked with ⟨discriminantChecked, armsChecked⟩ | tail
          · have armsReady : ∀ alternative ∈ alternatives,
                OwnedBigReadyWith certified program runtime projectionIds primitives
                  directContext returnType caller finalHeadroom P functions extra bigs Run
                  (headroom + spare) owned borrowed alternative.getCode :=
                fun alternative member =>
              checkOwnedBigIncOn_sound_within letNext decNext armsNext incNext runSound
                moduleCallSound calls contractLet literals decrements ties boxHeader projectsReady
                increments le (armsNext _ _ _ _ holds alternative member)
                (armsChecked alternative member).2
            have joinPoints : ∀ alternative ∈ alternatives,
                Direct.emitJoinPoints directContext alternative.getCode = .ok [] := by
              intro alternative member
              have empty := (armsChecked alternative member).1
              split at empty
              · assumption
              · cases empty
            split at discriminantChecked
            · rename_i type lookup
              split at discriminantChecked
              · rename_i route
                split at discriminantChecked
                · rename_i uint8
                  exact .scalarSwitch route lookup uint8 joinPoints armsReady
                · cases discriminantChecked
              · rename_i route
                have uint8 := eq_of_isConstType discriminantChecked
                subst uint8
                exact .scalarIf lookup route joinPoints armsReady
            · cases discriminantChecked
          · exact runSound _ le _ _ _ holds tail
      | _ => exact runSound _ le _ _ _ holds checked

/-- Soundness of `checkOwnedBigOn` at a run class `Run`, within a property `R` of bodies that
passes from a `let` and a `dec` to the rest and from a `cases` to its arms (`letNext`, `decNext`,
`armsNext`): a body with `R` that it accepts is `OwnedBigReadyWith` at `Run`, when `run` is sound
on the bodies with `R` (`runSound`), every `let y := f xs; return y` of a `let` that
`moduleCall owned` accepts is ready on the owned locals `owned` (`moduleCallSound`), the profile
has the header of `lean_box` when `boxes` holds (`boxHeader`), the projection identifiers are
those of the generated-main inline header and the program has the generated-main certificate and
composites when `projects` holds (`projectsReady`), and the other premises of
`checkOwnedBig_sound` hold. A projection `let` is `OwnedBigReadyWith.projection` or
`OwnedBigReadyWith.untrackedProjection`; a decrement of an owned local that does not head the owned
locals is `OwnedBigReadyWith.decOwned` after `OwnedBigReadyWith.perm` (`List.perm_cons_erase`):
`checkOwnedBigIncOn_sound_within` with no room for increments. -/
theorem checkOwnedBigOn_sound_within
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
    {returnType : Expr} {caller : Clight.Function} {finalHeadroom : Nat}
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
    {extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {bigs : List FVarId} {Run : Nat → List FVarId → List FVarId → Code .impure → Prop}
    {headroom : Nat}
    {contract : LetDecl .impure → Code .impure → Bool}
    {moduleCall : List FVarId → LetDecl .impure → Bool} {boxes projects : Bool}
    {run : List FVarId → List FVarId → Code .impure → Bool}
    {R : Code .impure → Prop}
    (letNext : ∀ declaration next, R (.let declaration next) → R next)
    (decNext : ∀ objectId count check persistent objects next,
      R (.dec objectId count check persistent objects next) → R next)
    (armsNext : ∀ typeName resultType discriminant alternatives,
      R (.cases (.mk typeName resultType discriminant ⟨alternatives⟩)) →
        ∀ alternative ∈ alternatives, R alternative.getCode)
    (runSound : ∀ owned borrowed code, R code → run owned borrowed code = true →
      OwnedBigReadyWith certified program runtime projectionIds primitives directContext
        returnType caller finalHeadroom P functions extra bigs Run headroom owned borrowed code)
    (moduleCallSound : ∀ owned borrowed declaration, moduleCall owned declaration = true →
      OwnedBigReadyWith certified program runtime projectionIds primitives directContext
        returnType caller finalHeadroom P functions extra bigs Run headroom owned borrowed
        (.let declaration (.return declaration.fvarId)))
    {base :
      Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (calls : ∀ owned borrowed, CallsRefineAt (WithCounts headroom fun allocation state memory =>
        (CertiLean.Runtime.OwnedLocalsReady owned borrowed state ∧ state.DropsBig bigs) ∧
          extra allocation state memory)
      program runtime projectionIds P functions base)
    (contractLet : ∀ declaration next, contract declaration next = true →
      ∃ call : ContractLet program directContext caller functions P primitives declaration next,
        ∀ arguments state finalState result,
          primitives.call call.target.name arguments state finalState result →
            base call.target.name arguments state finalState result)
    (literals :
      (∃ functionDeclaration : Decl .impure, directContext = {
          resolved.context runtimeBoundary with
          currentFunction := functionDeclaration.name
          currentParameters := functionDeclaration.params }) ∧
        CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64 ∧
        Nonempty
          (Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context
            runtimeHeader))
    (decrements :
      RefCountRuntimeLayer.Includes runtime ∧
        CertiLean.Runtime.DecrementRefinement primitives ∧
        Nonempty
          (OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
            runtimeHeader))
    (ties :
      ∃ ghost : MpzGhost,
        ∀ {allocation : BlockAllocation} {source : CertiLean.Runtime.State}
          {memory : Memory.State},
          extra allocation source memory → ghost.headed.Ties allocation source.heap memory)
    (boxHeader :
      boxes = true →
        Nonempty
          (Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader))
    (projectsReady :
      projects = true →
        projectionIds = Program.GeneratedMainInlineHeader.identifiers.projection ∧
          Nonempty (GeneratedMain.Clight1Execution.EmittedProgram.Certificate program) ∧
          program.composites = GeneratedMain.Clight1Execution.Layout.composites) :
    ∀ {fuel : Nat} {owned borrowed : List FVarId} {code : Code .impure}, R code →
      checkOwnedBigOn directContext contract moduleCall boxes projects run bigs fuel owned borrowed
          code = true →
        OwnedBigReadyWith certified program runtime projectionIds primitives directContext
          returnType caller finalHeadroom P functions extra bigs Run headroom owned borrowed code :=
  fun holds checked =>
    checkOwnedBigIncOn_sound_within (headroom := headroom) (budget := 0) letNext decNext armsNext
      (fun positive => absurd positive (Nat.lt_irrefl 0))
      (fun spare le => by obtain rfl := Nat.le_zero.mp le; exact runSound)
      (fun spare le => by obtain rfl := Nat.le_zero.mp le; exact moduleCallSound)
      (fun spare le => by obtain rfl := Nat.le_zero.mp le; exact calls)
      contractLet literals decrements ties boxHeader projectsReady
      (fun positive => absurd positive (Nat.lt_irrefl 0)) (Nat.le_refl 0) holds checked

/-- Soundness of `checkOwnedBig` within a property `R` of bodies that passes from a `let` and a
`dec` to the rest and from a `cases` to its arms (`letNext`, `decNext`, `armsNext`): a body with
`R` that it accepts is `OwnedBigReady`, when `run` is sound on the bodies with `R` (`runSound`)
and the other premises of `checkOwnedBig_sound` hold: `checkOwnedBigOn_sound_within` with no
boxed scalars and no field projections. -/
theorem checkOwnedBig_sound_within
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
    {returnType : Expr} {caller : Clight.Function} {finalHeadroom : Nat}
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
    {extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {bigs : List FVarId} {headroom : Nat}
    {contract : LetDecl .impure → Code .impure → Bool}
    {moduleCall : LetDecl .impure → Bool}
    {run : List FVarId → List FVarId → Code .impure → Bool}
    {R : Code .impure → Prop}
    (letNext : ∀ declaration next, R (.let declaration next) → R next)
    (decNext : ∀ objectId count check persistent objects next,
      R (.dec objectId count check persistent objects next) → R next)
    (armsNext : ∀ typeName resultType discriminant alternatives,
      R (.cases (.mk typeName resultType discriminant ⟨alternatives⟩)) →
        ∀ alternative ∈ alternatives, R alternative.getCode)
    (runSound : ∀ owned borrowed code, R code → run owned borrowed code = true →
      OwnedBigReady certified program runtime projectionIds primitives directContext returnType
        caller finalHeadroom P functions extra bigs headroom owned borrowed code)
    (moduleCallSound : ∀ owned borrowed declaration, moduleCall declaration = true →
      OwnedBigReady certified program runtime projectionIds primitives directContext returnType
        caller finalHeadroom P functions extra bigs headroom owned borrowed
        (.let declaration (.return declaration.fvarId)))
    {base :
      Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (calls : ∀ owned borrowed, CallsRefineAt (WithCounts headroom fun allocation state memory =>
        (CertiLean.Runtime.OwnedLocalsReady owned borrowed state ∧ state.DropsBig bigs) ∧
          extra allocation state memory)
      program runtime projectionIds P functions base)
    (contractLet : ∀ declaration next, contract declaration next = true →
      ∃ call : ContractLet program directContext caller functions P primitives declaration next,
        ∀ arguments state finalState result,
          primitives.call call.target.name arguments state finalState result →
            base call.target.name arguments state finalState result)
    (literals :
      (∃ functionDeclaration : Decl .impure, directContext = {
          resolved.context runtimeBoundary with
          currentFunction := functionDeclaration.name
          currentParameters := functionDeclaration.params }) ∧
        CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64 ∧
        Nonempty
          (Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context
            runtimeHeader))
    (decrements :
      RefCountRuntimeLayer.Includes runtime ∧
        CertiLean.Runtime.DecrementRefinement primitives ∧
        Nonempty
          (OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
            runtimeHeader))
    (ties :
      ∃ ghost : MpzGhost,
        ∀ {allocation : BlockAllocation} {source : CertiLean.Runtime.State}
          {memory : Memory.State},
          extra allocation source memory → ghost.headed.Ties allocation source.heap memory)
    {fuel : Nat} {owned borrowed : List FVarId} {code : Code .impure} (holds : R code)
    (checked :
      checkOwnedBig directContext contract moduleCall run bigs fuel owned borrowed code = true) :
    OwnedBigReady certified program runtime projectionIds primitives directContext returnType
      caller finalHeadroom P functions extra bigs headroom owned borrowed code :=
  checkOwnedBigOn_sound_within (moduleCall := fun _ => moduleCall) (boxes := false)
    (projects := false) letNext decNext armsNext runSound
    (fun owned borrowed declaration => moduleCallSound owned borrowed declaration) calls contractLet
    literals decrements ties (fun no => nomatch no) (fun no => nomatch no) holds checked

/-- Soundness of `checkOwnedBig`: a body that it accepts in the direct context is `OwnedBigReady`
at `extra` and a headroom, when `run` is sound for `OwnedBigReady` (`runSound`), every
`let y := f xs; return y` of a `let` that `moduleCall` accepts is `OwnedBigReady` on every owned
and borrowed locals (`moduleCallSound`), the calls of a call relation `base` refine under the
counts, the fact and `extra` on every owned and borrowed locals (`calls`), every `let` that
`contract` accepts is a `ContractLet` whose primitive calls are calls of `base`
(`contractLet`), the function declaration of the direct context, the literal steps and the
literal header certificate (`literals`) are given for the literal `let`s, the runtime layer, the
decrement steps and the decrement header certificate (`decrements`) for the `dec`s, and every
state of `extra` ties its heap to the headed ghost of a ghost (`ties`) for the `dec`s of `bigs`.
At `base = primitives.call` the containment is the identity. -/
theorem checkOwnedBig_sound
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
    {returnType : Expr} {caller : Clight.Function} {finalHeadroom : Nat}
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
    {extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {bigs : List FVarId} {headroom : Nat}
    {contract : LetDecl .impure → Code .impure → Bool}
    {moduleCall : LetDecl .impure → Bool}
    {run : List FVarId → List FVarId → Code .impure → Bool}
    (runSound : ∀ owned borrowed code, run owned borrowed code = true →
      OwnedBigReady certified program runtime projectionIds primitives directContext returnType
        caller finalHeadroom P functions extra bigs headroom owned borrowed code)
    (moduleCallSound : ∀ owned borrowed declaration, moduleCall declaration = true →
      OwnedBigReady certified program runtime projectionIds primitives directContext returnType
        caller finalHeadroom P functions extra bigs headroom owned borrowed
        (.let declaration (.return declaration.fvarId)))
    {base :
      Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (calls : ∀ owned borrowed, CallsRefineAt (WithCounts headroom fun allocation state memory =>
        (CertiLean.Runtime.OwnedLocalsReady owned borrowed state ∧ state.DropsBig bigs) ∧
          extra allocation state memory)
      program runtime projectionIds P functions base)
    (contractLet : ∀ declaration next, contract declaration next = true →
      ∃ call : ContractLet program directContext caller functions P primitives declaration next,
        ∀ arguments state finalState result,
          primitives.call call.target.name arguments state finalState result →
            base call.target.name arguments state finalState result)
    (literals :
      (∃ functionDeclaration : Decl .impure, directContext = {
          resolved.context runtimeBoundary with
          currentFunction := functionDeclaration.name
          currentParameters := functionDeclaration.params }) ∧
        CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64 ∧
        Nonempty
          (Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context
            runtimeHeader))
    (decrements :
      RefCountRuntimeLayer.Includes runtime ∧
        CertiLean.Runtime.DecrementRefinement primitives ∧
        Nonempty
          (OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
            runtimeHeader))
    (ties :
      ∃ ghost : MpzGhost,
        ∀ {allocation : BlockAllocation} {source : CertiLean.Runtime.State}
          {memory : Memory.State},
          extra allocation source memory → ghost.headed.Ties allocation source.heap memory) :
    ∀ {fuel : Nat} {owned borrowed : List FVarId} {code : Code .impure},
      checkOwnedBig directContext contract moduleCall run bigs fuel owned borrowed code = true →
        OwnedBigReady certified program runtime projectionIds primitives directContext returnType
          caller finalHeadroom P functions extra bigs headroom owned borrowed code :=
  fun checked =>
    checkOwnedBig_sound_within (R := fun _ => True) (fun _ _ _ => trivial)
      (fun _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial)
      (fun owned borrowed code _ => runSound owned borrowed code) moduleCallSound calls
      contractLet literals decrements ties trivial checked

/-- Calls that refine from the calls of `pre` refine from the calls of every stronger precondition
`pre'`. -/
theorem CallsRefineOn.mono
    {pre pre' : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    {calls :
      Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (refines : CallsRefineOn pre good program runtime projectionIds P functions calls)
    (stronger : ∀ name arguments state, pre' name arguments state → pre name arguments state) :
    CallsRefineOn pre' good program runtime projectionIds P functions calls :=
  fun name arguments state finalState result typed function mapped =>
    let ⟨kept, run⟩ := refines name arguments state finalState result typed function mapped
    ⟨kept, fun holds => run (stronger name arguments state holds)⟩

/-- **A module call that moves owned locals into the owned parameters of its callee.** A
`let y := f xs; return y` of a module call whose arguments `ownedCallArguments` accepts on the
owned locals `owned` is `OwnedBigReadyWith` at every run class `Run`, from the refinement of the
calls of the module from `ownedBigDropsArguments P owners bigsOf`
(`ownedBigDropsArguments_of_ownedCallArguments`). -/
theorem OwnedBigReady.callReturn_of_ownedCallArguments
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
    {returnType : Expr} {caller : Clight.Function} {finalHeadroom : Nat}
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
    {extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {bigs : List FVarId} {Run : Nat → List FVarId → List FVarId → Code .impure → Prop}
    {headroom : Nat} {owned borrowed : List FVarId}
    {declaration : LetDecl .impure} {ids : List FVarId} {owners : List Name}
    {bigsOf : Name → List FVarId}
    (refined :
      CallsRefineOn (ownedBigDropsArguments P owners bigsOf) (WithCounts headroom extra) program
        runtime projectionIds P functions primitives.call)
    (callLet : CallLet program directContext caller functions declaration)
    (notTail :
      Direct.isTailCall directContext (.let declaration (.return declaration.fvarId)) = false)
    (arguments_eq : callLet.arguments.toList = ids.map fun id => (.fvar id : Arg .impure))
    (parameterTypes :
      ∀ d ∈ P, d.name = callLet.name →
        CallParameterTypes directContext callLet.arguments.toList d.params.toList)
    (resultTyped :
      ∀ arguments state finalState result,
        primitives.call callLet.name arguments state finalState result →
          ModuleResultTyped P callLet.name result → GeneratedValueType result declaration.type)
    (checked :
      ownedCallArguments P owners bigsOf bigs owned callLet.name callLet.arguments = true)
    (ready : ReturnTypeReadiness.ReturnReady directContext returnType declaration.fvarId)
    (le : finalHeadroom ≤ headroom) :
    OwnedBigReadyWith certified program runtime projectionIds primitives directContext returnType
      caller finalHeadroom P functions extra bigs Run headroom owned borrowed
      (.let declaration (.return declaration.fvarId)) :=
  .callReturn (cost := 0) callLet notTail arguments_eq
    (OwnedBigReady.callReturnCalls_of_refinesOn
      (fact := fun state =>
        CertiLean.Runtime.OwnedLocalsReady owned borrowed state ∧ state.DropsBig bigs)
      refined callLet parameterTypes resultTyped
      fun holds evaluated =>
        ownedBigDropsArguments_of_ownedCallArguments checked holds.1 holds.2 evaluated)
    ready le

/-- `let y := f xs; return y` of a call of a module declaration `f` on locals `xs` (`ids`) whose
arguments `bigCallArguments P bigs` accepts is `OwnedBigReady` at the cost `0` on every owned and
borrowed locals, when the calls of `P` refine under the counts at `headroom` and `extra` from
`countedBigArguments P` (`refined`), the call is typed by the parameter types of the declarations
named as the callee (`parameterTypes`), its results have the declaration's type (`resultTyped`),
`y` has the representation of `returnType` (`ready`) and the headroom is at least `finalHeadroom`:
`OwnedBigReady.callReturn_of_ownedCallArguments` at no member of `owners`, where
`ownedBigDropsArguments P []` gives `countedBigArguments P` (`CallsRefineOn.mono`). It is the
premise `moduleCallSound` of `checkOwnedBig_sound` at one declaration, for every program. -/
theorem OwnedBigReady.callReturn_of_bigCallArguments
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
    {returnType : Expr} {caller : Clight.Function} {finalHeadroom : Nat}
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
    {extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {bigs : List FVarId} {headroom : Nat} {owned borrowed : List FVarId}
    {declaration : LetDecl .impure} {ids : List FVarId}
    (refined :
      CallsRefineOn (countedBigArguments P) (WithCounts headroom extra) program runtime
        projectionIds P functions primitives.call)
    (callLet : CallLet program directContext caller functions declaration)
    (notTail :
      Direct.isTailCall directContext (.let declaration (.return declaration.fvarId)) = false)
    (arguments_eq : callLet.arguments.toList = ids.map fun id => (.fvar id : Arg .impure))
    (parameterTypes :
      ∀ d ∈ P, d.name = callLet.name →
        CallParameterTypes directContext callLet.arguments.toList d.params.toList)
    (resultTyped :
      ∀ arguments state finalState result,
        primitives.call callLet.name arguments state finalState result →
          ModuleResultTyped P callLet.name result → GeneratedValueType result declaration.type)
    (checked : bigCallArguments P bigs callLet.name callLet.arguments = true)
    (ready : ReturnTypeReadiness.ReturnReady directContext returnType declaration.fvarId)
    (le : finalHeadroom ≤ headroom) :
    OwnedBigReady certified program runtime projectionIds primitives directContext returnType
      caller finalHeadroom P functions extra bigs headroom owned borrowed
      (.let declaration (.return declaration.fvarId)) :=
  OwnedBigReady.callReturn_of_ownedCallArguments (owners := []) (bigsOf := fun _ => [])
    (refined.mono fun _ _ _ holds => holds.2 fun outside => nomatch outside) callLet notTail
    arguments_eq parameterTypes resultTyped checked ready le

/-- A body of `callee` whose returns have the representation of its result type and that passes
`BodyProfile.checkRun` at no global or once reads is ready beside the big numbers of `bigs`, when
`caller` passes `globalsAbsent`. -/
theorem OwnedBigReady.run_of_checkRun
    {certified :
      Program.Certificate moduleName declarationNames output resolved runtimeBoundary
        LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    {callee : GeneratedCallee program runtime} {caller : Clight.Function} {finalHeadroom : Nat}
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
    {extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {bigs : List FVarId}
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {release decHeader} {runCalls : List (RunCallTarget program runtime projectionIds primitives)}
    {strict : Bool} {witness : BodyWitness} {headroom : Nat} {owned borrowed : List FVarId}
    {code : Code .impure}
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (absent : globalsAbsent program caller = true)
    (returns : ReturnTypeReadiness.CodeReady callee.directContext callee.declaration.type code)
    (checked :
      profile.checkRun release decHeader callee [] [] runCalls strict finalHeadroom witness
          headroom owned borrowed code = true) :
    OwnedBigReady certified program runtime projectionIds primitives callee.directContext
      callee.declaration.type caller finalHeadroom P functions extra bigs headroom owned borrowed
        code :=
  .run
    (And.intro
      ⟨strict, BodyProfile.checkRun_sound baseContext_eq namesNodup witness headroom owned
        borrowed code returns checked⟩
      (globalsAbsent_sound absent))

/-- Soundness of `checkOwnedBigOn` with the run test of `BodyProfile.checkRun` at some witness of
`witnesses`, at no global or once reads: a body of `callee` whose returns have the representation of
its result type and that the check accepts is `OwnedBigReady`, when `caller` passes
`globalsAbsent`, every `let y := f xs; return y` of a `let` that `moduleCall owned` accepts is
`OwnedBigReady` on the owned locals `owned` (`moduleCallSound`), the profile has the header of
`lean_box` when `boxes` holds (`boxHeader`), the projection header, an emitted program and the
composites of the layout when `projects` holds (`projectsReady`), and the other premises of
`checkOwnedBig_sound` hold. `checkOwnedBigOn_sound_within` at `ReturnTypeReadiness.CodeReady`, with
the run test sound by `OwnedBigReady.run_of_checkRun`. -/
theorem checkOwnedBigOn_sound_checkRun
    {certified :
      Program.Certificate moduleName declarationNames output resolved runtimeBoundary
        LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    {callee : GeneratedCallee program runtime} {caller : Clight.Function} {finalHeadroom : Nat}
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
    {extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {bigs : List FVarId} {headroom : Nat}
    {contract : LetDecl .impure → Code .impure → Bool}
    {moduleCall : List FVarId → LetDecl .impure → Bool} {boxes projects : Bool}
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {release decHeader} {runCalls : List (RunCallTarget program runtime projectionIds primitives)}
    {strict : Bool} {witnesses : List BodyWitness}
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (absent : globalsAbsent program caller = true)
    (moduleCallSound : ∀ owned borrowed declaration, moduleCall owned declaration = true →
      OwnedBigReady certified program runtime projectionIds primitives callee.directContext
        callee.declaration.type caller finalHeadroom P functions extra bigs headroom owned borrowed
        (.let declaration (.return declaration.fvarId)))
    {base :
      Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (calls : ∀ owned borrowed, CallsRefineAt (WithCounts headroom fun allocation state memory =>
        (CertiLean.Runtime.OwnedLocalsReady owned borrowed state ∧ state.DropsBig bigs) ∧
          extra allocation state memory)
      program runtime projectionIds P functions base)
    (contractLet : ∀ declaration next, contract declaration next = true →
      ∃ call :
          ContractLet program callee.directContext caller functions P primitives declaration next,
        ∀ arguments state finalState result,
          primitives.call call.target.name arguments state finalState result →
            base call.target.name arguments state finalState result)
    (literals :
      (∃ functionDeclaration : Decl .impure, callee.directContext = {
          resolved.context runtimeBoundary with
          currentFunction := functionDeclaration.name
          currentParameters := functionDeclaration.params }) ∧
        CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64 ∧
        Nonempty
          (Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context
            runtimeHeader))
    (decrements :
      RefCountRuntimeLayer.Includes runtime ∧
        CertiLean.Runtime.DecrementRefinement primitives ∧
        Nonempty
          (OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
            runtimeHeader))
    (ties :
      ∃ ghost : MpzGhost,
        ∀ {allocation : BlockAllocation} {source : CertiLean.Runtime.State}
          {memory : Memory.State},
          extra allocation source memory → ghost.headed.Ties allocation source.heap memory)
    (boxHeader :
      boxes = true →
        Nonempty
          (Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader))
    (projectsReady :
      projects = true →
        projectionIds = Program.GeneratedMainInlineHeader.identifiers.projection ∧
          Nonempty (GeneratedMain.Clight1Execution.EmittedProgram.Certificate program) ∧
          program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    {fuel : Nat} {owned borrowed : List FVarId} {code : Code .impure}
    (returns : ReturnTypeReadiness.CodeReady callee.directContext callee.declaration.type code)
    (checked :
      checkOwnedBigOn callee.directContext contract moduleCall boxes projects
          (fun owned borrowed code => witnesses.any fun witness =>
            profile.checkRun release decHeader callee [] [] runCalls strict finalHeadroom witness
              headroom owned borrowed code)
          bigs fuel owned borrowed code = true) :
    OwnedBigReady certified program runtime projectionIds primitives callee.directContext
      callee.declaration.type caller finalHeadroom P functions extra bigs headroom owned borrowed
        code :=
  checkOwnedBigOn_sound_within
    (R := ReturnTypeReadiness.CodeReady callee.directContext callee.declaration.type)
    (fun _ _ ready => ready.letDecl_next) (fun _ _ _ _ _ _ ready => ready.decrement_next)
    (fun _ _ _ _ ready _ member => ready.alternative member)
    (fun _ _ _ ready accepted => by
      obtain ⟨_, _, runChecked⟩ := List.any_eq_true.mp accepted
      exact OwnedBigReady.run_of_checkRun baseContext_eq namesNodup absent ready runChecked)
    moduleCallSound calls contractLet literals decrements ties boxHeader projectsReady returns
    checked

/-- Soundness of `checkOwnedBig` with the run test of `BodyProfile.checkRun` at some witness of
`witnesses`, at no global or once reads: a body of `callee` whose returns have the representation of
its result type and that the check accepts is `OwnedBigReady`, when `caller` passes
`globalsAbsent` and the other premises of `checkOwnedBig_sound` hold:
`checkOwnedBigOn_sound_checkRun` with no boxed scalars and no field projections. -/
theorem checkOwnedBig_sound_checkRun
    {certified :
      Program.Certificate moduleName declarationNames output resolved runtimeBoundary
        LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    {callee : GeneratedCallee program runtime} {caller : Clight.Function} {finalHeadroom : Nat}
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
    {extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {bigs : List FVarId} {headroom : Nat}
    {contract : LetDecl .impure → Code .impure → Bool}
    {moduleCall : LetDecl .impure → Bool}
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {release decHeader} {runCalls : List (RunCallTarget program runtime projectionIds primitives)}
    {strict : Bool} {witnesses : List BodyWitness}
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (absent : globalsAbsent program caller = true)
    (moduleCallSound : ∀ owned borrowed declaration, moduleCall declaration = true →
      OwnedBigReady certified program runtime projectionIds primitives callee.directContext
        callee.declaration.type caller finalHeadroom P functions extra bigs headroom owned borrowed
        (.let declaration (.return declaration.fvarId)))
    {base :
      Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (calls : ∀ owned borrowed, CallsRefineAt (WithCounts headroom fun allocation state memory =>
        (CertiLean.Runtime.OwnedLocalsReady owned borrowed state ∧ state.DropsBig bigs) ∧
          extra allocation state memory)
      program runtime projectionIds P functions base)
    (contractLet : ∀ declaration next, contract declaration next = true →
      ∃ call :
          ContractLet program callee.directContext caller functions P primitives declaration next,
        ∀ arguments state finalState result,
          primitives.call call.target.name arguments state finalState result →
            base call.target.name arguments state finalState result)
    (literals :
      (∃ functionDeclaration : Decl .impure, callee.directContext = {
          resolved.context runtimeBoundary with
          currentFunction := functionDeclaration.name
          currentParameters := functionDeclaration.params }) ∧
        CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64 ∧
        Nonempty
          (Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context
            runtimeHeader))
    (decrements :
      RefCountRuntimeLayer.Includes runtime ∧
        CertiLean.Runtime.DecrementRefinement primitives ∧
        Nonempty
          (OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
            runtimeHeader))
    (ties :
      ∃ ghost : MpzGhost,
        ∀ {allocation : BlockAllocation} {source : CertiLean.Runtime.State}
          {memory : Memory.State},
          extra allocation source memory → ghost.headed.Ties allocation source.heap memory)
    {fuel : Nat} {owned borrowed : List FVarId} {code : Code .impure}
    (returns : ReturnTypeReadiness.CodeReady callee.directContext callee.declaration.type code)
    (checked :
      checkOwnedBig callee.directContext contract moduleCall
          (fun owned borrowed code => witnesses.any fun witness =>
            profile.checkRun release decHeader callee [] [] runCalls strict finalHeadroom witness
              headroom owned borrowed code)
          bigs fuel owned borrowed code = true) :
    OwnedBigReady certified program runtime projectionIds primitives callee.directContext
      callee.declaration.type caller finalHeadroom P functions extra bigs headroom owned borrowed
        code :=
  checkOwnedBigOn_sound_checkRun (moduleCall := fun _ => moduleCall) (boxes := false)
    (projects := false) baseContext_eq namesNodup absent moduleCallSound calls contractLet literals
    decrements ties (fun no => nomatch no) (fun projected => nomatch projected) returns checked

end Checker

end CertiLean.CompCert.V318.Concrete.Runtime
