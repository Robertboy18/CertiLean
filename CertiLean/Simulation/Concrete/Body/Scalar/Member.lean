/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.Scalar.ShapedCall

/-!
# Calls of members with scalar and `size_t` field reads

A body `let y := g x₁ … xₙ; return y` whose callee `g` is a member of the module `P`, with a body
that reads the scalar and `size_t` areas of its object parameters, is certified by the
constructor `ScalarShapedReadyWith.memberTailCall`. Its premise `runs` asks, for every call of `g`
in the closed calls of `P`, a call run of the Clight function of `g` at the entry premise
`ScalarHeapReady`. This module proves that premise from the claims of the members
(`ScalarShapedCallRefines`), and the premise `runs` of `ScalarShapedReadyWith.memberLetCall` from
claims of the members that end in `ScalarHeapReady`. It gives the Boolean check of a tail call
and that of a `let` of a call of a member before a certified body (`memberLetCall`, whose premise
`kept` it proves from shaped closed calls).

* `ReadyCallRun.fundefCallRunWith`: a `ReadyCallRun` at `ready` is a `FundefCallRunWith` from
  `ready` to `True` of the internal definition, at every weaker result predicate;
  `FundefCallRunWith.weaken` weakens the postcondition and the result predicate of a
  `FundefCallRunWith`.
* `MemberCallRefinesWith pre post`: a Clight function refines a body in the model of the closed
  calls of the module from `pre` to `post`, and `MemberCallRefines post` the same from
  `ScalarHeapReady`; `ScalarShapedCallRefinesWith.memberCallRefines` gives it from
  `ScalarCallReady counted` to `fun _ _ _ => True`.
* `argumentsClaimed claims context parameters arguments`: position by position, every claim of
  `context` for a parameter is a claim of `claims` for the local passed to it (no claim for an
  erased argument); `argumentsClaimed_sound` gives `ParametersClaimed` of the argument values in a
  state whose locals meet `claims`.
* `memberRuns`: the premise `runs` of `memberTailCall` (`post := fun _ _ _ => True`) and of
  `memberLetCall` (`post := ScalarHeapReady`) for a name that no primitive call answers, when
  every declaration of `P` with that name has a body that its function refines
  (`MemberCallRefines post`) from the parameter shapes and claims of the name, the arguments fit
  those shapes (`callArgumentsFit`) and meet those claims (`argumentsClaimed`).
* `fieldInvariant_kept_of_callsShaped`: the premise `kept` of `memberLetCall` from shaped closed
  calls (`CallsShaped`) that keep the claims on nonempty field paths, at every shape and claim
  context.
* `BodyModule.checkMemberLet`: the kernel-evaluated check of a `let y := g x₁ … xₙ` before a body,
  and `BodyModule.checkMemberLet_sound`, which concludes `ScalarShapedReady` by `memberLetCall`
  from a certified rest, member claims to `ScalarHeapReady`, shaped closed calls and calls of
  members that keep the claims on field paths.
* `BodyModule.checkMemberTail`: the kernel-evaluated check of `let y := g x₁ … xₙ; return y`, and
  `BodyModule.checkMemberTail_sound`, which concludes `ScalarShapedReady` at the primitives with
  the partial applications at the arities of `P`, for every call table whose members are not
  primitive calls and refine their bodies (`MemberCallRefines` to any postcondition).

The results hold for every program, runtime, primitives, module, shape signature, shape context,
claim context and generated callee.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap

/-- A `ReadyCallRun` at `ready` of `function` is a `FundefCallRunWith` from `ready` to `True` of
its internal definition with its parameter types, at every result predicate `weaker` that the
run's result predicate `resultTyped` implies. -/
theorem ReadyCallRun.fundefCallRunWith
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {ready : BlockAllocation → Runtime.State → Memory.State → Prop} {function : Clight.Function}
    {resultTyped weaker : Runtime.Value → Prop} {arguments : List Runtime.Value}
    {state finalState : Runtime.State} {result : Runtime.Value}
    (run :
      ReadyCallRun program runtime projectionIds ready function resultTyped arguments state
        finalState result)
    (weaken : resultTyped result → weaker result) :
    FundefCallRunWith ready (fun _ _ _ => True) program runtime projectionIds
      (.internal function) (function.parameters.map Prod.snd) weaker arguments state finalState
      result :=
  fun reserved allocation memory argumentValues caller callerLocals callerTemps continuation
      temporary relation premise valid related casted =>
    let ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, preserved,
        finalRelation, valueRelation, typed⟩ :=
      run reserved allocation memory argumentValues caller callerLocals callerTemps continuation
        temporary relation premise valid related casted
    ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, preserved, finalRelation,
      trivial, valueRelation, weaken typed⟩

/-- A `FundefCallRunWith` holds at every postcondition `weakerPost` that its postcondition `post`
implies and at every result predicate `weaker` that its result predicate `resultTyped` implies at
the result. -/
theorem FundefCallRunWith.weaken
    {pre post weakerPost : BlockAllocation → Runtime.State → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {fundef : Clight.Fundef}
    {parameterTypes : List Clight.CType} {resultTyped weaker : Runtime.Value → Prop}
    {arguments : List Runtime.Value} {state finalState : Runtime.State} {result : Runtime.Value}
    (run :
      FundefCallRunWith pre post program runtime projectionIds fundef parameterTypes resultTyped
        arguments state finalState result)
    (keep :
      ∀ allocation sourceState memory,
        post allocation sourceState memory → weakerPost allocation sourceState memory)
    (weaken : resultTyped result → weaker result) :
    FundefCallRunWith pre weakerPost program runtime projectionIds fundef parameterTypes weaker
      arguments state finalState result :=
  fun reserved allocation memory argumentValues caller callerLocals callerTemps continuation
      temporary relation premise valid related casted =>
    let ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, preserved,
        finalRelation, holds, valueRelation, typed⟩ :=
      run reserved allocation memory argumentValues caller callerLocals callerTemps continuation
        temporary relation premise valid related casted
    ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, preserved, finalRelation,
      keep _ _ _ holds, valueRelation, weaken typed⟩

/-- `MemberCallRefinesWith pre post program runtime projectionIds primitives shapes claims P
function declaration code`: the Clight function `function` refines the body `code` of
`declaration` in the model of the closed calls of `P`, from `pre` to `post`. For arguments with
the parameter types of `declaration`, the parameter shapes of `shapes` and the parameter claims of
`claims` in a heap below its allocation frontier, every binding of the parameters and every run
of `code` to a result give a `FundefCallRunWith` from `pre` to `post` of the internal definition
of `function`, whose result has the generated type of the result type of `declaration`. At
`pre := ScalarCallReady counted` and `post := fun _ _ _ => True` it follows from
`ScalarShapedCallRefinesWith … counted` (`ScalarShapedCallRefinesWith.memberCallRefines`). -/
def MemberCallRefinesWith
    (pre post : BlockAllocation → Runtime.State → Memory.State → Prop)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (primitives : Runtime.Primitives)
    (shapes : ShapeContext)
    (claims : ClaimContext)
    (P : List (Decl .impure))
    (function : Clight.Function)
    (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  ∀ (arguments : List Runtime.Value) (state entryState bodyState : Runtime.State)
    (result : Runtime.Value),
    ParametersTyped declaration.params.toList arguments →
    ParametersShaped shapes state.heap declaration.params.toList arguments →
    ParametersClaimed claims state.heap declaration.params.toList arguments →
    state.HeapBelowNext →
    bindParams (Runtime.model (primitives.closeCalls P)) declaration.params.toList
        arguments (Source.Model.enter state) = some entryState →
    Exec (Runtime.model (primitives.closeCalls P)) JoinEnv.empty entryState code
        (.returned result bodyState) →
    FundefCallRunWith pre post program runtime projectionIds (.internal function)
      (function.parameters.map Prod.snd) (GeneratedValueType · declaration.type) arguments state
      (Source.Model.leave state bodyState) result

/-- `MemberCallRefines post`: `MemberCallRefinesWith` from `ScalarHeapReady` to `post`. -/
abbrev MemberCallRefines (post : BlockAllocation → Runtime.State → Memory.State → Prop) :=
  MemberCallRefinesWith ScalarHeapReady post

/-- A `ScalarShapedCallRefinesWith … counted` claim is a `MemberCallRefinesWith` claim from
`ScalarCallReady counted` to `True`: each of its `ReadyCallRun`s is a `FundefCallRunWith`
(`ReadyCallRun.fundefCallRunWith`). -/
theorem ScalarShapedCallRefinesWith.memberCallRefines {program : CheckedProgram}
    {runtime : Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : Runtime.Primitives} {shapes : ShapeContext} {claims : ClaimContext}
    {counted : Bool} {P : List (Decl .impure)} {function : Clight.Function}
    {declaration : Decl .impure} {code : Code .impure}
    (refines :
      ScalarShapedCallRefinesWith program runtime projectionIds primitives shapes claims counted P
        function declaration code) :
    MemberCallRefinesWith (ScalarCallReady counted) (fun _ _ _ => True) program runtime
      projectionIds primitives shapes claims P function declaration code :=
  fun arguments state entryState bodyState result typed shaped claimed _ bound execution =>
    (refines arguments state entryState bodyState result typed shaped claimed bound
      execution).fundefCallRunWith id

/-- `argumentsClaimed claims context parameters arguments`: position by position, every claim of
`context` for a parameter is a claim of `claims` for the local passed to it, and an argument that
is not a local has a parameter without claims. Extra parameters or arguments impose nothing. -/
def argumentsClaimed (claims context : ClaimContext) :
    List (Param .impure) → List (Arg .impure) → Bool
  | parameter :: parameters, argument :: arguments =>
      (match argument with
        | .fvar localId => (context parameter.fvarId).all fun claim => (claims localId).contains claim
        | _ => (context parameter.fvarId).isEmpty) &&
        argumentsClaimed claims context parameters arguments
  | _, _ => true

/-- `argumentsClaimed` is sound: in a state whose locals meet the claims of `claims`, the values of
arguments that pass the check meet the parameter claims of `context` (`ParametersClaimed`). -/
theorem argumentsClaimed_sound {primitives : Runtime.Primitives} {claims context : ClaimContext}
    {state : Runtime.State} (locals : LocalsClaimed claims state.heap state) :
    ∀ {parameters : List (Param .impure)} {arguments : List (Arg .impure)}
      {values : List (Runtime.model primitives).Value},
      argumentsClaimed claims context parameters arguments = true →
      EvalArgs (Runtime.model primitives) state arguments values →
      ParametersClaimed context state.heap parameters values
  | [], _, _, _, _ => trivial
  | _ :: _, [], _, _, evaluation => by cases evaluation; trivial
  | _ :: _, _ :: _, _, checked, evaluation => by
      cases evaluation with
      | cons head tail =>
          simp only [argumentsClaimed, Bool.and_eq_true] at checked
          refine ⟨?_, argumentsClaimed_sound locals checked.2 tail⟩
          cases head with
          | erased =>
              simp only [List.isEmpty_iff] at checked
              intro path shape member
              rw [checked.1] at member
              cases member
          | fvar read =>
              simp only [List.all_eq_true] at checked
              intro path shape member
              exact locals read path shape (List.mem_of_elem_eq_true (checked.1 _ member))

/-- `MemberCallRunsWith pre post program runtime projectionIds P signature memberClaims name
function R`: every call in `R` of `name`, on arguments with the parameter types
(`ModuleArgumentsTyped`), the parameter shapes of `signature` (`ArgumentsShaped`) and the parameter
claims of `memberClaims name` of every declaration of `P` named `name`, from a state whose objects
lie below its allocation frontier, is a `FundefCallRunWith` from `pre` to `post` of the internal
definition of `function` whose result has the type of a declaration of `P` named `name`
(`ModuleResultTyped`). -/
def MemberCallRunsWith (pre post : BlockAllocation → Runtime.State → Memory.State → Prop)
    (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (P : List (Decl .impure))
    (signature : ShapeSignature) (memberClaims : Name → ClaimContext) (name : Name)
    (function : Clight.Function)
    (R : Name → List Runtime.Value → Runtime.State → Runtime.State → Runtime.Value → Prop) :
    Prop :=
  ∀ arguments state finalState result,
    ModuleArgumentsTyped P name arguments →
    ArgumentsShaped P signature name state.heap arguments →
    (∀ d ∈ P, d.name = name →
      ParametersClaimed (memberClaims name) state.heap d.params.toList arguments) →
    state.HeapBelowNext →
    R name arguments state finalState result →
    FundefCallRunWith pre post program runtime projectionIds (.internal function)
      (function.parameters.map Prod.snd) (ModuleResultTyped P name) arguments state finalState
      result

/-- `MemberCallsRunWith pre post program runtime projectionIds P table signature memberClaims R`:
the calls in `R` of every name `name` that `table` maps to `function` have the runs of
`MemberCallRunsWith` of `function` at `name`. -/
def MemberCallsRunWith (pre post : BlockAllocation → Runtime.State → Memory.State → Prop)
    (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (P : List (Decl .impure))
    (table : Name → Option Clight.Function) (signature : ShapeSignature)
    (memberClaims : Name → ClaimContext)
    (R : Name → List Runtime.Value → Runtime.State → Runtime.State → Runtime.Value → Prop) :
    Prop :=
  ∀ name function, table name = some function →
    MemberCallRunsWith pre post program runtime projectionIds P signature memberClaims name
      function R

/-- **The runs of the closed calls of a member from its claims.** Let no call of `primitives`
answer `name` (`notPrimitive`), and let every declaration of `P` named `name` have a body that
`function` refines from `pre` to `post` (`members`, `MemberCallRefinesWith`). Then the closed calls
of `P` have the runs of `MemberCallRunsWith` at `name` and `function`: such a call runs the body of
a declaration of `P` named `name` (`Source.closedCall_cases`), whose claim gives the run. For every
program, runtime, module, primitive set, pair of premises, shape signature and member claims. -/
theorem MemberCallRunsWith.ofClaims {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    {pre post : BlockAllocation → Runtime.State → Memory.State → Prop}
    {P : List (Decl .impure)} {signature : ShapeSignature} {memberClaims : Name → ClaimContext}
    {name : Name} {function : Clight.Function}
    (notPrimitive :
      ∀ values state finalState result, ¬ primitives.call name values state finalState result)
    (members :
      ∀ d ∈ P, d.name = name → ∃ body, d.value = .code body ∧
        MemberCallRefinesWith pre post program runtime projectionIds primitives
          (signature.locals name) (memberClaims name) P function d body) :
    MemberCallRunsWith pre post program runtime projectionIds P signature memberClaims name
      function
      (Source.closedCall
        (rt := Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P))) P
        (primitives.withPartialApply (GlobalInfo.ofDecls P)).call Source.Model.enter
        Source.Model.leave) := by
  intro values state finalState result typed shaped claimed below called
  rcases Source.closedCall_cases called with
    primitive | ⟨d, member, named, body, value, entryState, bodyState, bound, execution, rfl⟩
  · exact absurd primitive (notPrimitive _ _ _ _)
  · obtain ⟨body', value', refines⟩ := members d member named
    cases value.symm.trans value'
    exact (refines values state entryState bodyState result (typed d member named)
      (shaped d member named) (claimed d member named) below
      ((Source.bindParams_withCall
        (rt := Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P)))
        (primitives.closeCalls P).call _ _ _).trans bound)
      execution).weaken (fun _ _ _ holds => holds)
      fun typedResult _ => ⟨d, member, named, typedResult⟩

/--
**The runs of a call of a member from the runs of its calls (compiler IR → C refinement).** Let no call of
`primitives` answer the name `name` (`notPrimitive`), let the call relation `R` be in the closed
calls of `P` (`closed`), and let the calls of `name` in `R` have the runs of `MemberCallRunsWith`
of `function` (`runs`). When the arguments `arguments` fit the parameter shapes of `name` from
`shapes` (`callArgumentsFit`) and meet its parameter claims from `claims` (`argumentsClaimed`),
every typed call of `name` in `R`, on the values of `arguments`, keeps the caller's locals (it runs
a body of `P`, `Source.closedCall_cases`) and, from a state with `FieldInvariant shapes claims`, is
a `FundefCallRunWith` from `pre` to `post` of `function` whose result has the type of a
declaration of `P` named `name`. For every program, runtime, module, primitive set, pair of
premises, shape signature, member claims, call relation, shape context, claim context and call.
-/
theorem MemberCallRunsWith.memberRuns {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    {pre post : BlockAllocation → Runtime.State → Memory.State → Prop}
    {P : List (Decl .impure)} {signature : ShapeSignature} {memberClaims : Name → ClaimContext}
    {shapes : ShapeContext} {claims : ClaimContext} {name : Name} {function : Clight.Function}
    {arguments : List (Arg .impure)}
    {R : Source.CallRel (Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P)))}
    (notPrimitive :
      ∀ values state finalState result, ¬ primitives.call name values state finalState result)
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall
          (rt := Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P))) P
          (primitives.withPartialApply (GlobalInfo.ofDecls P)).call Source.Model.enter
          Source.Model.leave name arguments state finalState result)
    (runs :
      MemberCallRunsWith pre post program runtime projectionIds P signature memberClaims name
        function R)
    (fit : callArgumentsFit P signature shapes name arguments = true)
    (claimed :
      ∀ d ∈ P, d.name = name →
        argumentsClaimed claims (memberClaims name) d.params.toList arguments = true) :
    ∀ values state finalState result,
      EvalArgs (Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P))) state
          arguments values →
      typedCalls P R name values state finalState result →
        (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
          (FieldInvariant shapes claims state →
            FundefCallRunWith pre post program runtime projectionIds
              (.internal function) (function.parameters.map Prod.snd) (ModuleResultTyped P name)
              values state finalState result) := by
  rintro values state finalState result evaluated ⟨typed, called⟩
  refine ⟨?_, fun invariant => runs values state finalState result typed
    (callArgumentsFit_sound invariant.heapInvariant fit evaluated)
    (fun d member named => argumentsClaimed_sound invariant.localsClaimed (claimed d member named)
      evaluated)
    invariant.heapInvariant.heapBelowNext called⟩
  rcases Source.closedCall_cases (closed _ _ _ _ _ called) with
    primitive | ⟨_, _, _, _, _, _, _, _, _, rfl⟩
  · exact absurd primitive (notPrimitive _ _ _ _)
  · exact fun _ => rfl

/--
**The runs of a call of a member (compiler IR → C refinement).** Let no call of `primitives` answer the name
`name` (`notPrimitive`), and let every declaration `d` of the module `P` named `name` have a body
that the Clight function `function` refines from `pre` to `post`, from the parameter shapes
`signature.locals name` and the parameter claims `memberClaims name` (`members`,
`MemberCallRefinesWith`). When the arguments `arguments` fit those shapes from `shapes`
(`callArgumentsFit`) and meet those claims from `claims` (`argumentsClaimed`), every typed call of
`name` in the closed calls of `P`, on the values of `arguments`, keeps the caller's locals and,
from a state with `FieldInvariant shapes claims`, is a `FundefCallRunWith` from `pre` to `post`
of `function` whose result has the type of a declaration of `P` named `name`:
`MemberCallRunsWith.memberRuns` at the closed calls, with their runs from the claims
(`MemberCallRunsWith.ofClaims`). At
`pre := ScalarCallReady counted` and `post := fun _ _ _ => True` this is the premise `runs` of
`ScalarShapedReadyWith.memberTailCall` (from `ScalarShapedCallRefinesWith` by
`ScalarShapedCallRefinesWith.memberCallRefines`), at `pre := ScalarHeapReady` and
`post := ScalarHeapReady` the premise `runs` of `ScalarShapedReadyWith.memberLetCall`.
-/
theorem memberRuns {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    {pre post : BlockAllocation → Runtime.State → Memory.State → Prop}
    {P : List (Decl .impure)} {signature : ShapeSignature} {memberClaims : Name → ClaimContext}
    {shapes : ShapeContext} {claims : ClaimContext} {name : Name} {function : Clight.Function}
    {arguments : List (Arg .impure)}
    (notPrimitive :
      ∀ values state finalState result, ¬ primitives.call name values state finalState result)
    (members :
      ∀ d ∈ P, d.name = name → ∃ body, d.value = .code body ∧
        MemberCallRefinesWith pre post program runtime projectionIds primitives
          (signature.locals name) (memberClaims name) P function d body)
    (fit : callArgumentsFit P signature shapes name arguments = true)
    (claimed :
      ∀ d ∈ P, d.name = name →
        argumentsClaimed claims (memberClaims name) d.params.toList arguments = true) :
    ∀ values state finalState result,
      EvalArgs (Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P))) state
          arguments values →
      typedCalls P
          (Source.closedCall (rt := Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P)))
            P (primitives.withPartialApply (GlobalInfo.ofDecls P)).call Source.Model.enter
            Source.Model.leave)
          name values state finalState result →
        (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
          (FieldInvariant shapes claims state →
            FundefCallRunWith pre post program runtime projectionIds
              (.internal function) (function.parameters.map Prod.snd) (ModuleResultTyped P name)
              values state finalState result) :=
  (MemberCallRunsWith.ofClaims notPrimitive members).memberRuns notPrimitive
    (fun _ _ _ _ _ called => called) fit claimed

/-- **Shaped closed calls keep the field invariant.** Let the closed calls of the module `P` over
`primitives` be shaped under `signature` (`shaped`, `CallsShaped`; it follows from `ModuleShaped`
by `closedCall_callsShaped`), let the arguments `arguments` fit the parameter shapes of `name` from
`shapes` (`callArgumentsFit`), and let every closed call of `name` keep each claim of `claims` on a
nonempty field path of the value of its local (`pathsKept`; it holds when every claim is on an
empty path, and when the call keeps the heap). Every closed call of `name` on the values of
`arguments` keeps `FieldInvariant shapes claims`: it is a `ShapeStep`, which keeps the local reads,
the heap below `next` and every shape of a value (`HeapInvariant.step`); a claim on an empty path
is a shape of the local's value, and `pathsKept` keeps the others. It is the premise `kept` of
`ScalarShapedReadyWith.memberLetCall`, for every module, shape context, claim context and call. A
`ShapeStep` alone does not keep a claim on a field path: a call may write a field of an object it
owns. -/
theorem fieldInvariant_kept_of_callsShaped {primitives : CertiLean.Runtime.Primitives}
    {P : List (Decl .impure)} {signature : CertiLean.Simulation.Concrete.Heap.ShapeSignature}
    {shapes : CertiLean.Simulation.Concrete.Heap.ShapeContext}
    {claims : CertiLean.Simulation.Concrete.Heap.ClaimContext} {name : Name}
    {arguments : List (Arg .impure)}
    (shaped :
      CallsShaped P signature
        (Source.closedCall (rt := CertiLean.Runtime.model primitives) P primitives.call
          Source.Model.enter Source.Model.leave))
    (fit : callArgumentsFit P signature shapes name arguments = true)
    (pathsKept :
      ∀ values state finalState result,
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P primitives.call
            Source.Model.enter Source.Model.leave name values state finalState result →
          ∀ ⦃localId path shape value⦄, (path, shape) ∈ claims localId → path ≠ [] →
            state.read localId = some value →
            CertiLean.Simulation.Concrete.Heap.PathShaped state.heap shape path value →
              CertiLean.Simulation.Concrete.Heap.PathShaped finalState.heap shape path value) :
    ∀ values state finalState result,
      EvalArgs (CertiLean.Runtime.model primitives) state arguments values →
      Source.closedCall (rt := CertiLean.Runtime.model primitives) P primitives.call
          Source.Model.enter Source.Model.leave name values state finalState result →
        FieldInvariant shapes claims state → FieldInvariant shapes claims finalState := by
  intro values state finalState result evaluated called holds
  have step :=
    (shaped name values state finalState result called
      (CertiLean.Simulation.Concrete.Heap.callArgumentsFit_sound holds.heapInvariant fit
        evaluated)
      holds.heapInvariant.heapBelowNext).1
  refine ⟨holds.heapInvariant.step step, fun localId value read path shape member => ?_⟩
  have earlier := (step.read_eq localId).symm.trans read
  have before := holds.localsClaimed earlier path shape member
  cases path with
  | nil => exact step.kept before
  | cons index path =>
      exact pathsKept values state finalState result called member (List.cons_ne_nil _ _) earlier
        before

section

variable {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {runtimeHeader : Program.HeaderBoundary}
  {primitives : Runtime.Primitives} {members : Name → Option Clight.Function}

/-- `module.checkMemberTail profile P callee index signature shapes claims memberClaims code`: the
body `code` is `let y := g x₁ … xₙ; return y`, the emitter's function table calls `g` as an
ordinary global, the arguments fit the parameter shapes `signature.locals g` of the declarations
of `P` named `g` from `shapes` (`callArgumentsFit`) and meet their parameter claims
`memberClaims g` from `claims` (`argumentsClaimed`), and the `let` passes `BodyModule.checkCall`
in the call table `members` of `module` at the module `P`. -/
def BodyModule.checkMemberTail
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (module : BodyModule program members) (P : List (Decl .impure))
    (callee : GeneratedCallee program runtime) (index : Nat) (signature : ShapeSignature)
    (shapes : ShapeContext) (claims : ClaimContext) (memberClaims : Name → ClaimContext) :
    Code .impure → Bool
  | .let declaration (.return result) =>
      match declaration.value with
      | .fap name arguments =>
          result.name == declaration.fvarId.name &&
            (match Direct.requireFunction callee.directContext name with
              | .ok info => (info.callMode matches .ordinary)
              | .error _ => false) &&
            callArgumentsFit P signature shapes name arguments.toList &&
            P.all (fun d =>
              d.name != name ||
                argumentsClaimed claims (memberClaims name) d.params.toList arguments.toList) &&
            module.checkCall profile P callee index declaration (.return declaration.fvarId)
      | _ => false
  | _ => false

/-- `module.checkMemberLet profile P callee index signature shapes claims memberClaims declaration
next`: the value of `declaration` is a full application `g x₁ … xₙ` that the emitter's function
table calls as an ordinary global, the arguments fit the parameter shapes `signature.locals g` of
the declarations of `P` named `g` from `shapes` (`callArgumentsFit`) and meet their parameter
claims `memberClaims g` from `claims` (`argumentsClaimed`), `shapes` and `claims` claim nothing
for the destination, and the `let` before `next` passes `BodyModule.checkCall` in the call table
`members` of `module` at the module `P`. -/
def BodyModule.checkMemberLet
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (module : BodyModule program members) (P : List (Decl .impure))
    (callee : GeneratedCallee program runtime) (index : Nat) (signature : ShapeSignature)
    (shapes : ShapeContext) (claims : ClaimContext) (memberClaims : Name → ClaimContext)
    (declaration : LetDecl .impure) (next : Code .impure) : Bool :=
  match declaration.value with
  | .fap name arguments =>
      (match Direct.requireFunction callee.directContext name with
        | .ok info => (info.callMode matches .ordinary)
        | .error _ => false) &&
        callArgumentsFit P signature shapes name arguments.toList &&
        P.all (fun d =>
          d.name != name ||
            argumentsClaimed claims (memberClaims name) d.params.toList arguments.toList) &&
        (shapes declaration.fvarId).isNone && (claims declaration.fvarId).isEmpty &&
        module.checkCall profile P callee index declaration next
  | _ => false

end

section

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified :
    Program.Certificate moduleName declarationNames output resolved runtimeBoundary
      LP64ClightContext.context runtimeHeader main}
  {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
  {primitives : Runtime.Primitives} {functions members : Name → Option Clight.Function}
  {callee : GeneratedCallee program runtime} {shapes : ShapeContext} {claims : ClaimContext}

/--
**The soundness of the check of a tail call of a member.** Let no call of `base` answer a name
that the call table `members` maps (`notPrimitive`), and let every declaration of the module `P`
with a name that `members` maps to `function` have a body that `function` refines from the
parameter shapes `signature.locals` and the parameter claims `memberClaims` of its name
(`refines`, `MemberCallRefinesWith` over `base` from `ScalarCallReady counted` to any
postcondition `post`: `ScalarShapedCallRefinesWith.memberCallRefines` gives it at `True`, and the
claims to `ScalarHeapReady` of `BodyModule.checkMemberLet_sound` serve as they are at
`counted = false`). A body that passes `BodyModule.checkMemberTail` for a module of `members` is
certified at `counted` by `ScalarShapedReadyWith.memberTailCall` at every primitives
`primitives` that are `base` with the partial applications at the arities of `P`
(`primitives_eq`), for every call table `functions`, by `memberRuns` and
`FundefCallRunWith.weaken` to `True`.
-/
theorem BodyModule.checkMemberTail_sound
    {profilePrimitives base : Runtime.Primitives}
    {profile : BodyProfile program runtime projectionIds runtimeHeader profilePrimitives}
    {module : BodyModule program members} {index : Nat} {signature : ShapeSignature}
    {memberClaims : Name → ClaimContext} {counted : Bool}
    {post : BlockAllocation → Runtime.State → Memory.State → Prop}
    (primitives_eq : primitives = base.withPartialApply (GlobalInfo.ofDecls P))
    (notPrimitive :
      ∀ name function, members name = some function →
        ∀ values state finalState result, ¬ base.call name values state finalState result)
    (refines :
      ∀ name function, members name = some function → ∀ d ∈ P, d.name = name →
        ∃ body, d.value = .code body ∧
          MemberCallRefinesWith (ScalarCallReady counted) post program runtime projectionIds base
            (signature.locals name) (memberClaims name) P function d body) :
    ∀ code : Code .impure,
      module.checkMemberTail profile P callee index signature shapes claims memberClaims code =
          true →
        ScalarShapedReadyWith certified program runtime projectionIds P primitives functions callee
          shapes claims counted code := by
  subst primitives_eq
  intro code checked
  unfold BodyModule.checkMemberTail at checked
  split at checked
  · rename_i declaration result
    split at checked
    · rename_i name arguments valueShape
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true, bne_iff_ne,
        ne_eq] at checked
      obtain ⟨⟨⟨⟨returned, mode⟩, fit⟩, claimed⟩, called⟩ := checked
      cases CertiLean.EmitC.SemanticBridge.fvarId_eq_of_name_eq returned
      refine BodyModule.checkCall_elim called
        (fun call parameterTypes variables resultType => ?_) (fun call _ _ _ _ => ?_)
      · obtain ⟨same, sameArguments⟩ := LetValue.fap.inj (call.value_eq.symm.trans valueShape)
        subst same
        subst sameArguments
        exact .memberTailCall call (BodyModule.checkCall_isTailCall_eq_false called)
          parameterTypes variables resultType
          fun values state finalState result evaluated typedCall =>
            (memberRuns (notPrimitive _ _ call.functionLookup) (refines _ _ call.functionLookup)
                fit (fun d member named => (claimed d member).resolve_left (not_not_intro named))
                values state finalState result evaluated typedCall).imp id
              fun run invariant => (run invariant).weaken (fun _ _ _ _ => trivial) id
      · have same : call.name = name :=
          (LetValue.fap.inj (call.value_eq.symm.trans valueShape)).1
        rw [← same, call.infoRequired] at mode
        simp [call.callMode] at mode
    · cases checked
  · cases checked


/--
**The soundness of the check of a `let` of a call of a member.** Let no call of `base` answer a
name that the call table `members` maps (`notPrimitive`), let every declaration of the module `P`
with a name that `members` maps to `function` have a body that `function` refines from and to
`ScalarHeapReady`, from the parameter shapes `signature.locals` and the parameter claims
`memberClaims` of its name (`refines`, `MemberCallRefines ScalarHeapReady` over `base`), let the
closed calls of `P` over `primitives`, which are `base` with the partial applications at the
arities of `P` (`primitives_eq`), be shaped under `signature` (`shaped`), and let every closed
call of a name that `members` maps keep each claim of `claims` on a nonempty field path of the
value of its local (`pathsKept`; it holds when every claim is on an empty path, and when those
calls keep the heap). A `let` that passes `BodyModule.checkMemberLet` for a module of `members`,
followed by a body `next` certified by `ScalarShapedReady` (`nextReady`), is certified by
`ScalarShapedReadyWith.memberLetCall` at `primitives`, for every call table `functions`: its premise
`runs` is `memberRuns` and its premise `kept` is `fieldInvariant_kept_of_callsShaped`.
-/
theorem BodyModule.checkMemberLet_sound
    {profilePrimitives base : CertiLean.Runtime.Primitives}
    {profile : BodyProfile program runtime projectionIds runtimeHeader profilePrimitives}
    {module : BodyModule program members} {index : Nat} {signature : ShapeSignature}
    {memberClaims : Name → ClaimContext}
    (primitives_eq : primitives = base.withPartialApply (GlobalInfo.ofDecls P))
    (notPrimitive :
      ∀ name function, members name = some function →
        ∀ values state finalState result, ¬ base.call name values state finalState result)
    (refines :
      ∀ name function, members name = some function → ∀ d ∈ P, d.name = name →
        ∃ body, d.value = .code body ∧
          MemberCallRefines ScalarHeapReady program runtime projectionIds base
            (signature.locals name) (memberClaims name) P function d body)
    (shaped :
      CallsShaped P signature
        (Source.closedCall (rt := CertiLean.Runtime.model primitives) P primitives.call
          Source.Model.enter Source.Model.leave))
    (pathsKept :
      ∀ name function, members name = some function →
      ∀ values state finalState result,
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P primitives.call
            Source.Model.enter Source.Model.leave name values state finalState result →
          ∀ ⦃localId path shape value⦄, (path, shape) ∈ claims localId → path ≠ [] →
            state.read localId = some value →
            CertiLean.Simulation.Concrete.Heap.PathShaped state.heap shape path value →
              CertiLean.Simulation.Concrete.Heap.PathShaped finalState.heap shape path value)
    {declaration : LetDecl .impure} {next : Code .impure}
    (checked :
      module.checkMemberLet profile P callee index signature shapes claims memberClaims
          declaration next =
        true)
    (nextReady :
      ScalarShapedReady certified program runtime projectionIds P primitives functions callee
        shapes claims next) :
    ScalarShapedReady certified program runtime projectionIds P primitives functions callee
      shapes claims (.let declaration next) := by
  subst primitives_eq
  unfold BodyModule.checkMemberLet at checked
  split at checked
  · rename_i name arguments valueShape
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
      Option.isNone_iff_eq_none, List.isEmpty_iff] at checked
    obtain ⟨⟨⟨⟨⟨mode, fit⟩, claimed⟩, unclaimed⟩, noClaims⟩, called⟩ := checked
    refine BodyModule.checkCall_elim called
      (fun call parameterTypes variables resultType => ?_) (fun call _ _ _ _ => ?_)
    · obtain ⟨same, sameArguments⟩ := LetValue.fap.inj (call.value_eq.symm.trans valueShape)
      subst same
      subst sameArguments
      exact .memberLetCall call (BodyModule.checkCall_isTailCall_eq_false called)
        parameterTypes variables resultType unclaimed noClaims
        (memberRuns (notPrimitive _ _ call.functionLookup) (refines _ _ call.functionLookup) fit
          fun d member named => (claimed d member).resolve_left (not_not_intro named))
        (fieldInvariant_kept_of_callsShaped shaped fit (pathsKept _ _ call.functionLookup))
        nextReady
    · have same : call.name = name :=
        (LetValue.fap.inj (call.value_eq.symm.trans valueShape)).1
      rw [← same, call.infoRequired] at mode
      simp [call.callMode] at mode
  · cases checked

end

end CertiLean.CompCert.V318.Concrete.Runtime
