/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Concrete.Closure.OwnedPapCases
public import CertiLean.Runtime.DecrementRefinement
public import CertiLean.Simulation.Contract.Increment

import all Lean.Compiler.LCNF.Basic

/-!
# Owned calls of callees that inspect object parameters on every path

`ClosureOwnedBodyReady.papCallNodeCases` certifies the call of a callee whose body is one `cases`
block on a parameter, which is then the only tagged local. This module certifies the call of a
callee whose body inspects several parameters of object type in nested `cases` blocks, each on
every path of the body, from the callee's own source run:

* `CasesOnPathsWith blocks x code`: every run of `code` reaches a `cases` block on `x` whose
  alternatives satisfy `blocks`, after only `cases` blocks on other locals, increments and
  nonpersistent decrements of no known layout. `CasesOnPaths x` is the case of blocks whose
  alternatives all name constructors within the limits `RuntimeLimits.lean64`; `casesOnPaths` is
  its kernel check (`CasesOnPaths.of_casesOnPaths`).
* `PathsFact blocks fact`: a fact of values in states that such a block gives the object value it
  inspects, and that holds in every earlier state with the same payloads at the same addresses.
  `PathsFact.constructors`: constructor values (`ObjectTagDiscriminant`) at the blocks of
  `CasesOnPaths` (`ObjectTagDiscriminant.of_payloads`).
* `CasesOnPathsWith.fact_of_exec`: so the value of `x` in the state of a run of such a code, at
  the model of the body runs of closed calls whose decrements are the concrete ones
  (`DecrementRefinement`), from a well-formed state, has the fact when it is an object:
  increments and decrements keep the payloads (`Increment.payloads`,
  `ReferenceDecrement.payloads`), and the block reads the tag of the object.
* `CasesOnPathsWith.fact_of_body`, `CasesOnPathsWith.keptFacts_of_closedCall`: the same in the
  caller's state before the parameters are bound, and for the arguments of a closed call of a
  declaration whose body is such a code, at every selection `tagged` of parameters of object type
  that the body inspects on every path. At `PathsFact.constructors` this is the tag premise of
  `ClosureOwnedCallsRefine.ownedPapCallRunTagged`.
* `pathsTagged`: the parameters of object type that the body inspects on every path
  (`taggedPaths_of_pathsTagged`).
* `ClosureOwnedBodyReady.papCallNodePaths`: the owned call node with pointers for such a callee,
  certified by `ClosureCasesReady` at the tagged locals that `tagged` selects.

All results hold for every program, runtime, module, callee, state and body.
Compiler IR → C refinement.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- `CasesOnPathsWith blocks x code`: every run of `code` reaches a `cases` block on `x` whose
alternatives satisfy `blocks` (`block`), after only `cases` blocks whose arms are all such codes
(`arms`), increments (`increment`) and nonpersistent decrements of no known layout
(`decrement`). -/
inductive CasesOnPathsWith (blocks : List (Alt .impure) → Prop) (x : FVarId) :
    Code .impure → Prop where
  | block {cases : Cases .impure} (discriminant : cases.discr = x)
      (alternatives : blocks cases.alts.toList) :
      CasesOnPathsWith blocks x (.cases cases)
  | arms {cases : Cases .impure}
      (armsOnPaths :
        ∀ alternative ∈ cases.alts.toList, CasesOnPathsWith blocks x alternative.getCode) :
      CasesOnPathsWith blocks x (.cases cases)
  | increment {objectId : FVarId} {count : Nat} {check persistent : Bool} {next : Code .impure}
      (nextOnPaths : CasesOnPathsWith blocks x next) :
      CasesOnPathsWith blocks x (.inc objectId count check persistent next)
  | decrement {objectId : FVarId} {count : Nat} {check : Bool} {next : Code .impure}
      (nextOnPaths : CasesOnPathsWith blocks x next) :
      CasesOnPathsWith blocks x (.dec objectId count check false none next)

/-- `CasesOnPaths x code`: `CasesOnPathsWith` at the blocks whose alternatives all name
constructors within the limits `RuntimeLimits.lean64`. -/
abbrev CasesOnPaths (x : FVarId) : Code .impure → Prop :=
  CasesOnPathsWith (fun alternatives => ∀ alternative ∈ alternatives, ∃ info,
    CertiLean.AltConstructor alternative = some info ∧
      CertiLean.CtorReady RuntimeLimits.lean64 info) x

section ByteComparisons

attribute [local instance high] CertiLean.EmitC.Utf8.FVarId.bytesBEq

mutual

/-- Whether every path of `code` reaches a `cases` block on `x` whose alternatives all name
constructors within the limits (`ctorAltsCheck`), after only `cases` blocks whose arms all pass,
increments and nonpersistent decrements of no known layout. Variables are compared by the UTF-8
bytes of their names. -/
def casesOnPaths (x : FVarId) : Code .impure → Bool
  | .cases (.mk _ _ discriminant alternatives) =>
      (discriminant == x && ctorAltsCheck alternatives.toList) ||
        casesOnPathsAlternatives x alternatives
  | .inc _ _ _ _ next => casesOnPaths x next
  | .dec _ _ _ false none next => casesOnPaths x next
  | _ => false

/-- Whether the arm of every alternative passes `casesOnPaths`. -/
def casesOnPathsAlternatives (x : FVarId) : Array (Alt .impure) → Bool
  | ⟨alternatives⟩ => casesOnPathsAlternativeList x alternatives

/-- Whether the arm of every alternative of a list passes `casesOnPaths`. -/
def casesOnPathsAlternativeList (x : FVarId) : List (Alt .impure) → Bool
  | [] => true
  | alternative :: alternatives =>
      casesOnPathsAlternative x alternative && casesOnPathsAlternativeList x alternatives

/-- Whether the arm of an alternative passes `casesOnPaths`. -/
def casesOnPathsAlternative (x : FVarId) : Alt .impure → Bool
  | .alt _ _ code _ => casesOnPaths x code
  | .ctorAlt _ code _ => casesOnPaths x code
  | .default code => casesOnPaths x code

end

mutual

/-- A code that passes `casesOnPaths x` is `CasesOnPaths x`. -/
theorem CasesOnPaths.of_casesOnPaths {x : FVarId} :
    ∀ {code : Code .impure}, casesOnPaths x code = true → CasesOnPaths x code
  | .cases (.mk _ _ discriminant ⟨alternatives⟩), checked => by
      simp only [casesOnPaths, casesOnPathsAlternatives, Bool.or_eq_true,
        Bool.and_eq_true] at checked
      rcases checked with ⟨same, constructors⟩ | armsChecked
      · exact .block (eq_of_beq same) (constructors_of_ctorAltsCheck constructors)
      · exact .arms (CasesOnPaths.of_casesOnPathsAlternativeList armsChecked)
  | .inc _ _ _ _ next, checked => by
      simp only [casesOnPaths] at checked
      exact .increment (CasesOnPaths.of_casesOnPaths checked)
  | .dec _ _ _ false none next, checked => by
      simp only [casesOnPaths] at checked
      exact .decrement (CasesOnPaths.of_casesOnPaths checked)
  | .dec _ _ _ true _ _, checked | .dec _ _ _ false (some _) _, checked
  | .let .., checked | .fun .., checked | .jp .., checked | .jmp .., checked
  | .return .., checked | .unreach .., checked | .oset .., checked | .uset .., checked
  | .sset .., checked | .setTag .., checked | .del .., checked => by
      simp [casesOnPaths] at checked

/-- The arm of every alternative of a list that passes `casesOnPathsAlternativeList x` is
`CasesOnPaths x`. -/
theorem CasesOnPaths.of_casesOnPathsAlternativeList {x : FVarId} :
    ∀ {alternatives : List (Alt .impure)}, casesOnPathsAlternativeList x alternatives = true →
      ∀ alternative ∈ alternatives, CasesOnPaths x alternative.getCode
  | [], _ => fun _ member => nomatch member
  | head :: tail, checked => by
      simp only [casesOnPathsAlternativeList, Bool.and_eq_true] at checked
      have headPaths := CasesOnPaths.of_casesOnPathsAlternative checked.1
      have tailPaths := CasesOnPaths.of_casesOnPathsAlternativeList checked.2
      intro alternative member
      rcases List.mem_cons.mp member with rfl | member
      · exact headPaths
      · exact tailPaths alternative member

/-- The arm of an alternative that passes `casesOnPathsAlternative x` is `CasesOnPaths x`. -/
theorem CasesOnPaths.of_casesOnPathsAlternative {x : FVarId} :
    ∀ {alternative : Alt .impure}, casesOnPathsAlternative x alternative = true →
      CasesOnPaths x alternative.getCode
  | .alt _ _ code _, checked => CasesOnPaths.of_casesOnPaths (code := code) checked
  | .ctorAlt _ code _, checked => CasesOnPaths.of_casesOnPaths (code := code) checked
  | .default code, checked => CasesOnPaths.of_casesOnPaths (code := code) checked

end

/-- The parameter has an object type and the body `code` inspects it on every path
(`casesOnPaths`). Variables are compared by the UTF-8 bytes of their names. -/
def pathsTagged (code : Code .impure) (parameter : Param .impure) : Bool :=
  casesOnPaths parameter.fvarId code && CertiLean.EmitC.Direct.isObjectType parameter.type

/-- The `taggedPaths` premise of `CasesOnPathsWith.keptFacts_of_closedCall` at the blocks of
`CasesOnPaths` and `tagged := pathsTagged code`, for every body and parameter list. -/
theorem taggedPaths_of_pathsTagged (code : Code .impure) (parameters : List (Param .impure)) :
    ∀ parameter ∈ parameters, pathsTagged code parameter = true →
      CasesOnPaths parameter.fvarId code ∧
        CertiLean.EmitC.Direct.isObjectType parameter.type = true := by
  intro parameter _ tagged
  simp only [pathsTagged, Bool.and_eq_true] at tagged
  exact ⟨CasesOnPaths.of_casesOnPaths tagged.1, tagged.2⟩

end ByteComparisons

/-- A constructor value of a later state is one of an earlier state that had, at every address of
an object of the later state, an object with the same payload. -/
theorem ObjectTagDiscriminant.of_payloads {state later : CertiLean.Runtime.State}
    {value : CertiLean.Runtime.Value}
    (payloads : ∀ ⦃candidate found⦄, later.heap candidate = some found →
      ∃ before, state.heap candidate = some before ∧ before.payload = found.payload)
    (tagged : ObjectTagDiscriminant later value) : ObjectTagDiscriminant state value := by
  cases tagged with
  | tagged payload fits => exact .tagged payload fits
  | heap address object lookup objectFields usizeFields scalarBytes constructor =>
      obtain ⟨before, beforeLookup, payload⟩ := payloads lookup
      exact .heap address before beforeLookup objectFields usizeFields scalarBytes
        (payload.trans constructor)

open CertiLean.Runtime in
/-- `PathsFact blocks fact`: a fact `fact state value` that a `cases` block whose alternatives
satisfy `blocks` gives the object value it inspects in a well-formed state, when the block selects
an arm (`atBlock`), and that holds in a state that had, at every address of an object of a later
state where it holds, an object with the same payload (`back`). -/
structure PathsFact (blocks : List (Alt .impure) → Prop)
    (fact : CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop) : Prop where
  atBlock : ∀ {state : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
    {alternatives : List (Alt .impure)} {tag : Nat} {body : Code .impure},
    state.WellFormed RuntimeLimits.lean64 → value.IsObject → blocks alternatives →
      value.caseTag? state = some tag → selectAlt? tag alternatives = some body →
        fact state value
  back : ∀ {state later : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value},
    (∀ ⦃candidate found⦄, later.heap candidate = some found →
      ∃ before, state.heap candidate = some before ∧ before.payload = found.payload) →
    fact later value → fact state value

/-- Constructor values (`ObjectTagDiscriminant`) are a `PathsFact` of the blocks of
`CasesOnPaths`, whose alternatives all name constructors within the limits
`RuntimeLimits.lean64`: such a block reads the case tag of a constructor value
(`ObjectTagDiscriminant.of_caseTag`, `tag_lt_of_selectAlt?`), and a constructor value is one of
every earlier state with the same payloads (`ObjectTagDiscriminant.of_payloads`). -/
theorem PathsFact.constructors :
    PathsFact (fun alternatives => ∀ alternative ∈ alternatives, ∃ info,
      CertiLean.AltConstructor alternative = some info ∧
        CertiLean.CtorReady RuntimeLimits.lean64 info) ObjectTagDiscriminant where
  atBlock wellFormed object constructors caseTag selected :=
    ObjectTagDiscriminant.of_caseTag wellFormed object caseTag
      (tag_lt_of_selectAlt? constructors selected)
  back payloads tagged := ObjectTagDiscriminant.of_payloads payloads tagged

open CertiLean.Runtime in
/-- In a run of a code that is `CasesOnPathsWith blocks x`, at the model of the body runs of
closed calls whose decrements are the concrete ones (`DecrementRefinement`), from a well-formed
state, an object value of `x` has every `PathsFact` of `blocks`. By induction on
`CasesOnPathsWith`: the block on `x` reads the case tag of its value (`PathsFact.atBlock`); a
block on another local runs a selected arm in the same state; an increment or a decrement keeps
the value of `x`, well-formedness and the payload of every object it leaves
(`Increment.payloads`, `ReferenceDecrement.payloads`, `PathsFact.back`). -/
theorem CasesOnPathsWith.fact_of_exec {primitives : Primitives}
    (decrementRefinement : DecrementRefinement primitives)
    {calls : Source.CallRel (model primitives)} {joins : JoinEnv}
    {blocks : List (Alt .impure) → Prop}
    {fact : CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (facts : PathsFact blocks fact) {x : FVarId} {value : CertiLean.Runtime.Value}
    (object : value.IsObject) {code : Code .impure} (paths : CasesOnPathsWith blocks x code) :
    ∀ {state : CertiLean.Runtime.State}
      {result : ExecResult (Source.withCall (model primitives) calls)},
      Exec (Source.withCall (model primitives) calls) joins state code result →
      state.WellFormed RuntimeLimits.lean64 → state.read x = some value →
      fact state value := by
  induction paths with
  | block same alternatives =>
      intro state result run wellFormed read
      match run with
      | .cases discriminant caseTag selected _ =>
          rw [same] at discriminant
          have equal :=
            Option.some.inj ((show state.read x = _ from discriminant).symm.trans read)
          subst equal
          exact facts.atBlock wellFormed object alternatives (Value.caseTag?_of_readTag? caseTag)
            selected
  | arms _ ih =>
      intro state result run wellFormed read
      match run with
      | .cases _ _ selected armRun =>
          obtain ⟨alternative, member, code_eq, _⟩ :=
            CertiLean.Source.Ownership.Invariant.selectAlt?_alt selected
          subst code_eq
          exact ih alternative member armRun wellFormed read
  | increment _ ih =>
      intro state result run wellFormed read
      match run with
      | .increment _ step next =>
          have concrete : Increment _ _ _ _ _ _ := step
          exact facts.back concrete.payloads
            (ih next (Increment.preserves_wellFormed _ _ _ _ _ _ concrete wellFormed)
              ((Increment.preserves_read _ _ _ _ _ _ concrete x).trans read))
  | decrement _ ih =>
      intro state result run wellFormed read
      match run with
      | .decrement _ step next =>
          have concrete := decrementRefinement.decrement step
          refine facts.back concrete.payloads
            (ih next ?_ ((concrete.preserves_read x).trans read))
          cases concrete with
          | taggedChecked => exact wellFormed
          | genericHeap _ release =>
              exact SynchronousRelease.preserves_wellFormed _ _ _ _ release wellFormed

open CertiLean.Runtime in
/-- After the parameters `params` are bound to `values` in the entered caller state `state`
(which keeps its heap), a run of a body that is `CasesOnPathsWith blocks` of a parameter, at the
model of the body runs of closed calls whose decrements are the concrete ones, gives an object
argument of that parameter every `PathsFact` of `blocks` in `state`. -/
theorem CasesOnPathsWith.fact_of_body {primitives : Primitives}
    (decrementRefinement : DecrementRefinement primitives)
    {calls : Source.CallRel (model primitives)} {joins : JoinEnv} {params : List (Param .impure)}
    {values : List CertiLean.Runtime.Value} {state bound : CertiLean.Runtime.State}
    {code : Code .impure} {result : ExecResult (Source.withCall (model primitives) calls)}
    {blocks : List (Alt .impure) → Prop}
    {fact : CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (facts : PathsFact blocks fact)
    (paramsNodup : (params.map fun parameter => parameter.fvarId.name).Nodup)
    (binding : CertiLean.bindParams (model primitives) params values (Source.Model.enter state) =
      some bound)
    (run : Exec (Source.withCall (model primitives) calls) joins bound code result)
    (wellFormed : state.WellFormed RuntimeLimits.lean64)
    {parameter : Param .impure} {value : CertiLean.Runtime.Value}
    (pair : (parameter, value) ∈ params.zip values)
    (paths : CasesOnPathsWith blocks parameter.fvarId code)
    (object : value.IsObject) : fact state value := by
  have read : bound.read parameter.fvarId = some value :=
    bindParams_read_of_mem_zip paramsNodup binding pair
  have kept : bound.heap = state.heap ∧ bound.next = state.next :=
    CertiLean.bindParams_invariant (rt := model primitives)
      (fun other : CertiLean.Runtime.State => other.heap = state.heap ∧ other.next = state.next)
      (fun _ _ _ holds => holds) binding ⟨rfl, rfl⟩
  obtain ⟨heapEq, nextEq⟩ := kept
  have boundWellFormed : bound.WellFormed RuntimeLimits.lean64 := by
    refine { heapBelowNext := ?_, validObjects := ?_ }
    · show ∀ address object, bound.heap address = some object → address < bound.next
      intro address object found
      rw [heapEq] at found
      rw [nextEq]
      exact wellFormed.heapBelowNext address object found
    · intro address object found
      rw [heapEq] at found
      exact wellFormed.validObjects address object found
  refine facts.back (fun candidate found lookup => ⟨found, ?_, rfl⟩)
    (CasesOnPathsWith.fact_of_exec decrementRefinement facts object paths run boundWellFormed
      read)
  rw [← heapEq]
  exact lookup

open CertiLean.Runtime in
/-- For a closed call of a declaration `target` of `P` (distinct names, distinct parameter names,
answered by no primitive) whose body is `code`, at the primitives whose decrements are the
concrete ones, from a well-formed state, every argument kept at `tagged` has every `PathsFact` of
`blocks`, when `tagged` selects only parameters of object type that `code` is
`CasesOnPathsWith blocks` of. At `PathsFact.constructors` this is the tag premise of
`ClosureOwnedCallsRefine.ownedPapCallRunTagged`. -/
theorem CasesOnPathsWith.keptFacts_of_closedCall {primitives : Primitives}
    (decrementRefinement : DecrementRefinement primitives)
    {blocks : List (Alt .impure) → Prop}
    {fact : CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (facts : PathsFact blocks fact)
    {P : List (Decl .impure)} {target : Decl .impure} (member : target ∈ P)
    (nodup : (P.map (·.name)).Nodup)
    (paramsNodup : (target.params.toList.map fun parameter => parameter.fvarId.name).Nodup)
    {code : Code .impure} (value_eq : target.value = .code code)
    (notPrimitive : ∀ {values : List CertiLean.Runtime.Value}
      {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
      ¬ primitives.call target.name values state finalState result)
    (tagged : Param .impure → Bool)
    (taggedPaths : ∀ parameter ∈ target.params.toList, tagged parameter = true →
      CasesOnPathsWith blocks parameter.fvarId code ∧
        EmitC.Direct.isObjectType parameter.type = true)
    {values : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (call : Source.closedCall (rt := model primitives) P primitives.call Source.Model.enter
      Source.Model.leave target.name values state finalState result)
    (typed : ParametersTyped target.params.toList values)
    (wellFormed : state.WellFormed RuntimeLimits.lean64) :
    ∀ value ∈ keptArguments tagged target.params.toList values, fact state value := by
  intro value kept
  obtain ⟨parameter, isTagged, pair, typedValue⟩ := mem_keptArguments tagged typed kept
  obtain ⟨paths, objectType⟩ := taggedPaths parameter (List.of_mem_zip pair).1 isTagged
  rcases Source.closedCall_cases call with
    called | ⟨d, mem, named, body, bodyValue, entryState, bodyState, binding, execution, _⟩
  · exact (notPrimitive called).elim
  obtain rfl := Source.eq_of_mem_of_name_eq nodup mem member named
  have code_eq : DeclValue.code body = .code code := bodyValue.symm.trans value_eq
  injection code_eq with body_eq
  subst body_eq
  exact CasesOnPathsWith.fact_of_body decrementRefinement facts paramsNodup binding execution
    wellFormed pair paths (typedValue.isObject_of_isObjectType objectType)

namespace ClosureOwnedBodyReady

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified :
    Program.Certificate moduleName declarationNames output resolved runtimeBoundary
      LP64ClightContext.context runtimeHeader main}
  {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
  {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
  {callee : GeneratedCallee program runtime} {paps : List Name}

/-- The owned call node with pointers (`papCallNode`) for a callee `target` whose body is
certified by `ClosureCasesReady` at the tagged locals that `tagged` selects (`ready`), each a
parameter of object type that the body is `CasesOnPaths` of (`taggedPaths`, for instance at
`tagged := pathsTagged target.code` by `taggedPaths_of_pathsTagged`), at primitives whose
decrements are the concrete ones (`decrementRefinement`), in a module of distinct names (`nodup`)
where no primitive answers the name of `target` (`notPrimitive`): the tags of the arguments that
`ownedPapCallRunTagged` asks come from the callee's own run
(`CasesOnPathsWith.keptFacts_of_closedCall` at `PathsFact.constructors`). For every program,
runtime, module, callee and body. -/
theorem papCallNodePaths {targets : Name → Option Clight.Function}
    {declaration : LetDecl .impure} {next : Code .impure} {counted : Bool}
    {owned borrowed : List FVarId}
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (refines :
      ∀ {code : Name → Value},
        CountedApplicationsRefine runtime projectionIds code primitives.applyClosure 0 →
        (∀ {closureValue : Runtime.Value} {values : List Runtime.Value}
          {state finalState : Runtime.State} {result : Runtime.Value},
          primitives.applyClosure closureValue values state finalState result →
            result.IsObject) →
        ClosureOwnedCallsRefine certified program runtime projectionIds P primitives functions
          code paps
          (Source.closedCall (rt := Runtime.model primitives) P primitives.call
            Source.Model.enter Source.Model.leave))
    (calleeBase : callee.baseContext = resolved.context runtimeBoundary)
    (target : GeneratedCallee program runtime) (keep tagged : Param .impure → Bool)
   
    (member : target.declaration ∈ P)
    (paramsNodup : (target.declaration.params.toList.map fun param => param.fvarId.name).Nodup)
    (baseContext_eq : target.baseContext = resolved.context runtimeBoundary)
    (taggedPaths : ∀ parameter ∈ target.declaration.params.toList, tagged parameter = true →
      CasesOnPaths parameter.fvarId target.code ∧
        EmitC.Direct.isObjectType parameter.type = true)
    (ready :
      ClosureCasesReady certified program runtime projectionIds P primitives functions target paps
        ((target.declaration.params.toList.filter keep).map Param.fvarId) []
        ((target.declaration.params.toList.filter tagged).map Param.fvarId) [] target.code)
    (nextReady :
      CalleeBodyReadyAt certified program runtime projectionIds P primitives functions callee
        counted [] next)
    (leaf : ClosureLeafReady primitives next)
    (nodup : (P.map (·.name)).Nodup)
    (notPrimitive : ∀ {values : List Runtime.Value} {state finalState : Runtime.State}
      {result : Runtime.Value},
      ¬ primitives.call target.declaration.name values state finalState result)
    (call : CallLet program callee.directContext callee.lowered.function targets declaration)
    (notTail : Direct.isTailCall callee.directContext (.let declaration next) = false)
    (variables : ∀ argument ∈ call.arguments.toList, argument ≠ .erased)
    (name_eq : target.declaration.name = call.name)
    (function_eq : target.lowered.function = call.function)
    (parameterTypes :
      CallParameterTypes callee.directContext call.arguments.toList
        target.declaration.params.toList)
    (fewer :
      ∀ {sourceState : Runtime.State} {values : List Runtime.Value},
        EvalArgs (Runtime.model primitives) sourceState call.arguments.toList values →
        ParametersTyped target.declaration.params.toList values →
        ∀ value, (keptArguments keep target.declaration.params.toList values).count value ≤
          (owned.filterMap sourceState.read).count value)
    (resultType :
      ∀ value, GeneratedValueType value target.declaration.type →
        GeneratedValueType value declaration.type) :
    ClosureOwnedBodyReady certified program runtime projectionIds P primitives functions callee
      paps owned borrowed (.let declaration next) := by
  refine .ownedPapCall call notTail variables ?_ nextReady leaf
  intro code applications resultsObjects codePointers sourceState evaluatedState values result
    holds fits sourceTyped evaluation closed
  have typed := parameterTypes.parametersTyped sourceTyped evaluation
  have closedTarget :
      Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
        Source.Model.leave target.declaration.name values sourceState evaluatedState result := by
    rw [name_eq]
    exact closed
  refine ⟨closedCall_reads notPrimitive closedTarget, ?_⟩
  intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary above relation counts good valid argumentsRelated casted
  have taggedValues :=
    CasesOnPathsWith.keptFacts_of_closedCall decrementRefinement PathsFact.constructors member
      nodup paramsNodup target.value notPrimitive tagged taggedPaths closedTarget typed
      relation.sourceWellFormed
  exact (ClosureOwnedCallsRefine.ownedPapCallRunTagged refines callee calleeBase target keep
    tagged member paramsNodup baseContext_eq ready name_eq function_eq parameterTypes fewer
    resultType applications resultsObjects codePointers holds fits sourceTyped evaluation
    taggedValues closed).2 reserved allocation memory argumentValues caller callerLocals
    callerTemps continuation temporary above relation counts good valid argumentsRelated casted

end ClosureOwnedBodyReady

end CertiLean.CompCert.V318.Concrete.Runtime
