/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EmitC.NameBytes
public import CertiLean.EndToEnd.Fragment
public import CertiLean.Impure.Ready
public import CertiLean.Runtime.Closed
public import CertiLean.Runtime.Ownership.SelectAlt
public import CertiLean.Simulation.Concrete.Body.Covered.Cases
public import CertiLean.Simulation.Concrete.Body.Ground
public import CertiLean.Simulation.Concrete.Call.HeapBelow
public import CertiLean.Simulation.Concrete.Closure.OwnedPapCall
public import CertiLean.Simulation.Concrete.SelfTail.Bind

/-!
# Owned calls of callees that are one object `cases` block with partial applications

`ClosureOwnedBodyReady.papCallNode` takes a callee whose body is certified by `ClosureCasesReady`
at no tagged local, so the callee's body cannot branch on the tag of an object parameter
(`ClosureCasesReady.objectCases` needs the discriminant among the tagged locals). This module
certifies the call of a callee whose body is one `cases` block on a parameter of object type,
with constructor alternatives only, from the callee's own source run:

* `ObjectTagDiscriminant.of_caseTag`: an object value of a well-formed state whose case tag is
  below the special tags is a constructor value (`ObjectTagDiscriminant`).
* `tag_lt_of_selectAlt?`: the tag that selects an arm of constructor alternatives within the
  limits `RuntimeLimits.lean64` is below the special tags.
* `ObjectTagDiscriminant.of_exec_cases`, `of_body_cases`, `of_closedCall_cases`: so the value of
  the discriminant of a run of such a block is a constructor value, in the state of the run, in
  the caller's state before the parameters are bound, and for a closed call of a declaration whose
  body is the block.
* `ObjectTagDiscriminant.keptTags_of_closedCall_cases`: the tag premise of
  `ClosureOwnedCallsRefine.ownedPapCallRunTagged` for the parameters that `tagged` selects, when it
  selects only the discriminant, at a parameter of object type (`mem_keptArguments`).
* `closedCall_reads`: a closed call of a name that no primitive answers leaves the caller's locals
  as they were.
* `ctorAltsCheck` and `discriminantTagged`: the kernel check of the alternatives
  (`constructors_of_ctorAltsCheck`) and the tagged parameter, the discriminant at an object type
  (`taggedDiscriminant_of_discriminantTagged`).
* `ClosureOwnedBodyReady.papCallNodeCases`: the owned call node with pointers for such a callee,
  certified by `ClosureCasesReady` at the tagged locals `discriminantTagged`.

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

open CertiLean.Runtime in
/-- A well-formed state's object value whose case tag is below the special tags is a constructor
value. -/
theorem ObjectTagDiscriminant.of_caseTag {limits : RuntimeLimits}
    {state : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value} {tag : Nat}
    (wellFormed : state.WellFormed limits) (object : value.IsObject)
    (caseTag : value.caseTag? state = some tag) (small : tag < SpecialTag.promise.encode) :
    ObjectTagDiscriminant state value := by
  cases value with
  | tagged payload =>
      simp only [Value.caseTag?, Option.some.injEq] at caseTag
      subst caseTag
      exact .tagged payload (by simp [SpecialTag.encode] at small; simp [UInt32.size]; omega)
  | heap address =>
      cases lookup : state.heap address with
      | none => simp [Value.caseTag?, lookup] at caseTag
      | some heapObject =>
          simp only [Value.caseTag?, lookup, Option.map_some, Option.some.injEq] at caseTag
          have valid := wellFormed.validObjects address heapObject lookup
          unfold HeapObject.Valid at valid
          obtain ⟨_, shape⟩ := valid
          cases payloadEq : heapObject.payload with
          | constructor objectFields usizeFields scalarBytes =>
              exact .heap address heapObject lookup objectFields usizeFields scalarBytes payloadEq
          | _ =>
              rw [payloadEq] at shape
              simp [SpecialTag.encode] at small shape
              try omega
  | scalar _ => exact absurd object (by simp [Value.IsObject])

open Lean.Compiler.LCNF CertiLean.Runtime in
/-- The tag that selects an arm of alternatives that all name constructors within the limits
`RuntimeLimits.lean64` is below the special tags. -/
theorem tag_lt_of_selectAlt? {tag : Nat} {alternatives : List (Alt .impure)} {body : Code .impure}
    (constructors : ∀ alternative ∈ alternatives, ∃ info,
      AltConstructor alternative = some info ∧ CtorReady RuntimeLimits.lean64 info)
    (selected : selectAlt? tag alternatives = some body) : tag < SpecialTag.promise.encode := by
  obtain ⟨alternative, member, _, cidx⟩ :=
    CertiLean.Source.Ownership.Invariant.selectAlt?_alt selected
  obtain ⟨info, constructor, ready⟩ := constructors alternative member
  cases alternative with
  | ctorAlt found code =>
      simp only [AltConstructor, Option.some.injEq] at constructor
      subst constructor
      have bound : RuntimeLimits.lean64.maxCtorTag < SpecialTag.promise.encode := by decide
      have := ready.1
      rw [cidx found code rfl] at this
      omega
  | default code => simp [AltConstructor] at constructor
  | alt _ _ _ impossible => nomatch impossible

open CertiLean.Runtime in
/-- In a run of a `cases` block whose alternatives all name constructors within the limits
`RuntimeLimits.lean64`, at the model of the body runs of closed calls, from a well-formed state,
an object value of the discriminant is a constructor value. -/
theorem ObjectTagDiscriminant.of_exec_cases {primitives : Primitives}
    {calls : Source.CallRel (model primitives)} {joins : JoinEnv}
    {state : CertiLean.Runtime.State} {cases : Cases .impure}
    {result : ExecResult (Source.withCall (model primitives) calls)}
    (run : Exec (Source.withCall (model primitives) calls) joins state (.cases cases) result)
    (constructors : ∀ alternative ∈ cases.alts.toList, ∃ info,
      AltConstructor alternative = some info ∧ CtorReady RuntimeLimits.lean64 info)
    (wellFormed : state.WellFormed RuntimeLimits.lean64)
    {value : CertiLean.Runtime.Value} (read : state.read cases.discr = some value)
    (object : value.IsObject) : ObjectTagDiscriminant state value := by
  match run with
  | .cases discriminant caseTag selected _ =>
      have same :=
        Option.some.inj ((show state.read cases.discr = _ from discriminant).symm.trans read)
      subst same
      exact ObjectTagDiscriminant.of_caseTag wellFormed object (Value.caseTag?_of_readTag? caseTag)
        (tag_lt_of_selectAlt? constructors selected)

open CertiLean.Runtime in
/-- After the parameters `params` are bound to `values` in the entered caller state `state`
(which keeps its heap), a run of a `cases` block on a parameter, with constructor alternatives
within the limits, gives an object argument of that parameter as a constructor value in
`state`. -/
theorem ObjectTagDiscriminant.of_body_cases {primitives : Primitives}
    {calls : Source.CallRel (model primitives)} {joins : JoinEnv} {params : List (Param .impure)}
    {values : List CertiLean.Runtime.Value} {state bound : CertiLean.Runtime.State}
    {cases : Cases .impure} {result : ExecResult (Source.withCall (model primitives) calls)}
    (paramsNodup : (params.map fun parameter => parameter.fvarId.name).Nodup)
    (binding : CertiLean.bindParams (model primitives) params values (Source.Model.enter state) =
      some bound)
    (run : Exec (Source.withCall (model primitives) calls) joins bound (.cases cases) result)
    (constructors : ∀ alternative ∈ cases.alts.toList, ∃ info,
      AltConstructor alternative = some info ∧ CtorReady RuntimeLimits.lean64 info)
    (wellFormed : state.WellFormed RuntimeLimits.lean64)
    {parameter : Param .impure} {value : CertiLean.Runtime.Value}
    (pair : (parameter, value) ∈ params.zip values)
    (discriminant : cases.discr = parameter.fvarId)
    (object : value.IsObject) : ObjectTagDiscriminant state value := by
  have read : bound.read cases.discr = some value :=
    discriminant ▸ bindParams_read_of_mem_zip paramsNodup binding pair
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
  exact ObjectTagDiscriminant.of_heap_eq heapEq.symm
    (ObjectTagDiscriminant.of_exec_cases run constructors boundWellFormed read object)

open CertiLean.Runtime in
/-- A closed call of a declaration `target` of `P` (distinct names, distinct parameter names,
answered by no primitive) whose body is a `cases` block on a parameter, with constructor
alternatives within the limits, from a well-formed state: an object argument of that parameter is
a constructor value in the caller's state. -/
theorem ObjectTagDiscriminant.of_closedCall_cases {primitives : Primitives}
    {P : List (Decl .impure)} {target : Decl .impure} (member : target ∈ P)
    (nodup : (P.map (·.name)).Nodup)
    (paramsNodup : (target.params.toList.map fun parameter => parameter.fvarId.name).Nodup)
    {cases : Cases .impure} (value_eq : target.value = .code (.cases cases))
    (constructors : ∀ alternative ∈ cases.alts.toList, ∃ info,
      AltConstructor alternative = some info ∧ CtorReady RuntimeLimits.lean64 info)
    (notPrimitive : ∀ {values : List CertiLean.Runtime.Value}
      {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
      ¬ primitives.call target.name values state finalState result)
    {values : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (call : Source.closedCall (rt := model primitives) P primitives.call Source.Model.enter
      Source.Model.leave target.name values state finalState result)
    (wellFormed : state.WellFormed RuntimeLimits.lean64)
    {parameter : Param .impure} {value : CertiLean.Runtime.Value}
    (pair : (parameter, value) ∈ target.params.toList.zip values)
    (discriminant : cases.discr = parameter.fvarId)
    (object : value.IsObject) : ObjectTagDiscriminant state value := by
  rcases Source.closedCall_cases call with
    called | ⟨d, mem, named, body, bodyValue, entryState, bodyState, binding, execution, _⟩
  · exact (notPrimitive called).elim
  obtain rfl := Source.eq_of_mem_of_name_eq nodup mem member named
  have code_eq : DeclValue.code body = .code (.cases cases) := bodyValue.symm.trans value_eq
  injection code_eq with body_eq
  subst body_eq
  exact ObjectTagDiscriminant.of_body_cases paramsNodup binding execution constructors wellFormed
    pair discriminant object

/-- A value that `keptArguments keep` keeps of typed arguments is the argument of a parameter
that `keep` selects, and it has that parameter's type. -/
theorem mem_keptArguments (keep : Param .impure → Bool)
    {params : List (Param .impure)} {values : List CertiLean.Runtime.Value}
    (typed : ParametersTyped params values) {value : CertiLean.Runtime.Value}
    (member : value ∈ keptArguments keep params values) :
    ∃ parameter, keep parameter = true ∧ (parameter, value) ∈ params.zip values ∧
      GeneratedValueType value parameter.type := by
  revert member
  induction typed with
  | nil => intro member; simp [keptArguments] at member
  | @cons parameter params argument arguments head tail ih =>
      intro member
      simp only [keptArguments] at member
      by_cases kept : keep parameter = true
      · rw [ite_eq_left kept] at member
        rcases List.mem_cons.mp member with rfl | member
        · exact ⟨parameter, kept, by rw [List.zip_cons_cons]; exact List.mem_cons_self, head⟩
        · obtain ⟨found, keptFound, pair, typedFound⟩ := ih member
          exact ⟨found, keptFound, by rw [List.zip_cons_cons]; exact List.mem_cons_of_mem _ pair,
            typedFound⟩
      · rw [ite_eq_right kept] at member
        obtain ⟨found, keptFound, pair, typedFound⟩ := ih member
        exact ⟨found, keptFound, by rw [List.zip_cons_cons]; exact List.mem_cons_of_mem _ pair,
          typedFound⟩

open CertiLean.Runtime in
/-- The tag premise of `ClosureOwnedCallsRefine.ownedPapCallRunTagged`: for a closed call of a
declaration whose body is a `cases` block with constructor alternatives within the limits, from
a well-formed state, every argument kept at `tagged` is a constructor value, when `tagged`
selects only the discriminant, at a parameter of object type. -/
theorem ObjectTagDiscriminant.keptTags_of_closedCall_cases {primitives : Primitives}
    {P : List (Decl .impure)} {target : Decl .impure} (member : target ∈ P)
    (nodup : (P.map (·.name)).Nodup)
    (paramsNodup : (target.params.toList.map fun parameter => parameter.fvarId.name).Nodup)
    {cases : Cases .impure} (value_eq : target.value = .code (.cases cases))
    (constructors : ∀ alternative ∈ cases.alts.toList, ∃ info,
      AltConstructor alternative = some info ∧ CtorReady RuntimeLimits.lean64 info)
    (notPrimitive : ∀ {values : List CertiLean.Runtime.Value}
      {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
      ¬ primitives.call target.name values state finalState result)
    (tagged : Param .impure → Bool)
    (taggedDiscriminant : ∀ parameter ∈ target.params.toList, tagged parameter = true →
      parameter.fvarId = cases.discr ∧ EmitC.Direct.isObjectType parameter.type = true)
    {values : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (call : Source.closedCall (rt := model primitives) P primitives.call Source.Model.enter
      Source.Model.leave target.name values state finalState result)
    (typed : ParametersTyped target.params.toList values)
    (wellFormed : state.WellFormed RuntimeLimits.lean64) :
    ∀ value ∈ keptArguments tagged target.params.toList values,
      ObjectTagDiscriminant state value := by
  intro value kept
  obtain ⟨parameter, isTagged, pair, typedValue⟩ :=
    mem_keptArguments tagged typed kept
  obtain ⟨discriminant, objectType⟩ :=
    taggedDiscriminant parameter (List.of_mem_zip pair).1 isTagged
  exact ObjectTagDiscriminant.of_closedCall_cases member nodup paramsNodup value_eq constructors
    notPrimitive call wellFormed pair discriminant.symm
    (typedValue.isObject_of_isObjectType objectType)

open CertiLean.Runtime in
/-- A closed call of a name that no primitive answers leaves the caller's locals as they were. -/
theorem closedCall_reads {primitives : Primitives} {P : List (Decl .impure)}
    {name : Lean.Name}
    (notPrimitive : ∀ {values : List CertiLean.Runtime.Value}
      {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
      ¬ primitives.call name values state finalState result)
    {values : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (call : Source.closedCall (rt := model primitives) P primitives.call Source.Model.enter
      Source.Model.leave name values state finalState result) :
    ∀ fvarId, finalState.read fvarId = state.read fvarId := by
  rcases Source.closedCall_cases call with
    called | ⟨_, _, _, _, _, _, _, _, _, rfl⟩
  · exact (notPrimitive called).elim
  · intro _
    rfl


/-- Whether every alternative names a constructor within the limits `RuntimeLimits.lean64`, with no
default alternative. -/
def ctorAltsCheck (alternatives : List (Alt .impure)) : Bool :=
  alternatives.all fun alternative =>
    match alternative with
    | .ctorAlt info _ _ => CertiLean.EndToEnd.ctorCheck info
    | _ => false

/-- The `constructors` premise of `ObjectTagDiscriminant.keptTags_of_closedCall_cases`, from
`ctorAltsCheck`. -/
theorem constructors_of_ctorAltsCheck {alternatives : List (Alt .impure)}
    (checked : ctorAltsCheck alternatives = true) :
    ∀ alternative ∈ alternatives, ∃ info,
      CertiLean.AltConstructor alternative = some info ∧
        CertiLean.CtorReady RuntimeLimits.lean64 info := by
  intro alternative member
  have passes := List.all_eq_true.mp checked alternative member
  match alternative, passes with
  | .ctorAlt info _ _, passes =>
      exact ⟨info, rfl, CertiLean.EndToEnd.ctorReady_of_ctorCheck passes⟩
  | .default _, passes => simp at passes
  | .alt .., passes => simp at passes

section ByteComparisons

attribute [local instance high] CertiLean.EmitC.Utf8.FVarId.bytesBEq

/-- The parameter is the discriminant `discr` and has an object type. Variables are compared by the
UTF-8 bytes of their names. -/
def discriminantTagged (discr : FVarId) (parameter : Param .impure) : Bool :=
  parameter.fvarId == discr && CertiLean.EmitC.Direct.isObjectType parameter.type

/-- The `taggedDiscriminant` premise of `ObjectTagDiscriminant.keptTags_of_closedCall_cases` at
`tagged := discriminantTagged discr`, for every parameter list. -/
theorem taggedDiscriminant_of_discriminantTagged (discr : FVarId)
    (parameters : List (Param .impure)) :
    ∀ parameter ∈ parameters, discriminantTagged discr parameter = true →
      parameter.fvarId = discr ∧ CertiLean.EmitC.Direct.isObjectType parameter.type = true := by
  intro parameter _ tagged
  simp only [discriminantTagged, Bool.and_eq_true] at tagged
  exact ⟨eq_of_beq tagged.1, tagged.2⟩

end ByteComparisons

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

/-- The owned call node with pointers (`papCallNode`) for a callee `target` whose body is one
`cases` block `cases` (`body_eq`) on a parameter of object type, whose alternatives all name
constructors within the limits `RuntimeLimits.lean64` (`ctorAltsCheck`), and whose body is
certified by `ClosureCasesReady` at the tagged locals `discriminantTagged cases.discr` (`ready`),
in a module of distinct names (`nodup`) where no primitive answers the name of `target`
(`notPrimitive`): the tags of the arguments that `ownedPapCallRunTagged` asks come from the
callee's own run (`ObjectTagDiscriminant.keptTags_of_closedCall_cases`). For every program,
runtime, module, callee and body. -/
theorem papCallNodeCases {cases : Cases .impure} {targets : Name → Option Clight.Function}
    {declaration : LetDecl .impure} {next : Code .impure} {counted : Bool}
    {owned borrowed : List FVarId}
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
    (target : GeneratedCallee program runtime) (keep : Param .impure → Bool)
    (member : target.declaration ∈ P)
    (paramsNodup : (target.declaration.params.toList.map fun param => param.fvarId.name).Nodup)
    (baseContext_eq : target.baseContext = resolved.context runtimeBoundary)
    (ready :
      ClosureCasesReady certified program runtime projectionIds P primitives functions target paps
        ((target.declaration.params.toList.filter keep).map Param.fvarId) []
        ((target.declaration.params.toList.filter (discriminantTagged cases.discr)).map
          Param.fvarId) [] target.code)
    (nextReady :
      CalleeBodyReadyAt certified program runtime projectionIds P primitives functions callee
        counted [] next)
    (leaf : ClosureLeafReady primitives next)
    (nodup : (P.map (·.name)).Nodup) (body_eq : target.code = .cases cases)
    (checked : ctorAltsCheck cases.alts.toList = true)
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
  have value_eq : target.declaration.value = .code (.cases cases) :=
    target.value.trans (congrArg DeclValue.code body_eq)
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
    ObjectTagDiscriminant.keptTags_of_closedCall_cases member nodup paramsNodup value_eq
      (constructors_of_ctorAltsCheck checked) notPrimitive (discriminantTagged cases.discr)
      (taggedDiscriminant_of_discriminantTagged cases.discr _) closedTarget typed
      relation.sourceWellFormed
  exact (ClosureOwnedCallsRefine.ownedPapCallRunTagged refines callee calleeBase target keep
    (discriminantTagged cases.discr) member paramsNodup baseContext_eq ready name_eq function_eq
    parameterTypes fewer resultType applications resultsObjects codePointers holds fits
    sourceTyped evaluation taggedValues closed).2 reserved allocation memory argumentValues caller
    callerLocals callerTemps continuation temporary above relation counts good valid
    argumentsRelated casted

end ClosureOwnedBodyReady

end CertiLean.CompCert.V318.Concrete.Runtime
