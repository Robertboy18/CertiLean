/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Closure.ObjTagRun

/-!
# The closed calls of callees that release owned parameters before closure applications

A generated function whose body is certified by `ClosureCasesReady` (`Closure/ObjTag.lean`)
releases some of its parameters, branches on object constructors or decrements shared closures
before it applies closures: the compiler's `f._redArg` callees of `reduceArity` that drop an
instance argument (`dec inst`) before they apply a closure parameter have this shape. Its call is a
counted run only from a caller state whose arguments meet the entry premises of
`ClosureCasesReady.closureCountedCallRunTo`. This module states that call contract for a call
relation and proves it for the closed calls of a module:

* `ClosureOwnedCallsRefine certified program runtime projectionIds P primitives functions code
  paps calls`: for every generated callee of a declaration of `P`, emitted in the context of the
  function section, whose body is certified by `ClosureCasesReady … paps` on the parameters that
  `keep` selects as owned locals, the room `room` and the parameters that `tagged` and `shared`
  select, every call of `calls` at its name on arguments of its parameter types, from a state
  whose arguments of the parameters that `keep` selects are `Runtime.ArgumentsReady`, whose counts
  have room for `room`, whose arguments of the parameters that `tagged` selects are constructor
  values and whose arguments of the parameters that `shared` selects are `SharedValues`, keeps the
  caller's reads and is a call run of the callee's lowered function from headroom 0 to headroom 0
  from the callers whose memory relates the closure objects of the source heap to their blocks by
  `code`, with the counts after the return;
* `ClosureOwnedCallsRefine.of_closedCall`: the closed calls of `P` (`Source.closedCall`) meet it
  when they are counted runs of the functions that `functions` maps (`CountedCallsRefine … 0`),
  the names of the declarations of `P` are distinct, no primitive call answers such a name and the
  closure applications of the primitives refine `lean_apply_n` at `code` and return objects: a
  closed call at the name of such a callee is a run of its body (`Source.closedCall_cases`), which
  `ClosureCasesReady.closureCountedCallRunTo` simulates;
* `ClosureOwnedCallsRefine.ownedCallRun`: the runs of the owned call node
  `ClosureOwnedBodyReady.ownedCall` from the `ClosureOwnedCallsRefine` of every code map whose
  closure applications refine, at a callee certified by `ClosureCasesReady` with no partially
  applied function, no tagged and no shared parameter: the caller passes values that its owned
  locals read at most as often to the owned parameters (`OwnedLocalsReady.argumentsReady`), from a
  room at least the callee's;
* `keptArguments_evalArgs`, `keptArguments_count_le`: when the argument expressions of the
  parameters that `keep` selects are distinct owned locals of the caller, the values that these
  parameters receive occur at most as often among the reads of the owned locals: the premise
  `fewer` of `ownedCallRun` from a check of the call's arguments.

All results hold for every program, runtime, module, primitives, function map and code map.
Claim level (1).
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/--
`ClosureOwnedCallsRefine certified program runtime projectionIds P primitives functions code paps
calls`: the calls of `calls` at the generated callees of `P` whose bodies are certified by
`ClosureCasesReady … paps` are call runs of their lowered functions from the caller states that
meet the entry premises of `ClosureCasesReady.closureCountedCallRunTo`.

For every generated callee `callee` whose declaration is a declaration of `P` with distinct
parameter names, emitted in the context of the function section of `certified`, at which `code`
maps every function of `paps` to the block of its emitted C function, and whose body is certified
by `ClosureCasesReady … paps` on the owned locals of the parameters that `keep` selects, no
borrowed local, the room `room` and the locals of the parameters that `tagged` and `shared` select,
every call of `calls` at the callee's name on arguments of its parameter types, from a state where
the arguments that `keep` selects are `Runtime.ArgumentsReady` at `closures`, the counts have room
for `room`, the arguments that `tagged` selects are constructor values and the arguments that
`shared` selects are `SharedValues`, where `closures` is `false` when `shared` selects a parameter,
keeps the caller's reads and is a `CountedClightCallRunAboveTo` of the callee's
lowered function from headroom 0 to headroom 0 at the closure heap relation of `code`, whose
result has the generated type of the callee's result type.

A definition of the interface, no claim level.
-/
def ClosureOwnedCallsRefine
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    (certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main)
    (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (P : List (Decl .impure))
    (primitives : Runtime.Primitives) (functions : Name → Option Clight.Function)
    (code : Name → Value) (paps : List Name)
    (calls : Source.CallRel (Runtime.model primitives)) : Prop :=
  ∀ (callee : GeneratedCallee program runtime) (keep tagged shared : Param .impure → Bool)
    {room : Nat} {closures : Bool},
    callee.declaration ∈ P →
    (callee.declaration.params.toList.map fun param => param.fvarId.name).Nodup →
    callee.baseContext = resolved.context runtimeBoundary →
    (∀ {f : Name}, f ∈ paps → ∀ {info : Direct.FunctionInfo}
      (source :
        PartialApplicationSourceFunction callee.directContext LP64ClightContext.context f info)
      block, (clightModel program runtime).findSymbol source.identifier = some block →
        code f = .pointer block Offset.zero) →
    ClosureCasesReady certified program runtime projectionIds P primitives functions callee paps
      ((callee.declaration.params.toList.filter keep).map Param.fvarId) [] room
      ((callee.declaration.params.toList.filter tagged).map Param.fvarId)
      ((callee.declaration.params.toList.filter shared).map Param.fvarId) callee.code →
    ∀ {arguments : List Runtime.Value} {state finalState : Runtime.State}
      {result : Runtime.Value},
      calls callee.declaration.name arguments state finalState result →
      ParametersTyped callee.declaration.params.toList arguments →
      CertiLean.Runtime.ArgumentsReady
        (keptArguments keep callee.declaration.params.toList arguments) state closures →
      CountsFit room state →
      (∀ value ∈ keptArguments tagged callee.declaration.params.toList arguments,
        ObjectTagDiscriminant state value) →
      CertiLean.Runtime.SharedValues
        (keptArguments shared callee.declaration.params.toList arguments) state →
      (closures = true → ∀ param, shared param = false) →
      (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
        CountedClightCallRunAboveTo (fun _ _ _ => True)
          (fun allocation sourceState memory =>
            EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
          (fun _ _ _ => True) program runtime projectionIds callee.lowered.function
          (GeneratedValueType · callee.declaration.type) 0 0 arguments state finalState result

/-- Evaluation commutes with keeping the arguments of the parameters that `keep` selects: the kept
argument expressions evaluate to the kept values. -/
theorem keptArguments_evalArgs {rt : RuntimeModel} {state : rt.State}
    (keep : Param .impure → Bool) :
    ∀ {params : List (Param .impure)} {arguments : List (Arg .impure)} {values : List rt.Value},
      EvalArgs rt state arguments values →
        EvalArgs rt state (keptArguments keep params arguments)
          (keptArguments keep params values) := by
  intro params
  induction params with
  | nil => intro _ _ evaluation; exact evaluation
  | cons param params rest =>
      intro _ _ evaluation
      cases evaluation with
      | nil => exact .nil
      | cons head tail =>
          cases kept : keep param
          · simp only [keptArguments, kept, Bool.false_eq_true, ↓reduceIte]
            exact rest tail
          · simp only [keptArguments, kept, ↓reduceIte]
            exact .cons head (rest tail)

/-- **Distinct owned locals passed to the kept parameters.** When the argument expressions of the
parameters that `keep` selects are the locals `passed` (`kept`), which are distinct (`nodup`) and
owned locals of the caller (`sub`), every value that these parameters receive occurs at most as
often among the reads of the owned locals `owned` as among the kept values. This is the premise
`fewer` of `ownedCallRun`, decided on the call's arguments. -/
theorem keptArguments_count_le {primitives : Runtime.Primitives} {keep : Param .impure → Bool}
    {params : List (Param .impure)} {arguments : List (Arg .impure)} {owned passed : List FVarId}
    (kept : keptArguments keep params arguments = passed.map Arg.fvar) (nodup : passed.Nodup)
    (sub : ∀ fvarId ∈ passed, fvarId ∈ owned) {state : Runtime.State}
    {values : List Runtime.Value}
    (evaluation : EvalArgs (Runtime.model primitives) state arguments values)
    (value : Runtime.Value) :
    (keptArguments keep params values).count value ≤ (owned.filterMap state.read).count value := by
  have fvars : ∀ (passed : List FVarId) {rt : RuntimeModel} {state : rt.State}
      {keptValues : List rt.Value},
      EvalArgs rt state (passed.map Arg.fvar) keptValues →
        keptValues = passed.filterMap (rt.read state) := by
    intro passed
    induction passed with
    | nil =>
        intro _ _ _ reads
        rw [List.map_nil] at reads
        cases reads
        rfl
    | cons fvarId passed rest =>
        intro _ _ _ reads
        rw [List.map_cons] at reads
        cases reads with
        | cons head tail => rw [List.filterMap_cons_some head.fvar_read, ← rest tail]
  have bound : ∀ (passed owned : List FVarId), passed.Nodup →
      (∀ fvarId ∈ passed, fvarId ∈ owned) →
        (passed.filterMap state.read).count value ≤ (owned.filterMap state.read).count value := by
    intro passed
    induction passed with
    | nil => intro _ _ _; simp
    | cons fvarId passed rest =>
        intro owned nodup sub
        rw [List.nodup_cons] at nodup
        have member : fvarId ∈ owned := sub fvarId (by simp)
        have restSub : ∀ other ∈ passed, other ∈ owned.erase fvarId := fun other otherMember =>
          (List.mem_erase_of_ne (fun same : other = fvarId => nodup.1 (same ▸ otherMember))).2
            (sub other (List.mem_cons_of_mem _ otherMember))
        rw [(List.Perm.filterMap state.read (List.perm_cons_erase member)).count_eq]
        cases read : state.read fvarId with
        | none =>
            rw [List.filterMap_cons_none read, List.filterMap_cons_none read]
            exact rest _ nodup.2 restSub
        | some _ =>
            rw [List.filterMap_cons_some read, List.filterMap_cons_some read, List.count_cons,
              List.count_cons]
            exact Nat.add_le_add_right (rest _ nodup.2 restSub) _
  have keptReads : keptArguments keep params values = passed.filterMap state.read :=
    fvars passed (rt := Runtime.model primitives) (state := state)
      (keptValues := keptArguments keep params values)
      (by rw [← kept]; exact keptArguments_evalArgs keep evaluation)
  rw [keptReads]
  exact bound passed owned nodup sub

namespace ClosureOwnedCallsRefine

/--
**The closed calls of a module at callees that release owned parameters before closure
applications refine (claim level 1).**

Let `program` be assembled from `certified` (`checkedProgramInput`), the typed closed calls of the
module `P` over `primitives.call` (`Source.closedCall`) be counted runs at headroom 0 of the
functions that `functions` maps, from all the arguments (`refined`) and from the arguments that
the C functions take (`entries`), the names of the declarations of `P` be distinct
(`nodup`), no primitive call answer the name of a declaration of `P` (`primitive`), and the closure
applications of `primitives` refine the external call of `lean_apply_n` at `code` and headroom 0
(`applications`) and return objects (`resultsObjects`). Then the closed calls of `P` are
`ClosureOwnedCallsRefine … code paps`: a closed call at the name of a callee is not a primitive
call, so it is a run of the body of the declaration of `P` with that name
(`Source.closedCall_cases`), which is the callee's declaration (`nodup`), under the closed calls;
`ClosureCasesReady.closureCountedCallRunTo` at those calls is the run, and the caller's reads are
kept since the return restores the caller's frame.
-/
theorem of_closedCall
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
    {code : Name → Value} {paps : List Name}
    (checkedProgramInput : program.input = certified.program)
    (refined :
      CountedCallsRefine program runtime projectionIds P functions 0
        (Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave))
    (entries :
      CountedCallsRefineEntries program runtime projectionIds P functions 0
        (Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave))
    (applications : CountedApplicationsRefine runtime projectionIds code primitives.applyClosure 0)
    (resultsObjects :
      ∀ {closureValue : Runtime.Value} {values : List Runtime.Value}
        {state finalState : Runtime.State} {result : Runtime.Value},
        primitives.applyClosure closureValue values state finalState result → result.IsObject)
    (nodup : (P.map (·.name)).Nodup)
    (primitive :
      ∀ name arguments state finalState result,
        primitives.call name arguments state finalState result → ∀ d ∈ P, d.name ≠ name) :
    ClosureOwnedCallsRefine certified program runtime projectionIds P primitives functions code
      paps
      (Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
        Source.Model.leave) := by
  intro callee keep tagged shared room closures member paramsNodup baseContext_eq codePointers
    ready arguments state finalState result call typed entry fits tags sharedArguments
    sharedClosures
  rcases Source.closedCall_cases call with
    called | ⟨d, mem, named, body, value, entryState, bodyState, binding, execution, rfl⟩
  · exact (primitive _ _ _ _ _ called _ member rfl).elim
  obtain rfl := Source.eq_of_mem_of_name_eq nodup mem member named
  have code_eq : DeclValue.code body = .code callee.code := value.symm.trans callee.value
  injection code_eq with body_eq
  subst body_eq
  exact
    ⟨fun _ => rfl,
      ClosureCasesReady.closureCountedCallRunTo checkedProgramInput (fun _ _ _ _ _ closed => closed)
        refined entries applications resultsObjects (fun _ _ _ => True) callee baseContext_eq
        codePointers keep tagged shared ready entry fits tags sharedArguments sharedClosures
        paramsNodup typed
        ((Source.bindParams_withCall (rt := Runtime.model primitives)
          (Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
            Source.Model.leave) _ _ _).trans binding)
        execution⟩

/--
**The run of a call that passes owned locals to owned parameters (claim level 1).**

Let the calls `calls` be `ClosureOwnedCallsRefine … code []` at every code map `code` whose closure
applications refine the external call of `lean_apply_n` at headroom 0 and return objects
(`refines`; `of_closedCall` gives it for the closed calls of a module), and `target` a generated
callee of a declaration of `P` with distinct parameter names, emitted in the context of the
function section, whose body is certified by `ClosureCasesReady … target []` on the parameters that
`keep` selects as owned locals, no borrowed local, the room `room` and no tagged and no shared
parameter. Then a call of `calls` at the name of `target` (`name_eq`), on the values of arguments
`arguments` that have its parameter types in the caller's context `directContext`
(`parameterTypes`), from a state where the caller's owned locals `owned` and borrowed locals
`borrowed` are `OwnedLocalsReady` and the counts have room for `callerRoom ≥ room` (`roomFit`),
when each value that the parameters selected by `keep` receive occurs at most as often among the
reads of `owned` (`fewer`), keeps the caller's reads and is a `CountedClightCallRunAboveTo` of the
callee's lowered function (`function_eq`) from headroom 0 to headroom 0 at the closure heap relation
of `code`, whose result has the type `type` (`resultType`). These are the runs of
`ClosureOwnedBodyReady.ownedCall`.
-/
theorem ownedCallRun
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
    {calls : Source.CallRel (Runtime.model primitives)}
    (refines :
      ∀ {code : Name → Value},
        CountedApplicationsRefine runtime projectionIds code primitives.applyClosure 0 →
        (∀ {closureValue : Runtime.Value} {values : List Runtime.Value}
          {state finalState : Runtime.State} {result : Runtime.Value},
          primitives.applyClosure closureValue values state finalState result →
            result.IsObject) →
        ClosureOwnedCallsRefine certified program runtime projectionIds P primitives functions
          code [] calls)
    (target : GeneratedCallee program runtime) (keep : Param .impure → Bool) {room : Nat}
    (member : target.declaration ∈ P)
    (paramsNodup : (target.declaration.params.toList.map fun param => param.fvarId.name).Nodup)
    (baseContext_eq : target.baseContext = resolved.context runtimeBoundary)
    (ready :
      ClosureCasesReady certified program runtime projectionIds P primitives functions target []
        ((target.declaration.params.toList.filter keep).map Param.fvarId) [] room [] []
        target.code)
    {directContext : Direct.Context} {owned borrowed : List FVarId} {callerRoom : Nat}
    {name : Name} {arguments : List (Arg .impure)} {function : Clight.Function} {type : Expr}
    (name_eq : target.declaration.name = name)
    (function_eq : target.lowered.function = function)
    (parameterTypes :
      CallParameterTypes directContext arguments target.declaration.params.toList)
    (fewer :
      ∀ {sourceState : Runtime.State} {values : List Runtime.Value},
        EvalArgs (Runtime.model primitives) sourceState arguments values →
        ParametersTyped target.declaration.params.toList values →
        ∀ value, (keptArguments keep target.declaration.params.toList values).count value ≤
          (owned.filterMap sourceState.read).count value)
    (roomFit : room ≤ callerRoom)
    (resultType :
      ∀ value, GeneratedValueType value target.declaration.type → GeneratedValueType value type) :
    ∀ {code : Name → Value},
      CountedApplicationsRefine runtime projectionIds code primitives.applyClosure 0 →
      (∀ {closureValue : Runtime.Value} {values : List Runtime.Value}
        {state finalState : Runtime.State} {result : Runtime.Value},
        primitives.applyClosure closureValue values state finalState result →
          result.IsObject) →
      ∀ {sourceState evaluatedState : Runtime.State} {values : List Runtime.Value}
        {result : Runtime.Value},
        CertiLean.Runtime.OwnedLocalsReady owned borrowed sourceState true →
        CountsFit callerRoom sourceState →
        SourceStateTyped directContext sourceState →
        EvalArgs (Runtime.model primitives) sourceState arguments values →
        calls name values sourceState evaluatedState result →
        (∀ fvarId, evaluatedState.read fvarId = sourceState.read fvarId) ∧
          CountedClightCallRunAboveTo (fun _ _ _ => True)
            (fun allocation sourceState memory =>
              EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
            (fun _ _ _ => True) program runtime projectionIds function
            (fun value => GeneratedValueType value type) 0 0 values sourceState evaluatedState
            result := by
  intro code applications resultsObjects sourceState evaluatedState values result holds fits
    sourceTyped evaluation call
  subst name_eq function_eq
  have typed := parameterTypes.parametersTyped sourceTyped evaluation
  have none : (target.declaration.params.toList.filter fun _ => false).map Param.fvarId = [] := by
    simp
  have readyAt :
      ClosureCasesReady certified program runtime projectionIds P primitives functions target []
        ((target.declaration.params.toList.filter keep).map Param.fvarId) [] room
        ((target.declaration.params.toList.filter fun _ => false).map Param.fvarId)
        ((target.declaration.params.toList.filter fun _ => false).map Param.fvarId)
        target.code := by
    rw [none]
    exact ready
  obtain ⟨reads, run⟩ :=
    refines applications resultsObjects target keep (fun _ => false) (fun _ => false) member
      paramsNodup baseContext_eq (fun member => nomatch member) readyAt call typed
      (holds.argumentsReady (fewer evaluation typed)) (fits.mono roomFit)
      (by rw [keptArguments_false typed]; exact fun _ member => nomatch member)
      (by rw [keptArguments_false typed]; intro _ member; exact nomatch member)
      (fun _ _ => rfl)
  exact ⟨reads, run.mono (resultType _) (Nat.le_refl 0) (Nat.le_refl 0)⟩

end ClosureOwnedCallsRefine

end CertiLean.CompCert.V318.Concrete.Runtime
