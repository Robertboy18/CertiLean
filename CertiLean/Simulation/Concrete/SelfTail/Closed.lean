/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Impure.Scope
import CertiLean.Simulation.Concrete.SelfTail.Bind
import CertiLean.Simulation.Concrete.Call.Callee
import CertiLean.Simulation.Concrete.SelfTail.Restart

/-!
# The closed self tail recursion of a generated function

A declaration whose self calls are tail calls jumps back to the `_start` label of its emitted
function instead of calling it. In the source, the self call runs the body again under the closed
calls of the module `[declaration]` (`Source.Model.prims.closeCalls`). This module ties the two
together for any single declaration, by well-founded induction on the closed calls:

* `SelfTailCallee` bundles the per-declaration data: the generated function (`GeneratedCallee`)
  with its placement, readiness facts and parameter origins, distinct non-`void` parameters and a
  name that is no modeled extern. `SelfTailFunction` adds the located body under the restarts of
  its self tail calls (`SelfTailRestart` at the root frame `none`).
* `SelfTailCallee.rootAt` is the located root at `_start` in every frame whose state relation,
  parameter reads and local allocation hold.
* `SelfTailCallee.BodyAt` is the located body at a root frame (`Option RootFrame`) over any
  primitives, under the restarts of its self tail calls at that frame; at `none` it is the field
  `body` of a `SelfTailFunction`.
* `SelfTailCallee.StartRuns` is the call relation of the runs of the lowered body from `_start`
  at a root frame, in every frame whose source state is the callee frame of the bound parameters;
  at `some ⟨reserved, rootMemory, returnType⟩` the runs also preserve the `reserved` blocks and
  type the result (`RootFrame.ReturnTyped`).
* `SelfTailCallee.RecursiveUnder` is the located body under every call relation contained in
  `StartRuns` at `none`. `SelfTailCallee.restart` proves every restart from `StartRuns`, at
  every root frame: the frame after the assignments of a self tail call agrees with the callee
  frame of the call on every parameter (`selfTailAssignedPairs_bindParams_read`), so its state
  relation, parameter reads and local allocation are those of the callee frame.
  `SelfTailFunction.recursiveUnder` follows.
* `SelfTailCallee.startRunsOn` proves, at every root frame of a set of frames, that every closed
  call of a module in which the declaration is the only one with its name is in `StartRuns`
  (`Source.closedCall_induction`), when the body under the calls in `StartRuns` at those frames
  holds at each of them; its step is `SelfTailCallee.startRuns_of_located`, one run of the body
  from `_start` at a root frame at which the located body holds. `SelfTailCallee.startRuns` is
  its instance at one root frame, under the restarts of `restart`, and
  `SelfTailFunction.closedRecursive` is the located body over the closed primitives of
  `[declaration]` (`startRuns` at `none`).
-/

namespace CertiLean.EmitC.Simulation

open Lean.Compiler.LCNF

/-- A family of data aligned with a parameter list has data at every parameter of the list. -/
theorem ParameterVariableData.nonempty_of_mem {VariableData : Lean.FVarId → Type}
    {parameter : Param .impure} :
    ∀ {parameters : List (Param .impure)},
      ParameterVariableData VariableData parameters → parameter ∈ parameters →
        Nonempty (VariableData parameter.fvarId)
  | _, .nil, member => by cases member
  | _, .cons head tail, member => by
      rcases List.mem_cons.mp member with rfl | member
      · exact ⟨head⟩
      · exact tail.nonempty_of_mem member

end CertiLean.EmitC.Simulation

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.CompCert.V318.Concrete.Laws

/-- The primitives of the module `[declaration]` before its calls are closed: the literal
semantics and boxing of the 64-bit runtime, and the closures at the arity of the declaration. -/
abbrev selfTailBasePrimitives (declaration : Decl .impure) : CertiLean.Runtime.Primitives :=
  Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [declaration])

/-- `selfTailBasePrimitives declaration` with the calls answered by `calls`. -/
abbrev selfTailPrimitives (declaration : Decl .impure)
    (calls : Source.CallRel (CertiLean.Runtime.model (selfTailBasePrimitives declaration))) :
    CertiLean.Runtime.Primitives :=
  { selfTailBasePrimitives declaration with call := calls }

/--
A generated function whose body runs from the `_start` label of its emitted C function, in the
checked program `program` under the runtime interface `runtime`, with distinct parameters and a
name that is no modeled extern.
-/
structure SelfTailCallee (program : CheckedProgram) (runtime : Runtime.Interface) where
  /-- The generated function: its declaration, emitted placement under `_start`, readiness facts
  and the checked bindings of its parameters at `_start`. -/
  callee : GeneratedCallee program runtime
  /-- The parameters have pairwise different names. -/
  parameterNamesNodup :
    (callee.declaration.params.toList.map fun parameter => parameter.fvarId.name).Nodup
  /-- The declaration is not named by a modeled extern (`Source.primNames`), so no extern
  step of the source model (`Source.Model.Prim`) answers its calls. -/
  notPrimitive : callee.declaration.name ∉ Source.primNames

/--
A `SelfTailCallee` with its located body under the restarts of its self tail calls: for every
call relation `calls`, if every self tail call restarts at `_start` (`SelfTailRestart none`), the
body is a located recursive simulation over the primitives whose calls are `calls`.
-/
structure SelfTailFunction (program : CheckedProgram) (runtime : Runtime.Interface) extends
    SelfTailCallee program runtime where
  /-- The located body under the restarts of its self tail calls. -/
  body :
    ∀ {projectionIds : ProjectionHeaderClight.Identifiers}
      {calls :
        Source.CallRel (CertiLean.Runtime.model (selfTailBasePrimitives callee.declaration))}
      {continuation : ClightSemantics.Continuation (clightModel program runtime)}
      {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
      {rootAllocation : BlockAllocation}
      {sourceResult :
        ExecResult (CertiLean.Runtime.model (selfTailPrimitives callee.declaration calls))},
      (∀ argumentArray resultId,
        SelfTailRestart none (selfTailPrimitives callee.declaration calls) projectionIds
          targetLocals rootAllocation (callee.placement.rebaseContinuation continuation)
          argumentArray resultId) →
      LocatedRecursive program runtime (selfTailPrimitives callee.declaration calls)
        projectionIds callee.directContext callee.lowered continuation continuation
        targetLocals rootAllocation JoinEnv.empty sourceResult callee.code []

/-- `RootFrame.ReturnTyped frame value`: `True` at `none`, and at `some ⟨_, _, returnType⟩`
`value` has the generated type `returnType`. -/
def RootFrame.ReturnTyped (frame : Option RootFrame) (value : CertiLean.Runtime.Value) : Prop :=
  match frame with
  | none => True
  | some ⟨_, _, returnType⟩ => GeneratedValueType value returnType

/-- A proposition that holds under the root premises of `frame` (`RootFrame.Premises`) holds
under `RootFrame.withPremises frame`. -/
theorem RootFrame.withPremises.intro {program : CheckedProgram} {runtime : Runtime.Interface}
    {frame : Option RootFrame}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {body : Prop}
    (proof : RootFrame.Premises frame targetLocals rootAllocation → body) :
    RootFrame.withPremises frame targetLocals rootAllocation body := by
  rcases frame with _ | ⟨reserved, rootMemory, returnType⟩
  · exact proof trivial
  · exact fun valid avoids below unreserved => proof ⟨valid, avoids, below, unreserved⟩

/-- A proposition that holds when `memory` preserves the frame (`RootFrame.Preserves`) holds
under `RootFrame.withPreserves frame memory`. -/
theorem RootFrame.withPreserves.intro {frame : Option RootFrame} {memory : Memory.State}
    {body : Prop} (proof : RootFrame.Preserves frame memory → body) :
    RootFrame.withPreserves frame memory body := by
  rcases frame with _ | ⟨reserved, rootMemory, returnType⟩
  · exact proof trivial
  · exact proof

namespace SelfTailCallee

variable {program : CheckedProgram} {runtime : Runtime.Interface}

/-- The primitives of the module `[f.callee.declaration]` before its calls are closed. -/
abbrev basePrimitives (f : SelfTailCallee program runtime) :
    CertiLean.Runtime.Primitives :=
  selfTailBasePrimitives f.callee.declaration

/-- `f.basePrimitives` with the calls answered by `calls`. -/
abbrev primitivesWith (f : SelfTailCallee program runtime)
    (calls : Source.CallRel (CertiLean.Runtime.model f.basePrimitives)) :
    CertiLean.Runtime.Primitives :=
  selfTailPrimitives f.callee.declaration calls

/-- The primitives of the closed module `[f.callee.declaration]`: a call of the declaration runs
its body. -/
abbrev closedPrimitives (f : SelfTailCallee program runtime) :
    CertiLean.Runtime.Primitives :=
  Source.Model.prims.closeCalls [f.callee.declaration]

/-- The emitted placement of the body under `_start`, under the continuation `continuation`. -/
abbrev placement (f : SelfTailCallee program runtime)
    (continuation : ClightSemantics.Continuation (clightModel program runtime)) :
    EmittedFunctionStartPlacement f.callee.directContext f.callee.code LP64ClightContext.context
      f.callee.lowered continuation :=
  f.callee.placement.rebaseContinuation continuation

/-- The lowering state at `_start`, after the parameters. -/
abbrev startState (f : SelfTailCallee program runtime) : ToClight.State :=
  f.callee.placement.bodyInitialLoweringState

/--
The located body of `f` over the primitives `primitives` at the root frame `frame`, under the
restarts of its self tail calls at `frame`: for every call relation `calls`, if every self tail
call restarts at `_start` (`SelfTailRestart frame`), the body is a located recursive simulation
at `frame` over the primitives whose calls are `calls`, at every root, in every continuation,
with the result relation of `frame` (`RootFrame.resultRelation`). At `none` and
`f.basePrimitives` it is the field `body` of a `SelfTailFunction`.
-/
def BodyAt (f : SelfTailCallee program runtime) (frame : Option RootFrame)
    (primitives : CertiLean.Runtime.Primitives) : Prop :=
  ∀ {projectionIds : ProjectionHeaderClight.Identifiers}
    {calls : Source.CallRel (CertiLean.Runtime.model primitives)}
    {continuation : ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceResult : ExecResult (CertiLean.Runtime.model { primitives with call := calls })},
    (∀ argumentArray resultId,
      SelfTailRestart frame { primitives with call := calls } projectionIds targetLocals
        rootAllocation (f.placement continuation) argumentArray resultId) →
    LocatedRecursiveWith frame none program runtime { primitives with call := calls } projectionIds
      f.callee.directContext f.callee.lowered continuation continuation targetLocals rootAllocation
      JoinEnv.empty sourceResult
      (RootFrame.resultRelation frame
        (ResultRelation program runtime { primitives with call := calls } projectionIds
          continuation.callContinuation targetLocals rootAllocation))
      f.callee.code

/--
**The located root at `_start`.** In every frame whose generated state relation, reads of the
parameters at the lowering state at `_start`, and local allocation hold, the body is an exact
located root under every continuation: the root runtime invariant of a function entry
(`AllocationRootRuntimeInvariant.ofFunctionEntry`) with the readiness facts of the callee.
-/
theorem rootAt (f : SelfTailCallee program runtime)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (continuation : ClightSemantics.Continuation (clightModel program runtime))
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation} {targetMemory : Memory.State}
    {sourceState : CertiLean.Runtime.State}
    (relation :
      GeneratedFunctionStateRelation projectionIds program.composites targetLocals allocation
        sourceState targetMemory)
    (reads :
      ScopedCapturedReadBoundary program runtime f.callee.directContext
        (Scope.empty.addParams
          (f.callee.declaration.params.toList.filter fun parameter => !parameter.type.isVoid))
        f.startState targetLocals targetTemps allocation targetMemory sourceState)
    (localEntry :
      JumpLocalEntry (clightModel program runtime) LP64ClightContext.context
        f.callee.directContext f.callee.lowered.function f.startState targetLocals) :
    Nonempty
      (LocatedRoot program runtime projectionIds f.callee.directContext
        f.callee.lowered continuation targetLocals targetTemps allocation targetMemory JoinEnv.empty
        sourceState f.callee.code (f.placement continuation)) := by
  have environment :
      RootEnvironment program runtime projectionIds f.callee.directContext
        f.callee.lowered continuation targetLocals targetTemps allocation JoinEnv.empty sourceState
        f.callee.code (f.placement continuation) (fun memory => memory = targetMemory) :=
    ⟨fun _ atEntry => by
      subst atEntry
      exact
        AllocationRootRuntimeInvariant.ofFunctionEntry _ relation f.callee.globals
          f.callee.globalsCovered f.callee.ready f.callee.origins reads localEntry⟩
  exact
    environment.toLocatedEntry rfl f.callee.context_eq f.callee.functionInfo f.callee.active
      f.callee.value f.callee.functionEmission f.callee.parametersReady
      f.callee.boxedParametersReady f.callee.labelsUnique
      LP64ClightContext.sourceIdentifiersInjective f.callee.cNamesReady
      f.callee.joinResolutionReady f.callee.jumpTypesReady f.callee.selfCallsReady
      f.callee.partialApplicationsReady f.callee.objectRepresentationsReady
      f.callee.scalarBoxingReady f.callee.returnTypesReady
      f.callee.partialApplicationLocalsReady

/--
The runs of the lowered body from `_start` at the root frame `frame`, as a call relation over the
primitives `primitives`. A call of the declaration from `state` to `finalState` with result
`result` is in `StartRuns` when, in every Clight frame of the function that holds the callee frame
`entryState` of the bound arguments (the state relation at `allocation`, the reads of the
parameters at the lowering state at `_start`, and the allocation of the function's locals), under
the root premises of `frame` (`RootFrame.Premises`) and with a memory that preserves the frame
(`RootFrame.Preserves`), the statements under `_start` run to a `returning` state whose memory and
value are related to `finalState` and `result` at a world extending `rootAllocation`, whose memory
preserves the frame, and whose result has the return type of the frame (`RootFrame.ReturnTyped`).
At `none` the frame parts are `True`.
-/
def StartRuns (f : SelfTailCallee program runtime) (frame : Option RootFrame)
    (primitives : CertiLean.Runtime.Primitives)
    (projectionIds : ProjectionHeaderClight.Identifiers) :
    Source.CallRel (CertiLean.Runtime.model primitives) :=
  fun name arguments state finalState result =>
    name = f.callee.declaration.name →
    ∀ (continuation : ClightSemantics.Continuation (clightModel program runtime))
      (targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
      (targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
      (allocation rootAllocation : BlockAllocation) (targetMemory : Memory.State)
      (entryState : CertiLean.Runtime.State),
      bindParams (CertiLean.Runtime.model primitives)
          f.callee.declaration.params.toList arguments (Source.Model.enter state) =
        some entryState →
      GeneratedFunctionStateRelation projectionIds program.composites targetLocals
        allocation entryState targetMemory →
      ScopedCapturedReadBoundary program runtime f.callee.directContext
        (Scope.empty.addParams
          (f.callee.declaration.params.toList.filter fun parameter => !parameter.type.isVoid))
        f.startState targetLocals targetTemps allocation targetMemory entryState →
      JumpLocalEntry (clightModel program runtime) LP64ClightContext.context
        f.callee.directContext f.callee.lowered.function f.startState targetLocals →
      SourceStateTyped f.callee.directContext entryState →
      rootAllocation.Extends allocation →
      RootFrame.Premises frame targetLocals rootAllocation →
      RootFrame.Preserves frame targetMemory →
      ∃ traces targetValue finalMemory,
        ClightSemantics.Steps (clightModel program runtime)
            (Clight1FunctionEntry program runtime)
            (.executing f.callee.lowered.function
              (Clight.Statement.sourceSeq (f.placement continuation).bodyStatements)
              continuation targetLocals targetTemps targetMemory)
            traces (.returning targetValue continuation.callContinuation finalMemory) ∧
          (∃ finalAllocation,
            rootAllocation.Extends finalAllocation ∧
              AllocationStateRelation projectionIds (LocalBlock targetLocals) finalAllocation
                finalState finalMemory ∧
              finalAllocation.ValueRelation result targetValue) ∧
          RootFrame.Preserves frame finalMemory ∧
          RootFrame.ReturnTyped frame result

/--
The located body of the declaration under every call relation `calls` whose calls run from
`_start`: the body is a located recursive simulation over `f.primitivesWith calls`, at the root,
in every continuation.
-/
def RecursiveUnder (f : SelfTailCallee program runtime)
    (projectionIds : ProjectionHeaderClight.Identifiers) : Prop :=
  ∀ {calls : Source.CallRel (CertiLean.Runtime.model f.basePrimitives)},
    (∀ name arguments state finalState result,
      calls name arguments state finalState result →
        f.StartRuns none f.basePrimitives projectionIds name arguments state finalState
          result) →
    ∀ {continuation : ClightSemantics.Continuation (clightModel program runtime)}
      {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
      {rootAllocation : BlockAllocation}
      {sourceResult : ExecResult (CertiLean.Runtime.model (f.primitivesWith calls))},
      LocatedRecursive program runtime (f.primitivesWith calls) projectionIds
        f.callee.directContext f.callee.lowered continuation continuation targetLocals rootAllocation
        JoinEnv.empty sourceResult f.callee.code []

/-- The emitter context of the body is the one of the declaration. -/
theorem currentParameters_eq (f : SelfTailCallee program runtime) :
    f.callee.directContext.currentParameters = f.callee.declaration.params := by
  rw [f.callee.context_eq]

/-- The function being emitted in the body is the declaration. -/
theorem currentFunction_eq (f : SelfTailCallee program runtime) :
    f.callee.directContext.currentFunction = f.callee.declaration.name := by
  rw [f.callee.context_eq]

/--
The frame after the assignments of a self tail call of `f` and the callee frame of the call
agree at every non-`void` parameter: the callee frame `entry` binds the parameters to the
argument values in a frame without locals, and the frame `bound` after the assignments reads
each non-`void` parameter with the same value.
-/
theorem entry_read_eq (f : SelfTailCallee program runtime)
    {primitives : CertiLean.Runtime.Primitives} {argumentArray : Array (Arg .impure)}
    {sourceState entryFrame bound entry : CertiLean.Runtime.State}
    {values assignedValues : List CertiLean.Runtime.Value}
    (arity :
      f.callee.directContext.currentParameters.toList.length = argumentArray.toList.length)
    (evaluated :
      EvalArgs (CertiLean.Runtime.model primitives) sourceState argumentArray.toList values)
    (assignedEvaluated :
      EvalArgs (CertiLean.Runtime.model primitives) sourceState
        ((selfTailAssignedPairs f.callee.directContext argumentArray).map Prod.snd)
        assignedValues)
    (assigned :
      bindParams (CertiLean.Runtime.model primitives)
          ((selfTailAssignedPairs f.callee.directContext argumentArray).map Prod.fst)
          assignedValues sourceState =
        some bound)
    (entryBound :
      bindParams (CertiLean.Runtime.model primitives) f.callee.declaration.params.toList
          values entryFrame =
        some entry)
    {parameter : Param .impure} (member : parameter ∈ f.callee.declaration.params.toList)
    (nonvoid : parameter.type.isVoid = false) :
    entry.read parameter.fvarId = bound.read parameter.fvarId := by
  have currentMember : parameter ∈ f.callee.directContext.currentParameters.toList := by
    rw [f.currentParameters_eq]
    exact member
  obtain ⟨_, zipped⟩ := exists_mem_zip_of_length_eq arity currentMember
  have nodup := f.parameterNamesNodup
  rw [← f.currentParameters_eq] at nodup entryBound
  exact selfTailAssignedPairs_bindParams_read nodup evaluated assignedEvaluated assigned
    entryBound zipped nonvoid

/--
**The callee frame of a self tail call of `f` is typed.** When the frame `bound` after the
assignments is typed and every `void` parameter gets the erased argument
(`SelfTailVoidErased`), the callee frame `entry` is typed: a non-`void` parameter reads as in
`bound` (`entry_read_eq`), and a `void` parameter reads the erased value, a tagged value of a
type emitted as an object pointer.
-/
theorem entry_typed (f : SelfTailCallee program runtime)
    {primitives : CertiLean.Runtime.Primitives} {argumentArray : Array (Arg .impure)}
    {sourceState bound entry : CertiLean.Runtime.State}
    {values assignedValues : List CertiLean.Runtime.Value}
    (arity :
      f.callee.directContext.currentParameters.toList.length = argumentArray.toList.length)
    (voidErased : SelfTailVoidErased f.callee.directContext argumentArray)
    (evaluated :
      EvalArgs (CertiLean.Runtime.model primitives) sourceState argumentArray.toList values)
    (assignedEvaluated :
      EvalArgs (CertiLean.Runtime.model primitives) sourceState
        ((selfTailAssignedPairs f.callee.directContext argumentArray).map Prod.snd)
        assignedValues)
    (assigned :
      bindParams (CertiLean.Runtime.model primitives)
          ((selfTailAssignedPairs f.callee.directContext argumentArray).map Prod.fst)
          assignedValues sourceState =
        some bound)
    (entryBound :
      bindParams (CertiLean.Runtime.model primitives) f.callee.declaration.params.toList
          values (Source.Model.enter sourceState) =
        some entry)
    (typed : SourceStateTyped f.callee.directContext bound) :
    SourceStateTyped f.callee.directContext entry := fun {fvarId} {value} found => by
  rcases bindParams_read_of_read_eq_some entryBound found with
    ⟨parameter, member, sameName⟩ | entered
  · obtain rfl := CertiLean.EmitC.SemanticBridge.fvarId_eq_of_name_eq sameName
    cases isVoid : parameter.type.isVoid with
    | false =>
        rw [f.entry_read_eq arity evaluated assignedEvaluated assigned entryBound member
          isVoid] at found
        exact typed found
    | true =>
        have currentMember : parameter ∈ f.callee.directContext.currentParameters.toList := by
          rw [f.currentParameters_eq]
          exact member
        obtain ⟨argument, zipped⟩ := exists_mem_zip_of_length_eq arity currentMember
        obtain ⟨erased, emission⟩ := voidErased _ zipped isVoid
        have nodup := f.parameterNamesNodup
        rw [← f.currentParameters_eq] at nodup entryBound
        have none :
            ((f.callee.directContext.currentParameters.toList.zip argumentArray.toList).filter
              fun _ => false) = [] := by
          simp
        obtain ⟨argumentValue, argumentEvaluated, entryRead, -⟩ :=
          bindParams_filter_read (fun _ => false) (keptValues := []) (state := sourceState)
            (bound := sourceState) nodup evaluated (by rw [none]; exact .nil)
            (by rw [none]; rfl) entryBound zipped
        dsimp only at erased
        subst erased
        obtain rfl := EvalArg.erased_value argumentEvaluated
        rw [entryRead] at found
        obtain rfl := Option.some.inj found
        exact ⟨parameter.type, f.callee.parameterTypes parameter member, .tagged 0 _ emission⟩
  · simp [Source.Model.enter, CertiLean.Runtime.State.read] at entered

/-- A non-`void` parameter of `f` is in the scope after the assignments of a self tail call whose
arguments are in the scope `scope`: it is assigned, or it is its own argument. -/
theorem addParams_variables_of_mem (f : SelfTailCallee program runtime)
    {argumentArray : Array (Arg .impure)} {scope : Scope}
    (arity :
      f.callee.directContext.currentParameters.toList.length = argumentArray.toList.length)
    (ready : Every (ArgReady scope) argumentArray.toList)
    {parameter : Param .impure} (member : parameter ∈ f.callee.declaration.params.toList)
    (nonvoid : parameter.type.isVoid = false) :
    (scope.addParams
        ((selfTailAssignedPairs f.callee.directContext argumentArray).map Prod.fst)).variables
      parameter.fvarId := by
  have currentMember : parameter ∈ f.callee.directContext.currentParameters.toList := by
    rw [f.currentParameters_eq]
    exact member
  obtain ⟨argument, zipped⟩ := exists_mem_zip_of_length_eq arity currentMember
  by_cases assignedMember :
      (parameter, argument) ∈ selfTailAssignedPairs f.callee.directContext argumentArray
  · exact Scope.addParams_variables
      (.inl (List.mem_map.mpr ⟨parameter, List.mem_map.mpr ⟨_, assignedMember, rfl⟩, rfl⟩))
  · have nonvoidMember :
        (parameter, argument) ∈ selfTailNonvoidPairs f.callee.directContext argumentArray :=
      List.mem_filter.mpr ⟨zipped, by simp [nonvoid]⟩
    have equal : Direct.parameterEqualsArgument parameter argument = true := by
      cases equal : Direct.parameterEqualsArgument parameter argument with
      | true => rfl
      | false =>
          exact absurd (List.mem_filter.mpr ⟨nonvoidMember, by simp [equal]⟩) assignedMember
    cases argument with
    | erased => simp [Direct.parameterEqualsArgument] at equal
    | type _ impure => cases impure
    | fvar fvarId =>
        obtain rfl : parameter.fvarId = fvarId :=
          @LawfulBEq.eq_of_beq _ Utf8.FVarId.bytesBEq Utf8.FVarId.bytesLawfulBEq _ _ equal
        have argumentReady : ArgReady scope (.fvar parameter.fvarId) :=
          Every.of_mem ready (List.of_mem_zip zipped).2
        exact Scope.addParams_variables (.inr argumentReady)

/--
**The restart of a self tail call of `f`**, at every root frame `frame` and over every primitives
`primitives`. For every call relation `calls` whose calls are in `f.StartRuns frame primitives`,
every self tail call of the body restarts at `_start` (`SelfTailRestart frame`), whatever Clight
statements follow it: the source call binds the parameters to the argument values in the callee frame,
which agrees with the frame after the assignments at every non-`void` parameter
(`entry_read_eq`) and reads the erased value at every `void` one; so the state relation
(`ofSameHeap`), the reads of the non-`void` parameters (re-indexed to the lowering state at
`_start` by the parameter origins), the typing (`entry_typed`), the local allocation, the root
premises and the preserved frame after the jump hold at the callee frame, and `StartRuns` runs
the body, preserves the frame and types the result.
-/
theorem restart (f : SelfTailCallee program runtime) {frame : Option RootFrame}
    {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {calls : Source.CallRel (CertiLean.Runtime.model primitives)}
    (runs :
      ∀ name arguments state finalState result,
        calls name arguments state finalState result →
          f.StartRuns frame primitives projectionIds name arguments state finalState result)
    {continuation : ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    (argumentArray : Array (Arg .impure)) (resultId : FVarId) :
    SelfTailRestart frame { primitives with call := calls } projectionIds targetLocals
      rootAllocation (f.placement continuation) argumentArray resultId := by
  refine RootFrame.withPremises.intro ?_
  intro premises allocation targetMemory sourceState scope values callState result
    assignedValues boundState arity voidErased rootExtension _ ready evaluated call
    assignedEvaluated bound assigned
  refine RootFrame.withPreserves.intro ?_
  intro preserved
  have length :
      f.callee.declaration.params.toList.length = values.length := by
    rw [← f.currentParameters_eq, arity]
    exact (EvalArgs.length_eq evaluated).symm
  obtain ⟨entry, entryBound⟩ :=
    bindParams_exists_of_length_eq
      (rt := CertiLean.Runtime.model { primitives with call := calls })
      (sourceState := Source.Model.enter sourceState) length
  have reads :
      ScopedCapturedReadBoundary program runtime f.callee.directContext
        (Scope.empty.addParams
          (f.callee.declaration.params.toList.filter fun parameter => !parameter.type.isVoid))
        f.startState targetLocals assigned.finalTemps assigned.finalAllocation
        assigned.finalMemory entry :=
    { capture := fun {fvarId} {sourceValue} inScope found =>
        Classical.choice (by
          obtain ⟨parameter, kept, rfl⟩ :=
            List.mem_map.mp ((Scope.of_addParams_variables inScope).resolve_right id)
          obtain ⟨member, nonvoid⟩ := List.mem_filter.mp kept
          replace nonvoid : parameter.type.isVoid = false := by simpa using nonvoid
          rw [f.entry_read_eq arity evaluated assignedEvaluated bound entryBound member
            nonvoid] at found
          obtain ⟨origin⟩ := f.callee.origins.nonempty_of_mem kept
          exact
            ⟨(assigned.finalReads.capture
                (f.addParams_variables_of_mem arity ready member nonvoid) found).relocateToOrigin
              assigned.finalLocalEntry.loweringIdentifiers origin f.callee.loweringIdentifiers⟩) }
  obtain ⟨entryHeap, entryNext⟩ :=
    CertiLean.Runtime.State.heap_next_of_bindParams entryBound
  obtain ⟨boundHeap, boundNext⟩ := CertiLean.Runtime.State.heap_next_of_bindParams bound
  have state :=
    assigned.finalRelation.ofSameHeap (other := entry) (entryHeap.trans boundHeap.symm)
      (entryNext.trans boundNext.symm)
  have localEntry :
      JumpLocalEntry (clightModel program runtime) LP64ClightContext.context
        f.callee.directContext f.callee.lowered.function f.startState targetLocals :=
    ⟨f.callee.loweringIdentifiers, assigned.finalLocalEntry.localNamesInjective,
      assigned.finalLocalEntry.localBlocksInjective, assigned.finalLocalEntry.functionAllocation⟩
  have typed : SourceStateTyped f.callee.directContext entry :=
    f.entry_typed arity voidErased evaluated assignedEvaluated bound entryBound assigned.finalTyped
  obtain ⟨traces, targetValue, finalMemory, steps, ⟨finalAllocation, extension, related,
      valueRelated⟩, kept, resultTyped⟩ :=
    runs _ _ _ _ _ call f.currentFunction_eq continuation.callContinuation targetLocals
      assigned.finalTemps assigned.finalAllocation rootAllocation assigned.finalMemory entry
      ((Source.bindParams_withCall (rt := CertiLean.Runtime.model primitives) calls _ _
        _).symm.trans entryBound)
      state reads localEntry typed (rootExtension.trans assigned.allocationExtension) premises
      preserved
  rw [ClightSemantics.Continuation.callContinuation_callContinuation] at steps
  rcases frame with _ | ⟨reserved, rootMemory, returnType⟩
  · exact
      ⟨traces, _, steps, rfl, finalAllocation, extension, related.ofSameHeap rfl rfl,
        valueRelated⟩
  · exact
      ⟨traces, _, steps,
        ⟨⟨rfl, finalAllocation, extension, related.ofSameHeap rfl rfl, valueRelated⟩,
          fun _ _ _ returning => by
            cases returning
            exact kept,
          fun _ _ returned => by
            cases returned
            exact resultTyped⟩⟩

/--
**One run of the body of `f` runs from `_start`, on the states of an invariant.** When the body
of `f` under the call relation `calls` is a located recursive simulation at the root frame `frame`
on the source states of the invariant `invariant`, in every local environment that the function
entry of `f.callee.lowered.function` allocates (`body`), a terminating run of the body under
`calls` from the parameters bound to `arguments` in the frame `Source.Model.enter state`, whose
bound state has the invariant (`holds`, `InvariantHolds`), is in `f.StartRuns frame`: the local
environment of a run from `_start` is allocated by the function entry
(`JumpLocalEntry.functionAllocation`), and the root of the body at the callee frame (`rootAt`)
takes the located body as an exact body certificate (`body_of_located` with
`LocatedRecursiveWith.elim`), which runs from the statements under `_start` to a `returning` state
whose memory preserves the frame, with the result at the frame's return type.
-/
theorem startRuns_of_locatedOn (f : SelfTailCallee program runtime) {frame : Option RootFrame}
    {invariant : Option (CertiLean.Runtime.State → Prop)}
    {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {calls : Source.CallRel (CertiLean.Runtime.model primitives)}
    (body :
      ∀ {continuation : ClightSemantics.Continuation (clightModel program runtime)}
        {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
        {rootAllocation : BlockAllocation}
        {sourceResult :
          ExecResult (CertiLean.Runtime.model { primitives with call := calls })},
        ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
            f.callee.lowered.function targetLocals →
          LocatedRecursiveWith frame invariant program runtime { primitives with call := calls }
            projectionIds f.callee.directContext f.callee.lowered continuation continuation
            targetLocals rootAllocation JoinEnv.empty sourceResult
            (RootFrame.resultRelation frame
              (ResultRelation program runtime { primitives with call := calls } projectionIds
                continuation.callContinuation targetLocals rootAllocation))
            f.callee.code)
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (bound :
      bindParams (CertiLean.Runtime.model primitives) f.callee.declaration.params.toList
        arguments (Source.Model.enter state) = some entryState)
    (holds : InvariantHolds invariant entryState)
    (execution :
      Exec (Source.withCall (CertiLean.Runtime.model primitives) calls) .empty entryState
        f.callee.code (.returned result bodyState)) :
    f.StartRuns frame primitives projectionIds f.callee.declaration.name arguments state
      (Source.Model.leave state bodyState) result := by
  intro _ continuation targetLocals targetTemps allocation rootAllocation targetMemory entry
    entryBound relation reads localEntry typed rootExtension premises preserved
  rw [entryBound] at bound
  obtain rfl : entry = entryState := Option.some.inj bound
  obtain ⟨root⟩ := f.rootAt projectionIds continuation relation reads localEntry
  have sourceExecution :
      Exec (CertiLean.Runtime.model { primitives with call := calls }) JoinEnv.empty entry
        f.callee.code (.returned result bodyState) :=
    execution
  obtain ⟨certificate⟩ :=
    root.body_of_located f.callee.joinPoints fun located =>
      LocatedRecursiveWith.elim (body localEntry.functionAllocation) premises located typed holds
        rootExtension preserved sourceExecution
  obtain ⟨traces, steps⟩ := certificate.bodyExecution
  rcases frame with _ | ⟨reserved, rootMemory, returnType⟩
  · obtain ⟨targetValue, finalMemory, target_eq, finalAllocation, extension, related,
        valueRelated⟩ :=
      ResultRelation.exists_returning certificate.resultRelated
    rw [target_eq] at steps
    exact
      ⟨traces, targetValue, finalMemory, steps,
        ⟨finalAllocation, extension, related.ofSameHeap rfl rfl, valueRelated⟩, trivial, trivial⟩
  · obtain ⟨resultRelated, kept, resultTyped⟩ := certificate.resultRelated
    obtain ⟨targetValue, finalMemory, target_eq, finalAllocation, extension, related,
        valueRelated⟩ :=
      ResultRelation.exists_returning resultRelated
    rw [target_eq] at steps
    exact
      ⟨traces, targetValue, finalMemory, steps,
        ⟨finalAllocation, extension, related.ofSameHeap rfl rfl, valueRelated⟩,
        kept _ _ _ target_eq, resultTyped _ _ rfl⟩

/--
**One run of the body of `f` runs from `_start`.** When the body of `f` under the call relation
`calls` is a located recursive simulation at the root frame `frame` (`body`), a terminating run of
the body under `calls` from the parameters bound to `arguments` in the frame `Source.Model.enter
state` is in `f.StartRuns frame` (`startRuns_of_locatedOn` with no invariant).
-/
theorem startRuns_of_located (f : SelfTailCallee program runtime) {frame : Option RootFrame}
    {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {calls : Source.CallRel (CertiLean.Runtime.model primitives)}
    (body :
      ∀ {continuation : ClightSemantics.Continuation (clightModel program runtime)}
        {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
        {rootAllocation : BlockAllocation}
        {sourceResult :
          ExecResult (CertiLean.Runtime.model { primitives with call := calls })},
        LocatedRecursiveWith frame none program runtime { primitives with call := calls }
          projectionIds f.callee.directContext f.callee.lowered continuation continuation
          targetLocals rootAllocation JoinEnv.empty sourceResult
          (RootFrame.resultRelation frame
            (ResultRelation program runtime { primitives with call := calls } projectionIds
              continuation.callContinuation targetLocals rootAllocation))
          f.callee.code)
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (bound :
      bindParams (CertiLean.Runtime.model primitives) f.callee.declaration.params.toList
        arguments (Source.Model.enter state) = some entryState)
    (execution :
      Exec (Source.withCall (CertiLean.Runtime.model primitives) calls) .empty entryState
        f.callee.code (.returned result bodyState)) :
    f.StartRuns frame primitives projectionIds f.callee.declaration.name arguments state
      (Source.Model.leave state bodyState) result :=
  f.startRuns_of_locatedOn (fun _ => body) bound trivial execution

/--
**Every closed call of a module runs a self tail recursive function from `_start`**, at every
root frame of a set `frames` and over every primitives `primitives`. In a module `P` in which
`f`'s declaration is the only declaration with its name (`unique`), over primitives that make no
call of that name (`primitiveCalls`), when, for every call relation `calls` contained in the
closed calls of `P` whose calls are in `f.StartRuns` at every frame of `frames`, the body of `f`
under `calls` is a located recursive simulation at every frame of `frames` (`body`), every closed
call of `P` is in `f.StartRuns` at every frame of `frames`. By induction on the closed calls of
`P` (`Source.closedCall_induction`): a run of the body is an exact body certificate at the frame
of the call (`body_of_located` with `LocatedRecursiveWith.elim`), which runs from the statements
under `_start` to a `returning` state whose memory preserves the frame, with the result at the
frame's return type.
-/
theorem startRunsOn (f : SelfTailCallee program runtime) {frames : Option RootFrame → Prop}
    {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    (body :
      ∀ {calls : Source.CallRel (CertiLean.Runtime.model primitives)},
        (∀ name arguments state finalState result, calls name arguments state finalState result →
          Source.closedCall (rt := CertiLean.Runtime.model primitives) P primitives.call
            Source.Model.enter Source.Model.leave name arguments state finalState result) →
        (∀ name arguments state finalState result, calls name arguments state finalState result →
          ∀ frame, frames frame →
            f.StartRuns frame primitives projectionIds name arguments state finalState result) →
        ∀ {frame : Option RootFrame}, frames frame →
          ∀ {continuation : ClightSemantics.Continuation (clightModel program runtime)}
            {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
            {rootAllocation : BlockAllocation}
            {sourceResult :
              ExecResult (CertiLean.Runtime.model { primitives with call := calls })},
            LocatedRecursiveWith frame none program runtime { primitives with call := calls }
              projectionIds f.callee.directContext f.callee.lowered continuation continuation
              targetLocals rootAllocation JoinEnv.empty sourceResult
              (RootFrame.resultRelation frame
                (ResultRelation program runtime { primitives with call := calls } projectionIds
                  continuation.callContinuation targetLocals rootAllocation))
              f.callee.code)
    (primitiveCalls :
      ∀ arguments state finalState result,
        ¬ primitives.call f.callee.declaration.name arguments state finalState result)
    (unique : ∀ d ∈ P, d.name = f.callee.declaration.name → d = f.callee.declaration)
    {name : Name} {arguments : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (closed :
      Source.closedCall (rt := CertiLean.Runtime.model primitives) P primitives.call
        Source.Model.enter Source.Model.leave name arguments state finalState result) :
    ∀ frame, frames frame →
      f.StartRuns frame primitives projectionIds name arguments state finalState result := by
  refine Source.closedCall_induction
    (T := fun name arguments state finalState result =>
      ∀ frame, frames frame →
        f.StartRuns frame primitives projectionIds name arguments state finalState result)
    (fun _ _ _ _ _ primitive _ _ same => by
      subst same
      exact (primitiveCalls _ _ _ _ primitive).elim) ?_ closed
  intro calls closedCalls runs d member code value arguments state entryState result bodyState
    bound execution frame inFrames same
  obtain rfl := unique d member same
  have code_eq : code = f.callee.code := by
    have sameValue := value.symm.trans f.callee.value
    injection sameValue
  subst code_eq
  exact f.startRuns_of_located (body closedCalls runs inFrames) bound execution same

/--
**Every closed call of a module runs a self tail recursive function from `_start`**, at every root
frame `frame` and over every primitives `primitives`. In a module `P` in which `f`'s declaration
is the only declaration with its name (`unique`), over primitives that make no call of that name
(`primitiveCalls`), when the body of `f` holds at `frame` (`BodyAt`), every closed call of `P` is
in `f.StartRuns frame primitives`: `startRunsOn` at the one frame `frame`, the restarts of the
body by `restart`.
-/
theorem startRuns (f : SelfTailCallee program runtime) {frame : Option RootFrame}
    {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    (body : f.BodyAt frame primitives)
    (primitiveCalls :
      ∀ arguments state finalState result,
        ¬ primitives.call f.callee.declaration.name arguments state finalState result)
    (unique : ∀ d ∈ P, d.name = f.callee.declaration.name → d = f.callee.declaration)
    {name : Name} {arguments : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (closed :
      Source.closedCall (rt := CertiLean.Runtime.model primitives) P primitives.call
        Source.Model.enter Source.Model.leave name arguments state finalState result) :
    f.StartRuns frame primitives projectionIds name arguments state finalState result :=
  f.startRunsOn (frames := (· = frame))
    (fun _ runs _ same => by
      subst same
      exact body fun argumentArray resultId =>
        f.restart (fun _ _ _ _ _ call => runs _ _ _ _ _ call _ rfl) argumentArray resultId)
    primitiveCalls unique closed frame rfl

end SelfTailCallee

namespace SelfTailFunction

variable {program : CheckedProgram} {runtime : Runtime.Interface}

/-- **The restart of every self tail recursive function**: its body under every call relation
contained in `StartRuns` at `none`, from `body` with the restarts of `restart`. -/
theorem recursiveUnder (f : SelfTailFunction program runtime)
    (projectionIds : ProjectionHeaderClight.Identifiers) :
    f.RecursiveUnder projectionIds :=
  fun runs => f.body fun argumentArray resultId =>
    f.restart runs argumentArray resultId

/--
**The located body of a self tail recursive declaration over its closed module**, at the root,
in every continuation: `recursiveUnder` at the closed calls, which run from `_start` by
`startRuns` at `none` with the field `body`.
-/
theorem closedRecursive (f : SelfTailFunction program runtime)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {continuation : ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceResult : ExecResult (CertiLean.Runtime.model f.closedPrimitives)} :
    LocatedRecursive program runtime f.closedPrimitives projectionIds f.callee.directContext
      f.callee.lowered continuation continuation targetLocals rootAllocation JoinEnv.empty
      sourceResult f.callee.code [] :=
  f.recursiveUnder projectionIds fun _ _ _ _ _ call =>
    f.startRuns (frame := none) (primitives := f.basePrimitives) (P := [f.callee.declaration])
      (fun restart => f.body restart)
      (fun _ _ _ _ primitive => f.notPrimitive (Source.Model.Prim.mem_primNames primitive))
      (fun _ member _ => List.mem_singleton.mp member) call

end SelfTailFunction

end CertiLean.CompCert.V318.Concrete.Runtime
