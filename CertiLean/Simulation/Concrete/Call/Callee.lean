/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Semantics.Rebase
public import CertiLean.Impure.Scope
public import CertiLean.Simulation.Concrete.Call.Framed
public import CertiLean.Simulation.Concrete.Call.Module
public import CertiLean.Simulation.Concrete.Call.Present
public import CertiLean.Simulation.Concrete.RootEntry
public import CertiLean.Simulation.Entry.Ordinary

/-!
# The internal call of a generated function, from its body simulation

`ClightCallRun.of_framedLocatedRecursive` turns the framed located recursive simulation
(`FramedLocatedRecursive`) of the body of a generated function into a `ClightCallRun` of that
function: the call, from any caller frame, steps back to the caller with the result in the call's
temporary. The function is described by a `GeneratedCallee`: the emitted placement of its body,
the compiler readiness facts that `RootEnvironment.toLocatedEntry` consumes and the
origins of its parameters. The simulation keeps every block reserved by the caller, so the body
may call and allocate.

`ClightCallRun.of_framedLocatedRecursiveOn` is the same for a simulation on the source states of
an invariant (`FramedLocatedRecursiveOn`), given the invariant at the entry state; its
simulation may also use that the entry locals are allocated by the function entry of the callee
(`FunctionEntry1LocalAllocation`), so that no local shadows a runtime helper. It is the case of
every caller world of `GeneratedCallee.callRun_at`, the call at one caller world from a simulation
at the roots of that caller only (its reserved blocks and memory, and the worlds extending its
world). `GeneratedCallee.callRun_kept` is that call for a simulation whose result
relation keeps only a part `kept` of the caller's blocks (the body of a once read of a cold cell
writes its slot and its cell); `GeneratedCallee.callRun_at` is its case `kept := reserved`.

The proof is shared with the counted calls of `Body/Counted.lean` and `Heap/Run.lean`:
`GeneratedCallee.BodyRecursiveWith … ready fact resultRelation result bodyState` is the body
premise of all of them, with an entry premise `ready` on the world, source state and target
memory, the fact `fact` on the source state and the result relation `resultRelation`.
`GeneratedCallee.returning_of_bodyRecursiveWith` runs the call with continuation `stop` to a
return to `stop`, and `GeneratedCallee.callRun_of_bodyRecursiveWith` rebases it onto every caller
frame at `ResultRelation`; `CountsReady.of_bindParams` carries the counts of the caller's memory
to the entry of the callee. The proof enters the callee in four steps.

* Function entry (`Laws.functionEntry_nonempty`) allocates the callee's locals at or beyond the
  caller's frontier (`functionEntry1_frame`), so the caller's `AllocationStateRelation` becomes the
  callee's `GeneratedFunctionStateRelation` in a world extending the caller's.
* Each parameter is read from its local (`ScopedCapturedReadBoundary.nonempty_of_bindParams`):
  `bindParams` writes the arguments in the order of the parameters, and function entry stores the
  argument values in the same order (`FunctionEntry1.parameterDereference`).
* The located root, the exact body certificate (`LocatedRoot.body_of_located`) and the
  internal execution (`BodyCertificate.internalExecution`) run the body called with `stop`
  to a return state related to the source result.
* The framed simulation keeps the caller's reserved blocks, which lie below the callee's locals,
  and its returned value has the declaration's result type (`FramedResultRelation`);
  `Steps.callReturn` rebases the run onto the caller frame. Every source address of the final
  world is either an address of the caller's world, which avoids the caller's blocks, or one
  allocated since, whose block lies at or beyond the caller's frontier
  (`BlockEmbedding.Extends.fresh`), above every valid caller block.

A generated function is a `JoinedCallee`, whose body may declare join points; a `GeneratedCallee`
is one with no join point before its first `cases`. `JoinedCallee.functionNames` is the
emitted-function certificate of a callee, so the separation of its identifiers from the runtime
helper names holds for every generated function; the straight-line steps of the bodies consume it.

`bodiesRefine_of_moduleCallees` is the module theorem: if every declaration of a module `P` is a
`ModuleCallee` (a `GeneratedCallee` with the framed located simulation of its body under every
call relation contained in the closed calls of `P` whose calls refine), the bodies of `P` refine
(`BodiesRefine`). The arguments of a call have the LCNF parameter types (`ParametersTyped`), so
binding them keeps the entry state typed (`SourceStateTyped.of_bindParams`).
-/

@[expose] public section

namespace CertiLean.Runtime

open Lean.Compiler.LCNF

/-- Binding parameters keeps the heap and the next address. -/
theorem State.heap_next_of_bindParams {primitives : Primitives} :
    ∀ {parameters : List (Param .impure)} {arguments : List Value} {state boundState : State},
      bindParams (model primitives) parameters arguments state = some boundState →
        boundState.heap = state.heap ∧ boundState.next = state.next
  | [], [], _, _, bound => by
      cases Option.some.inj bound
      exact ⟨rfl, rfl⟩
  | [], _ :: _, _, _, bound => by simp [bindParams] at bound
  | _ :: _, [], _, _, bound => by simp [bindParams] at bound
  | _ :: _, _ :: _, _, _, bound => by
      simp only [bindParams] at bound
      have bound := State.heap_next_of_bindParams bound
      exact bound

end CertiLean.Runtime

namespace CertiLean.EmitC.Simulation

open Lean.Compiler.LCNF
open CertiLean.CompCert.V318

/-- The Clight parameters of a generated function, read off the checked bindings of its source
parameters, in order. -/
def ParameterVariableData.clightParameters
    {directContext : Direct.Context} {clightContext : ToClight.Context}
    {loweringState : ToClight.State} :
    {parameters : List (Param .impure)} →
      ParameterVariableData
          (LocalBindingOrigin directContext clightContext loweringState)
          parameters →
        List (Clight.Ident × Clight.CType)
  | _, .nil => []
  | _, .cons head tail => (head.binding.identifier, head.binding.type) :: tail.clightParameters

/-- The Clight parameters read off the bindings of a list of parameters are one per parameter. -/
theorem ParameterVariableData.length_clightParameters
    {directContext : Direct.Context} {clightContext : ToClight.Context}
    {loweringState : ToClight.State} :
    ∀ {parameters : List (Param .impure)}
      (data : ParameterVariableData
        (LocalBindingOrigin directContext clightContext loweringState) parameters),
      data.clightParameters.length = parameters.length
  | _, .nil => rfl
  | _, .cons _ tail => congrArg (· + 1) tail.length_clightParameters

end CertiLean.EmitC.Simulation

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/-- Two members of a list whose images under `f` are distinct are equal when their images are. -/
theorem eq_of_mem_of_map_nodup {α β : Type} {f : α → β} :
    ∀ {entries : List α}, (entries.map f).Nodup →
      ∀ {first second : α}, first ∈ entries → second ∈ entries → f first = f second →
        first = second
  | [], _, _, _, member, _, _ => by simp at member
  | head :: tail, nodup, first, second, firstMember, secondMember, same => by
      rw [List.map_cons, List.nodup_cons] at nodup
      rcases List.mem_cons.1 firstMember with rfl | firstTail <;>
        rcases List.mem_cons.1 secondMember with rfl | secondTail
      · rfl
      · exact absurd (same ▸ List.mem_map_of_mem (f := f) secondTail) nodup.1
      · exact absurd (same.symm ▸ List.mem_map_of_mem (f := f) firstTail) nodup.1
      · exact eq_of_mem_of_map_nodup nodup.2 firstTail secondTail same

/-- Cast-fixed argument values match their types in number. -/
theorem ArgumentsCasted.length_eq {program : CheckedProgram} {runtime : Runtime.Interface}
    {memory : Memory.State} {types : List Clight.CType} {values : List Value}
    (casted : ArgumentsCasted program runtime memory types values) :
    types.length = values.length := by
  induction casted with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- Source and Clight values related by an allocation are lists of the same length. -/
theorem BlockAllocation.ArgumentsRelation.length_eq {allocation : BlockAllocation}
    {sources : List Runtime.Value} {targets : List Value}
    (related : allocation.ArgumentsRelation sources targets) :
    sources.length = targets.length := by
  induction related with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/--
Argument values related to a list `arguments` with one entry per parameter of `parameters`, and
cast to the C parameters of a function with one C parameter per parameter that is not void, leave
no parameter void: the values are as many as the parameters that are not void and as the
parameters.
-/
theorem BlockAllocation.ArgumentsRelation.filter_nonvoid {program : CheckedProgram}
    {runtime : Runtime.Interface} {memory : Memory.State} {allocation : BlockAllocation}
    {function : Clight.Function} {parameters : List (Param .impure)}
    {arguments : List Runtime.Value} {argumentValues : List Value}
    (related : allocation.ArgumentsRelation arguments argumentValues)
    (length : parameters.length = arguments.length)
    (filtered :
      (parameters.filter fun parameter => !parameter.type.isVoid).length =
        function.parameters.length)
    (casted :
      ArgumentsCasted program runtime memory (function.parameters.map Prod.snd) argumentValues) :
    (parameters.filter fun parameter => !parameter.type.isVoid) = parameters := by
  have all : (parameters.filter fun parameter => !parameter.type.isVoid).length =
      parameters.length := by
    rw [filtered, length, related.length_eq, ← casted.length_eq, List.length_map]
  exact filter_nonvoid_of_nonvoid fun parameter member => by
    simpa using List.length_filter_eq_length_iff.1 all parameter member

/--
Argument values related to a list `arguments` with one entry per parameter of `parameters`, and
cast to the C parameters of a function with one C parameter per parameter that is not void, are
related to the entries of the parameters that are not void (`nonvoidEntries`): the values are as
many as the parameters that are not void and as the parameters, so no parameter is void
(`ArgumentsRelation.filter_nonvoid`) and `nonvoidEntries` keeps every argument.
-/
theorem BlockAllocation.ArgumentsRelation.nonvoid {program : CheckedProgram}
    {runtime : Runtime.Interface} {memory : Memory.State} {allocation : BlockAllocation}
    {function : Clight.Function} {parameters : List (Param .impure)}
    {arguments : List Runtime.Value} {argumentValues : List Value}
    (related : allocation.ArgumentsRelation arguments argumentValues)
    (length : parameters.length = arguments.length)
    (filtered :
      (parameters.filter fun parameter => !parameter.type.isVoid).length =
        function.parameters.length)
    (casted :
      ArgumentsCasted program runtime memory (function.parameters.map Prod.snd) argumentValues) :
    allocation.ArgumentsRelation (nonvoidEntries parameters arguments) argumentValues := by
  rw [nonvoidEntries_of_nonvoid fun parameter member => by
    simpa using List.filter_eq_self.1 (related.filter_nonvoid length filtered casted) parameter
      member]
  exact related

/-- Source and Clight values related by an allocation keep the relation at the entries of the
parameters that `drop` does not mark (`presentEntries`). -/
theorem BlockAllocation.ArgumentsRelation.presentEntries {allocation : BlockAllocation}
    (drop : Param .impure → Bool) :
    ∀ (parameters : List (Param .impure)) {sources : List Runtime.Value} {targets : List Value},
      allocation.ArgumentsRelation sources targets →
        allocation.ArgumentsRelation (Runtime.presentEntries drop parameters sources)
          (Runtime.presentEntries drop parameters targets)
  | [], _, _, related => related
  | _ :: _, _, _, .nil => .nil
  | parameter :: parameters, _, _, .cons head tail => by
      have ih := presentEntries drop parameters tail
      by_cases dropped : drop parameter = true
      · simpa [Runtime.presentEntries, dropped] using ih
      · simp only [Bool.not_eq_true] at dropped
        simp only [Runtime.presentEntries, dropped, Bool.false_eq_true, ↓reduceIte]
        exact .cons head ih

/--
A run of a Clight function with one C parameter per non-void parameter of `parameters`, from the
non-void entries (`nonvoidEntries`) of a list `arguments` with one entry per parameter, is its run
from `arguments`: argument values related to `arguments` and cast to the C parameters are as many
as the non-void parameters and as the parameters, so no parameter is void and `nonvoidEntries`
keeps every argument. With a void parameter there are no such argument values.
-/
theorem ClightCallRun.allArguments {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {function : Clight.Function}
    {resultTyped : Runtime.Value → Prop} {parameters : List (Param .impure)}
    {arguments : List Runtime.Value} {state finalState : Runtime.State} {result : Runtime.Value}
    (length : parameters.length = arguments.length)
    (filtered :
      (parameters.filter fun parameter => !parameter.type.isVoid).length =
        function.parameters.length)
    (run : ClightCallRun program runtime projectionIds function resultTyped
      (nonvoidEntries parameters arguments) state finalState result) :
    ClightCallRun program runtime projectionIds function resultTyped arguments state finalState
      result := by
  intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary relation valid related casted
  exact run reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary relation valid (related.nonvoid length filtered casted) casted

/-- `ClightCallRun.allArguments` between a premise `pre` and a fact `post`: a run of a Clight
function with one C parameter per non-void parameter of `parameters` from the non-void entries
(`nonvoidEntries`) of a list `arguments` with one entry per parameter is its run from `arguments`
(`BlockAllocation.ArgumentsRelation.nonvoid`). -/
theorem ClightCallRunBetween.allArguments
    {pre post : BlockAllocation → Runtime.State → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {function : Clight.Function}
    {resultTyped : Runtime.Value → Prop} {parameters : List (Param .impure)}
    {arguments : List Runtime.Value} {state finalState : Runtime.State} {result : Runtime.Value}
    (length : parameters.length = arguments.length)
    (filtered :
      (parameters.filter fun parameter => !parameter.type.isVoid).length =
        function.parameters.length)
    (run : ClightCallRunBetween pre post program runtime projectionIds function resultTyped
      (nonvoidEntries parameters arguments) state finalState result) :
    ClightCallRunBetween pre post program runtime projectionIds function resultTyped arguments
      state finalState result :=
  fun _ _ _ _ _ _ _ _ _ relation holds valid related casted =>
    run _ _ _ _ _ _ _ _ _ relation holds valid (related.nonvoid length filtered casted) casted

/-- Related argument lists stay related in an extending world. -/
theorem BlockAllocation.ArgumentsRelation.transport {earlier later : BlockAllocation}
    (extension : earlier.Extends later) {sources : List Runtime.Value} {targets : List Value}
    (related : earlier.ArgumentsRelation sources targets) :
    later.ArgumentsRelation sources targets := by
  induction related with
  | nil => exact .nil
  | cons head _ ih => exact .cons (head.transport extension) ih

/-- A by-value variable local designates itself, undecayed. -/
private theorem decayArray_localExpr_of_byValue {binding : ToClight.LocalBinding}
    (kind : binding.kind = .variable) (byValue : ClightSemantics.ByValueType binding.type) :
    ToClight.decayArray (ToClight.localExpr binding) =
      .variable binding.identifier binding.type := by
  cases binding with
  | mk sourceName identifier type bindingKind =>
      simp only at kind byValue ⊢
      subst kind
      cases byValue <;> rfl

/-- At the entry of a generated function, whose C parameters are its parameters that are not
void: after `bindParams` binds `parameters` to `arguments` in `state`, a variable holds its value
in `state`, or it is a void parameter, or it is read from the local of the last parameter of its
name that is not void, which holds the related argument value of the C call (`nonvoidEntries`),
fixed by the cast to the parameter's type and stored in the local's block by function entry. -/
theorem capturedRead_of_bindParams
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {directContext : Direct.Context} {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation} {memory castMemory : Memory.State} :
    ∀ {parameters : List (Param .impure)}
      (origins :
        ParameterVariableData
          (LocalBindingOrigin directContext LP64ClightContext.context loweringState)
          (parameters.filter fun parameter => !parameter.type.isVoid))
      {arguments : List Runtime.Value} {argumentValues : List Value}
      {state boundState : Runtime.State},
      bindParams (Runtime.model primitives) parameters arguments state = some boundState →
      allocation.ArgumentsRelation (nonvoidEntries parameters arguments) argumentValues →
      ArgumentsCasted program runtime castMemory (origins.clightParameters.map Prod.snd)
        argumentValues →
      (∀ parameter ∈ origins.clightParameters, ClightSemantics.ByValueType parameter.2) →
      (∀ {identifier : Clight.Ident} {type : Clight.CType} {value : Value},
        ClightSemantics.ParameterValueMember (model := clightModel program runtime) identifier
            type value origins.clightParameters argumentValues →
          ClightSemantics.AssignmentReadback (clightModel program runtime) type value →
          ∃ block, targetLocals identifier = some (block, type) ∧
            (clightModel program runtime).dereference type memory block
              (clightModel program runtime).zeroOffset
              (clightModel program runtime).fullBitfield value) →
      ∀ {fvarId : FVarId} {sourceValue : Runtime.Value},
        boundState.read fvarId = some sourceValue →
          state.read fvarId = some sourceValue ∨
            (∃ parameter ∈ parameters, parameter.type.isVoid = true ∧
              parameter.fvarId = fvarId) ∨
            Nonempty
              (AllocationCapturedLocalRead program runtime directContext loweringState targetLocals
                targetTemps allocation memory fvarId sourceValue)
  | [], origins, arguments, argumentValues, state, boundState, bound, _, _, _, _, fvarId,
      sourceValue, read => by
      cases arguments with
      | nil =>
          cases Option.some.inj bound
          exact .inl read
      | cons => simp [bindParams] at bound
  | parameter :: parameters, origins, arguments, argumentValues, state, boundState, bound,
      related, casted, byValue, dereference, fvarId, sourceValue, read => by
      cases arguments with
      | nil => simp [bindParams] at bound
      | cons argument arguments =>
          simp only [bindParams] at bound
          rw [nonvoidEntries_cons] at related
          -- the head's write: either the read is of the head's name, or it reads `state`
          have written_cases :
              Runtime.State.read ((Runtime.model primitives).write state parameter.fvarId argument)
                  fvarId = some sourceValue →
                (fvarId = parameter.fvarId ∧ argument = sourceValue) ∨
                  state.read fvarId = some sourceValue := by
            intro written
            by_cases same : fvarId.name = parameter.fvarId.name
            · have fvarId_eq : fvarId = parameter.fvarId := by
                cases fvarId
                cases h : parameter.fvarId
                rw [h] at same
                simp only at same
                rw [same]
              subst fvarId_eq
              exact .inl ⟨rfl, by
                simpa [CertiLean.Runtime.model, Runtime.State.write,
                  Runtime.State.read] using written⟩
            · exact .inr (by
                simpa [CertiLean.Runtime.model, Runtime.State.write,
                  Runtime.State.read, same] using written)
          cases hvoid : parameter.type.isVoid with
          | true =>
              have filtered : (parameter :: parameters).filter
                  (fun parameter => !parameter.type.isVoid) =
                    parameters.filter (fun parameter => !parameter.type.isVoid) := by
                simp [hvoid]
              simp only [hvoid, ↓reduceIte] at related
              -- `origins` is over the tail's filtered list
              revert origins
              rw [filtered]
              intro origins casted byValue dereference
              rcases capturedRead_of_bindParams origins bound related casted byValue
                  dereference read with written | voidRead | captured
              · rcases written_cases written with ⟨fvarId_eq, _⟩ | stateRead
                · exact .inr (.inl ⟨parameter, List.mem_cons_self, hvoid, fvarId_eq.symm⟩)
                · exact .inl stateRead
              · obtain ⟨voidParameter, member, isVoid, fvarId_eq⟩ := voidRead
                exact .inr (.inl ⟨voidParameter, List.mem_cons_of_mem _ member, isVoid, fvarId_eq⟩)
              · exact .inr (.inr captured)
          | false =>
              have filtered : (parameter :: parameters).filter
                  (fun parameter => !parameter.type.isVoid) =
                    parameter :: parameters.filter (fun parameter => !parameter.type.isVoid) := by
                simp [hvoid]
              simp only [hvoid] at related
              revert origins
              rw [filtered]
              intro origins casted byValue dereference
              cases origins with
              | cons head tail =>
                  cases related with
                  | cons headRelated tailRelated =>
                      rename_i argumentValue argumentValues
                      cases casted with
                      | cons headCast tailCast =>
                          rcases capturedRead_of_bindParams tail bound tailRelated tailCast
                              (fun parameter member =>
                                byValue parameter (List.mem_cons_of_mem _ member))
                              (fun member readback => dereference (.tail _ _ _ member) readback)
                              read with written | voidRead | captured
                          · rcases written_cases written with ⟨fvarId_eq, value_eq⟩ | stateRead
                            · subst fvarId_eq
                              subst value_eq
                              have headByValue :
                                  ClightSemantics.ByValueType head.binding.type :=
                                byValue _ List.mem_cons_self
                              have headCasted :=
                                (Laws.byValueAssignment program runtime).castedAfterCast headCast
                              obtain ⟨block, lookup, stored⟩ :=
                                dereference (.head _ _)
                                  ((Laws.byValueAssignment program runtime).byValueReadback
                                    headByValue headCasted)
                              refine .inr (.inr ⟨{
                                sourceName := head.sourceName
                                sourceSurfaceType := head.sourceSurfaceType
                                sourceBinding := head.binding
                                readBlock := block
                                targetValue := argumentValue
                                argumentEmission := head.localEmission
                                sourceBindingLookup := head.bindingLookup
                                sourceTypeTranslation := head.typeTranslation
                                sourceKind := head.variableKind
                                sourceLocalLookup := lookup
                                valueRelated := headRelated
                                targetObjectCasted := fun _ => headCasted
                                evaluation := by
                                  rw [decayArray_localExpr_of_byValue head.variableKind
                                    headByValue]
                                  exact .lvalue (.local lookup) stored }⟩)
                            · exact .inl stateRead
                          · obtain ⟨voidParameter, member, isVoid, fvarId_eq⟩ := voidRead
                            exact .inr (.inl ⟨voidParameter, List.mem_cons_of_mem _ member,
                              isVoid, fvarId_eq⟩)
                          · exact .inr (.inr captured)

/-- At the entry of a generated function whose C parameters are its non-void parameters, every
variable of the scope of the non-void parameters is read from its local. -/
theorem ScopedCapturedReadBoundary.nonempty_of_bindParams
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {directContext : Direct.Context} {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation} {memory castMemory : Memory.State} {parameters : List (Param .impure)}
    (nodup : (parameters.map (·.fvarId.name)).Nodup)
    (origins :
      ParameterVariableData
        (LocalBindingOrigin directContext LP64ClightContext.context loweringState)
        (parameters.filter fun parameter => !parameter.type.isVoid))
    {arguments : List Runtime.Value} {argumentValues : List Value}
    {state entryState : Runtime.State}
    (bound :
      bindParams (Runtime.model primitives) parameters arguments (Source.Model.enter state) =
        some entryState)
    (related : allocation.ArgumentsRelation (nonvoidEntries parameters arguments) argumentValues)
    (casted :
      ArgumentsCasted program runtime castMemory (origins.clightParameters.map Prod.snd)
        argumentValues)
    (byValue : ∀ parameter ∈ origins.clightParameters, ClightSemantics.ByValueType parameter.2)
    (dereference :
      ∀ {identifier : Clight.Ident} {type : Clight.CType} {value : Value},
        ClightSemantics.ParameterValueMember (model := clightModel program runtime) identifier
            type value origins.clightParameters argumentValues →
          ClightSemantics.AssignmentReadback (clightModel program runtime) type value →
          ∃ block, targetLocals identifier = some (block, type) ∧
            (clightModel program runtime).dereference type memory block
              (clightModel program runtime).zeroOffset
              (clightModel program runtime).fullBitfield value) :
    Nonempty
      (ScopedCapturedReadBoundary program runtime directContext
        (Scope.empty.addParams (parameters.filter fun parameter => !parameter.type.isVoid))
        loweringState targetLocals targetTemps allocation memory entryState) :=
  ⟨{ capture := fun {_ _} member read =>
      Classical.choice (by
        rcases capturedRead_of_bindParams origins bound related casted byValue
            dereference read with
          entered | ⟨voidParameter, voidMember, isVoid, voidFvarId⟩ | captured
        · simp [Source.Model.enter, Runtime.State.read] at entered
        · rcases Scope.of_addParams_variables member with filteredMember | inEmpty
          · obtain ⟨parameter, parameterMember, parameterFvarId⟩ :=
              List.mem_map.1 filteredMember
            have kept := (List.mem_filter.1 parameterMember)
            have same := eq_of_mem_of_map_nodup nodup kept.1 voidMember
              (congrArg FVarId.name (parameterFvarId.trans voidFvarId.symm))
            subst same
            simp [isVoid] at kept
          · exact inEmpty.elim
        · exact captured) }⟩

/--
A generated function of a recorded module, with the facts the internal call of it needs. Its body
may declare join points anywhere:

* `declaration` is the internalized declaration with body `code`, `baseContext` the context its
  module is emitted in, `info` the function information `baseContext` holds for it, and
  `directContext` the context of its body (`context_eq`);
* `placement` is the emitted placement of the body in the Clight function `lowered.function`,
  with no statement before `_start` (`outerEmpty`);
* the readiness facts of the body that `RootEnvironment.toLocatedEntry` consumes,
  the globals the body calls (`globals`, `globalsCovered`) and the compiler readiness `ready` of
  the body in the scope of its parameters;
* `origins`, the checked binding of each source parameter at `_start`, whose Clight
  parameters are those of `lowered.function` (`parameters_eq`), with duplicate-free names and
  by-value types (`namesNodup`, `parametersByValue`), and the facts `loweringIdentifiers` and
  `localNamesInjective` of the body's locals;
* `parameterTypes`: `directContext` types the local of each parameter at the parameter's LCNF
  type, and `parametersNodup`: the parameters have pairwise different names.

`JoinedCallee.locatedRootAt` enters the body with lexical entries anchored at its parameters and
body, so that its jumps are simulated. `GeneratedCallee` is such a function with no join point
before its first `cases`.
-/
structure JoinedCallee (program : CheckedProgram) (runtime : Runtime.Interface) : Type where
  baseContext : Direct.Context
  directContext : Direct.Context
  declaration : Decl .impure
  code : Code .impure
  info : Direct.FunctionInfo
  lowered : ToClight.LoweredFunction
  placement :
    EmittedFunctionStartPlacement directContext code LP64ClightContext.context lowered
      (.stop : ClightSemantics.Continuation (clightModel program runtime))
  outerEmpty : placement.surfaceOuterBefore = []
  context_eq :
    directContext = {
      baseContext with
      currentFunction := declaration.name
      currentParameters := declaration.params
    }
  functionInfo : Direct.requireFunction baseContext declaration.name = .ok info
  active : ¬(info.hasInitAttribute || info.declarationMode = .simpleGround)
  value : declaration.value = .code code
  functionEmission :
    Direct.emitFunctionDefinition baseContext declaration = .ok (some placement.definition)
  parametersReady :
    NameReadiness.JoinParametersResolverReady directContext declaration.params.toList
  boxedParametersReady : NameReadiness.BoxedEntryParametersReady baseContext declaration
  labelsUnique : GeneratedLabelReadiness.Code.GeneratedLabelsUnique directContext code
  cNamesReady : NameReadiness.CodeCNamesReady directContext code
  joinResolutionReady : Nonempty (JoinResolutionReadiness.CodeReady directContext code)
  jumpTypesReady : Readiness.CodeJumpTypesReady directContext code
  selfCallsReady :
    Readiness.CodeSelfCallsReady directContext.currentFunction
      directContext.currentParameters.toList code
  partialApplicationsReady :
    Nonempty
      (PartialApplicationReadiness.CodeReady (clightModel program runtime)
        directContext LP64ClightContext.context code)
  objectRepresentationsReady : ObjectRepresentationReadiness.CodeReady directContext code
  scalarBoxingReady : ScalarBoxingReadiness.CodeReady code
  returnTypesReady : ReturnTypeReadiness.CodeReady directContext declaration.type code
  partialApplicationLocalsReady :
    PartialApplicationLocalReadiness.Environment directContext
      LP64ClightContext.context lowered.function JoinEnv.empty code
  globals : GlobalInfo
  globalsCovered : Readiness.ContextCoversGlobals directContext globals
  ready :
    CodeReady globals RuntimeLimits.lean64
      (Scope.empty.addParams
        (declaration.params.toList.filter fun parameter => !parameter.type.isVoid)) code
  origins :
    ParameterVariableData
      (LocalBindingOrigin directContext LP64ClightContext.context
        placement.bodyInitialLoweringState)
      (declaration.params.toList.filter fun parameter => !parameter.type.isVoid)
  parameters_eq : lowered.function.parameters = origins.clightParameters
  namesNodup :
    ((lowered.function.parameters ++ lowered.function.variables).map Prod.fst).Nodup
  parametersByValue :
    ∀ parameter ∈ lowered.function.parameters, ClightSemantics.ByValueType parameter.2
  loweringIdentifiers :
    placement.bodyInitialLoweringState.SourceIdentifiersAgree LP64ClightContext.context
  localNamesInjective : LocalNamesInjective directContext
  parameterTypes :
    ∀ parameter ∈ declaration.params.toList,
      directContext.localType parameter.fvarId = some parameter.type
  parametersNodup : (declaration.params.toList.map (·.fvarId.name)).Nodup

/--
A generated function of a recorded module (`JoinedCallee`) whose body declares no join point before
its first `cases` (`joinPoints`), so that no statement follows the statements of the body in the
function. A theorem about every generated function takes a `JoinedCallee`, and applies to a
`GeneratedCallee` by its projection `toJoinedCallee`.
-/
structure GeneratedCallee (program : CheckedProgram) (runtime : Runtime.Interface) : Type extends
    JoinedCallee program runtime where
  joinPoints : Direct.emitJoinPoints directContext code = .ok []

/-- A callee without join points before its first `cases` stands where a callee whose body may
declare join points is expected. -/
instance {program : CheckedProgram} {runtime : Runtime.Interface} :
    CoeOut (GeneratedCallee program runtime) (JoinedCallee program runtime) :=
  ⟨GeneratedCallee.toJoinedCallee⟩

/--
**The simulation of a body without join points, in the form of a callee whose body may declare
them.** A recursive simulation of `code` from unanchored located entries, followed by no Clight
statement, is one from the entries anchored at any root `root`, before every Clight tail
`clightTail` that is empty when `code` declares no join point before its first `cases`
(`admissible`), when it declares none (`joinPoints`).
-/
theorem LocatedRecursiveWith.ofJoinFree {frame : Option RootFrame}
    {invariant : Option (Runtime.State → Prop)} {program : CheckedProgram}
    {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {code : Code .impure} {root : Option LexicalRoot} {clightTail : List Clight.Statement}
    {entryPremises : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    (joinPoints : Direct.emitJoinPoints directContext code = .ok [])
    (admissible : Direct.emitJoinPoints directContext code = .ok [] → clightTail = [])
    (recursive :
      LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
        sourceResult resultRelation code [] none entryPremises) :
    LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult resultRelation code clightTail root entryPremises := by
  obtain rfl := admissible joinPoints
  rcases frame with _ | ⟨reserved, rootMemory, returnType⟩
  · exact fun {_ _ _ _ _} located => recursive located.unanchored
  · exact fun reservedValid rootAvoids rootBelow localsUnreserved _ _ _ _ _ located =>
      recursive reservedValid rootAvoids rootBelow localsUnreserved located.unanchored

/-- The lowered function of a callee whose body may declare join points has one C parameter per
non-void parameter of its declaration. -/
theorem JoinedCallee.parameters_length {program : CheckedProgram} {runtime : Runtime.Interface}
    (callee : JoinedCallee program runtime) :
    (callee.declaration.params.toList.filter fun parameter => !parameter.type.isVoid).length =
      callee.lowered.function.parameters.length := by
  rw [callee.parameters_eq, callee.origins.length_clightParameters]

/-- The emitted-function certificate of a callee whose body may declare join points, from which
the separation of its identifiers from the runtime helper names is derived. -/
def JoinedCallee.functionNames {program : CheckedProgram} {runtime : Runtime.Interface}
    (callee : JoinedCallee program runtime) :
    OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
      (model := clightModel program runtime) (clightContext := LP64ClightContext.context)
      callee.directContext callee.lowered.function where
  code := callee.code
  lowered := callee.lowered
  continuation := .stop
  placement := callee.placement
  function_eq := rfl
  baseContext := callee.baseContext
  declaration := callee.declaration
  info := callee.info
  sourceIdentifiersInjective := LP64ClightContext.sourceIdentifiersInjective
  requireFunction := callee.functionInfo
  active := callee.active
  value_eq := callee.value
  emission := callee.functionEmission

/--
**The located root of a callee at `_start`**, under the continuation `continuation`, with lexical
entries anchored at the parameters of the callee that are not void and its body. In every frame
whose generated state relation, reads of these parameters at the lowering state at `_start`, and
local allocation hold, the body is an exact located root: the root runtime invariant of a function
entry (`AllocationRootRuntimeInvariant.ofFunctionEntryAt`) with the readiness facts of the callee.
The frame of a call (`JoinedCallee.locatedRootAt`) is such a frame, and so is the frame after the
assignments of a self tail call.
-/
theorem JoinedCallee.startRootAt
    {program : CheckedProgram} {runtime : Runtime.Interface}
    (callee : JoinedCallee program runtime)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (continuation : ClightSemantics.Continuation (clightModel program runtime))
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation} {targetMemory : Memory.State} {sourceState : Runtime.State}
    (relation :
      GeneratedFunctionStateRelation projectionIds program.composites targetLocals allocation
        sourceState targetMemory)
    (reads :
      ScopedCapturedReadBoundary program runtime callee.directContext
        (Scope.empty.addParams
          (callee.declaration.params.toList.filter fun parameter => !parameter.type.isVoid))
        callee.placement.bodyInitialLoweringState targetLocals targetTemps allocation targetMemory
        sourceState)
    (localEntry :
      JumpLocalEntry (clightModel program runtime) LP64ClightContext.context callee.directContext
        callee.lowered.function callee.placement.bodyInitialLoweringState targetLocals) :
    Nonempty
      (LocatedRoot program runtime projectionIds callee.directContext callee.lowered continuation
        targetLocals targetTemps allocation targetMemory JoinEnv.empty sourceState callee.code
        (callee.placement.rebaseContinuation continuation)
        (some ⟨(callee.declaration.params.toList.filter fun parameter => !parameter.type.isVoid),
          callee.code⟩)) := by
  have environment :
      RootEnvironment program runtime projectionIds callee.directContext callee.lowered
        continuation targetLocals targetTemps allocation JoinEnv.empty sourceState callee.code
        (callee.placement.rebaseContinuation continuation) (fun memory => memory = targetMemory)
        (some ⟨(callee.declaration.params.toList.filter fun parameter => !parameter.type.isVoid),
          callee.code⟩) :=
    ⟨fun _ atEntry => by
      subst atEntry
      exact
        AllocationRootRuntimeInvariant.ofFunctionEntryAt
          ⟨(callee.declaration.params.toList.filter fun parameter => !parameter.type.isVoid),
            callee.code⟩
          relation callee.globals callee.globalsCovered callee.ready callee.origins reads
          localEntry⟩
  exact
    environment.toLocatedEntry rfl callee.context_eq callee.functionInfo callee.active
      callee.value callee.functionEmission callee.parametersReady callee.boxedParametersReady
      callee.labelsUnique LP64ClightContext.sourceIdentifiersInjective callee.cNamesReady
      callee.joinResolutionReady callee.jumpTypesReady callee.selfCallsReady
      callee.partialApplicationsReady callee.objectRepresentationsReady
      callee.scalarBoxingReady callee.returnTypesReady callee.partialApplicationLocalsReady

/-- Entering a callee whose body may declare join points under the continuation
`continuation`: function entry from a caller memory related to `state`, with argument values
related to `arguments` and cast to the parameter types, gives the callee's locals, temporaries
and memory, which preserves every block of the caller's memory and puts the locals at or beyond
the caller's frontier, and the located root of the body under `continuation`, at the placement of
the callee rebased to it, in a world extending the caller's, with lexical entries anchored at the
parameters and body of the callee (`JoinedCallee.startRootAt`). -/
theorem JoinedCallee.locatedRootAt
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (callee : JoinedCallee program runtime)
    (continuation : ClightSemantics.Continuation (clightModel program runtime))
    {primitives : Runtime.Primitives}
    {arguments : List Runtime.Value} {state entryState : Runtime.State}
    {reserved : Block → Prop} {allocation : BlockAllocation} {memory : Memory.State}
    {argumentValues : List Value}
    (bound :
      bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (related :
      allocation.ArgumentsRelation
        (nonvoidEntries callee.declaration.params.toList arguments) argumentValues)
    (casted :
      ArgumentsCasted program runtime memory
        (callee.lowered.function.parameters.map Prod.snd) argumentValues) :
    ∃ (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
      (entryTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
      (entryMemory : Memory.State) (entryAllocation : BlockAllocation),
      ClightSemantics.FunctionEntry1 (clightModel program runtime) (allocator program runtime)
          callee.lowered.function argumentValues memory entryLocals entryTemps entryMemory ∧
        memory.PreservesExistingBlocks entryMemory ∧
        (∀ {block : Block}, LocalBlock entryLocals block →
          memory.nextBlock.toNat ≤ block.toNat) ∧
        allocation.Extends entryAllocation ∧
        Nonempty
          (LocatedRoot program runtime projectionIds callee.directContext
            callee.lowered continuation entryLocals entryTemps entryAllocation entryMemory
            JoinEnv.empty entryState callee.code
            (callee.placement.rebaseContinuation continuation)
            (some ⟨(callee.declaration.params.toList.filter fun parameter =>
              !parameter.type.isVoid), callee.code⟩)) := by
  have length_eq :
      callee.lowered.function.parameters.length = argumentValues.length := by
    simpa using casted.length_eq
  obtain ⟨entryLocals, entryTemps, entryMemory, entry⟩ :=
    Laws.functionEntry_nonempty program runtime callee.lowered.function argumentValues memory
      callee.namesNodup callee.parametersByValue length_eq
  obtain ⟨preservation, fresh⟩ := functionEntry1_frame entry
  obtain ⟨entryHeap, entryNext⟩ := Runtime.State.heap_next_of_bindParams bound
  obtain ⟨entryAllocation, entryExtension, -, later⟩ :=
    (relation.reserveFrontier.ofSameHeap entryHeap entryNext).preserveTarget preservation
  have stateRelation :
      GeneratedFunctionStateRelation projectionIds program.composites entryLocals
        entryAllocation entryState entryMemory :=
    { runtime :=
        { later with
          avoidsReserved := fun address below owned =>
            later.avoidsReserved address below (fresh owned) }
      callerLocals := Memory.functionEntry_localAllocationInvariant program runtime entry }
  have parametersCasted :
      ArgumentsCasted program runtime memory (callee.origins.clightParameters.map Prod.snd)
        argumentValues := by
    rw [← callee.parameters_eq]
    exact casted
  obtain ⟨reads⟩ :=
    ScopedCapturedReadBoundary.nonempty_of_bindParams (targetTemps := entryTemps)
      (memory := entryMemory)
      callee.parametersNodup
      callee.origins bound (related.transport entryExtension) parametersCasted
      (by
        rw [← callee.parameters_eq]
        exact callee.parametersByValue)
      (fun member readback =>
        entry.parameterDereference (Laws.assignmentSeparation program runtime)
          (Laws.functionEntryLocalBlocksInjective program runtime entry)
          (by rw [callee.parameters_eq]; exact member) readback)
  obtain ⟨root⟩ :=
    callee.startRootAt projectionIds continuation stateRelation reads
      { loweringIdentifiers := callee.loweringIdentifiers
        localNamesInjective := callee.localNamesInjective
        localBlocksInjective := Laws.functionEntryLocalBlocksInjective program runtime entry
        functionAllocation :=
          ⟨allocator program runtime, argumentValues, memory, entryTemps, entryMemory, entry⟩ }
  exact
    ⟨entryLocals, entryTemps, entryMemory, entryAllocation, entry, preservation, fresh,
      entryExtension, ⟨root⟩⟩

/-- Entering a generated callee under the continuation `continuation`: function entry from a
caller memory related to `state`, with argument values related to `arguments` and cast to the
parameter types, gives the callee's locals, temporaries and memory, which preserves every block of
the caller's memory and puts the locals at or beyond the caller's frontier, and the located root
of the body under `continuation`, at the placement of the callee rebased to it, in a world
extending the caller's. -/
theorem GeneratedCallee.locatedRootAt
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (callee : GeneratedCallee program runtime)
    (continuation : ClightSemantics.Continuation (clightModel program runtime))
    {primitives : Runtime.Primitives}
    {arguments : List Runtime.Value} {state entryState : Runtime.State}
    {reserved : Block → Prop} {allocation : BlockAllocation} {memory : Memory.State}
    {argumentValues : List Value}
    (bound :
      bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (related :
      allocation.ArgumentsRelation
        (nonvoidEntries callee.declaration.params.toList arguments) argumentValues)
    (casted :
      ArgumentsCasted program runtime memory
        (callee.lowered.function.parameters.map Prod.snd) argumentValues) :
    ∃ (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
      (entryTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
      (entryMemory : Memory.State) (entryAllocation : BlockAllocation),
      ClightSemantics.FunctionEntry1 (clightModel program runtime) (allocator program runtime)
          callee.lowered.function argumentValues memory entryLocals entryTemps entryMemory ∧
        memory.PreservesExistingBlocks entryMemory ∧
        (∀ {block : Block}, LocalBlock entryLocals block →
          memory.nextBlock.toNat ≤ block.toNat) ∧
        allocation.Extends entryAllocation ∧
        Nonempty
          (LocatedRoot program runtime projectionIds callee.directContext
            callee.lowered continuation entryLocals entryTemps entryAllocation entryMemory
            JoinEnv.empty entryState callee.code
            (callee.placement.rebaseContinuation continuation)) := by
  obtain ⟨entryLocals, entryTemps, entryMemory, entryAllocation, entry, preservation, fresh,
      entryExtension, ⟨root⟩⟩ :=
    callee.toJoinedCallee.locatedRootAt continuation bound relation related casted
  exact
    ⟨entryLocals, entryTemps, entryMemory, entryAllocation, entry, preservation, fresh,
      entryExtension, ⟨⟨root.singleton, root.located.unanchored⟩⟩⟩

/-- Entering a generated callee: `GeneratedCallee.locatedRootAt` under `.stop`, the
continuation of the placement of the callee. -/
theorem GeneratedCallee.locatedRoot
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (callee : GeneratedCallee program runtime)
    {primitives : Runtime.Primitives}
    {arguments : List Runtime.Value} {state entryState : Runtime.State}
    {reserved : Block → Prop} {allocation : BlockAllocation} {memory : Memory.State}
    {argumentValues : List Value}
    (bound :
      bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (related :
      allocation.ArgumentsRelation
        (nonvoidEntries callee.declaration.params.toList arguments) argumentValues)
    (casted :
      ArgumentsCasted program runtime memory
        (callee.lowered.function.parameters.map Prod.snd) argumentValues) :
    ∃ (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
      (entryTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
      (entryMemory : Memory.State) (entryAllocation : BlockAllocation),
      ClightSemantics.FunctionEntry1 (clightModel program runtime) (allocator program runtime)
          callee.lowered.function argumentValues memory entryLocals entryTemps entryMemory ∧
        memory.PreservesExistingBlocks entryMemory ∧
        (∀ {block : Block}, LocalBlock entryLocals block →
          memory.nextBlock.toNat ≤ block.toNat) ∧
        allocation.Extends entryAllocation ∧
        Nonempty
          (LocatedRoot program runtime projectionIds callee.directContext
            callee.lowered .stop entryLocals entryTemps entryAllocation entryMemory JoinEnv.empty
            entryState callee.code callee.placement) :=
  callee.locatedRootAt .stop bound relation related casted

/-- Every source address of a world extending the caller's world avoids the caller's `reserved`
blocks, which are valid in the caller's memory: an address of the caller's world keeps its block,
and one allocated since has a block at or beyond the caller's frontier
(`BlockAllocation.Extends.avoids`). -/
theorem AllocationStateRelation.avoidsReserved_of_extends
    {projectionIds : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {allocation finalAllocation : BlockAllocation} {state : Runtime.State} {memory : Memory.State}
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (reservedValid : ∀ block, reserved block → memory.validBlock block)
    (callerExtension : allocation.Extends finalAllocation) :
    finalAllocation.embedding.Avoids reserved :=
  callerExtension.avoids relation.avoidsReserved fun block isReserved => by
    rw [← relation.targetNext_eq]
    exact reservedValid block isReserved

/-- The frame `Source.Model.enter state` has no locals, so every context types it. -/
theorem SourceStateTyped.enter (directContext : Direct.Context)
    (state : Runtime.State) :
    SourceStateTyped directContext (Source.Model.enter state) := by
  intro localId sourceValue read
  simp [Source.Model.enter, Runtime.State.read] at read

/-- Binding parameters whose locals `directContext` types at their LCNF types to arguments of
those types (`ParametersTyped`) keeps a source state typed. -/
theorem SourceStateTyped.of_bindParams
    {directContext : Direct.Context} {primitives : Runtime.Primitives} :
    ∀ {parameters : List (Param .impure)} {arguments : List Runtime.Value}
      {state boundState : Runtime.State},
      (∀ parameter ∈ parameters,
        directContext.localType parameter.fvarId = some parameter.type) →
      ParametersTyped parameters arguments →
      SourceStateTyped directContext state →
      bindParams (Runtime.model primitives) parameters arguments state = some boundState →
      SourceStateTyped directContext boundState
  | _, _, _, _, _, .nil, typed, bound => by
      cases Option.some.inj bound
      exact typed
  | parameter :: _, _ :: _, _, _, types, .cons head tail, typed, bound =>
      of_bindParams (fun other member => types other (List.mem_cons_of_mem parameter member))
        tail (typed.write (types parameter List.mem_cons_self) head) bound

/-- `CountsReady` reaches the entry of a call: binding the parameters in the frame
`Source.Model.enter state` keeps the heap (`Runtime.State.heap_next_of_bindParams`), and the
counts survive a world extending the caller's and a memory preserving every existing block
(`CountsReady.preserveTarget`). -/
theorem CountsReady.of_bindParams
    {projectionIds : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {primitives : Runtime.Primitives} {parameters : List (Param .impure)}
    {arguments : List Runtime.Value} {headroom : Nat}
    {allocation entryAllocation : BlockAllocation} {state entryState : Runtime.State}
    {memory entryMemory : Memory.State}
    (counts : CountsReady headroom allocation state memory)
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (bound :
      bindParams (Runtime.model primitives) parameters arguments (Source.Model.enter state) =
        some entryState)
    (extension : allocation.Extends entryAllocation)
    (preservation : memory.PreservesExistingBlocks entryMemory) :
    CountsReady headroom entryAllocation entryState entryMemory :=
  fun address object lookup =>
    counts.preserveTarget relation extension preservation address object
      (by rw [(Runtime.State.heap_next_of_bindParams bound).1] at lookup; exact lookup)

/--
`callee.BodyRecursiveAt projectionIds primitives ready fact resultRelation result bodyState
entryLocals rootAllocation reserved rootMemory`: at the entry locals `entryLocals`, root world
`rootAllocation`, `reserved` blocks and root memory `rootMemory`, under the root premises on them
(the `reserved` blocks are valid in `rootMemory`,
`rootAllocation` avoids them, the frontier of `rootMemory` is at most the target frontier of
`rootAllocation`, and no entry local has a `reserved` block), from every located entry of
`callee.code` called with `stop` whose world, source state and target memory satisfy `ready`, with
a source state that satisfies `fact` and is typed by `callee.directContext`, a world that
`rootAllocation` extends and a memory that preserves the `reserved` blocks of `rootMemory`, every
source run of the body to `.returned result bodyState` has a recursive simulation whose result
relation is `FramedResultRelation reserved rootMemory callee.declaration.type
(resultRelation entryLocals rootAllocation)` pinned to that result.
-/
def GeneratedCallee.BodyRecursiveAt
    {program : CheckedProgram} {runtime : Runtime.Interface}
    (callee : GeneratedCallee program runtime)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (primitives : Runtime.Primitives)
    (ready : BlockAllocation → Runtime.State → Memory.State → Prop)
    (fact : Runtime.State → Prop)
    (resultRelation :
      ClightSemantics.LocalEnvironment (clightModel program runtime) → BlockAllocation →
        ExecResult (Runtime.model primitives) →
          ClightSemantics.State (clightModel program runtime) → Prop)
    (result : Runtime.Value) (bodyState : Runtime.State)
    (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (rootAllocation : BlockAllocation) (reserved : Block → Prop) (rootMemory : Memory.State) :
    Prop :=
  (∀ block, reserved block → rootMemory.validBlock block) →
  rootAllocation.embedding.Avoids reserved →
  rootMemory.nextBlock.toNat ≤ rootAllocation.targetNext.toNat →
  (∀ {identifier block type}, entryLocals identifier = some (block, type) → ¬ reserved block) →
  ∀ {loweringState : ToClight.State}
    {targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation} {targetMemory : Memory.State} {sourceState : Runtime.State},
    LocatedEntryRelation program runtime projectionIds callee.directContext
        callee.lowered.function callee.lowered.stringTable .stop loweringState entryLocals
        targetTemps allocation targetMemory JoinEnv.empty sourceState callee.code [] →
    ready allocation sourceState targetMemory →
    fact sourceState →
    SourceStateTyped callee.directContext sourceState →
    rootAllocation.Extends allocation →
    rootMemory.PreservesReservedBlocks reserved targetMemory →
    Exec (Runtime.model primitives) JoinEnv.empty sourceState callee.code
        (.returned result bodyState) →
    Nonempty
      (RecursiveSimulation.RecursiveBasicBlockSimulation
        (PinnedResultRelation
          (FramedResultRelation reserved rootMemory callee.declaration.type
            (resultRelation entryLocals rootAllocation))
          (.returned result bodyState))
        callee.directContext LP64ClightContext.context loweringState
        (Clight1FunctionEntry program runtime) callee.lowered.function .stop entryLocals
        targetTemps targetMemory JoinEnv.empty sourceState callee.code
        (.returned result bodyState) [])

/--
`callee.BodyRecursiveWith projectionIds primitives ready fact resultRelation result bodyState`:
`callee.BodyRecursiveAt … entryLocals rootAllocation reserved rootMemory` for every entry locals
`entryLocals` allocated by the function entry of `callee.lowered.function`
(`FunctionEntry1LocalAllocation`), root world `rootAllocation`, `reserved` blocks and root memory
`rootMemory`.

It is the body premise of `ClightCallRun.of_framedLocatedRecursiveOn` (`FramedLocatedRecursiveOn`,
with `ready` true and `fact` the invariant), of `EntryCountedCallRun.of_countedFramedLocatedRecursive`
(`CountedFramedLocatedRecursive`, with `ready` the counts `CountsReady headroom`) and of
`CountedClightCallReturn.of_countedReturnRecursive` (`CountedReturnRecursive`, with the result
relation `CountedResultRelation`), with the premises in the order of `CountedLocatedRecursiveWith`.
-/
def GeneratedCallee.BodyRecursiveWith
    {program : CheckedProgram} {runtime : Runtime.Interface}
    (callee : GeneratedCallee program runtime)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (primitives : Runtime.Primitives)
    (ready : BlockAllocation → Runtime.State → Memory.State → Prop)
    (fact : Runtime.State → Prop)
    (resultRelation :
      ClightSemantics.LocalEnvironment (clightModel program runtime) → BlockAllocation →
        ExecResult (Runtime.model primitives) →
          ClightSemantics.State (clightModel program runtime) → Prop)
    (result : Runtime.Value) (bodyState : Runtime.State) : Prop :=
  ∀ (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)),
    ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
        callee.lowered.function entryLocals →
    ∀ (rootAllocation : BlockAllocation) (reserved : Block → Prop) (rootMemory : Memory.State),
      callee.BodyRecursiveAt projectionIds primitives ready fact resultRelation result bodyState
        entryLocals rootAllocation reserved rootMemory

section ReturningOfBodyRecursiveAt

variable
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (callee : GeneratedCallee program runtime)
    {primitives : Runtime.Primitives}
    {ready : BlockAllocation → Runtime.State → Memory.State → Prop}
    {fact : Runtime.State → Prop}
    {resultRelation :
      ClightSemantics.LocalEnvironment (clightModel program runtime) → BlockAllocation →
        ExecResult (Runtime.model primitives) →
          ClightSemantics.State (clightModel program runtime) → Prop}
    {final : BlockAllocation → Memory.State → Prop}
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value}

/-- Simulate a generated call when the entry invariant depends on the actual
locals allocated by the C function prologue. In particular, the initial string
globals stay readable when the body writes its own result local. -/
theorem GeneratedCallee.returningAtEntry
    {atEntry : ClightSemantics.LocalEnvironment (clightModel program runtime) →
      BlockAllocation → Runtime.State → Memory.State → Prop}
    {reserved : Block → Prop} {allocation : BlockAllocation} {memory : Memory.State}
    {argumentValues : List Value}
    (recursive :
      ∀ (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)),
        ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
            callee.lowered.function entryLocals →
        ∀ (rootAllocation : BlockAllocation), allocation.Extends rootAllocation →
          callee.BodyRecursiveAt projectionIds primitives (atEntry entryLocals) fact resultRelation result
            bodyState entryLocals rootAllocation reserved memory)
    (returned :
      ∀ entryLocals rootAllocation target,
        resultRelation entryLocals rootAllocation (.returned result bodyState) target →
          ∃ resultValue finalMemory finalAllocation,
            target = .returning resultValue .stop finalMemory ∧
              rootAllocation.Extends finalAllocation ∧
              AllocationStateRelation projectionIds (LocalBlock entryLocals) finalAllocation
                bodyState finalMemory ∧
              final finalAllocation finalMemory ∧
              finalAllocation.ValueRelation result resultValue)
    (bound :
      bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (entryFact : fact entryState)
    (execution :
      Exec (Runtime.model primitives) JoinEnv.empty entryState callee.code
        (.returned result bodyState))
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (entryReady :
      ∀ entryLocals entryTemps entryAllocation entryMemory,
        ClightSemantics.FunctionEntry1 (clightModel program runtime) (allocator program runtime)
          callee.lowered.function argumentValues memory entryLocals entryTemps entryMemory →
        allocation.Extends entryAllocation → memory.PreservesExistingBlocks entryMemory →
          atEntry entryLocals entryAllocation entryState entryMemory)
    (reservedValid : ∀ block, reserved block → memory.validBlock block)
    (related : allocation.ArgumentsRelation
        (nonvoidEntries callee.declaration.params.toList arguments) argumentValues)
    (casted :
      ArgumentsCasted program runtime memory (callee.lowered.function.parameters.map Prod.snd)
        argumentValues) :
    ∃ resultValue finalMemory finalAllocation traces,
      ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
        (.calling (.internal callee.lowered.function) argumentValues .stop memory) traces
        (.returning resultValue .stop finalMemory) ∧
      allocation.Extends finalAllocation ∧
      memory.PreservesReservedBlocks reserved finalMemory ∧
      AllocationStateRelation projectionIds reserved finalAllocation
        (Source.Model.leave state bodyState) finalMemory ∧
      final finalAllocation finalMemory ∧
      finalAllocation.ValueRelation result resultValue ∧
      GeneratedValueType result callee.declaration.type := by
  obtain ⟨entryLocals, entryTemps, entryMemory, entryAllocation, entry, preservation, fresh,
      entryExtension, ⟨root⟩⟩ :=
    callee.locatedRoot bound relation related casted
  obtain ⟨certificate⟩ :=
    root.body_of_located callee.joinPoints fun located =>
      recursive entryLocals ⟨allocator program runtime, _, _, entryTemps, entryMemory, entry⟩
        entryAllocation entryExtension reservedValid
        (relation.avoidsReserved_of_extends reservedValid entryExtension)
        (by
          rw [relation.targetNext_eq]
          exact BlockEmbedding.Extends.targetBound entryExtension)
        (fun lookup isReserved =>
          Nat.lt_irrefl _
            (Nat.lt_of_lt_of_le (reservedValid _ isReserved) (fresh ⟨_, _, lookup⟩)))
        located (entryReady _ _ _ _ entry entryExtension preservation) entryFact typed
        (BlockAllocation.Extends.refl _) (preservation.preservesReservedBlocks reservedValid)
        execution
  obtain ⟨traces, steps⟩ := certificate.internalExecution callee.outerEmpty entry
  obtain ⟨resultRelated, frame, resultTyped⟩ := certificate.resultRelated
  obtain ⟨resultValue, finalMemory, finalAllocation, target_eq, extension, finalRelation, holds,
      valueRelated⟩ := returned _ _ _ resultRelated
  rw [target_eq] at steps
  have callerExtension : allocation.Extends finalAllocation := entryExtension.trans extension
  exact
    ⟨resultValue, finalMemory, finalAllocation, _, steps, callerExtension,
      frame _ _ _ target_eq,
      AllocationStateRelation.leave
        { finalRelation with
          avoidsReserved := relation.avoidsReserved_of_extends reservedValid callerExtension }
        state,
      holds, valueRelated, resultTyped _ _ rfl⟩

include program runtime projectionIds callee primitives ready fact resultRelation final arguments
    state entryState bodyState result

/--
**The call of a generated function with continuation `stop`, from its body simulation at the
caller's world.** `GeneratedCallee.returning_of_bodyRecursiveWith` at one caller world: for the
`reserved` blocks, caller world `allocation` and memory `memory` of the call, the body premise
`callee.BodyRecursiveAt … entryLocals rootAllocation reserved memory` is needed only at the root
memory `memory`, the `reserved` blocks of the call and the root worlds `rootAllocation` that
extend `allocation`, so it may rest on premises on that world, such as the placement of statics
(`StaticValues.PlacedAt`), which pass from `allocation` to `rootAllocation`. The conclusion is
that of `returning_of_bodyRecursiveWith` at this world.

The proof enters the callee (`GeneratedCallee.locatedRoot`), takes the body certificate of
the located root (`LocatedRoot.body_of_located`) and its internal execution
(`BodyCertificate.internalExecution`), and leaves the callee's frame
(`AllocationStateRelation.leave`).
-/
theorem GeneratedCallee.returning_of_bodyRecursiveAt
    {reserved : Block → Prop} {allocation : BlockAllocation} {memory : Memory.State}
    {argumentValues : List Value}
    (recursive :
      ∀ (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)),
        ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
            callee.lowered.function entryLocals →
        ∀ (rootAllocation : BlockAllocation), allocation.Extends rootAllocation →
          callee.BodyRecursiveAt projectionIds primitives ready fact resultRelation result
            bodyState entryLocals rootAllocation reserved memory)
    (returned :
      ∀ entryLocals rootAllocation target,
        resultRelation entryLocals rootAllocation (.returned result bodyState) target →
          ∃ resultValue finalMemory finalAllocation,
            target = .returning resultValue .stop finalMemory ∧
              rootAllocation.Extends finalAllocation ∧
              AllocationStateRelation projectionIds (LocalBlock entryLocals) finalAllocation
                bodyState finalMemory ∧
              final finalAllocation finalMemory ∧
              finalAllocation.ValueRelation result resultValue)
    (bound :
      bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (entryFact : fact entryState)
    (execution :
      Exec (Runtime.model primitives) JoinEnv.empty entryState callee.code
        (.returned result bodyState))
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (entryReady :
      ∀ entryAllocation entryMemory, allocation.Extends entryAllocation →
        memory.PreservesExistingBlocks entryMemory → ready entryAllocation entryState entryMemory)
    (reservedValid : ∀ block, reserved block → memory.validBlock block)
    (related : allocation.ArgumentsRelation
        (nonvoidEntries callee.declaration.params.toList arguments) argumentValues)
    (casted :
      ArgumentsCasted program runtime memory (callee.lowered.function.parameters.map Prod.snd)
        argumentValues) :
    ∃ resultValue finalMemory finalAllocation traces,
      ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
        (.calling (.internal callee.lowered.function) argumentValues .stop memory) traces
        (.returning resultValue .stop finalMemory) ∧
      allocation.Extends finalAllocation ∧
      memory.PreservesReservedBlocks reserved finalMemory ∧
      AllocationStateRelation projectionIds reserved finalAllocation
        (Source.Model.leave state bodyState) finalMemory ∧
      final finalAllocation finalMemory ∧
      finalAllocation.ValueRelation result resultValue ∧
      GeneratedValueType result callee.declaration.type :=
  callee.returningAtEntry (atEntry := fun _ => ready) recursive returned bound typed entryFact
    execution relation (fun _ _ w m _ => entryReady w m) reservedValid related casted

/--
**The call of a generated function with continuation `stop`, from its body simulation.**

Let `callee` be a generated function whose body `callee.code` satisfies
`callee.BodyRecursiveWith projectionIds primitives ready fact resultRelation result bodyState`,
where every Clight state that `resultRelation entryLocals rootAllocation` relates to
`.returned result bodyState` is a return to `stop` in a final world extending `rootAllocation`
in which `AllocationStateRelation` relates `bodyState` to the final memory at the blocks of
`entryLocals`, `final` holds of the final world and memory, and the returned value is related to
`result` (`returned`). When `bindParams` binds the parameters of `callee.declaration` to
`arguments` in the frame `Source.Model.enter state`, giving a source state typed by the body's
context that satisfies `fact`, and the body runs from it to `result` in `bodyState`, then for
every `reserved` blocks, caller world `allocation` and memory `memory` with
`AllocationStateRelation` between `state` and `memory` in `allocation`, such that `ready` holds at
the entry state for every world extending `allocation` and every memory preserving the blocks of
`memory`, with every `reserved` block valid in `memory` and argument values related to `arguments`
in `allocation` and fixed by the cast to the parameter types of `callee.lowered.function`, the call
of `callee.lowered.function` with continuation `stop` steps to a return to `stop` in a memory that
keeps the `reserved` blocks of `memory`, in a world extending `allocation` in which
`AllocationStateRelation` relates `Source.Model.leave state bodyState` to the final memory and
`final` holds, with the returned value related to `result`, and `result` has the generated type
`callee.declaration.type`. It is `GeneratedCallee.returning_of_bodyRecursiveAt` at every caller
world.
-/
theorem GeneratedCallee.returning_of_bodyRecursiveWith
    (recursive :
      callee.BodyRecursiveWith projectionIds primitives ready fact resultRelation result bodyState)
    (returned :
      ∀ entryLocals rootAllocation target,
        resultRelation entryLocals rootAllocation (.returned result bodyState) target →
          ∃ resultValue finalMemory finalAllocation,
            target = .returning resultValue .stop finalMemory ∧
              rootAllocation.Extends finalAllocation ∧
              AllocationStateRelation projectionIds (LocalBlock entryLocals) finalAllocation
                bodyState finalMemory ∧
              final finalAllocation finalMemory ∧
              finalAllocation.ValueRelation result resultValue)
    (bound :
      bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (entryFact : fact entryState)
    (execution :
      Exec (Runtime.model primitives) JoinEnv.empty entryState callee.code
        (.returned result bodyState)) :
    ∀ (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State)
      (argumentValues : List Value),
      AllocationStateRelation projectionIds reserved allocation state memory →
      (∀ entryAllocation entryMemory, allocation.Extends entryAllocation →
        memory.PreservesExistingBlocks entryMemory → ready entryAllocation entryState entryMemory) →
      (∀ block, reserved block → memory.validBlock block) →
      allocation.ArgumentsRelation
        (nonvoidEntries callee.declaration.params.toList arguments) argumentValues →
      ArgumentsCasted program runtime memory (callee.lowered.function.parameters.map Prod.snd)
        argumentValues →
      ∃ resultValue finalMemory finalAllocation traces,
        ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
          (.calling (.internal callee.lowered.function) argumentValues .stop memory) traces
          (.returning resultValue .stop finalMemory) ∧
        allocation.Extends finalAllocation ∧
        memory.PreservesReservedBlocks reserved finalMemory ∧
        AllocationStateRelation projectionIds reserved finalAllocation
          (Source.Model.leave state bodyState) finalMemory ∧
        final finalAllocation finalMemory ∧
        finalAllocation.ValueRelation result resultValue ∧
        GeneratedValueType result callee.declaration.type :=
  fun _ _ _ _ relation entryReady reservedValid related casted =>
    callee.returning_of_bodyRecursiveAt
      (fun entryLocals entry rootAllocation _ => recursive entryLocals entry rootAllocation _ _)
      returned bound typed entryFact execution relation entryReady reservedValid related casted

end ReturningOfBodyRecursiveAt

/--
**The call of a generated function from every caller frame, from its body simulation.**

`GeneratedCallee.returning_of_bodyRecursiveWith` at the result relation `ResultRelation` of a
return to `stop`, rebased onto every caller frame (`Steps.callReturn`): let `callee` be a
generated function whose body `callee.code` satisfies
`callee.BodyRecursiveWith projectionIds primitives ready fact (ResultRelation … .stop) result
bodyState`. When `bindParams` binds the parameters of `callee.declaration` to `arguments` in the
frame `Source.Model.enter state`, giving a source state typed by the body's context that satisfies
`fact`, and the body runs from it to `result` in `bodyState`, then for every `reserved` blocks,
caller world `allocation`, memory `memory`, argument values and caller frame, with
`AllocationStateRelation` between `state` and `memory` in `allocation`, such that `ready` holds at
the entry state for every world extending `allocation` and every memory preserving the blocks of
`memory`, with every `reserved` block valid in `memory` and argument values related to `arguments`
in `allocation` and fixed by the cast to the parameter types of `callee.lowered.function`, the call
of `callee.lowered.function` steps from the calling state to the caller's frame with the result in
the temporary, in a memory that keeps the `reserved` blocks of `memory`, in a world extending
`allocation` in which `AllocationStateRelation` relates `Source.Model.leave state bodyState` to the
final memory, with the returned value related to `result`, and `result` has the generated type
`callee.declaration.type`.
-/
theorem GeneratedCallee.callRun_of_bodyRecursiveWith
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (callee : GeneratedCallee program runtime)
    {primitives : Runtime.Primitives}
    {ready : BlockAllocation → Runtime.State → Memory.State → Prop}
    {fact : Runtime.State → Prop}
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value}
    (recursive :
      callee.BodyRecursiveWith projectionIds primitives ready fact
        (ResultRelation program runtime primitives projectionIds .stop) result bodyState)
    (bound :
      bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (entryFact : fact entryState)
    (execution :
      Exec (Runtime.model primitives) JoinEnv.empty entryState callee.code
        (.returned result bodyState)) :
    ∀ (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State)
      (argumentValues : List Value) (caller : Clight.Function)
      (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
      (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
      (continuation : ClightSemantics.Continuation (clightModel program runtime))
      (temporary : Clight.Ident),
      AllocationStateRelation projectionIds reserved allocation state memory →
      (∀ entryAllocation entryMemory, allocation.Extends entryAllocation →
        memory.PreservesExistingBlocks entryMemory → ready entryAllocation entryState entryMemory) →
      (∀ block, reserved block → memory.validBlock block) →
      allocation.ArgumentsRelation
        (nonvoidEntries callee.declaration.params.toList arguments) argumentValues →
      ArgumentsCasted program runtime memory (callee.lowered.function.parameters.map Prod.snd)
        argumentValues →
      ClightCallReturns program runtime projectionIds reserved reserved callee.lowered.function
          argumentValues caller callerLocals callerTemps continuation temporary memory allocation
          (GeneratedValueType · callee.declaration.type) (Source.Model.leave state bodyState)
          result := by
  intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary relation entryReady reservedValid related casted
  obtain ⟨resultValue, finalMemory, finalAllocation, _, steps, extension, frame, finalRelation, -,
      valueRelated, resultTyped⟩ :=
    callee.returning_of_bodyRecursiveWith (final := fun _ _ => True) recursive
      (fun _ _ target resultRelated => by
        cases target with
        | returning resultValue returnContinuation finalMemory =>
            obtain ⟨rfl, finalAllocation, extension, finalRelation, valueRelated⟩ := resultRelated
            exact
              ⟨resultValue, finalMemory, finalAllocation, rfl, extension, finalRelation, trivial,
                valueRelated⟩
        | _ => cases resultRelated)
      bound typed entryFact execution reserved allocation memory argumentValues relation
      entryReady reservedValid related casted
  exact
    ⟨resultValue, finalMemory, finalAllocation, _,
      steps.callReturn (some temporary) caller callerLocals callerTemps continuation, extension,
      frame, finalRelation, valueRelated, resultTyped⟩

/--
**The internal call of a generated function at one caller world, whose body simulation keeps a
part `kept` of the caller's blocks.**

Let `callee` be a generated function, and let `reserved`, `allocation` and `memory` be the reserved
blocks, world and memory of one caller, with `AllocationStateRelation` between the source state
`state` and `memory` in `allocation`, every `reserved` block valid in `memory`, and argument values
related to `arguments` in `allocation` and fixed by the cast to the parameter types of
`callee.lowered.function`. Suppose the body `callee.code` has a located recursive simulation
called with `stop` on the source states that satisfy `invariant` (`LocatedRecursiveWith`) at the
roots of this caller only: for every entry locals allocated by the function entry and every root
world extending `allocation`, at the root frame `⟨reserved, memory, callee.declaration.type⟩`, of
the source run to `.returned result bodyState`, with the result relation at the root frame
`⟨kept, memory, callee.declaration.type⟩` of a set `kept` of blocks. When `bindParams` binds the
parameters of `callee.declaration` to `arguments` in the frame `Source.Model.enter state`, giving
a source state typed by the body's context that satisfies `invariant`, and the body runs from it
to `result` in `bodyState`, then the call of `callee.lowered.function` steps from the calling
state to the caller's frame with the result in the temporary, in a memory that keeps the `kept`
blocks of `memory`, in a world extending `allocation` in which `AllocationStateRelation` relates
`Source.Model.leave state bodyState` to the final memory at `reserved`, with the returned value
related to `result`, and `result` has the generated type `callee.declaration.type`.

At `kept := reserved` it is `GeneratedCallee.callRun_at`. The body of a once read of a cold cell
keeps the caller's blocks outside the slot and the cell of the read, which it writes
(`LocatedRecursiveWith.onceColdReadLet`, `Closing.Input.CalleeEntryReady.onceColdReadsCallRefines`).
-/
theorem GeneratedCallee.callRun_kept
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (callee : GeneratedCallee program runtime)
    {primitives : CertiLean.Runtime.Primitives}
    {invariant : CertiLean.Runtime.State → Prop}
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    {reserved kept : Block → Prop} {allocation : BlockAllocation} {memory : Memory.State}
    {argumentValues : List Value} (caller : Clight.Function)
    (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
    (continuation : ClightSemantics.Continuation (clightModel program runtime))
    (temporary : Clight.Ident)
    (recursive :
      ∀ (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)),
        ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
            callee.lowered.function entryLocals →
        ∀ (rootAllocation : BlockAllocation), allocation.Extends rootAllocation →
          LocatedRecursiveWith (some ⟨reserved, memory, callee.declaration.type⟩)
            (some invariant) program runtime primitives projectionIds callee.directContext
            callee.lowered .stop .stop entryLocals rootAllocation JoinEnv.empty
            (.returned result bodyState)
            (RootFrame.resultRelation (some ⟨kept, memory, callee.declaration.type⟩)
              (ResultRelation program runtime primitives projectionIds
                (ClightSemantics.Continuation.stop).callContinuation entryLocals rootAllocation))
            callee.code)
    (bound :
      bindParams (CertiLean.Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (entryInvariant : invariant entryState)
    (execution :
      Exec (CertiLean.Runtime.model primitives) JoinEnv.empty entryState callee.code
        (.returned result bodyState))
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (reservedValid : ∀ block, reserved block → memory.validBlock block)
    (related : allocation.ArgumentsRelation
        (nonvoidEntries callee.declaration.params.toList arguments) argumentValues)
    (casted :
      ArgumentsCasted program runtime memory (callee.lowered.function.parameters.map Prod.snd)
        argumentValues) :
    ClightCallReturns program runtime projectionIds kept reserved callee.lowered.function
        argumentValues caller callerLocals callerTemps continuation temporary memory allocation
        (GeneratedValueType · callee.declaration.type) (Source.Model.leave state bodyState)
        result := by
  obtain ⟨entryLocals, entryTemps, entryMemory, entryAllocation, entry, preservation, fresh,
      entryExtension, ⟨root⟩⟩ :=
    callee.locatedRoot bound relation related casted
  obtain ⟨certificate⟩ :=
    root.body_of_located callee.joinPoints fun located =>
      (recursive entryLocals
        ⟨allocator program runtime, _, _, entryTemps, entryMemory, entry⟩
        entryAllocation entryExtension).elim
        ⟨reservedValid,
          relation.avoidsReserved_of_extends reservedValid entryExtension,
          by
            rw [relation.targetNext_eq]
            exact BlockEmbedding.Extends.targetBound entryExtension,
          fun lookup isReserved =>
            Nat.lt_irrefl _
              (Nat.lt_of_lt_of_le (reservedValid _ isReserved) (fresh ⟨_, _, lookup⟩))⟩
        located typed entryInvariant (BlockAllocation.Extends.refl _)
        (preservation.preservesReservedBlocks reservedValid)
        execution
  obtain ⟨traces, steps⟩ := certificate.internalExecution callee.outerEmpty entry
  have resultRelated := certificate.resultRelated
  generalize certificate.recursive.simulation.targetState = target at steps resultRelated
  cases target with
  | returning resultValue returnContinuation finalMemory =>
      obtain ⟨⟨continuation_eq, finalAllocation, extension, final, valueRelated⟩, frame, typed⟩ :=
        resultRelated
      simp only [ClightSemantics.Continuation.callContinuation] at continuation_eq
      subst continuation_eq
      have callerExtension : allocation.Extends finalAllocation := entryExtension.trans extension
      exact
        ⟨resultValue, finalMemory, finalAllocation, _,
          steps.callReturn (some temporary) caller callerLocals callerTemps continuation,
          callerExtension, frame _ _ _ rfl,
          AllocationStateRelation.leave
            { final with
              avoidsReserved := relation.avoidsReserved_of_extends reservedValid callerExtension }
            state,
          valueRelated, typed _ _ rfl⟩
  | _ =>
      obtain ⟨impossible, -⟩ := resultRelated
      cases impossible

/--
**The internal call of a generated function at one caller world.** `GeneratedCallee.callRun_kept`
at `kept := reserved`: when the body `callee.code` has a framed located recursive simulation called
with `stop` on the source states that satisfy `invariant` (`FramedLocatedRecursiveOn`) at the roots
of this caller only, the call of `callee.lowered.function` steps back to the caller's frame in a
memory that keeps the `reserved` blocks of `memory`: the conclusion of `ClightCallRun` at this
caller.

It generalizes `ClightCallRun.of_framedLocatedRecursiveOn`, whose simulation holds at every root,
to a simulation at the roots of one caller; that theorem is its corollary.
-/
theorem GeneratedCallee.callRun_at
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (callee : GeneratedCallee program runtime)
    {primitives : CertiLean.Runtime.Primitives}
    {invariant : CertiLean.Runtime.State → Prop}
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    {reserved : Block → Prop} {allocation : BlockAllocation} {memory : Memory.State}
    {argumentValues : List Value} (caller : Clight.Function)
    (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
    (continuation : ClightSemantics.Continuation (clightModel program runtime))
    (temporary : Clight.Ident)
    (recursive :
      ∀ (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)),
        ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
            callee.lowered.function entryLocals →
        ∀ (rootAllocation : BlockAllocation), allocation.Extends rootAllocation →
          FramedLocatedRecursiveOn invariant program runtime primitives projectionIds
            callee.directContext callee.lowered .stop .stop entryLocals rootAllocation reserved
            memory callee.declaration.type JoinEnv.empty (.returned result bodyState)
            callee.code)
    (bound :
      bindParams (CertiLean.Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (entryInvariant : invariant entryState)
    (execution :
      Exec (CertiLean.Runtime.model primitives) JoinEnv.empty entryState callee.code
        (.returned result bodyState))
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (reservedValid : ∀ block, reserved block → memory.validBlock block)
    (related : allocation.ArgumentsRelation
        (nonvoidEntries callee.declaration.params.toList arguments) argumentValues)
    (casted :
      ArgumentsCasted program runtime memory (callee.lowered.function.parameters.map Prod.snd)
        argumentValues) :
    ClightCallReturns program runtime projectionIds reserved reserved callee.lowered.function
        argumentValues caller callerLocals callerTemps continuation temporary memory allocation
        (GeneratedValueType · callee.declaration.type) (Source.Model.leave state bodyState)
        result :=
  callee.callRun_kept (kept := reserved) caller callerLocals callerTemps continuation temporary
    recursive bound typed entryInvariant execution relation reservedValid related casted

/--
**The internal call of a generated function whose body simulation keeps the caller's blocks,
on the source states of an invariant.**

Let `callee` be a generated function whose body `callee.code` has a framed located recursive
simulation called with `stop` on the source states that satisfy `invariant`
(`FramedLocatedRecursiveOn`), for every entry locals allocated by the function entry of
`callee.lowered.function` (`FunctionEntry1LocalAllocation`), root world, `reserved` blocks and
root memory, of the source run to `.returned result bodyState`, with returned values of the
declaration's result type. When `bindParams` binds the parameters of `callee.declaration` to
`arguments` in the frame `Source.Model.enter state`, giving a source state typed by the body's
context that satisfies `invariant`, and the body runs from it to `result` in `bodyState`, the
Clight function `callee.lowered.function` has a `ClightCallRun` from `state` to
`Source.Model.leave state bodyState` with `result`, which has the generated type
`callee.declaration.type`. It is `GeneratedCallee.callRun_at` at every caller world.
-/
theorem ClightCallRun.of_framedLocatedRecursiveOn
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (callee : GeneratedCallee program runtime)
    {primitives : Runtime.Primitives}
    {invariant : Runtime.State → Prop}
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value}
    (recursive :
      ∀ (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)),
        ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
            callee.lowered.function entryLocals →
        ∀ (rootAllocation : BlockAllocation) (reserved : Block → Prop) (rootMemory : Memory.State),
          FramedLocatedRecursiveOn invariant program runtime primitives projectionIds
            callee.directContext callee.lowered .stop .stop entryLocals rootAllocation reserved
            rootMemory callee.declaration.type JoinEnv.empty (.returned result bodyState)
            callee.code)
    (bound :
      bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (entryInvariant : invariant entryState)
    (execution :
      Exec (Runtime.model primitives) JoinEnv.empty entryState callee.code
        (.returned result bodyState)) :
    ClightCallRun program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type)
      (nonvoidEntries callee.declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result :=
  fun reserved _ memory _ caller callerLocals callerTemps continuation temporary relation =>
    callee.callRun_at caller callerLocals callerTemps continuation temporary
      (fun entryLocals allocated rootAllocation _ =>
        recursive entryLocals allocated rootAllocation reserved memory)
      bound typed entryInvariant execution relation

/--
**The internal call of a generated function whose body simulation keeps the caller's blocks.**

Let `callee` be a generated function whose body `callee.code` has a framed located recursive
simulation called with `stop` (`FramedLocatedRecursive`), for every entry locals, root world,
`reserved` blocks and root memory, of the source run to `.returned result bodyState`, with returned
values of the declaration's result type. When `bindParams` binds the parameters of
`callee.declaration` to `arguments` in the frame `Source.Model.enter state`, giving a source state
typed by the body's context, and the body runs from it to `result` in `bodyState`, the Clight
function `callee.lowered.function` has a `ClightCallRun` from `state` to
`Source.Model.leave state bodyState` with `result`, which has the generated type
`callee.declaration.type`. The body may call functions and allocate: the frame of the call comes
from the simulation.
-/
theorem ClightCallRun.of_framedLocatedRecursive
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (callee : GeneratedCallee program runtime)
    {primitives : Runtime.Primitives}
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value}
    (recursive :
      ∀ (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
        (rootAllocation : BlockAllocation) (reserved : Block → Prop) (rootMemory : Memory.State),
        FramedLocatedRecursive program runtime primitives projectionIds callee.directContext
          callee.lowered .stop .stop entryLocals rootAllocation reserved rootMemory
          callee.declaration.type JoinEnv.empty (.returned result bodyState) callee.code)
    (bound :
      bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (execution :
      Exec (Runtime.model primitives) JoinEnv.empty entryState callee.code
        (.returned result bodyState)) :
    ClightCallRun program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type)
      (nonvoidEntries callee.declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result :=
  ClightCallRun.of_framedLocatedRecursiveOn (invariant := fun _ => True) callee
    (fun entryLocals _ rootAllocation reserved rootMemory =>
      (recursive entryLocals rootAllocation reserved rootMemory).on _)
    bound typed trivial execution

/--
The body simulation of the declaration `d` of the module `P` over the primitives `primitives`,
from the arguments that its C definition takes: for every call relation `R` contained in
`Source.closedCall P primitives.call enter leave` whose typed calls refine
(`CallsRefine P functions R`), if `d` has the body `body` and `functions` maps `d` to `function`,
every terminating run of `body` under `R` from the caller state `state` with the parameters bound
to arguments of their types (`ParametersTyped`) in the frame `enter state` is a `ClightCallRun` of
`function` from the arguments of the non-void parameters (`nonvoidEntries`) and `state` to
`leave state bodyState` with the returned result, of the generated type of `d`'s result type.
-/
def BodyRefines (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (P : List (Decl .impure))
    (primitives : Runtime.Primitives) (functions : Name → Option Clight.Function)
    (d : Decl .impure) : Prop :=
  ∀ R : Source.CallRel (Runtime.model primitives),
    (∀ name arguments state finalState result, R name arguments state finalState result →
      Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
        Source.Model.leave name arguments state finalState result) →
    CallsRefine program runtime projectionIds P functions R →
    ∀ body, d.value = .code body → ∀ function, functions d.name = some function →
      ∀ arguments state entryState result bodyState,
        ParametersTyped d.params.toList arguments →
        bindParams (Runtime.model primitives) d.params.toList arguments
            (Source.Model.enter state) = some entryState →
        Exec (Source.withCall (Runtime.model primitives) R) .empty entryState body
            (.returned result bodyState) →
        ClightCallRun program runtime projectionIds function (GeneratedValueType · d.type)
          (nonvoidEntries d.params.toList arguments) state (Source.Model.leave state bodyState)
          result

/--
The bodies of the module `P` refine (`BodiesRefine`) when the body of every declaration refines
from the arguments of its C definition (`BodyRefines`) and every function that `functions` maps a
declaration to has one C parameter per non-void parameter of it (`length`):
`ClightCallRun.allArguments`.
-/
theorem bodiesRefine_of_bodyRefines
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
    (refines : ∀ d ∈ P, BodyRefines program runtime projectionIds P primitives functions d)
    (length : ∀ d ∈ P, ∀ function, functions d.name = some function →
      (d.params.toList.filter fun parameter => !parameter.type.isVoid).length =
        function.parameters.length) :
    BodiesRefine program runtime projectionIds P primitives functions := by
  intro R closed refined d member body value function mapped arguments state entryState result
    bodyState typed bound execution
  exact ClightCallRun.allArguments (bindParams_length_eq_of_some bound)
    (length d member function mapped)
    (refines d member R closed refined body value function mapped arguments state entryState
      result bodyState typed bound execution)

/--
A declaration `declaration` of the module `P`, compiled to a generated function of `functions`:
its `GeneratedCallee` `callee`, whose declaration is `declaration` and whose lowered function is
the one `functions` maps `declaration.name` to, and the framed located recursive simulation of its
body called with `stop` (`FramedLocatedRecursive`) at the declaration's result type for every
terminating source run, over the
primitives whose calls are any relation `R` contained in the closed calls of `P` whose calls
refine (`CallsRefine P functions R`). The calls of the body to declarations of `P` are answered by
`R`, so the simulation of a calling body takes the `ClightCallRun` of each callee from
`CallsRefine` (`LocatedRecursiveWith.callLet`), and the knot (`bodiesRefine_of_moduleCallees`,
`moduleCallRun_of_closedCall`) supplies it.
-/
structure ModuleCallee (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (P : List (Decl .impure))
    (primitives : Runtime.Primitives) (functions : Name → Option Clight.Function)
    (declaration : Decl .impure) : Type where
  callee : GeneratedCallee program runtime
  declaration_eq : callee.declaration = declaration
  functionLookup : functions declaration.name = some callee.lowered.function
  recursive :
    ∀ R : Source.CallRel (Runtime.model primitives),
      (∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name arguments state finalState result) →
      CallsRefine program runtime projectionIds P functions R →
      ∀ (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
        (rootAllocation : BlockAllocation) (reserved : Block → Prop) (rootMemory : Memory.State)
        (result : Runtime.Value) (bodyState : Runtime.State),
        FramedLocatedRecursive program runtime { primitives with call := R } projectionIds
          callee.directContext callee.lowered .stop .stop entryLocals rootAllocation reserved rootMemory
          declaration.type JoinEnv.empty (.returned result bodyState) callee.code

/--
The body of a `ModuleCallee` refines from the arguments of its C definition (`BodyRefines`):
`ClightCallRun.of_framedLocatedRecursive` at the primitives of each call relation. The arguments
have the LCNF parameter types (`ParametersTyped`), so binding them keeps the entry state typed
(`SourceStateTyped.of_bindParams`).
-/
theorem ModuleCallee.bodyRefines
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
    {declaration : Decl .impure}
    (moduleCallee : ModuleCallee program runtime projectionIds P primitives functions declaration) :
    BodyRefines program runtime projectionIds P primitives functions declaration := by
  intro R closed refined body value function mapped arguments state entryState result bodyState
    typed bound execution
  obtain ⟨callee, rfl, functionLookup, recursive⟩ := moduleCallee
  cases Option.some.inj (functionLookup.symm.trans mapped)
  cases value.symm.trans callee.value
  have entryTyped : SourceStateTyped callee.directContext entryState :=
    SourceStateTyped.of_bindParams callee.parameterTypes typed
      (SourceStateTyped.enter callee.directContext state) bound
  exact ClightCallRun.of_framedLocatedRecursive callee
    (primitives := { primitives with call := R })
    (fun entryLocals rootAllocation reserved rootMemory =>
      recursive R closed refined entryLocals rootAllocation reserved rootMemory result bodyState)
    ((Source.bindParams_withCall (rt := Runtime.model primitives) R _ _ _).trans bound)
    entryTyped execution

/-- The function that `functions` maps a `ModuleCallee` to has one C parameter per non-void
parameter of its declaration (`JoinedCallee.parameters_length`). -/
theorem ModuleCallee.parameters_length
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
    {declaration : Decl .impure}
    (moduleCallee : ModuleCallee program runtime projectionIds P primitives functions declaration)
    {function : Clight.Function} (mapped : functions declaration.name = some function) :
    (declaration.params.toList.filter fun parameter => !parameter.type.isVoid).length =
      function.parameters.length := by
  obtain ⟨callee, rfl, functionLookup, _⟩ := moduleCallee
  cases Option.some.inj (functionLookup.symm.trans mapped)
  exact callee.parameters_length

/--
**The module theorem.** If every declaration of the module `P` is a `ModuleCallee` of
`functions`, the bodies of `P` refine (`BodiesRefine`): every terminating run of a body under a
call relation `R` contained in the closed calls of `P` whose calls refine, entered with arguments
of the parameter types, is a `ClightCallRun` of the declaration's lowered function whose result has
the declaration's result type (`bodiesRefine_of_bodyRefines` at `ModuleCallee.bodyRefines`). With
`callsRefine_closeCalls` this gives `CallsRefine` for the closed calls of `P`.
-/
theorem bodiesRefine_of_moduleCallees
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
    (callees : ∀ d ∈ P, ModuleCallee program runtime projectionIds P primitives functions d) :
    BodiesRefine program runtime projectionIds P primitives functions :=
  bodiesRefine_of_bodyRefines (fun d member => (callees d member).bodyRefines)
    fun d member _ mapped => (callees d member).parameters_length mapped

end CertiLean.CompCert.V318.Concrete.Runtime

/- Realized here, once, for the modules that use them (each would otherwise realize its own copy): the equation
lemmas of the definitions below (`eq_<n>`, with the `else_eq` lemmas of their `_sparseCasesOn_<n>` definitions) and
the `eq_def` lemmas below. -/
attribute [local simp] CertiLean.EmitC.Simulation.ParameterVariableData.clightParameters
  CertiLean.EmitC.Simulation.ParameterVariableData.clightParameters.eq_def
