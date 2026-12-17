/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Closure.ObjTag
import CertiLean.Simulation.Concrete.Closure.BodyReadyTo

/-!
# The call of a body with object `cases` before closure applications, to the closure blocks

`ClosureCasesReadyOn.closureCountedRecursiveAt` simulates a body certified by `ClosureCasesReadyOn`
at every result relation and every last index `after`, from the simulation of its owned bodies at
that index. This module takes the result relation at the counts and the closure heap relation of a
code map `code`, and the owned bodies at that relation
(`ClosureOwnedBodyReady.closureCountedRecursiveAt`), and turns it into the call of the generated
function whose body is such a body:

* `ClosureCasesReadyOn.closureCountedCallRunWith`: the call for a body certified at every last
  index `after` whose owned bodies are simulated to the closure blocks.
* `ClosureCasesReadyOn.closureCountedCallRunAt`: from every caller whose memory has the counts of
  the caller state and relates its closure objects to their blocks by `code`, the call of the
  generated function returns with `CountsReady 0` and the closure blocks of the final state, for a
  body with object `cases` on parameters, closure applications in front of them, and spines, but
  no `cases` on a discriminant of any kind and no self tail call.
* `ClosureCasesReady.closureCountedCallRunAt`: the same from all the arguments, for a body with no
  closure application in front of its `cases` and no spine.

The results hold for every program, runtime, primitives and code map.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

namespace ClosureCasesReadyOn

/--
**The counted call of a generated function whose body has object `cases` before it applies
closures, at every last index whose owned bodies return to the closure blocks.**
`closureCountedCallRunAt` for a body certified by `ClosureCasesReadyOn` at a last index `after`,
from `leaf`: every owned body certified at `after` is simulated to the result relation at the
counts and the closure heap relation at `code`.
For every program, runtime, primitives, code map and last index.
-/
theorem closureCountedCallRunWith
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
    {code : Name → Value} {applies : Bool} {spines : List (FVarId × List Nat)}
    (above : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (checkedProgramInput : program.input = certified.program)
    {R : Source.CallRel (Runtime.model primitives)}
    (applications : CountedApplicationsRefine runtime projectionIds code primitives.applyClosure 0)
    (resultsObjects :
      ∀ {closureValue : Runtime.Value} {values : List Runtime.Value}
        {state finalState : Runtime.State} {result : Runtime.Value},
        primitives.applyClosure closureValue values state finalState result → result.IsObject)
    (callee : GeneratedCallee program runtime)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    (codePointers :
      ∀ {f : Name} {info : Direct.FunctionInfo}
        (source :
          PartialApplicationSourceFunction callee.directContext LP64ClightContext.context f info)
        block, (clightModel program runtime).findSymbol source.identifier = some block →
          code f = .pointer block Offset.zero)
    {paps : List Name} (keep tagged shared : Param .impure → Bool) {room : Nat}
    {closures : Bool}
    {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
    (ready :
      ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
        paps applies [] false spines (fun _ => none)
        ((callee.declaration.params.toList.filter keep).map Param.fvarId) [] room
        ((callee.declaration.params.toList.filter tagged).map Param.fvarId)
        ((callee.declaration.params.toList.filter shared).map Param.fvarId) callee.code
        after)
    (leaf :
      ∀ {owned borrowed : List FVarId} {room : Nat} {body : Code .impure}
        {functionContinuation executionContinuation :
          ClightSemantics.Continuation (clightModel program runtime)}
        {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
        {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
        {sourceJoins : JoinEnv} {result : Runtime.Value} {bodyState : Runtime.State}
        {returnType : Expr},
        ClosureOwnedBodyReady certified program runtime projectionIds P primitives functions callee
            paps owned borrowed room body after →
          ReturnTypeReadiness.CodeReady callee.directContext returnType body →
          ClosureCountedRecursive program runtime { primitives with call := R } projectionIds
            callee.directContext callee.lowered functionContinuation executionContinuation
            targetLocals rootAllocation reserved rootMemory sourceJoins (.returned result bodyState)
            (FramedResultRelation reserved rootMemory returnType
              (ResultRelationAt
                (WithCounts 0 fun allocation sourceState memory =>
                  EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
                program runtime { primitives with call := R } projectionIds
                executionContinuation.callContinuation targetLocals rootAllocation))
            code 0
            (fun source =>
              CertiLean.Runtime.OwnedLocalsReady owned borrowed source true ∧
                CountsFit room source)
            body)
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value}
    (entry :
      CertiLean.Runtime.ArgumentsReady
        (keptArguments keep callee.declaration.params.toList arguments) state closures)
    (fits : CountsFit room state)
    (tags :
      ∀ value ∈ keptArguments tagged callee.declaration.params.toList arguments,
        ObjectTagDiscriminant state value)
    (spined : ParametersSpines spines state callee.declaration.params.toList arguments)
    (apart :
      applies = true → ∀ value ∈ keptArguments tagged callee.declaration.params.toList arguments,
        ∀ address, value = .heap address →
          ¬ CertiLean.Runtime.Reaches state
            (keptArguments keep callee.declaration.params.toList arguments) address)
    (sharedArguments :
      CertiLean.Runtime.SharedValues
        (keptArguments shared callee.declaration.params.toList arguments) state)
    (sharedClosures : closures = true → ∀ param, shared param = false)
    (nodup : (callee.declaration.params.toList.map fun param => param.fvarId.name).Nodup)
    (typed : ParametersTyped callee.declaration.params.toList arguments)
    (bound :
      bindParams (Runtime.model { primitives with call := R }) callee.declaration.params.toList
        arguments (Source.Model.enter state) = some entryState)
    (execution :
      Exec (Runtime.model { primitives with call := R }) .empty entryState callee.code
        (.returned result bodyState)) :
    CountedClightCallRunAbove above
      (fun allocation sourceState memory =>
        EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
      program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type) 0 0
      (nonvoidEntries callee.declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result := by
  obtain ⟨reads, heap_eq, -, -⟩ := keptArguments_of_bindParams tagged nodup bound
  obtain ⟨sharedReads, -, -, -⟩ := keptArguments_of_bindParams shared nodup bound
  exact CountedClightCallRunAboveTo.of_closureCountedRecursiveAt callee above
    (primitives := { primitives with call := R })
    (fun entryLocals allocated rootAllocation _ _ =>
      ClosureCasesReadyOn.closureCountedRecursiveAt checkedProgramInput resultsObjects
        baseContext_eq (fun _ => codePointers) ready callee.returnTypesReady
        (fun isTrue => by simp [List.filter_eq_nil_iff, sharedClosures isTrue]) allocated
        (extra := []) applications (fun _ member => nomatch member)
        (fun _ member => nomatch member) (fun _ member => nomatch member)
        (fun _ member => nomatch member) (fun _ member => nomatch member)
        (fun _ member => nomatch member) (fun _ member => nomatch member)
        (fun nonempty => absurd rfl nonempty)
        (relation := fun continuation =>
          ResultRelationAt
            (WithCounts 0 fun allocation sourceState memory =>
              EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
            program runtime { primitives with call := R } projectionIds continuation entryLocals
            rootAllocation)
        (fun _ => leaf)
        (fun fvarId _ _ ready =>
          LocatedEntryRelation.countedReturnRecursiveAt
            (EmbeddedClosureHeapRelation.tieKeeps projectionIds code) fvarId ready
            (Nat.le_refl 0))
        (fun allowed => absurd allowed Bool.false_ne_true))
    bound
    (SourceStateTyped.of_bindParams callee.parameterTypes typed
      (SourceStateTyped.enter callee.directContext state) bound)
    ⟨⟨CertiLean.Runtime.OwnedLocalsReady.of_bindParamsKept keep nodup bound
          (entry.of_heap_eq (state' := Source.Model.enter state) rfl rfl),
        fits.of_heap_eq (CertiLean.Runtime.State.heap_next_of_bindParams bound).1⟩,
      fun _ member value read =>
        ObjectTagDiscriminant.of_heap_eq (state := state) heap_eq
          (tags value (reads ▸ List.mem_filterMap.mpr ⟨_, member, read⟩)),
      by rw [sharedReads]; exact sharedArguments.of_heap_eq (state := state) heap_eq,
      fun allowed => TaggedApart.of_bindParams keep tagged nodup bound fun value member =>
        ⟨ObjectTagDiscriminant.of_heap_eq (state := state) rfl (tags value member),
          fun address eq reaches => apart allowed value member address eq
            (CertiLean.Runtime.Reaches.of_heap_eq (state' := Source.Model.enter state) rfl
              reaches)⟩,
      KindedBounded.nil,
      LiveSpines.of_enter nodup spined bound⟩
    execution

/--
**The counted call of a generated function whose body has object `cases` before it applies
closures, to the closure blocks (claim level (1)).**

Under the premises of `ClosureOwnedBodyReady.closureCountedRecursiveAt` (`refined` and `entries` at
the counts and the closure heap relation at `code`, `codePointers` at every function), when the
body `callee.code` is certified by `ClosureCasesReadyOn … paps applies [] false spines` at the
closure heap relation (its owned bodies return to callers whose memory holds the closure blocks of
the source heap at `code`), on the owned locals of the parameters that `keep` selects, no borrowed
local, the room `room` and the locals of the parameters that `tagged` and `shared` select, every
terminating run of it, in the model of `primitives` with the calls `R`, entered with arguments of
the parameter types bound in the frame `Source.Model.enter state` under distinct parameter names,
to `result` in `bodyState`, is a `CountedClightCallRunAbove` of `callee.lowered.function` from
headroom 0 to headroom 0 at the closure heap relation at `code`, from the caller worlds of every
`above`, from the entries of `arguments` at the parameters that are not void (`nonvoidEntries`),
from `state` to `Source.Model.leave state bodyState` with `result`, under the premises on the
arguments of `ClosureCasesReadyOn.closureCountedCallRunToOn` (`entry`, `fits`, `tags`, `spined`,
`apart`, `sharedArguments`, `sharedClosures`). It is
`CountedClightCallRunAboveTo.of_closureCountedRecursiveAt` of
`ClosureCasesReadyOn.closureCountedRecursiveAt` at the result relation at the counts and the
closure heap relation, whose owned bodies are `ClosureOwnedBodyReady.closureCountedRecursiveAt`
and whose returns are `LocatedEntryRelation.countedReturnRecursiveAt` at
`EmbeddedClosureHeapRelation.tieKeeps`; the entry fact is that of
`ClosureCasesReadyOn.closureCountedCallRunToOn` with no discriminant of any kind.
-/
theorem closureCountedCallRunAt
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
    {code : Name → Value} {applies : Bool} {spines : List (FVarId × List Nat)}
    (above : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (checkedProgramInput : program.input = certified.program)
    {R : Source.CallRel (Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name arguments state finalState result)
    (applications : CountedApplicationsRefine runtime projectionIds code primitives.applyClosure 0)
    (resultsObjects :
      ∀ {closureValue : Runtime.Value} {values : List Runtime.Value}
        {state finalState : Runtime.State} {result : Runtime.Value},
        primitives.applyClosure closureValue values state finalState result → result.IsObject)
    (callee : GeneratedCallee program runtime)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    (refined :
      CallsRefineAt
        (WithCounts 0 fun allocation sourceState memory =>
          EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
        program runtime projectionIds P functions R)
    (entries :
      (∃ d ∈ P, d.name = callee.declaration.name) → (∃ d ∈ P, d.name ≠ callee.declaration.name) →
        CallsRefineWith
          (fun name =>
            EntriesRun
              (ClightCallRunAt
                (WithCounts 0 fun allocation sourceState memory =>
                  EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
                program runtime projectionIds)
              P name)
          P functions R)
    (codePointers :
      ∀ {f : Name} {info : Direct.FunctionInfo}
        (source :
          PartialApplicationSourceFunction callee.directContext LP64ClightContext.context f info)
        block, (clightModel program runtime).findSymbol source.identifier = some block →
          code f = .pointer block Offset.zero)
    {paps : List Name} (keep tagged shared : Param .impure → Bool) {room : Nat}
    {closures : Bool}
    (ready :
      ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
        paps applies [] false spines (fun _ => none)
        ((callee.declaration.params.toList.filter keep).map Param.fvarId) [] room
        ((callee.declaration.params.toList.filter tagged).map Param.fvarId)
        ((callee.declaration.params.toList.filter shared).map Param.fvarId) callee.code
        (fun code allocation sourceState memory =>
          EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory))
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value}
    (entry :
      CertiLean.Runtime.ArgumentsReady
        (keptArguments keep callee.declaration.params.toList arguments) state closures)
    (fits : CountsFit room state)
    (tags :
      ∀ value ∈ keptArguments tagged callee.declaration.params.toList arguments,
        ObjectTagDiscriminant state value)
    (spined : ParametersSpines spines state callee.declaration.params.toList arguments)
    (apart :
      applies = true → ∀ value ∈ keptArguments tagged callee.declaration.params.toList arguments,
        ∀ address, value = .heap address →
          ¬ CertiLean.Runtime.Reaches state
            (keptArguments keep callee.declaration.params.toList arguments) address)
    (sharedArguments :
      CertiLean.Runtime.SharedValues
        (keptArguments shared callee.declaration.params.toList arguments) state)
    (sharedClosures : closures = true → ∀ param, shared param = false)
    (nodup : (callee.declaration.params.toList.map fun param => param.fvarId.name).Nodup)
    (typed : ParametersTyped callee.declaration.params.toList arguments)
    (bound :
      bindParams (Runtime.model { primitives with call := R }) callee.declaration.params.toList
        arguments (Source.Model.enter state) = some entryState)
    (execution :
      Exec (Runtime.model { primitives with call := R }) .empty entryState callee.code
        (.returned result bodyState)) :
    CountedClightCallRunAbove above
      (fun allocation sourceState memory =>
        EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
      program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type) 0 0
      (nonvoidEntries callee.declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result :=
  closureCountedCallRunWith above checkedProgramInput applications resultsObjects callee
    baseContext_eq codePointers keep tagged shared ready
    (fun ready returnsReady =>
      ready.closureCountedRecursiveAt checkedProgramInput closed applications resultsObjects
        baseContext_eq refined entries codePointers returnsReady)
    entry fits tags spined apart sharedArguments sharedClosures nodup typed bound execution

end ClosureCasesReadyOn

namespace ClosureCasesReady

/--
**The counted call of a generated function that releases owned parameters or begins with object
`cases` before it applies closures, to the closure blocks (claim level (1)).** It is
`ClosureCasesReadyOn.closureCountedCallRunAt` at `applies := false` and no spine, whose premises
`spined` and `apart` are vacuous: under the premises of
`ClosureOwnedBodyReady.closureCountedRecursiveAt`, when the body `callee.code` is certified by
`ClosureCasesReady … paps` at the closure heap relation on the owned locals of the parameters that
`keep` selects, no borrowed local, the room `room` and the locals of the parameters that `tagged`
and `shared` select, every terminating run of it is a `CountedClightCallRunAbove` of
`callee.lowered.function` from headroom 0 to headroom 0 at the closure heap relation at `code`, from
the caller worlds of every `above`, from all the arguments
(`CountedClightCallRunAboveTo.allArguments`).
-/
theorem closureCountedCallRunAt
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
    {code : Name → Value} {closures : Bool}
    (above : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (checkedProgramInput : program.input = certified.program)
    {R : Source.CallRel (Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name arguments state finalState result)
    (applications : CountedApplicationsRefine runtime projectionIds code primitives.applyClosure 0)
    (resultsObjects :
      ∀ {closureValue : Runtime.Value} {values : List Runtime.Value}
        {state finalState : Runtime.State} {result : Runtime.Value},
        primitives.applyClosure closureValue values state finalState result → result.IsObject)
    (callee : GeneratedCallee program runtime)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    (refined :
      CallsRefineAt
        (WithCounts 0 fun allocation sourceState memory =>
          EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
        program runtime projectionIds P functions R)
    (entries :
      (∃ d ∈ P, d.name = callee.declaration.name) → (∃ d ∈ P, d.name ≠ callee.declaration.name) →
        CallsRefineWith
          (fun name =>
            EntriesRun
              (ClightCallRunAt
                (WithCounts 0 fun allocation sourceState memory =>
                  EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
                program runtime projectionIds)
              P name)
          P functions R)
    (codePointers :
      ∀ {f : Name} {info : Direct.FunctionInfo}
        (source :
          PartialApplicationSourceFunction callee.directContext LP64ClightContext.context f info)
        block, (clightModel program runtime).findSymbol source.identifier = some block →
          code f = .pointer block Offset.zero)
    {paps : List Name} (keep tagged shared : Param .impure → Bool) {room : Nat}
    (ready :
      ClosureCasesReady certified program runtime projectionIds P primitives functions callee paps
        ((callee.declaration.params.toList.filter keep).map Param.fvarId) [] room
        ((callee.declaration.params.toList.filter tagged).map Param.fvarId)
        ((callee.declaration.params.toList.filter shared).map Param.fvarId) callee.code
        (fun code allocation sourceState memory =>
          EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory))
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value}
    (entry :
      CertiLean.Runtime.ArgumentsReady
        (keptArguments keep callee.declaration.params.toList arguments) state closures)
    (fits : CountsFit room state)
    (tags :
      ∀ value ∈ keptArguments tagged callee.declaration.params.toList arguments,
        ObjectTagDiscriminant state value)
    (sharedArguments :
      CertiLean.Runtime.SharedValues
        (keptArguments shared callee.declaration.params.toList arguments) state)
    (sharedClosures : closures = true → ∀ param, shared param = false)
    (nodup : (callee.declaration.params.toList.map fun param => param.fvarId.name).Nodup)
    (typed : ParametersTyped callee.declaration.params.toList arguments)
    (bound :
      bindParams (Runtime.model { primitives with call := R }) callee.declaration.params.toList
        arguments (Source.Model.enter state) = some entryState)
    (execution :
      Exec (Runtime.model { primitives with call := R }) .empty entryState callee.code
        (.returned result bodyState)) :
    CountedClightCallRunAbove above
      (fun allocation sourceState memory =>
        EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
      program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type) 0 0
      arguments state (Source.Model.leave state bodyState) result :=
  CountedClightCallRunAboveTo.allArguments (bindParams_length_eq_of_some bound)
    callee.parameters_length
    (ClosureCasesReadyOn.closureCountedCallRunAt above checkedProgramInput closed applications
      resultsObjects callee baseContext_eq refined entries codePointers keep tagged shared
      (spines := []) ready entry fits tags (fun _ _ _ _ member => nomatch member) nofun
      sharedArguments sharedClosures nodup typed bound execution)

end ClosureCasesReady

end CertiLean.CompCert.V318.Concrete.Runtime
