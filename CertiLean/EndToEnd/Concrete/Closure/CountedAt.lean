/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Callee
public import CertiLean.Simulation.Concrete.Closure.BodyReadyTo

/-!
# The counted calls of a module, to the closure blocks after the return

The counted calls of a module (`ReadySignaturesAt.countedCallsRefine`,
`Simulation/Concrete/Heap/Counted/Steps.lean`) run from the callers with the counts of their source
heap. This module gives the same knot at the closure heap relation at a code map `code`: a caller
whose memory relates every closure object of its source heap to its block by `code`
(`EmbeddedClosureHeapRelation`) gets such a memory back.

* `CountedCallsAt good program runtime projectionIds primitives signatures`: every call by
  `primitives.call` of a name with a signature, on arguments of the parameter types, keeps the
  caller's reads and is a call run of the signature's callee from headroom 0 to headroom 0 from
  the callers at `good` back to such callers (`CountedClightCallRunAbove`);
* `ReadySignaturesAt.callsRefineWith_of_signatures`: for ready signatures, a call relation of
  closed calls whose calls of the names of signatures and whose primitive calls are runs at a run
  predicate `run` is `CallsRefineWith run`;
* `ReadySignaturesAt.callsRefineAt_of_callsAt`, `ReadySignaturesAt.entriesAt_of_callsAt`: its
  instances for a call relation that is `CountedCallsAt good` and whose primitive calls are runs
  at `WithCounts 0 good`: `CallsRefineAt (WithCounts 0 good)`, also from the arguments that the C
  functions take;
* `ReadySignaturesAt.countedCallsAt`: the knot `Source.closedCall_induction`. The closed calls of
  the module are `CountedCallsAt` the closure heap relation, when the primitive calls keep it
  (`primitiveRuns`) and `code` maps every function to the block of its emitted C function
  (`codePointers`): the body of a signature is `BodyReadyWith.closureReturnAt` under inner
  calls that are such runs;
* `ReadySignaturesAt.countedCallsRefineAt`: the typed closed calls of the module are
  `CallsRefineAt (WithCounts 0 …)` at the closure heap relation, also from the arguments that the
  C functions take;
* `ClosureSignaturesAt.callsRefineAt`: with the callees whose bodies apply closures, the closed
  calls of the functions that `closures` maps are call runs to the closure blocks too
  (`ClosureSignaturesAt.closureCallsRefineAt`).

All results hold for every program, runtime, module, function map and code map and are
operational refinement statements (compiler IR → C refinement).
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
open CertiLean.EmitC.Correspondence
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/-- A `CountedClightCallRunAbove` from every caller world at the premise `good`, from `headroom`
to `headroom`, is a `ClightCallRunAt` at the counts at `headroom` and `good`
(`WithCounts headroom good`). -/
theorem CountedClightCallRunAbove.clightCallRunAt
    {good : BlockAllocation → Runtime.State → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {function : Clight.Function}
    {resultTyped : Runtime.Value → Prop} {headroom : Nat} {arguments : List Runtime.Value}
    {state finalState : Runtime.State} {result : Runtime.Value}
    (run :
      CountedClightCallRunAbove (fun _ _ _ => True) good program runtime projectionIds function
        resultTyped headroom headroom arguments state finalState result) :
    ClightCallRunAt (WithCounts headroom good) program runtime projectionIds function resultTyped
      arguments state finalState result := by
  intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary relation held valid related casted
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, final,
      finalCounts, finalGood, valueRelated, typed⟩ :=
    run reserved allocation memory argumentValues caller callerLocals callerTemps continuation
      temporary trivial relation held.1 held.2 valid related casted
  exact ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, final,
    ⟨finalCounts, finalGood⟩, valueRelated, typed⟩

/--
`CountedCallsAt good program runtime projectionIds primitives signatures`: every call by
`primitives.call` of a name that `signatures` maps to `signature`, from `state` to `finalState`
with `result`, on arguments `values` of the parameter types of the callee (`ParametersTyped`),
keeps the caller's reads and is a `CountedClightCallRunAbove` of
`signature.callee.lowered.function` from every caller world, from headroom 0 to headroom 0 from
the callers at `good` back to such callers, from the entries of `values` at the parameters that
are not void (`nonvoidEntries`), whose result has the generated type of the callee's result type.
A definition of the interface, no compilation claim.
-/
def CountedCallsAt (good : BlockAllocation → Runtime.State → Memory.State → Prop)
    (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (primitives : Runtime.Primitives)
    (signatures : Name → Option (CallSignature program runtime)) : Prop :=
  ∀ {name : Name} {signature : CallSignature program runtime}
    {values : List Runtime.Value} {state finalState : Runtime.State} {result : Runtime.Value},
    signatures name = some signature →
    ParametersTyped signature.callee.declaration.params.toList values →
    primitives.call name values state finalState result →
    (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
      CountedClightCallRunAbove (fun _ _ _ => True) good program runtime projectionIds
        signature.callee.lowered.function (GeneratedValueType · signature.callee.declaration.type)
        0 0 (nonvoidEntries signature.callee.declaration.params.toList values) state finalState
        result

section

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified :
    Program.Certificate moduleName declarationNames output resolved
      runtimeBoundary LP64ClightContext.context runtimeHeader main}
  {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
  {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
  {counted applies : Bool} {signatures : Name → Option (CallSignature program runtime)}

namespace ReadySignaturesAt

/--
**The calls of ready signatures refine at a run predicate (compiler IR → C refinement).**

For ready signatures (`ReadySignaturesAt`), a run predicate `run` and a call relation `R` of
closed calls of `P` over `primitives.call`, when every typed call of `R` of the name of a signature
keeps the caller's reads and is a `run` of the signature's lowered function (`signed`), and the
typed primitive calls are `CallsRefineWith run` (`primitiveRuns`), the typed calls of `R` are
`CallsRefineWith run`: `functions` maps the name of a signature to its lowered function
(`functionLookup`), and another call that `functions` maps is a primitive call
(`Source.closedCall_cases`, `unmapped`).
-/
theorem callsRefineWith_of_signatures
    (readies :
      ReadySignaturesAt certified program runtime projectionIds P primitives functions counted
        signatures applies)
    {run :
      Name → Clight.Function → (Runtime.Value → Prop) → List Runtime.Value → Runtime.State →
        Runtime.State → Runtime.Value → Prop}
    {R : Source.CallRel (Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name arguments state finalState result)
    (primitiveRuns : CallsRefineWith run P functions primitives.call)
    (signed :
      ∀ {name signature arguments state finalState result}, signatures name = some signature →
        typedCalls P R name arguments state finalState result →
          (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
            run name signature.callee.lowered.function (ModuleResultTyped P name) arguments state
              finalState result) :
    CallsRefineWith run P functions R := by
  intro name arguments state finalState result typedCall function lookup
  cases signature_eq : signatures name with
  | some signature =>
      rw [readies.functionLookup signature_eq] at lookup
      cases lookup
      exact signed signature_eq typedCall
  | none =>
      rcases Source.closedCall_cases (closed _ _ _ _ _ typedCall.2) with
        primitive | ⟨d, member, rfl, body, value, _⟩
      · exact primitiveRuns _ _ _ _ _ ⟨typedCall.1, primitive⟩ function lookup
      · rw [readies.unmapped d member body value signature_eq] at lookup
        cases lookup

/--
**Calls at a premise at the signatures give `CallsRefineAt` (compiler IR → C refinement).**

For ready signatures (`ReadySignaturesAt`), a premise `good` and a call relation `R` of closed
calls of `P` over `primitives.call` that is `CountedCallsAt good`, when the typed primitive calls
are runs at `WithCounts 0 good` (`primitiveRuns`), the typed calls of `R` are
`CallsRefineAt (WithCounts 0 good)` (`callsRefineWith_of_signatures`): a call of the name of a
signature is the run of its callee from all the arguments
(`CountedClightCallRunAboveTo.allArguments`, `CountedClightCallRunAbove.clightCallRunAt`).
-/
theorem callsRefineAt_of_callsAt
    (readies :
      ReadySignaturesAt certified program runtime projectionIds P primitives functions counted
        signatures applies)
    {good : BlockAllocation → Runtime.State → Memory.State → Prop}
    (primitiveRuns :
      CallsRefineAt (WithCounts 0 good) program runtime projectionIds P functions primitives.call)
    {R : Source.CallRel (Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name arguments state finalState result)
    (calls :
      CountedCallsAt good program runtime projectionIds { primitives with call := R } signatures) :
    CallsRefineAt (WithCounts 0 good) program runtime projectionIds P functions R :=
  readies.callsRefineWith_of_signatures
    (run := fun _ function resultTyped =>
      ClightCallRunAt (WithCounts 0 good) program runtime projectionIds function resultTyped)
    closed primitiveRuns fun signature_eq typedCall =>
      have member := readies.member signature_eq
      have name_eq := readies.name_eq signature_eq
      have typedArguments := typedCall.1 _ member name_eq
      have called := calls signature_eq typedArguments typedCall.2
      ⟨called.1,
        CountedClightCallRunAbove.clightCallRunAt
          ((called.2.allArguments typedArguments.length_eq
              (CallSignature.callee _).parameters_length).mono
            (fun typedResult _ => ⟨_, member, name_eq, typedResult⟩) (Nat.le_refl _)
            (Nat.le_refl _))⟩

/--
**Calls at a premise at the signatures give runs from their entries (compiler IR → C refinement).**

`callsRefineAt_of_callsAt` from the arguments that the C functions take
(`callsRefineWith_of_signatures`): a call of the name of a signature is the run of its callee from
the entries of the arguments at the parameters of its declaration that are not void, the
declaration of `P` with that name; another call that `functions` maps is a primitive call, a run
from all the arguments by `primitiveRuns`, which are the arguments that the C function takes since
the declarations of `P` with its name have no void parameter (`nonvoid`,
`EntriesRun.of_declaredNonvoid`).
-/
theorem entriesAt_of_callsAt
    (readies :
      ReadySignaturesAt certified program runtime projectionIds P primitives functions counted
        signatures applies)
    (nonvoid : DeclaredNonvoid P primitives.call)
    {good : BlockAllocation → Runtime.State → Memory.State → Prop}
    (primitiveRuns :
      CallsRefineAt (WithCounts 0 good) program runtime projectionIds P functions primitives.call)
    {R : Source.CallRel (Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name arguments state finalState result)
    (calls :
      CountedCallsAt good program runtime projectionIds { primitives with call := R } signatures) :
    CallsRefineWith
      (fun name =>
        EntriesRun (ClightCallRunAt (WithCounts 0 good) program runtime projectionIds) P name)
      P functions R :=
  readies.callsRefineWith_of_signatures closed
    (fun _ _ _ _ _ typedCall function lookup =>
      have primitive := primitiveRuns _ _ _ _ _ typedCall function lookup
      ⟨primitive.1, EntriesRun.of_declaredNonvoid (nonvoid _ _ _ _ _ typedCall.2) primitive.2⟩)
    fun signature_eq typedCall =>
      have member := readies.member signature_eq
      have name_eq := readies.name_eq signature_eq
      have called := calls signature_eq (typedCall.1 _ member name_eq) typedCall.2
      ⟨called.1,
        .inl ⟨_, member, name_eq,
          CountedClightCallRunAbove.clightCallRunAt
            (called.2.mono (fun typedResult _ => ⟨_, member, name_eq, typedResult⟩)
              (Nat.le_refl _) (Nat.le_refl _))⟩⟩

/--
**The knot of the counted calls at the closure heap relation (compiler IR → C refinement).**

For ready signatures (`ReadySignaturesAt`), when every primitive call at the name of a declaration
of `P` is at declarations without void parameters (`nonvoid`), the typed primitive calls are runs
at headroom 0 from the callers whose memory holds the closure blocks of the source heap at `code`
back to such callers (`primitiveRuns`), and `code` maps every function to the block of its
emitted C function in the context of every signature's callee (`codePointers`), the closed calls
of `P` over `primitives.call` (`Source.closedCall`) are `CountedCallsAt` the closure heap
relation at `code`. By `Source.closedCall_induction`: the inner calls of a body are closed calls
that satisfy the claim, so they are `CallsRefineAt` at the counts and the closure heap relation
(`callsRefineAt_of_callsAt`, `entriesAt_of_callsAt`), and the body of the signature's callee has
the simulation `BodyReadyWith.closureReturnAt` under them, its call run
`CountedClightCallRunAboveTo.of_closureCountedRecursiveAt`.
-/
theorem countedCallsAt
    (readies :
      ReadySignaturesAt certified program runtime projectionIds P primitives functions counted
        signatures applies)
    (nonvoid : DeclaredNonvoid P primitives.call)
    {code : Name → Value}
    (primitiveRuns :
      CallsRefineAt
        (WithCounts 0 fun allocation sourceState memory =>
          EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
        program runtime projectionIds P functions primitives.call)
    (codePointers :
      ∀ {name signature}, signatures name = some signature →
        ∀ {f : Name} {info : Direct.FunctionInfo}
          (source :
            PartialApplicationSourceFunction signature.callee.directContext
              LP64ClightContext.context f info)
          block, (clightModel program runtime).findSymbol source.identifier = some block →
            code f = .pointer block Offset.zero)
    (applications :
      applies = true →
        ApplicationsKeep runtime projectionIds primitives.applyClosure 0
          fun allocation sourceState memory =>
            EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory := by
      exact fun allowed => absurd allowed Bool.false_ne_true) :
    CountedCallsAt
      (fun allocation sourceState memory =>
        EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
      program runtime projectionIds
      { primitives with
        call :=
          Source.closedCall (rt := Runtime.model primitives) P primitives.call
            Source.Model.enter Source.Model.leave }
      signatures := by
  intro name signature values state finalState result signature_eq typed call
  refine Source.closedCall_induction (rt := Runtime.model primitives)
    (T := fun name values state finalState result =>
      ∀ signature : CallSignature program runtime,
        signatures name = some signature →
          ParametersTyped signature.callee.declaration.params.toList values →
            (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
              CountedClightCallRunAbove (fun _ _ _ => True)
                (fun allocation sourceState memory =>
                  EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
                program runtime projectionIds signature.callee.lowered.function
                (GeneratedValueType · signature.callee.declaration.type) 0 0
                (nonvoidEntries signature.callee.declaration.params.toList values) state
                finalState result)
    ?_ ?_ call signature signature_eq typed
  · intro name values state finalState result primitive signature signature_eq
    rw [readies.primitive _ _ _ _ _ primitive] at signature_eq
    cases signature_eq
  · intro R closed inner d member body value values state entryState result bodyState binding
      execution signature signature_eq typed
    obtain rfl := readies.declaration_eq _ signature signature_eq d member rfl
    have code_eq : DeclValue.code body = .code signature.callee.code :=
      value.symm.trans signature.callee.value
    injection code_eq with body_eq
    subst body_eq
    have calls :
        CountedCallsAt
          (fun allocation sourceState memory =>
            EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
          program runtime projectionIds { primitives with call := R } signatures :=
      fun signature_eq typed call => inner _ _ _ _ _ call _ signature_eq typed
    have bound :
        bindParams (Runtime.model { primitives with call := R })
            signature.callee.declaration.params.toList values (Source.Model.enter state) =
          some entryState :=
      (Source.bindParams_withCall (rt := Runtime.model primitives) R _ _ _).trans binding
    obtain ⟨guardCalls, keeps, checked⟩ :
        ∃ guardCalls, (counted = true → primitives.KeepsCountedAt guardCalls) ∧
          (counted = true →
            CertiLean.Runtime.setsGuarded guardCalls [] [] signature.callee.code = true) := by
      cases counted
      · exact ⟨true, fun allowed => absurd allowed Bool.false_ne_true,
          fun allowed => absurd allowed Bool.false_ne_true⟩
      · obtain ⟨guardCalls, keeps, checked⟩ := readies.guarded rfl
        exact ⟨guardCalls, fun _ => keeps, fun _ => checked signature_eq⟩
    exact
      ⟨fun _ => rfl,
        CountedClightCallRunAboveTo.of_closureCountedRecursiveAt signature.callee
          (fun _ _ _ => True) (primitives := { primitives with call := R })
          (fact := fun _ => True)
          (fun _ _ _ _ _ => by
            unfold ClosureCountedRecursive ClosureCountedRecursiveWith
            exact BodyReadyWith.closureReturnAt readies.checkedProgramInput
              (readies.baseContext_eq signature_eq) closed
              (readies.callsRefineAt_of_callsAt primitiveRuns closed calls)
              (fun _ _ => readies.entriesAt_of_callsAt nonvoid primitiveRuns closed calls)
              (codePointers signature_eq) (readies.ready signature_eq) (calls := guardCalls)
              (fun allowed => (keeps allowed).closedCall closed) checked
              signature.callee.returnTypesReady applications)
          bound
          (SourceStateTyped.of_bindParams signature.callee.parameterTypes typed
            (SourceStateTyped.enter signature.callee.directContext state) bound)
          trivial execution⟩

/--
**The closed calls of a module with ready signatures refine to the closure blocks (claim level
1).**

For ready signatures (`ReadySignaturesAt`), under the premises of `countedCallsAt`, the typed
closed calls of `P` over `primitives.call` (`Source.closedCall`) are runs at headroom 0 from the
callers whose memory holds the closure blocks of the source heap at `code` back to such callers
(`CallsRefineAt (WithCounts 0 …)`), also on the arguments at the parameters that are not void of
the declaration of `P` with their name, the arguments that the C functions take (`EntriesRun`):
the knot `countedCallsAt`, then `callsRefineAt_of_callsAt` and `entriesAt_of_callsAt`.
-/
theorem countedCallsRefineAt
    (readies :
      ReadySignaturesAt certified program runtime projectionIds P primitives functions counted
        signatures applies)
    (nonvoid : DeclaredNonvoid P primitives.call)
    {code : Name → Value}
    (primitiveRuns :
      CallsRefineAt
        (WithCounts 0 fun allocation sourceState memory =>
          EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
        program runtime projectionIds P functions primitives.call)
    (codePointers :
      ∀ {name signature}, signatures name = some signature →
        ∀ {f : Name} {info : Direct.FunctionInfo}
          (source :
            PartialApplicationSourceFunction signature.callee.directContext
              LP64ClightContext.context f info)
          block, (clightModel program runtime).findSymbol source.identifier = some block →
            code f = .pointer block Offset.zero)
    (applications :
      applies = true →
        ApplicationsKeep runtime projectionIds primitives.applyClosure 0
          fun allocation sourceState memory =>
            EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory := by
      exact fun allowed => absurd allowed Bool.false_ne_true) :
    CallsRefineAt
        (WithCounts 0 fun allocation sourceState memory =>
          EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
        program runtime projectionIds P functions
        (Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave) ∧
      CallsRefineWith
        (fun name =>
          EntriesRun
            (ClightCallRunAt
              (WithCounts 0 fun allocation sourceState memory =>
                EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
              program runtime projectionIds)
            P name)
        P functions
        (Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave) :=
  ⟨readies.callsRefineAt_of_callsAt primitiveRuns (fun _ _ _ _ _ call => call)
      (readies.countedCallsAt nonvoid primitiveRuns codePointers applications),
    readies.entriesAt_of_callsAt nonvoid primitiveRuns (fun _ _ _ _ _ call => call)
      (readies.countedCallsAt nonvoid primitiveRuns codePointers applications)⟩

end ReadySignaturesAt

/--
**The closed calls of a module whose callees apply closures, to the closure blocks (claim level
1).**

For the callees of `ClosureSignaturesAt`, when every primitive call at the name of a declaration
of `P` is at declarations without void parameters (`nonvoid`), the typed primitive calls are runs
at headroom 0 from the callers whose memory holds the closure blocks of the source heap at `code`
back to such callers (`primitiveRuns`), and `code` maps every function to the block of its
emitted C function in the context of every counted callee (`codePointers`) and of every callee
whose body applies closures (`calleePointers`), the typed closed calls of `P` over
`primitives.call` (`Source.closedCall`) are such runs of the functions that `functions` maps,
also from the arguments that the C functions take (`ReadySignaturesAt.countedCallsRefineAt`), and
of the functions that `closures` maps (`ClosureCallsRefineTo` at the closure heap relation,
`ClosureSignaturesAt.closureCallsRefineAt`).
-/
theorem ClosureSignaturesAt.callsRefineAt
    {closures : Name → Option Clight.Function} {code : Name → Value} {paps : List Name}
    {callees : Name → Option (GeneratedCallee program runtime)}
    (readies :
      ClosureSignaturesAt certified program runtime projectionIds P primitives functions counted
        closures code paps signatures callees)
    (nonvoid : DeclaredNonvoid P primitives.call)
    (primitiveRuns :
      CallsRefineAt
        (WithCounts 0 fun allocation sourceState memory =>
          EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
        program runtime projectionIds P functions primitives.call)
    (codePointers :
      ∀ {name signature}, signatures name = some signature →
        ∀ {f : Name} {info : Direct.FunctionInfo}
          (source :
            PartialApplicationSourceFunction signature.callee.directContext
              LP64ClightContext.context f info)
          block, (clightModel program runtime).findSymbol source.identifier = some block →
            code f = .pointer block Offset.zero)
    (calleePointers :
      ∀ {name callee}, callees name = some callee →
        ∀ {f : Name} {info : Direct.FunctionInfo}
          (source :
            PartialApplicationSourceFunction callee.directContext LP64ClightContext.context f info)
          block, (clightModel program runtime).findSymbol source.identifier = some block →
            code f = .pointer block Offset.zero) :
    CallsRefineAt
        (WithCounts 0 fun allocation sourceState memory =>
          EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
        program runtime projectionIds P functions
        (Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave) ∧
      CallsRefineWith
        (fun name =>
          EntriesRun
            (ClightCallRunAt
              (WithCounts 0 fun allocation sourceState memory =>
                EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
              program runtime projectionIds)
            P name)
        P functions
        (Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave) ∧
      ClosureCallsRefineTo program runtime projectionIds P closures code
        (fun allocation sourceState memory =>
          EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
        (Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave) :=
  have refined :=
    readies.signaturesReady.countedCallsRefineAt nonvoid primitiveRuns codePointers
  ⟨refined.1, refined.2, readies.closureCallsRefineAt refined.1 refined.2 calleePointers⟩

end

end CertiLean.CompCert.V318.Concrete.Runtime
