/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Heap.Counted.Cascade

/-!
# A run body that begins with a call from a fact the call does not keep

`LocalsRunReady` takes a call `let y := f xs; next` whose callee runs from every caller world on
`CountedArgumentsReady` arguments (`LocalsRunReady.call`). A callee that begins with object `cases`
runs only from states in which its arguments are constructor values, and a callee that reads
statics or once cells runs only from caller worlds in which they are placed and warm. No call keeps
the first fact (it speaks of the heap, which the call changes), so such a call is taken at the head
of a body, where the entry fact still holds:

* `LocalsRunReady.countedReturnRecursiveCallAbove`: a body `let y := f xs; next` whose call runs,
  from the source states of a fact `extra`, on arguments that are values of locals (so that a fact
  about every local, such as `ConstructorsTagged`, covers them), and from the caller worlds of a
  premise `warm` with a `WarmRoot` at the root, as a counted run of the generated function, and
  whose `next` is `LocalsRunReady`, has the counted simulation (`CountedReturnRecursive`) at the
  fact of `LocalsRunReady.countedReturnRecursiveWith` and `extra`.

Every program, function, fact `extra`, premise `warm`, table and code.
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
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/--
**The counted simulation of a body that begins with a call from a fact, for all programs.** For a
body `let y := f xs; next` with the facts of `LocalsRunReady.call` about the call, except that the
calls of `calls` run as counted runs of `function` only from the source states of `extra`, on
arguments that are values of locals, and from the caller worlds of `warm` (`callRun`), and `next`
is `LocalsRunReady`: under the premises of
`LocalsRunReady.countedReturnRecursiveWith` and a `WarmRoot` of `warm` at the root, the body has
the counted simulation from `headroom` to `finalHeadroom` at the fact of
`LocalsRunReady.countedReturnRecursiveWith` and `extra`. The call is
`LocatedEntryRelation.countedCallLetRecursive` from the caller worlds of `warm`
(`WarmRoot`, its transport and monotonicity), and `next` is
`LocalsRunReady.countedReturnRecursiveWith`.
-/
theorem LocalsRunReady.countedReturnRecursiveCallAbove
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    {directContext : Direct.Context} {returnType : Expr} {finalHeadroom : Nat}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident × Clight.Ident × Clight.Ident)}
    {lowered : ToClight.LoweredFunction} {strict : Bool}
    {headroom nextHeadroom : Nat} {owned : List FVarId} {declaration : LetDecl .impure}
    {next : Code .impure} {name : Name} {arguments : Array (Arg .impure)}
    {argumentIds : List FVarId} {identifier : Clight.Ident} {function : Clight.Function}
    {info : Direct.FunctionInfo} {functionSurfaceType resultSurfaceType : Surface.CType}
    {calls : Name → List Runtime.Value → Runtime.State → Runtime.State → Runtime.Value → Prop}
    {parameters : List (Param .impure)}
    {extra : Runtime.State → Prop}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    (valueShape : declaration.value = .fap name arguments)
    (argumentsShape : arguments.toList = argumentIds.map Arg.fvar)
    (member : (identifier, .function (.internal function)) ∈ program.input.definitions)
    (definitionNamesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (argumentTypes :
      CallArgumentTypes directContext arguments.toList (function.parameters.map Prod.snd))
    (resultEmission : Direct.ofImpureType declaration.type = .ok resultSurfaceType)
    (resultTranslation :
      ToClight.ofType LP64ClightContext.context resultSurfaceType = .ok function.returnType)
    (infoRequired : Direct.requireFunction directContext name = .ok info)
    (callMode : info.callMode = .ordinary)
    (referenceMode : info.referenceMode = .ordinary)
    (parametersPresent :
      ∀ parameter ∈ info.signature.params.toList, parameter.type.isVoid = false)
    (globalEmission : Direct.functionGlobal info = .ok (.global info.cName functionSurfaceType))
    (identifierResolution : LP64ClightContext.context.identifier info.cName = some identifier)
    (functionTypeTranslation :
      ToClight.ofType LP64ClightContext.context functionSurfaceType =
        .ok (ClightSemantics.functionType function))
    (parameterCount : info.signature.params.size = function.parameters.length)
    (parametersNonempty : function.parameters ≠ [])
    (covers :
      ∀ {values : List Runtime.Value} {state finalState : Runtime.State}
        {result : Runtime.Value},
        primitives.call name values state finalState result →
          values = [] ∨ calls name values state finalState result)
    (keeps : Runtime.RunCallsKeep calls name headroom nextHeadroom)
    (callRun :
      ∀ {values : List Runtime.Value} {state finalState : Runtime.State}
        {result : Runtime.Value},
        calls name values state finalState result →
          ParametersTyped parameters values →
          Runtime.CountedArgumentsReady values state → extra state →
          (∀ value ∈ values, ∃ fvarId, state.read fvarId = some value) →
          CountedClightCallRunAbove warm (fun _ _ _ => True) program runtime projectionIds
            function (fun value => GeneratedValueType value declaration.type) headroom
            nextHeadroom values state finalState result)
    (callPersistent :
      ∀ {values : List Runtime.Value} {state finalState : Runtime.State}
        {result value : Runtime.Value},
        calls name values state finalState result → state.HeapBelowNext →
          state.Persistent value → finalState.Persistent value)
    (fresh : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name)
    (notTail : Direct.isTailCall directContext (.let declaration next) = false)
    (nextReady :
      LocalsRunReady certified program runtime projectionIds primitives directContext
        returnType finalHeadroom pointers cells strict nextHeadroom (declaration.fvarId :: owned)
          [] next)
    (parameterTypes : CallParameterTypes directContext arguments.toList parameters)
    (checkedProgramInput : program.input = certified.program)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      RuntimeRefinement.NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {staticValue : Name → SourceValue}
    (placed :
      (StaticValues.mk pointers staticValue).PlacedAt directContext program.input reserved
        rootAllocation rootMemory)
    (reads :
      ∀ entry ∈ pointers, ∀ {arguments state finalState result},
        primitives.call entry.1 arguments state finalState result →
          finalState = state ∧ result = staticValue entry.1)
    (notLocal :
      ∀ entry ∈ pointers,
        entry.2 ∉ (lowered.function.parameters ++ lowered.function.variables).map Prod.fst)
    (cellsTyped : ∀ entry ∈ cells, GeneratedValueType (staticValue entry.1) entry.2.1)
    (filled :
      ∀ entry ∈ cells,
        RootFrame.OnceFilled (some ⟨reserved, rootMemory, default⟩) program.input rootAllocation
          (staticValue entry.1) entry.2.2.2.1 entry.2.2.2.2.1 entry.2.2.2.2.2)
    (cellReads :
      ∀ entry ∈ cells, ∀ {arguments state finalState result},
        primitives.call entry.1 arguments state finalState result →
          finalState = state ∧ result = staticValue entry.1)
    (cellsNotLocal :
      ∀ entry ∈ cells,
        ∀ identifier ∈ [entry.2.2.1, entry.2.2.2.1, entry.2.2.2.2.1, entry.2.2.2.2.2],
        identifier ∉ (lowered.function.parameters ++ lowered.function.variables).map Prod.fst)
    (callsNotLocal :
      ∀ entry ∈ program.input.definitions,
        entry.1 ∉ (lowered.function.parameters ++ lowered.function.variables).map Prod.fst)
    (warmRoot : WarmRoot warm reserved rootAllocation rootMemory)
    (root : Option LexicalRoot := none) :
    CountedReturnRecursive program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      returnType sourceJoins sourceResult headroom finalHeadroom
      (fun state =>
        (CertiLean.Runtime.OwnedPersistentReady (argumentIds ++ owned) [] [] state ∧
          ∀ name ∈ pointers.map Prod.fst ++ cells.map Prod.fst,
            state.Persistent (staticValue name)) ∧ extra state)
      (.let declaration next) root := by
  have nextRecursive :=
    LocalsRunReady.countedReturnRecursiveWith (functionContinuation := functionContinuation)
      (executionContinuation := executionContinuation) (targetLocals := targetLocals)
      (rootAllocation := rootAllocation) (reserved := reserved) (rootMemory := rootMemory)
      (sourceJoins := sourceJoins) (sourceResult := sourceResult) nextReady checkedProgramInput
      directTarget functionNames compatibility placed reads notLocal cellsTyped filled cellReads
      cellsNotLocal callsNotLocal root
  have argumentsNonempty : argumentIds ≠ [] := by
    rintro rfl
    obtain ⟨_, _, parameters_eq⟩ := List.exists_cons_of_ne_nil parametersNonempty
    rw [argumentsShape, parameters_eq] at argumentTypes
    cases argumentTypes
  have called_of :
      ∀ {state finalState : Runtime.State} {values : List Runtime.Value}
        {result : Runtime.Value},
        EvalArgs (Runtime.model primitives) state arguments.toList values →
        primitives.call name values state finalState result →
          values = argumentIds.filterMap state.read ∧
            calls name values state finalState result := by
    intro state finalState values result evaluation called
    have values_eq := EvalArgs.filterMap_read
      (show EvalArgs _ _ (argumentIds.map Arg.fvar) _ from argumentsShape ▸ evaluation)
    refine ⟨values_eq, (covers called).resolve_left fun empty => argumentsNonempty ?_⟩
    have length := evaluation.length_eq
    simp only [empty, argumentsShape, List.length_map] at length
    exact List.eq_nil_of_length_eq_zero length.symm
  have variables : ∀ argument ∈ arguments.toList, argument ≠ .erased := by
    rw [argumentsShape]
    intro argument argumentMember
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp argumentMember
    exact fun erased => nomatch erased
  let callLet : CallLet program directContext lowered.function (fun _ => some function)
      declaration :=
    { name := name, arguments := arguments, value_eq := valueShape, identifier := identifier,
      function := function, functionLookup := rfl, member := member,
      definitionNamesNodup := definitionNamesNodup,
      identifierAbsent := callsNotLocal _ member, argumentTypes := argumentTypes,
      resultSurfaceType := resultSurfaceType, resultEmission := resultEmission,
      resultTranslation := resultTranslation, info := info, infoRequired := infoRequired,
      callMode := callMode, referenceMode := referenceMode,
      parametersPresent := parametersPresent, functionSurfaceType := functionSurfaceType,
      globalEmission := globalEmission, identifierResolution := identifierResolution,
      functionTypeTranslation := functionTypeTranslation, parameterCount := parameterCount,
      parametersNonempty := parametersNonempty }
  exact
    LocatedEntryRelation.countedCallLetRecursive (above := warm)
      (fun extends_ preserves =>
        warmRoot.mono (fun _ => Or.inr)
          (warmRoot.transport _ _ _ _ _ warmRoot.root extends_ preserves))
      callLet notTail
      (AllocationRemainingFVarReads.callArgumentsSetups_of_variables argumentTypes variables)
      (fun holds typed evaluation called => by
        have parametersTyped := parameterTypes.parametersTyped typed evaluation
        obtain ⟨values_eq, called⟩ := called_of evaluation called
        subst values_eq
        have counted := holds.1.1.countedArguments
        rw [List.filterMap_append] at counted
        exact ⟨fun fvarId => congrFun (keeps called).1 fvarId,
          callRun called parametersTyped counted.left holds.2 fun value member =>
            let ⟨fvarId, _, read⟩ := List.mem_filterMap.mp member
            ⟨fvarId, read⟩⟩)
      (fun holds fits evaluation => by
        rw [valueShape] at evaluation
        obtain ⟨values, argumentsEvaluation, called⟩ := Source.evalLet_fap_inv evaluation
        obtain ⟨values_eq, called⟩ := called_of argumentsEvaluation called
        subst values_eq
        exact ⟨holds.1.1.call keeps called fresh fits,
          fun entry entryMember =>
            (callPersistent called holds.1.1.2.1 (holds.1.2 entry entryMember)).of_keeps
              fun _ object lookup uncounted => ⟨object, lookup, uncounted⟩⟩)
      nextRecursive

end CertiLean.CompCert.V318.Concrete.Runtime
