/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Semantics.Unrebase
public import CertiLean.Simulation.Concrete.Heap.Call.Floor
public import CertiLean.Simulation.Concrete.Heap.Unbox

/-!
# The counted simulation of a body with counted calls

`CountedCallRunReady` bodies call the counted declarations `signatures` of the module. Their counted
simulation needs, of each call relation of the primitives, what a counted call gives the caller:

* `CountedCallRuns program runtime projectionIds primitives signatures`: every call by
  `primitives.call` of a name that `signatures` maps to `signature`, on arguments of the parameter
  types that meet `signature.floor` in the caller's heap, keeps the caller's reads, is a
  `CountedClightCallRun` of the generated function of `signature` from `headroom + cost` to
  `headroom` at every headroom, and, from room for `headroom + cost` more references, drops every
  count of the caller's heap within its entry bound (`CallsDropWithin`), so lowers the caller's
  floors by at most `signature.releases` (`CountedCallRuns.counts`).
* `CountedCallee.toSignature`: the signature of a counted callee.
* `CountedCallRunReady.countedReturnRecursive`: the counted simulation of a `CountedCallRunReady`
  body to its return, at the fact `CountsAtLeast floor`, when the call relation is
  `CountedCallRuns`.
* `lower_countedCallClightCallReturn`, `lower_countedCallClightCallRun`: the counted call of a
  generated function whose body is `CountedCallRunReady`, at the top level (to a returning state,
  `CountedClightCallReturn`) and from every caller frame.
* `CountedClightCallRun.callReturn`: conversely, a counted call from every caller frame is a
  counted call to `stop` (`ClightSemantics.Steps.returning_of_callReturn`), the form in which an
  external call such as `lean_apply_n` runs its callee.

`Heap/ModuleRun.lean` gives the `CountedCallRuns` of a `CountedModule`, whose callees call each
other (`CountedModule.countedCallRuns`), by the knot of the closed-call induction
(`Source.closedCall_induction` at `run` and `drops`); the call-free counted callees of a module
are a `CountedModule` (`CountedCallees.countedModule`, `Heap/CalleesModule.lean`).

Compiler IR → C refinement: the source calls are those of `primitives.call`.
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

/-- **A counted call from every caller frame is a counted call to `stop` (compiler IR → C refinement).** The
converse of `CountedClightCallReturn.callRun`: at the caller frame
`.call (some .one) function (emptyLocalEnvironment _) (fun _ => none) .stop`, the call of `function`
steps back to that frame, so with the continuation `stop` it returns the same value in the same
memory (`ClightSemantics.Steps.returning_of_callReturn`), with the same conclusions on the final
memory and world. -/
theorem CountedClightCallRun.callReturn
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {function : Clight.Function}
    {resultTyped : Runtime.Value → Prop} {headroom finalHeadroom : Nat}
    {arguments : List Runtime.Value} {state finalState : Runtime.State} {result : Runtime.Value}
    (run :
      CountedClightCallRun program runtime projectionIds function resultTyped headroom
        finalHeadroom arguments state finalState result) :
    CountedClightCallReturn program runtime projectionIds function resultTyped headroom
      finalHeadroom arguments state finalState result := by
  intro reserved allocation memory argumentValues relation counts valid related casted
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, rest⟩ :=
    run reserved allocation memory argumentValues function
      (ClightSemantics.emptyLocalEnvironment _) (fun _ => none) .stop .one relation counts valid
      related casted
  obtain ⟨before, returned⟩ := steps.returning_of_callReturn
  exact ⟨resultValue, finalMemory, finalAllocation, before, returned, rest⟩

/-- The signature of a counted callee: its generated callee, function section, cost and floor. -/
def CountedCallee.toSignature
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    (counted : CountedCallee certified program runtime projectionIds primitives) :
    CountedSignature certified program runtime where
  callee := counted.callee
  baseContext_eq := counted.baseContext_eq
  cost := counted.cost
  floor := counted.floor

/--
`CountedCallRuns program runtime projectionIds primitives signatures`: every call by
`primitives.call` of a name that `signatures` maps to `signature`, from a caller state `state` to
`finalState` with `result`, on arguments `values` of the parameter types of the callee
(`ParametersTyped`) that meet `signature.floor` in the heap of `state` (`ParametersAtLeast`):

* keeps the caller's reads and is a `CountedClightCallRun` of `signature.callee.lowered.function`
  from `headroom + signature.cost` to `headroom`, whose result has the generated type of the
  callee's result type, at every headroom (`run`);
* keeps the caller's reads and, from a heap of `state` whose objects have room for
  `headroom + signature.cost` more references (`CountsFit`), lowers every single-threaded count of
  the heap of `state` at an address `a` by less than `CountsDropWithin.entryBound signature.floor …
  a`, without the types (`drops`, `CallsDropWithin`), so takes every `CountsAtLeast floor` of
  `state` to `CountsAtLeast (fun y => floor y - signature.releases)` of `finalState`
  (`CountedCallRuns.counts`).
-/
structure CountedCallRuns
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (primitives : Runtime.Primitives)
    (signatures : Name → Option (CountedSignature certified program runtime)) : Prop where
  /-- A call keeps the caller's reads and is a counted run of the generated function. -/
  run :
    ∀ {name : Name} {signature : CountedSignature certified program runtime}
      {values : List Runtime.Value} {state finalState : Runtime.State} {result : Runtime.Value},
      signatures name = some signature →
      ParametersTyped signature.callee.declaration.params.toList values →
      ParametersAtLeast signature.floor state.heap signature.callee.declaration.params.toList
        values →
      primitives.call name values state finalState result →
      (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
        ∀ headroom,
          CountedClightCallRun program runtime projectionIds signature.callee.lowered.function
            (GeneratedValueType · signature.callee.declaration.type) (headroom + signature.cost)
            headroom values state finalState result
  /-- A call keeps the caller's reads and drops every count of the caller's heap within its
  entry bound. -/
  drops : CallsDropWithin primitives signatures

/-- A counted call run from a heap with room for `headroom + signature.cost` more references
(`room`) lowers the caller's floors by at most `signature.releases` (`CountsAtLeast.call` at
`CountsDropWithin.entryBound_le`). `CountsAtLeast` excludes stuck objects at a positive floor. -/
theorem CountedCallRuns.counts
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (runs : CountedCallRuns program runtime projectionIds primitives signatures)
    {name : Name} {signature : CountedSignature certified program runtime}
    {values : List Runtime.Value} {state finalState : Runtime.State} {result : Runtime.Value}
    (signature_eq : signatures name = some signature)
    (meets :
      ParametersAtLeast signature.floor state.heap signature.callee.declaration.params.toList
        values)
    (call : primitives.call name values state finalState result)
    {floor : FVarId → Nat} (atLeast : CountsAtLeast floor state)
    {headroom : Nat} (room : CountsFit (headroom + signature.cost) state) :
    CountsAtLeast (fun fvarId => floor fvarId - signature.releases) finalState := by
  obtain ⟨reads, rest⟩ := runs.drops signature_eq meets call
  obtain ⟨drop, -⟩ := rest headroom room
  exact atLeast.call reads drop (CountsDropWithin.entryBound_le signature.floor_le_releases)

/-- Every element of a list has a partner in its `zip` with a list of the same length. -/
private theorem exists_mem_zip_of_mem {α β : Type} :
    ∀ {left : List α} {right : List β} {element : α}, element ∈ left →
      left.length = right.length → ∃ partner, (element, partner) ∈ left.zip right
  | [], _, _, member, _ => absurd member List.not_mem_nil
  | _ :: _, [], _, _, length => by simp at length
  | _ :: _, partner :: _, _, member, length => by
      rcases List.mem_cons.1 member with rfl | member
      · exact ⟨partner, by rw [List.zip_cons_cons]; exact List.mem_cons_self⟩
      · obtain ⟨other, pairMember⟩ := exists_mem_zip_of_mem member (by simpa using length)
        exact ⟨other, by rw [List.zip_cons_cons]; exact List.mem_cons_of_mem _ pairMember⟩

/-- The arguments of a call whose pairs with the parameters are all variables, with one argument
for each parameter, are variables. -/
private theorem arguments_ne_erased {arguments : Array (Arg .impure)}
    {parameters : Array (Param .impure)} {floor calleeFloor : FVarId → Nat}
    (arity : arguments.size = parameters.size)
    (meets :
      ∀ pair ∈ arguments.toList.zip parameters.toList,
        ∃ fvarId, pair.1 = .fvar fvarId ∧ calleeFloor pair.2.fvarId ≤ floor fvarId) :
    ∀ argument ∈ arguments.toList, argument ≠ .erased := by
  intro argument member erased
  obtain ⟨parameter, pairMember⟩ :=
    exists_mem_zip_of_mem (right := parameters.toList) member (by simpa using arity)
  obtain ⟨fvarId, argument_eq, -⟩ := meets _ pairMember
  subst erased
  cases argument_eq

/--
**The counted simulation of a run with counted calls to the return (compiler IR → C refinement).**

`CountedRunReady.countedReturnRecursive` for `CountedCallRunReady` bodies of `lowered.function`:
every body `code` with `CountedCallRunReady complete program runtime projectionIds primitives
directContext returnType lowered.function signatures finalHeadroom headroom floor code` has a
counted simulation in `lowered` from `headroom` to `finalHeadroom` at the fact
`CountsAtLeast floor` whose result relation keeps the counts (`CountedReturnRecursive`), at every
function and execution continuation, root world, `reserved` blocks, root memory, join environment
and source result, when the calls of `primitives` of the names of `signatures` are
`CountedCallRuns` (`runs`), the program is the one of `certified` (`checkedProgramInput`),
`directContext` targets LP64 (`directTarget`), the emitted function names of `lowered.function`
are certified (`functionNames`) and the natural literals of `directContext` fit the target
(`compatibility`). A call `let` (`countedCallLetRecursive`) takes its arguments without setup
(`AllocationRemainingFVarReads.callArgumentsSetups_of_variables`), its counted run from `runs.run`
and the floors after the call from `runs.counts` (`CountedCallRuns.counts`).
-/
theorem CountedCallRunReady.countedReturnRecursive
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    {directContext : Direct.Context} {returnType : Expr} {finalHeadroom : Nat}
    {lowered : ToClight.LoweredFunction}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (checkedProgramInput : program.input = certified.program)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      RuntimeRefinement.NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (runs : CountedCallRuns program runtime projectionIds primitives signatures)
    {headroom : Nat} {floor : FVarId → Nat} {code : Code .impure}
    (ready :
      CountedCallRunReady certified program runtime projectionIds primitives directContext
        returnType lowered.function signatures finalHeadroom headroom floor code)
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)} :
    CountedReturnRecursive program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      returnType sourceJoins sourceResult headroom finalHeadroom (CountsAtLeast floor) code := by
  induction ready with
  | «return» fvarId ready le =>
      exact LocatedEntryRelation.countedReturnRecursive fvarId ready le
  | projection projectionIds_eq certificate composites_eq valueShape objectType unclaimed _
      nextRecursive =>
      subst projectionIds_eq
      exact
        LocatedEntryRelation.countedProjectionLetRecursive certificate
          composites_eq functionNames compatibility valueShape objectType
          (fun atLeast _ _ => atLeast.write_of_eq_zero unclaimed)
          nextRecursive
  | inc includes header small _ nextRecursive =>
      exact
        LocatedEntryRelation.countedIncRecursive (certified := certified)
          includes checkedProgramInput header directTarget functionNames small
          (fun atLeast read step room => atLeast.increment read step room) nextRecursive
  | @dec _ floor _ _ _ decrementRefinement release projectionIds_eq objectLayout shared _
      nextRecursive =>
      subst projectionIds_eq
      exact
        LocatedEntryRelation.countedDecRecursive (certified := certified)
          (floor := fun fvarId => floor fvarId - 1)
          decrementRefinement checkedProgramInput release objectLayout
          (definitionNamesNodup_of certified checkedProgramInput) functionNames
          (Nat.sub_pos_of_lt shared) (fun _ atLeast => atLeast.countsAbove)
          (fun atLeast _ step => atLeast.decrementNonfinal step) nextRecursive
  | @checkedDec _ floor _ _ _ _ runtime_eq decrementRefinement release projectionIds_eq
      objectLayout shared _ nextRecursive =>
      subst runtime_eq projectionIds_eq
      exact
        LocatedEntryRelation.countedCheckedDecRecursive (certified := certified)
          (floor := fun fvarId => floor fvarId - 1)
          decrementRefinement checkedProgramInput release objectLayout
          (definitionNamesNodup_of certified checkedProgramInput) functionNames
          (Nat.sub_pos_of_lt shared) (fun _ atLeast => atLeast.countsAbove)
          (fun atLeast _ step => atLeast.decrementNonfinal step) nextRecursive
  | @decCall _ floor _ _ _ decrementRefinement header includes shared _ nextRecursive =>
      exact
        LocatedEntryRelation.countedDecCallRecursive (certified := certified)
          includes decrementRefinement checkedProgramInput header functionNames
          (fun atLeast =>
            DecrementReady.of_countsAbove (floor := fun fvarId => floor fvarId - 1)
              atLeast.countsAbove (Nat.sub_pos_of_lt shared))
          (fun atLeast read step =>
            atLeast.decrementNonfinal
              (CountsAbove.decrementNonfinal_of_referenceDecrement atLeast.countsAbove
                (floor := fun fvarId => floor fvarId - 1) (Nat.sub_pos_of_lt shared) read
                step))
          nextRecursive
  | persistentInc _ nextRecursive =>
      exact LocatedEntryRelation.countedPersistentIncRecursive nextRecursive
  | persistentDec decrementRefinement _ nextRecursive =>
      exact
        LocatedEntryRelation.countedPersistentDecRecursive decrementRefinement
          nextRecursive
  | @call _ floor declaration _ signature callLet notTail signature_eq arity meets unclaimed
      parameterTypes resultTyped _ nextRecursive =>
      have function_eq : callLet.function = signature.callee.lowered.function := by
        have lookup := callLet.functionLookup
        simp only [CountedSignature.functions, signature_eq, Option.map_some] at lookup
        exact (Option.some.inj lookup).symm
      exact
        LocatedEntryRelation.countedCallLetRecursive (above := fun _ _ _ => True)
          (fun _ _ => trivial) callLet notTail
          (AllocationRemainingFVarReads.callArgumentsSetups_of_variables callLet.argumentTypes
            (arguments_ne_erased arity meets))
          (fun atLeast sourceTyped evaluation called => by
            obtain ⟨reads, run⟩ :=
              runs.run signature_eq
                (CallParameterTypes.parametersTyped sourceTyped parameterTypes evaluation)
                (ParametersAtLeast.of_evalArgs atLeast evaluation meets) called
            rw [function_eq]
            exact ⟨reads, ((run _).mono (resultTyped _) (Nat.le_refl _) (Nat.le_refl _)).above⟩)
          (fun atLeast room evaluation => by
            rw [callLet.value_eq] at evaluation
            obtain ⟨values, argumentsEvaluation, called⟩ := Source.evalLet_fap_inv evaluation
            exact
              (runs.counts signature_eq
                  (ParametersAtLeast.of_evalArgs atLeast argumentsEvaluation meets) called
                  atLeast room).write_of_eq_zero
                (show floor declaration.fvarId - signature.releases = 0 by omega))
          nextRecursive
  | unbox projectionIds_eq certificate boxing valueShape declarationType unclaimed _
      nextRecursive =>
      subst projectionIds_eq
      exact
        LocatedEntryRelation.countedUnboxLetRecursive certificate
          functionNames boxing .uint32 valueShape declarationType
          (fun atLeast _ => atLeast.write_of_eq_zero unclaimed) nextRecursive
  | unboxNarrow projectionIds_eq certificate boxing valueShape narrow unclaimed _
      nextRecursive =>
      subst projectionIds_eq
      exact
        LocatedEntryRelation.countedUnboxLetRecursive certificate
          functionNames boxing (.narrow narrow) valueShape rfl
          (fun atLeast _ => atLeast.write_of_eq_zero unclaimed) nextRecursive

/--
**The top-level call of a generated function whose body has counted calls (compiler IR → C refinement).**

`lower_countedClightCallRun` for a `CountedCallRunReady` body at the top level: let `callee` be a
generated function of the program of `certified` whose body is `CountedCallRunReady …
callee.directContext callee.declaration.type callee.lowered.function signatures finalHeadroom
headroom floor`, and let the calls of `primitives` of the names of `signatures` be
`CountedCallRuns` (`runs`). When
`arguments` have the generated types of the parameters of `callee.declaration` (`typed`) and meet
`floor` in the heap of the caller's source state `state` (`meets`), `bindParams` binds the
parameters to `arguments` in `Source.Model.enter state` giving `entryState`, and the body runs from
`entryState` to `result` in `bodyState`, the Clight function `callee.lowered.function` has a
`CountedClightCallReturn` from `headroom` to `finalHeadroom` from `state` to
`Source.Model.leave state bodyState` with `result`, which has the generated type of
`callee.declaration.type`.
-/
theorem lower_countedCallClightCallReturn
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (checkedProgramInput : program.input = certified.program)
    (callee : GeneratedCallee program runtime)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    (runs : CountedCallRuns program runtime projectionIds primitives signatures)
    {headroom finalHeadroom : Nat} {floor : FVarId → Nat}
    (ready :
      CountedCallRunReady certified program runtime projectionIds primitives callee.directContext
        callee.declaration.type callee.lowered.function signatures finalHeadroom headroom floor
        callee.code)
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value}
    (typed : ParametersTyped callee.declaration.params.toList arguments)
    (meets : ParametersAtLeast floor state.heap callee.declaration.params.toList arguments)
    (bound :
      bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (execution :
      Exec (Runtime.model primitives) .empty entryState callee.code
        (.returned result bodyState)) :
    CountedClightCallReturn program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type) headroom finalHeadroom arguments state
      (Source.Model.leave state bodyState) result := by
  have directTarget : callee.directContext.target = Surface.TargetModel.lp64 := by
    rw [callee.context_eq, baseContext_eq]
    exact certified.clight.source.envelope.functionSection.directTarget_eq
  have directContext_eq :
      callee.directContext = {
        resolved.context runtimeBoundary with
        currentFunction := callee.declaration.name
        currentParameters := callee.declaration.params
      } := by
    rw [callee.context_eq, baseContext_eq]
  have compatibility :
      RuntimeRefinement.NatLiteralTargetCompatibility callee.directContext
        LP64ClightContext.context :=
    programNatLiteralTargetCompatibilityAtDeclaration certified directContext_eq rfl
  exact (CountedClightCallReturn.of_countedReturnRecursive callee
    (fun _ _ _ _ _ =>
      ready.countedReturnRecursive checkedProgramInput directTarget callee.functionNames
        compatibility runs)
    bound
    (SourceStateTyped.of_bindParams callee.parameterTypes typed
      (SourceStateTyped.enter callee.directContext state) bound)
    (CountsAtLeast.bindParams_enter meets bound) execution).allArguments
      (bindParams_length_eq_of_some bound) callee.parameters_length

/--
**The counted call of a generated function whose body has counted calls (compiler IR → C refinement).** The
`CountedClightCallRun` of `lower_countedCallClightCallReturn`, by
`CountedClightCallReturn.callRun`: from every caller frame, the call steps back to the caller with
the result in the temporary.
-/
theorem lower_countedCallClightCallRun
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (checkedProgramInput : program.input = certified.program)
    (callee : GeneratedCallee program runtime)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    (runs : CountedCallRuns program runtime projectionIds primitives signatures)
    {headroom finalHeadroom : Nat} {floor : FVarId → Nat}
    (ready :
      CountedCallRunReady certified program runtime projectionIds primitives callee.directContext
        callee.declaration.type callee.lowered.function signatures finalHeadroom headroom floor
        callee.code)
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value}
    (typed : ParametersTyped callee.declaration.params.toList arguments)
    (meets : ParametersAtLeast floor state.heap callee.declaration.params.toList arguments)
    (bound :
      bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (execution :
      Exec (Runtime.model primitives) .empty entryState callee.code
        (.returned result bodyState)) :
    CountedClightCallRun program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type) headroom finalHeadroom arguments state
      (Source.Model.leave state bodyState) result :=
  (lower_countedCallClightCallReturn checkedProgramInput callee baseContext_eq runs ready typed
    meets bound execution).callRun

end CertiLean.CompCert.V318.Concrete.Runtime
