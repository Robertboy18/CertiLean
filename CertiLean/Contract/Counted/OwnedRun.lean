/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Counted.Drops
public import CertiLean.Contract.Counted.OwnedReturn

/-!
# The call of a body with checked drops at the owned-locals flow

`DropsKeeps.callRunNats` runs a body with checked drops on the states of one invariant that gives
the big numbers at the dropped locals. This module runs it at the facts of the owned-locals flow
instead, one per code node (`fun code => some (OwnedFlow.Holds signature context frame code)`,
`CountedSites.of_ownedFlow`): a checked drop `dec x` of an owned local may free its object and
run the release cascade, for any object, not only a big number.

* `DropsKeeps.ownedCallRun`: a generated callee whose body is certified at `counted = true` and
  any `drops`, passes `ContractLine.checkCountedWith drops`, and has `OwnedFlow.Holds` at its
  entry, under a call relation `R` within the closed calls of its module with the `Array` and the
  `Nat` calls that keeps the ownership contract (`CallContract`), is a `ClightCallRunAt` under
  `WithCounts 0 good` from the arguments of the parameters that are not void.
* `DropsKeeps.ownedCallRun_of_check`: the same when `ownedFlowCheck` accepts the body on its owned
  parameters, from a caller state at the entry premises of the ownership contract
  (`Source.Ownership.Invariant.Entry` for the owned arguments and the frame, the heap scope and
  room for the headroom of the check), which give `OwnedFlow.Holds` at the entry of the body
  (`CoveredFact.bindParams`, `OwnedFlow.Holds.of_check`).

It holds for every program, frame, signature and argument list.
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
open CertiLean.EmitC.RuntimeRefinement

/-- Lift per-site facts to a full Clight call. This separates the simulation
of the body and the caller frame from the method used to infer ownership.
Scalar releases require allocator headers at every related memory. -/
theorem DropsKeeps.callRunOfSites
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : DropsKeeps projectionIds good)
    (checkedProgramInput : program.input = certified.program)
    {callee : GeneratedCallee program runtime}
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {drops : Bool}
    (bodyReady :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        true [] [] false drops callee.code)
    {checked : List (Decl .impure)} {excluded : List Name}
    (line : ContractLine.checkCountedWith drops excluded checked callee.code = true)
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        @Source.closedCall (CertiLean.Runtime.model primitives) P
          primitives.withArrayCalls.withNatCalls.call Source.Model.enter Source.Model.leave
          name arguments state finalState result)
    (arrays :
      TableCallsRefineAt Source.Model.ArrayOp.table (WithCounts 0 good) program runtime
        projectionIds P primitives callee.directContext callee.lowered.function R)
    (nats :
      NatCallsRefineAt (WithCounts 0 good) program runtime projectionIds P primitives
        callee.directContext callee.lowered.function R)
    (rows :
      ∀ ⦃name arguments state finalState result⦄ ⦃function : Clight.Function⦄,
        functions name = some function → (∀ d ∈ P, d.name ≠ name) →
          R name arguments state finalState result →
            primitives.withArrayCalls.call name arguments state finalState result)
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    {facts : Code .impure → Option (CertiLean.Runtime.State → Prop)}
    {scalars : Bool}
    (sites : CountedSites projectionIds good { primitives with call := R } pre drops false
      facts callee.code false scalars)
    (headers : scalars = true → ∀ {allocation source memory}, good allocation source memory →
      PayloadHeaders CertiLean.Runtime.Payload.ScalarOf true allocation source memory)
    (refined :
      CallsRefineOn pre (WithCounts 0 good) program runtime projectionIds P functions R)
    (entries :
      CallsRefineWith
        (fun name function resultTyped arguments state finalState result =>
          pre name arguments state →
            EntriesRun (ClightCallRunAt (WithCounts 0 good) program
              runtime projectionIds) P name function resultTyped arguments state finalState result)
        P functions R)
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (parameters : ParametersTyped callee.declaration.params.toList arguments)
    (bound :
      bindParams (CertiLean.Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (entered : state.HeapBelowNext → InvariantHolds (facts callee.code) entryState)
    (execution :
      Exec (Source.withCall (CertiLean.Runtime.model primitives) R) .empty entryState callee.code
        (.returned result bodyState)) :
    ClightCallRunAt (WithCounts 0 good) program runtime projectionIds
      callee.lowered.function (GeneratedValueType · callee.declaration.type)
      (nonvoidEntries callee.declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result := by
  have boundHeap : entryState.heap = state.heap :=
    (CertiLean.Runtime.State.heap_next_of_bindParams bound).1
  have boundCall :=
    (Source.bindParams_withCall (rt := CertiLean.Runtime.model primitives) R _ _ _).trans bound
  have closedExacts :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          (primitives.withArrayCalls.withNatCalls.withTable Source.Model.ExactOp.table).call
          Source.Model.enter Source.Model.leave name arguments state finalState result :=
    fun _ _ _ _ _ called =>
      Source.closedCall_of_le (fun _ _ _ _ _ withNats => Or.inl withNats)
        (closed _ _ _ _ _ called)
  intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary relation holds reservedValid related casted
  exact
    ClightCallRunAt.of_locatedRecursiveOn_warm callee (primitives := { primitives with call := R })
      (warm := fun _ _ _ => True)
      (invariant := facts callee.code)
      (fun _ _ _ _ _ _ _ _ _ =>
        CalleeBodyReadyWith.countedFramedLocatedRecursiveOnSites checkedProgramInput
          baseContext_eq (facts := facts)
          (fun _ _ _ _ _ called =>
            Source.closedCall_of_le (fun _ _ _ _ _ withExacts => Or.inl withExacts)
              (closedExacts _ _ _ _ _ called))
          keeps.keeps keeps.increment keeps.replaceStore keeps.preserveTarget
          (within := fun _ _ _ => True) refined.and_true arrays nats
          (TableCallsRefineAt.of_closedCall
            (fun op _ _ _ _ withNats =>
              Source.Model.ExactOp.call_of_withNatCalls (op := op) rfl withNats)
            closed)
          (TableCallsRefineAt.of_closedCall
            (fun op _ _ _ _ withExacts =>
              Source.Model.ByteArrayOp.call_of_withExacts (op := op) rfl withExacts)
            closedExacts)
          rows bodyReady line
          (entries.imp fun _ _ _ _ _ _ _ ran held =>
            (ran held.1).imp fun _ run => run.of_good (fun _ _ _ holds => holds.1)
              fun _ _ _ holds => ⟨holds, trivial⟩)
          sites.frees
          callee.returnTypesReady
          (StaticValues.placed_nil _ (fun _ => .erased) _ _ _) (fun _ static => nomatch static)
          (value := fun _ => .erased) (fun _ cell => nomatch cell) (fun cell => nomatch cell)
          (fun _ cell => nomatch cell) (by intros; trivial) (by intros; trivial)
          (by intros; trivial) (scalarHeaders := headers))
      boundCall
      (SourceStateTyped.of_bindParams callee.parameterTypes parameters
        (SourceStateTyped.enter callee.directContext state) bound)
      (fun _ _ _ relation _ => entered relation.sourceWellFormed.heapBelowNext)
      (fun _ _ _ _ _ relation both extension preserved =>
        ⟨both.1.of_bindParams relation bound extension preserved,
          keeps.keeps.heap (keeps.keeps.preserve both.2 relation extension preserved) boundHeap⟩)
      execution (fun _ _ both => ⟨both.1, keeps.keeps.heap both.2 rfl⟩) reserved allocation memory
      argumentValues caller callerLocals callerTemps continuation temporary relation holds
      reservedValid trivial related casted

/--
**The call of a body with checked drops refines at the owned-locals flow.**

For a checked program assembled from `certified` (`checkedProgramInput`), a generated callee of a
module `P` whose body is certified at `counted = true`, with no once read and no self tail call
and at any `drops` (`bodyReady`; at `drops = true` it takes the checked decrements
`BodyReadyWith.checkedDec`) and passes `ContractLine.checkCountedWith drops` (`line`), a tie
`good` with the laws of the drops (`keeps`, `DropsKeeps`), a call relation `R` within the closed
calls of `P` over `primitives` with the `Array` calls and the calls of the table of the exported
`Nat` runtime functions (`closed`), whose calls of the `Array` table (`arrays`) and of the `Nat`
table (`nats`) refine under `WithCounts 0 good`, whose calls of a name that `functions` maps and
no declaration of `P` has are calls of `primitives` with the `Array` calls (`rows`), and which
keeps the ownership contract of `signature` and `objects` (`contract`, `CallContract`), calls of
`R` that refine from the calls of a precondition `pre` (`refined`, `CallsRefineOn`), also from the
arguments that the C functions take (`entries`, `EntriesRun`), and, at the `let`s of the body,
the premises of `CountedSites.of_ownedFlow` (`boxed`, `resultScalar`, `objectTypes`, `callPre`):
every terminating run of the body under `R`, entered with typed arguments (`parameters`) at a
state with `OwnedFlow.Holds signature context frame` of the body when the caller state is below
its heap frontier (`entered`; `OwnedFlow.Holds.of_check` from a successful `ownedFlowCheck`), is a
`ClightCallRunAt` under `WithCounts 0 good` from the arguments of the parameters that are not void
(`nonvoidEntries`).

The body simulation is `CalleeBodyReadyWith.countedFramedLocatedRecursiveOnSites` at the facts of
the flow (`CountedSites.of_ownedFlow`, whose drops are `CountedDropReady.of_decrementReady` under
`keeps.decrement` and `keeps.release`), with no call of an exact quotient or of a read of a byte
array (`TableCallsRefineAt.of_closedCall`); the call is
`ClightCallRunAt.of_locatedRecursiveOn_warm`, as in `DropsKeeps.callRunNats`. It holds for every
program.
-/
theorem DropsKeeps.ownedCallRun
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : DropsKeeps projectionIds good)
    (checkedProgramInput : program.input = certified.program)
    {callee : GeneratedCallee program runtime}
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {drops : Bool}
    (bodyReady :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        true [] [] false drops callee.code)
    {checked : List (Decl .impure)} {excluded : List Name}
    (line : ContractLine.checkCountedWith drops excluded checked callee.code = true)
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        @Source.closedCall (CertiLean.Runtime.model primitives) P
          primitives.withArrayCalls.withNatCalls.call Source.Model.enter Source.Model.leave
          name arguments state finalState result)
    (arrays :
      TableCallsRefineAt Source.Model.ArrayOp.table (WithCounts 0 good) program runtime
        projectionIds P primitives callee.directContext callee.lowered.function R)
    (nats :
      NatCallsRefineAt (WithCounts 0 good) program runtime projectionIds P primitives
        callee.directContext callee.lowered.function R)
    (rows :
      ∀ ⦃name arguments state finalState result⦄ ⦃function : Clight.Function⦄,
        functions name = some function → (∀ d ∈ P, d.name ≠ name) →
          R name arguments state finalState result →
            primitives.withArrayCalls.call name arguments state finalState result)
    {signature : Name → Option (List Bool × Nat)} {frame : List CertiLean.Runtime.Value}
    {objects : Name → List Bool × Bool} {context : Direct.Context}
    (contract : CertiLean.Runtime.CallContract signature objects R)
    (boxed : ∀ {declaration : LetDecl .impure} {next : Code .impure},
      CountedSuffix callee.code (.let declaration next) →
        ∀ ⦃state : CertiLean.Runtime.State⦄,
          OwnedFlow.Holds signature context frame (.let declaration next) state →
          ∀ name arguments values, declaration.value = .fap name arguments →
            EvalArgs (CertiLean.Runtime.model { primitives with call := R }) state
                arguments.toList values →
              CertiLean.Runtime.ObjectArgumentsBoxed (objects name).1 values)
    (resultScalar : ∀ {declaration : LetDecl .impure} {next : Code .impure},
      CountedSuffix callee.code (.let declaration next) →
        ∀ name arguments, declaration.value = .fap name arguments →
          (signature name).isSome = true → (objects name).2 = false →
            ScalarLocal context declaration.fvarId)
    (objectTypes : ∀ {declaration : LetDecl .impure} {next : Code .impure},
      CountedSuffix callee.code (.let declaration next) →
        ∀ info arguments, declaration.value = .ctor info arguments →
          ∀ id, (.fvar id : Arg .impure) ∈ arguments.toList →
            ∃ type, context.localType id = some type ∧ Direct.isObjectType type = true)
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    (callPre : ∀ {declaration : LetDecl .impure} {next : Code .impure},
      CountedSuffix callee.code (.let declaration next) →
        ∀ name arguments, declaration.value = .fap name arguments →
          ∀ ⦃source : CertiLean.Runtime.State⦄ ⦃values : List CertiLean.Runtime.Value⦄,
            OwnedFlow.Holds signature context frame (.let declaration next) source →
              EvalArgs (CertiLean.Runtime.model { primitives with call := R }) source
                  arguments.toList values →
                pre name values source)
    (refined :
      CallsRefineOn pre (WithCounts 0 good) program runtime projectionIds P functions R)
    (entries :
      CallsRefineWith
        (fun name function resultTyped arguments state finalState result =>
          pre name arguments state →
            EntriesRun (ClightCallRunAt (WithCounts 0 good) program
              runtime projectionIds) P name function resultTyped arguments state finalState result)
        P functions R)
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (parameters : ParametersTyped callee.declaration.params.toList arguments)
    (bound :
      bindParams (CertiLean.Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (entered : state.HeapBelowNext → OwnedFlow.Holds signature context frame callee.code entryState)
    (execution :
      Exec (Source.withCall (CertiLean.Runtime.model primitives) R) .empty entryState callee.code
        (.returned result bodyState)) :
    ClightCallRunAt (WithCounts 0 good) program runtime projectionIds
      callee.lowered.function (GeneratedValueType · callee.declaration.type)
      (nonvoidEntries callee.declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result :=
  keeps.callRunOfSites checkedProgramInput baseContext_eq bodyReady line closed arrays nats rows
    (CountedSites.of_ownedFlow keeps.decrement keeps.release contract boxed resultScalar
      objectTypes callPre) nofun refined entries parameters bound entered execution

/-- **The call of a body with checked drops refines when `ownedFlowCheck` accepts it.**
`DropsKeeps.ownedCallRun` with its entry fact from the check: when `ownedFlowCheck signature fuel`
accepts the body of the callee on its owned parameters (those whose `borrow` flag is `false`,
`ownedArguments`) at a headroom `headroom` below the largest count (`checked`, `bounded`), the
parameters have distinct names (`distinct`) and their types in `context` (`types`), the arguments
are no unboxed scalars at the parameters of object type (`boxedArguments`), and the caller state
below its heap frontier is at `Source.Ownership.Invariant.Entry` for the owned arguments and the
frame, in the heap scope, with room for `headroom` (`entry`), the body has `OwnedFlow.Holds` at its
entry: the covered fact by `CoveredFact.bindParams`, the owned parameters boxed by
`ObjectLocalsBoxed.bindParams`, the room because binding the parameters keeps the heap. It holds for
every program, frame, signature, fuel and argument list. -/
theorem DropsKeeps.ownedCallRun_of_check
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : DropsKeeps projectionIds good)
    (checkedProgramInput : program.input = certified.program)
    {callee : GeneratedCallee program runtime}
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {drops : Bool}
    (bodyReady :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        true [] [] false drops callee.code)
    {checked : List (Decl .impure)} {excluded : List Name}
    (line : ContractLine.checkCountedWith drops excluded checked callee.code = true)
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        @Source.closedCall (CertiLean.Runtime.model primitives) P
          primitives.withArrayCalls.withNatCalls.call Source.Model.enter Source.Model.leave
          name arguments state finalState result)
    (arrays :
      TableCallsRefineAt Source.Model.ArrayOp.table (WithCounts 0 good) program runtime
        projectionIds P primitives callee.directContext callee.lowered.function R)
    (nats :
      NatCallsRefineAt (WithCounts 0 good) program runtime projectionIds P primitives
        callee.directContext callee.lowered.function R)
    (rows :
      ∀ ⦃name arguments state finalState result⦄ ⦃function : Clight.Function⦄,
        functions name = some function → (∀ d ∈ P, d.name ≠ name) →
          R name arguments state finalState result →
            primitives.withArrayCalls.call name arguments state finalState result)
    {signature : Name → Option (List Bool × Nat)} {frame : List CertiLean.Runtime.Value}
    {objects : Name → List Bool × Bool} {context : Direct.Context}
    (contract : CertiLean.Runtime.CallContract signature objects R)
    (boxed : ∀ {declaration : LetDecl .impure} {next : Code .impure},
      CountedSuffix callee.code (.let declaration next) →
        ∀ ⦃state : CertiLean.Runtime.State⦄,
          OwnedFlow.Holds signature context frame (.let declaration next) state →
          ∀ name arguments values, declaration.value = .fap name arguments →
            EvalArgs (CertiLean.Runtime.model { primitives with call := R }) state
                arguments.toList values →
              CertiLean.Runtime.ObjectArgumentsBoxed (objects name).1 values)
    (resultScalar : ∀ {declaration : LetDecl .impure} {next : Code .impure},
      CountedSuffix callee.code (.let declaration next) →
        ∀ name arguments, declaration.value = .fap name arguments →
          (signature name).isSome = true → (objects name).2 = false →
            ScalarLocal context declaration.fvarId)
    (objectTypes : ∀ {declaration : LetDecl .impure} {next : Code .impure},
      CountedSuffix callee.code (.let declaration next) →
        ∀ info arguments, declaration.value = .ctor info arguments →
          ∀ id, (.fvar id : Arg .impure) ∈ arguments.toList →
            ∃ type, context.localType id = some type ∧ Direct.isObjectType type = true)
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    (callPre : ∀ {declaration : LetDecl .impure} {next : Code .impure},
      CountedSuffix callee.code (.let declaration next) →
        ∀ name arguments, declaration.value = .fap name arguments →
          ∀ ⦃source : CertiLean.Runtime.State⦄ ⦃values : List CertiLean.Runtime.Value⦄,
            OwnedFlow.Holds signature context frame (.let declaration next) source →
              EvalArgs (CertiLean.Runtime.model { primitives with call := R }) source
                  arguments.toList values →
                pre name values source)
    (refined :
      CallsRefineOn pre (WithCounts 0 good) program runtime projectionIds P functions R)
    (entries :
      CallsRefineWith
        (fun name function resultTyped arguments state finalState result =>
          pre name arguments state →
            EntriesRun (ClightCallRunAt (WithCounts 0 good) program
              runtime projectionIds) P name function resultTyped arguments state finalState result)
        P functions R)
    {fuel headroom : Nat}
    (checkedFlow :
      ownedFlowCheck signature fuel
          (CertiLean.Runtime.ownedArguments (callee.declaration.params.toList.map (·.borrow))
            (callee.declaration.params.toList.map (·.fvarId)))
          callee.code = some headroom)
    (bounded : 1 + headroom < 2 ^ 31)
    (distinct : (callee.declaration.params.toList.map (·.fvarId.name)).Nodup)
    (types : ∀ parameter ∈ callee.declaration.params.toList,
      context.localType parameter.fvarId = some parameter.type)
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (parameters : ParametersTyped callee.declaration.params.toList arguments)
    (boxedArguments :
      CertiLean.Runtime.ObjectArgumentsBoxed
        (callee.declaration.params.toList.map fun parameter => Direct.isObjectType parameter.type)
        arguments)
    (bound :
      bindParams (CertiLean.Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (entry : state.HeapBelowNext →
      Source.Ownership.Invariant.Entry
          (CertiLean.Runtime.ownedArguments (callee.declaration.params.toList.map (·.borrow))
            arguments ++ frame) state state ∧
        (Source.Ownership.Invariant.ChildrenPresent state ∧ state.CascadeHeap) ∧
          CountsFit headroom state)
    (execution :
      Exec (Source.withCall (CertiLean.Runtime.model primitives) R) .empty entryState callee.code
        (.returned result bodyState)) :
    ClightCallRunAt (WithCounts 0 good) program runtime projectionIds
      callee.lowered.function (GeneratedValueType · callee.declaration.type)
      (nonvoidEntries callee.declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result :=
  keeps.ownedCallRun checkedProgramInput baseContext_eq bodyReady line closed arrays nats rows
    contract boxed resultScalar objectTypes callPre refined entries parameters bound
    (fun below =>
      have ⟨entered, scope, fits⟩ := entry below
      OwnedFlow.Holds.of_check checkedFlow (CoveredFact.bindParams distinct bound entered scope)
        (ObjectLocalsBoxed.bindParams distinct types
          (fun _ member => (CertiLean.Runtime.ownedArguments_sublist _ _).subset member)
          boxedArguments bound)
        (fun address object lookup => fits address object (by
          have same : _ = state.heap :=
            (CertiLean.Runtime.State.heap_next_of_bindParams bound).1
          rw [← same]
          exact lookup))
        bounded)
    execution

end CertiLean.CompCert.V318.Concrete.Runtime
