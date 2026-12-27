/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Call.Entries
public import CertiLean.Simulation.Concrete.Call.WarmLet

/-!
# The ordinary call of a module member at its void parameters

A `let` whose value is the full application of a declaration of the module with a void parameter
calls its C function on the arguments at the parameters that are not void (`OrdinaryCallLet`).

* `CallsRefineEntries.warm`: calls that refine from the arguments that the C functions take, from
  every caller world, refine from them from the worlds that satisfy a premise `warm`.
* `LocatedRecursiveWith.ordinaryCallLetAt`: the step of that `let` at an entry premise `good` that
  the argument setup and the store of the result keep, from the calls of the module that refine
  from the arguments that the C functions take at `ClightCallRunAt good`:
  `LocatedRecursiveWith.presentCallLetAt_of_lowering` at the target of the call, with the calls
  premise of `CallsRefineWith.presentCalls`, the argument setup of variable arguments and the
  lowering of `OrdinaryCallLet.lowering_setup`.
* `CallsRefineWith.presentCallsOn` and `LocatedRecursiveWith.ordinaryCallLetOn`: the same from
  calls that refine only from the source states at which a precondition holds of the call, at the
  states of an invariant at which the precondition holds of every such call; `ordinaryCallLetAt`
  is its instance at the precondition that always holds.
* `LocatedRecursiveWith.ordinaryCallLetWarm`: its instance inside a root frame where `warm` holds
  at the root (`WarmRoot`), at the entry premise `RootFrame.WarmWithin`.

They hold for every program, every module and every such call; a callee without a void parameter
is the case where the non-void entries are all the arguments.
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

/-- Calls that refine from the arguments that the C functions take, from every caller world
(`CallsRefineEntries`), refine from them from the caller worlds that satisfy any premise `warm`
(`ClightCallRun.warm` at each run, through `EntriesRun.imp` and `CallsRefineWith.imp`). -/
theorem CallsRefineEntries.warm {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    {calls :
      Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (warm : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (refined : CallsRefineEntries program runtime projectionIds P functions calls) :
    CallsRefineWith
      (fun name => EntriesRun (ClightCallRunWarm warm program runtime projectionIds) P name) P
      functions calls :=
  CallsRefineWith.imp refined fun _ _ _ _ _ _ _ entries =>
    EntriesRun.imp entries fun _ ran => ClightCallRun.warm warm ran

/-- The calls of a `let` from the arguments that the C function takes, from the calls of a
precondition: when the typed calls of `primitives` refine from the arguments that the C functions
take at `ClightCallRunAt good` from the source states at which the precondition `precondition`
holds of the call (`refined`), a `PresentLetTarget` at the void parameters, under the premises of
`CallsRefineWith.presentCalls`, at which `precondition` holds of the call on the values of its
arguments from every state of the invariant (`callPre`), has the `calls` premise of
`LocatedRecursiveWith.presentCallLetAt_of_lowering` at `pre := good ∧ invariant` and
`post := good`: from a state of the invariant the internal definition runs on the non-void entries
of the argument values (`EntriesRun.present`). -/
theorem CallsRefineWith.presentCallsOn
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
    {invariant : Option (CertiLean.Runtime.State → Prop)}
    {precondition : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    (refined :
      CallsRefineWith
        (fun name function resultTyped arguments state finalState result =>
          precondition name arguments state →
            EntriesRun (ClightCallRunAt good program runtime projectionIds) P name function
              resultTyped arguments state finalState result) P functions primitives.call)
    {directContext : Direct.Context} {caller : Clight.Function} {declaration : LetDecl .impure}
    (target :
      PresentLetTarget (fun parameter => parameter.type.isVoid) program directContext caller
        declaration)
    {function : Clight.Function} (found : functions target.name = some function)
    (internal : target.fundef = .internal function)
    (declared : ∃ d ∈ P, d.name = target.name)
    (mask :
      ∀ d ∈ P, d.name = target.name →
        d.params.toList.map (fun parameter => parameter.type.isVoid) =
          target.parameters.map fun parameter => parameter.type.isVoid)
    (callPre :
      ∀ ⦃state : CertiLean.Runtime.State⦄ ⦃values : List CertiLean.Runtime.Value⦄,
        InvariantHolds invariant state →
          EvalArgs (CertiLean.Runtime.model primitives) state target.arguments.toList values →
            precondition target.name values state) :
    ∀ values state finalState result,
      EvalArgs (CertiLean.Runtime.model primitives) state target.arguments.toList values →
      typedCalls P primitives.call target.name values state finalState result →
        (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
          FundefCallRunWith
            (fun allocation sourceState memory =>
              good allocation sourceState memory ∧ InvariantHolds invariant sourceState)
            good program runtime projectionIds target.fundef target.parameterTypes
            (ModuleResultTyped P target.name) (nonvoidEntries target.parameters values) state
            finalState result := by
  intro values state finalState result evaluated typed
  obtain ⟨reads, entries⟩ :=
    refined target.name values state finalState result typed function found
  have typesEq : target.parameterTypes = function.parameters.map Prod.snd := by
    have typedFundef := target.fundefTyped
    rw [internal] at typedFundef
    exact (Clight.CType.function.inj typedFundef).1.symm
  refine ⟨reads, ?_⟩
  intro reserved allocation memory argumentValues callerFunction callerLocals callerTemps
    continuation temporary relation both
  have run :
      FundefCallRunAt good program runtime projectionIds target.fundef target.parameterTypes
        (ModuleResultTyped P target.name) (nonvoidEntries target.parameters values) state
        finalState result := by
    rw [internal, typesEq]
    exact ClightCallRunAt.fundefCallRunAt
      (EntriesRun.present declared mask (entries (callPre both.2 evaluated)))
  exact run reserved allocation memory argumentValues callerFunction callerLocals callerTemps
    continuation temporary relation both.1

namespace LocatedRecursiveWith

section OrdinaryCallLet

variable
    {frame : Option RootFrame}
    {invariant : Option (CertiLean.Runtime.State → Prop)}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (CertiLean.Runtime.model primitives)}
    {resultRelation :
      ExecResult (CertiLean.Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (setupKeeps :
      ∀ ⦃allocation laterAllocation : BlockAllocation⦄ ⦃sourceState : CertiLean.Runtime.State⦄
        ⦃memory laterMemory : Memory.State⦄,
        GeneratedFunctionStateRelation projectionIds program.composites targetLocals allocation
            sourceState memory →
          rootAllocation.Extends allocation → InvariantHolds invariant sourceState →
          allocation.Extends laterAllocation →
          laterAllocation.sourceNext = allocation.sourceNext →
          memory.PreservesExistingBlocks laterMemory →
          good allocation sourceState memory → good laterAllocation sourceState laterMemory)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    (storeKeeps :
      ∀ ⦃allocation : BlockAllocation⦄ ⦃sourceState evaluatedState : CertiLean.Runtime.State⦄
        ⦃memory : Memory.State⦄ ⦃loweringState : ToClight.State⦄
        ⦃destination : LetLocal directContext LP64ClightContext.context loweringState declaration⦄
        ⦃result : CertiLean.Runtime.Value⦄
        (outcome :
          LetCallOutcome program runtime projectionIds targetLocals allocation sourceState
            evaluatedState memory destination result),
        rootAllocation.Extends outcome.laterAllocation →
          InvariantHolds invariant (evaluatedState.write declaration.fvarId result) →
          good outcome.laterAllocation evaluatedState outcome.callMemory →
          good outcome.laterAllocation (evaluatedState.write declaration.fvarId result)
            outcome.finalMemory)

include setupKeeps storeKeeps

omit storeKeeps in
/--
**The ordinary call of a module member from one source fact to another.** At the premises of
`ordinaryCallLetOn`, but for arguments that have a setup (`setups`: variables, or erased arguments
too when `lean_box` is resolved), with the fact `invariant` at the `let` and the fact
`nextInvariant` at its continuation `next`: when every evaluation of the `let`'s value from a source state of
`invariant`, followed by the write of the destination, ends in a source state of `nextInvariant`
(`letSteps`), and the store of the call's result keeps `good` at the states of `nextInvariant`
(`storeNext`), every recursive simulation of `next` at `nextInvariant` and the entry premise
`good` extends to the `let` at `invariant`: `presentCallLetStep_of_lowering` at
`pre := good ∧ invariant`, `post := good` and `afterStore := good`, through `intro_entryPremise`
and `elim_entryPremise`. `ordinaryCallLetOn` is its instance `nextInvariant := invariant` at
variables.
-/
theorem ordinaryCallLetStepOn
    {nextInvariant : Option (CertiLean.Runtime.State → Prop)}
    (storeNext :
      ∀ ⦃allocation : BlockAllocation⦄ ⦃sourceState evaluatedState : CertiLean.Runtime.State⦄
        ⦃memory : Memory.State⦄ ⦃loweringState : ToClight.State⦄
        ⦃destination : LetLocal directContext LP64ClightContext.context loweringState declaration⦄
        ⦃result : CertiLean.Runtime.Value⦄
        (outcome :
          LetCallOutcome program runtime projectionIds targetLocals allocation sourceState
            evaluatedState memory destination result),
        rootAllocation.Extends outcome.laterAllocation →
          InvariantHolds nextInvariant (evaluatedState.write declaration.fvarId result) →
          good outcome.laterAllocation evaluatedState outcome.callMemory →
          good outcome.laterAllocation (evaluatedState.write declaration.fvarId result)
            outcome.finalMemory)
    {precondition : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    (refined :
      CallsRefineWith
        (fun name function resultTyped arguments state finalState result =>
          precondition name arguments state →
            EntriesRun (ClightCallRunAt good program runtime projectionIds) P name function
              resultTyped arguments state finalState result) P functions primitives.call)
    (call : OrdinaryCallLet program directContext lowered.function declaration)
    {function : Clight.Function} (found : functions call.name = some function)
    (internal : call.fundef = .internal function)
    (notTail : Direct.isTailCall directContext (.let declaration next) = false)
    (parameterTypes :
      CallParameterTypes.checkModule directContext P call.name call.arguments.toList = true)
    (setups :
      CallArgumentsSetups primitives program runtime projectionIds directContext targetLocals
        (nonvoidEntries call.parameters call.arguments.toList) call.parameterTypes)
    (declared : ∃ d ∈ P, d.name = call.name)
    (mask :
      ∀ d ∈ P, d.name = call.name →
        d.params.toList.map (fun parameter => parameter.type.isVoid) =
          call.parameters.map fun parameter => parameter.type.isVoid)
    (resultType : CallResultType.checkModule P call.name declaration.type = true)
    (callPre :
      ∀ ⦃state : CertiLean.Runtime.State⦄ ⦃values : List CertiLean.Runtime.Value⦄,
        InvariantHolds invariant state →
          EvalArgs (CertiLean.Runtime.model primitives) state call.arguments.toList values →
            precondition call.name values state)
    (letSteps :
      ∀ ⦃state evaluatedState : CertiLean.Runtime.State⦄ ⦃value : CertiLean.Runtime.Value⦄,
        InvariantHolds invariant state →
          EvalLet (CertiLean.Runtime.model primitives) state declaration.type declaration.value
              evaluatedState value →
            InvariantHolds nextInvariant
              ((CertiLean.Runtime.model primitives).write evaluatedState declaration.fvarId
                value))
    (nextRecursive :
      LocatedRecursiveWith frame nextInvariant program runtime primitives projectionIds
        directContext lowered functionContinuation executionContinuation targetLocals
        rootAllocation sourceJoins sourceResult resultRelation next clightTail root [good]) :
    LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult resultRelation (.let declaration next) clightTail root [good] :=
  intro_entryPremise fun premises located entry typed holds extension preserved execution =>
    (presentCallLetStep_of_lowering
        (pre := fun allocation sourceState memory =>
          good allocation sourceState memory ∧ InvariantHolds invariant sourceState)
        (post := good) (afterStore := good)
        (fun _ _ _ _ _ relation rootExtension holdsNow laterExtension frontier preservation
            both =>
          ⟨setupKeeps relation rootExtension holdsNow laterExtension frontier preservation both.1,
            both.2⟩)
        call.toPresentLetTarget
        (CallsRefineWith.presentCallsOn refined call.toPresentLetTarget found internal declared
          mask callPre)
        notTail (CallParameterTypes.of_checkModule parameterTypes) setups
        (by
          intro _ _ destination _ _ _ emission _ lowering fresh
          exact ⟨_, _, call.lowering_setup destination emission lowering fresh⟩)
        (fun _ _ _ result _ => CallResultType.of_checkModule resultType result)
        (fun {_ _ _ _ _ _ _} outcome _ => storeNext outcome) letSteps
        nextRecursive).elim_entryPremise
      premises located ⟨entry, holds⟩ typed holds extension preserved execution

/--
**The ordinary call of a module member at its void parameters, from the calls of a
precondition.** At an entry premise `good` that the argument setup keeps (`setupKeeps`) and that
the store of the call's result keeps (`storeKeeps`), when the calls of `primitives` refine from the
arguments that the C functions take at `ClightCallRunAt good` from the source states at which the
precondition `precondition` holds of the call (`refined`), and `precondition` holds of the call on
the values of its arguments at every state of the invariant (`callPre`), the `let` of an
`OrdinaryCallLet` `call` that is not a tail call and preserves the invariant (`preserves`), whose
name `functions` maps to `function` with the internal definition of `function` (`internal`), at a
name that a declaration of `P` has (`declared`) and whose declarations have the void parameters of
`call.parameters` (`mask`), with module-checked parameter and result types and variable arguments
at the parameters that are not void, steps to its continuation `next`:
`presentCallLetAt_of_lowering` at `pre := good ∧ invariant` and `post := good`, from the calls of
`CallsRefineWith.presentCallsOn`, with the invariant added to the entry premise and dropped again
(`intro_entryPremise`, `elim_entryPremise`), as `callLetAt_of_lowering` does:
`ordinaryCallLetStepOn` at `nextInvariant := invariant`.
-/
theorem ordinaryCallLetOn
    {precondition : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    (refined :
      CallsRefineWith
        (fun name function resultTyped arguments state finalState result =>
          precondition name arguments state →
            EntriesRun (ClightCallRunAt good program runtime projectionIds) P name function
              resultTyped arguments state finalState result) P functions primitives.call)
    (call : OrdinaryCallLet program directContext lowered.function declaration)
    {function : Clight.Function} (found : functions call.name = some function)
    (internal : call.fundef = .internal function)
    (notTail : Direct.isTailCall directContext (.let declaration next) = false)
    (parameterTypes :
      CallParameterTypes.checkModule directContext P call.name call.arguments.toList = true)
    (variables :
      ∀ argument ∈ nonvoidEntries call.parameters call.arguments.toList, argument ≠ .erased)
    (declared : ∃ d ∈ P, d.name = call.name)
    (mask :
      ∀ d ∈ P, d.name = call.name →
        d.params.toList.map (fun parameter => parameter.type.isVoid) =
          call.parameters.map fun parameter => parameter.type.isVoid)
    (resultType : CallResultType.checkModule P call.name declaration.type = true)
    (callPre :
      ∀ ⦃state : CertiLean.Runtime.State⦄ ⦃values : List CertiLean.Runtime.Value⦄,
        InvariantHolds invariant state →
          EvalArgs (CertiLean.Runtime.model primitives) state call.arguments.toList values →
            precondition call.name values state)
    (preserves : LetPreservesWith invariant primitives declaration)
    (nextRecursive :
      LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        sourceJoins sourceResult resultRelation next clightTail root [good]) :
    LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult resultRelation (.let declaration next) clightTail root [good] :=
  ordinaryCallLetStepOn setupKeeps storeKeeps refined call found internal notTail parameterTypes
    (AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.argumentTypes variables)
    declared mask resultType callPre (fun _ _ _ holds step => preserves.holds holds step)
    nextRecursive

/--
**The ordinary call of a module member at its void parameters.** At an entry premise `good` that
the argument setup keeps (`setupKeeps`, as in `callLetAt_of_lowering`) and that the store of the
call's result keeps (`storeKeeps`), when the calls of `primitives` refine from the arguments that
the C functions take at `ClightCallRunAt good` (`refined`), the `let` of an `OrdinaryCallLet`
`call` that is not a tail call and preserves the invariant (`preserves`), whose name `functions`
maps to `function` with the internal definition of `function` (`internal`), at a name that a
declaration of `P` has (`declared`) and whose declarations have the void parameters of
`call.parameters` (`mask`), with module-checked parameter and result types and variable arguments
at the parameters that are not void, steps to its continuation `next`: the C function runs on the
non-void entries of the argument values: `ordinaryCallLetOn` at the precondition that always
holds.
-/
theorem ordinaryCallLetAt
    (refined :
      CallsRefineWith
        (fun name => EntriesRun (ClightCallRunAt good program runtime projectionIds) P name) P
        functions primitives.call)
    (call : OrdinaryCallLet program directContext lowered.function declaration)
    {function : Clight.Function} (found : functions call.name = some function)
    (internal : call.fundef = .internal function)
    (notTail : Direct.isTailCall directContext (.let declaration next) = false)
    (parameterTypes :
      CallParameterTypes.checkModule directContext P call.name call.arguments.toList = true)
    (variables :
      ∀ argument ∈ nonvoidEntries call.parameters call.arguments.toList, argument ≠ .erased)
    (declared : ∃ d ∈ P, d.name = call.name)
    (mask :
      ∀ d ∈ P, d.name = call.name →
        d.params.toList.map (fun parameter => parameter.type.isVoid) =
          call.parameters.map fun parameter => parameter.type.isVoid)
    (resultType : CallResultType.checkModule P call.name declaration.type = true)
    (preserves : LetPreservesWith invariant primitives declaration)
    (nextRecursive :
      LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        sourceJoins sourceResult resultRelation next clightTail root [good]) :
    LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult resultRelation (.let declaration next) clightTail root [good] :=
  ordinaryCallLetOn (precondition := fun _ _ _ => True) setupKeeps storeKeeps
    (CallsRefineWith.imp refined fun _ _ _ _ _ _ _ entries _ => entries) call found internal
    notTail parameterTypes variables declared mask resultType (fun _ _ _ _ => trivial) preserves
    nextRecursive

end OrdinaryCallLet

/--
**The ordinary call of a module member at its void parameters inside a warm root frame.** Inside
the root frame `⟨reserved, rootMemory, returnType⟩` where `warm` holds at the root (`warmRoot`),
when the calls of `primitives` refine from the arguments that the C functions take at
`ClightCallRunWarm warm` (`refined`), the `let` of an `OrdinaryCallLet` `call` that is not a tail
call, whose name `functions` maps to `function` with the internal definition of `function`
(`internal`), at a name that a declaration of `P` has (`declared`) and whose declarations have the
void parameters of `call.parameters` (`mask`), with module-checked parameter and result types and
variable arguments at the parameters that are not void, steps to its continuation `next`:
`ordinaryCallLetAt` at `RootFrame.WarmWithin`, which the setup and the store keep, from the calls
inside the frame (`ClightCallRunWarm.within`), and `drop_warmWithin` at the root.
-/
theorem ordinaryCallLetWarm
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (CertiLean.Runtime.model primitives)}
    {resultRelation :
      ExecResult (CertiLean.Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop} {reserved : Block → Prop}
    {rootMemory : Memory.State} {returnType : Expr}
    (warmRoot : WarmRoot warm reserved rootAllocation rootMemory)
    (refined :
      CallsRefineWith
        (fun name => EntriesRun (ClightCallRunWarm warm program runtime projectionIds) P name) P
        functions primitives.call)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    (call : OrdinaryCallLet program directContext lowered.function declaration)
    {function : Clight.Function} (found : functions call.name = some function)
    (internal : call.fundef = .internal function)
    (notTail : Direct.isTailCall directContext (.let declaration next) = false)
    (parameterTypes :
      CallParameterTypes.checkModule directContext P call.name call.arguments.toList = true)
    (variables :
      ∀ argument ∈ nonvoidEntries call.parameters call.arguments.toList, argument ≠ .erased)
    (declared : ∃ d ∈ P, d.name = call.name)
    (mask :
      ∀ d ∈ P, d.name = call.name →
        d.params.toList.map (fun parameter => parameter.type.isVoid) =
          call.parameters.map fun parameter => parameter.type.isVoid)
    (resultType : CallResultType.checkModule P call.name declaration.type = true)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) none program runtime
        primitives projectionIds directContext lowered functionContinuation executionContinuation
        targetLocals rootAllocation sourceJoins sourceResult resultRelation next clightTail root) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) none program runtime
      primitives projectionIds directContext lowered functionContinuation executionContinuation
      targetLocals rootAllocation sourceJoins sourceResult resultRelation (.let declaration next)
      clightTail root :=
  drop_warmWithin warmRoot.root <|
    ordinaryCallLetAt
      (good := RootFrame.WarmWithin warm reserved rootMemory returnType targetLocals rootAllocation)
      (fun _ _ _ _ _ _ _ _ later _ existing within => within.existing later existing)
      (fun _ _ _ _ _ _ _ outcome _ _ within =>
        within.assign outcome.destinationLookup outcome.assignment)
      (CallsRefineWith.imp refined fun _ _ _ _ _ _ _ entries =>
        EntriesRun.imp entries fun _ ran =>
          ClightCallRunWarm.within warmRoot.transport warmRoot.mono ran)
      call found internal notTail parameterTypes variables declared mask resultType trivial
      (nextRecursive.append_entryPremises _)

end LocatedRecursiveWith

end CertiLean.CompCert.V318.Concrete.Runtime
