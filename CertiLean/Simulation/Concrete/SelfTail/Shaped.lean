/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.Shaped
public import CertiLean.Simulation.Concrete.Heap.ShapedCalls
public import CertiLean.Simulation.Concrete.SelfTail.Framed

/-!
# Self tail calls on shaped arguments

A declaration whose body does object `cases` on its parameters runs only from arguments with its
parameter shapes. Its self tail calls restart the body at `_start` on the arguments of the call. A
body that passes `codeShapeOk` makes every call on shaped arguments, its self tail calls too
(`HeapInvariant.exec_shapedCalls`), so the runs from `_start` are needed on shaped arguments only:

* `SelfTailCallee.ShapedStartRuns f P signature frame`: the calls of `f.StartRuns frame` on
  arguments with the parameter shapes of `P` under `signature` (`ArgumentsShaped`), from a state
  whose objects lie below `next`;
* `SelfTailCallee.restart_of_shapedCalls`: under the shaped calls of a call relation
  (`shapedCalls P signature calls`) whose calls are in `ShapedStartRuns`, every self tail call of
  the body restarts at `_start` (`SelfTailRestart`): a shaped call carries the shapes of its
  arguments and the bound of the heap, so it is in `StartRuns` (`restart`);
* `SelfTailCallee.ShapedModuleBody`: the located body of `f` on the source states with the
  heap-shape invariant of its parameter shapes, from entry locals allocated by its function entry;
* `SelfTailCallee.bodiesRefineShaped_of_tails`: the bodies of a shaped module with self tail
  recursive declarations refine on shaped arguments (`BodiesRefineShapedWith`), by the call knot
  of the module: every typed closed call on shaped arguments is a `ModuleCallRun`, and every
  closed call runs each self tail recursive declaration from `_start` on shaped arguments;
* `SelfTailCallee.shapedModuleBody_of_ready`: the located body of `f` on shaped entries from the
  certificate of its body by the shaped validator with self tail calls
  (`ShapedBodyReadyWith … true`).
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap

namespace SelfTailCallee

variable {program : CheckedProgram} {runtime : Runtime.Interface}

/--
The runs of the lowered body of `f` from `_start` at the root frame `frame` on shaped arguments:
a call is in `ShapedStartRuns` when it is in `f.StartRuns frame` if its arguments have the
parameter shapes of the declarations of `P` with the called name under `signature`
(`ArgumentsShaped`) and the objects of its state lie below `next` (`HeapBelowNext`).
-/
def ShapedStartRuns (f : SelfTailCallee program runtime) (P : List (Decl .impure))
    (signature : ShapeSignature) (frame : Option RootFrame)
    (primitives : CertiLean.Runtime.Primitives)
    (projectionIds : ProjectionHeaderClight.Identifiers) :
    Source.CallRel (CertiLean.Runtime.model primitives) :=
  fun name (arguments : List CertiLean.Runtime.Value) (state : CertiLean.Runtime.State)
      finalState result =>
    ArgumentsShaped P signature name state.heap arguments → state.HeapBelowNext →
      f.StartRuns frame primitives projectionIds name arguments state finalState result

/--
**The restart of a self tail call of `f` under shaped calls**, at every root frame `frame`. For
every call relation `calls` whose calls are in `f.ShapedStartRuns P signature frame primitives`,
every self tail call of the body under the shaped calls of `calls` (`shapedCalls P signature
calls`) restarts at `_start` (`SelfTailRestart frame`): a shaped call is a call of `calls` on
shaped arguments from a state whose objects lie below `next`, so it is in `f.StartRuns frame`
(`restart`).
-/
theorem restart_of_shapedCalls (f : SelfTailCallee program runtime)
    {P : List (Decl .impure)} {signature : ShapeSignature} {frame : Option RootFrame}
    {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {calls : Source.CallRel (CertiLean.Runtime.model primitives)}
    (runs :
      ∀ name arguments state finalState result,
        calls name arguments state finalState result →
          f.ShapedStartRuns P signature frame primitives projectionIds name arguments state
            finalState result)
    {continuation : ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    (argumentArray : Array (Arg .impure)) (resultId : FVarId) :
    SelfTailRestart frame { primitives with call := shapedCalls P signature calls }
      projectionIds targetLocals rootAllocation (f.placement continuation) argumentArray
      resultId :=
  f.restart (fun _ _ _ _ _ call => runs _ _ _ _ _ call.1 call.2.1 call.2.2) argumentArray
    resultId

/--
The located body of `f` in the module `P` on shaped entries: as `ModuleBody`, for the source
states with the heap-shape invariant of the parameter shapes of `f` under `signature`
(`FramedLocatedRecursiveOn (HeapInvariant (signature.locals f.callee.declaration.name))`), from
entry locals allocated by the function entry of `f.callee.lowered.function`, under every call
relation whose typed calls refine from all the arguments and from the arguments that the C
functions take (`CallsRefineEntries`).
-/
def ShapedModuleBody (f : SelfTailCallee program runtime)
    (projectionIds : ProjectionHeaderClight.Identifiers) (P : List (Decl .impure))
    (signature : ShapeSignature) (primitives : CertiLean.Runtime.Primitives)
    (functions : Name → Option Clight.Function) : Prop :=
  ∀ {reserved : Block → Prop} {rootMemory : Memory.State}
    {calls : Source.CallRel (CertiLean.Runtime.model primitives)}
    {continuation : ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceResult : ExecResult (CertiLean.Runtime.model { primitives with call := calls })},
    (∀ name arguments state finalState result, calls name arguments state finalState result →
      Source.closedCall (rt := CertiLean.Runtime.model primitives) P primitives.call
        Source.Model.enter Source.Model.leave name arguments state finalState result) →
    CallsRefine program runtime projectionIds P functions calls →
    CallsRefineEntries program runtime projectionIds P functions calls →
    (∀ restartContinuation argumentArray resultId,
      SelfTailRestart (some ⟨reserved, rootMemory, f.callee.declaration.type⟩)
        { primitives with call := calls } projectionIds targetLocals rootAllocation
        (f.placement restartContinuation) argumentArray resultId) →
    ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
        f.callee.lowered.function targetLocals →
      FramedLocatedRecursiveOn (HeapInvariant (signature.locals f.callee.declaration.name))
        program runtime { primitives with call := calls } projectionIds f.callee.directContext
        f.callee.lowered continuation continuation targetLocals rootAllocation reserved
        rootMemory f.callee.declaration.type JoinEnv.empty sourceResult f.callee.code

/--
**The bodies of a shaped module with self tail recursive declarations refine on shaped
arguments.** In a module `P` whose bodies pass `codeShapeOk` under `signature` (`module`), over
primitives with the concrete literal and boxing relations whose calls are shaped
(`primitiveShaped`) and refine on shaped arguments (`primitiveRuns`) and make no call of the names
of `tails` (`primitiveCalls`), in which the declaration of each `f` of `tails` is the only one
with its name (`unique`) and is mapped to its lowered function (`mapped`), when the located body
of each `f` holds on shaped entries (`ShapedModuleBody`) and the bodies of the other declarations
refine on shaped arguments under every call relation whose shaped calls refine (`bodies`), the
bodies of `P` refine on shaped arguments in both forms (`BodiesRefineShapedWith` at `BothRun` of
`ClightCallRun`; a tail callee has no void parameter, so its entries are its arguments). By
induction on the closed calls of `P` (the call knot), every closed call is a `ModuleCallRun` if
its arguments have the parameter types and shapes and its heap lies below `next`, and runs each
`f` from `_start` at every root frame with its declaration's result type on shaped arguments
(`ShapedStartRuns`): a run of the body of an `f` under the induction relation is a run under its
shaped calls (`HeapInvariant.exec_shapedCalls`), which runs from `_start`
(`startRuns_of_locatedOn` at the heap-shape invariant, its restarts by `restart_of_shapedCalls`)
and so refines (`clightCallRun_of_startRuns`); a run of another body refines by `bodies`. A run of
the body of an `f` under a relation contained in the closed calls of `P` is a closed call of `P`
(`Source.closedCall_body`), so it refines by the call knot.
-/
theorem bodiesRefineShaped_of_tails (tails : List (SelfTailCallee program runtime))
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {signature : ShapeSignature} {primitives : CertiLean.Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    (literal : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (boxing : CertiLean.Runtime.BoxingRefinement primitives)
    (primitiveShaped : CallsShaped P signature primitives.call)
    (module : ModuleShaped P signature)
    (located : ∀ f ∈ tails, f.ShapedModuleBody projectionIds P signature primitives functions)
    (bodies :
      ∀ R : Source.CallRel (CertiLean.Runtime.model primitives),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall (rt := CertiLean.Runtime.model primitives) P primitives.call
            Source.Model.enter Source.Model.leave name arguments state finalState result) →
        CallsRefineShapedWith (BothRun (ClightCallRun program runtime projectionIds) P) P
          signature functions R →
        ∀ d ∈ P, (∀ f ∈ tails, d.name ≠ f.callee.declaration.name) →
        ∀ body, d.value = .code body → ∀ function, functions d.name = some function →
          ∀ arguments state entryState result bodyState,
            ParametersTyped d.params.toList arguments →
            ParametersShaped (signature.locals d.name) state.heap d.params.toList arguments →
            state.HeapBelowNext →
            bindParams (CertiLean.Runtime.model primitives) d.params.toList arguments
                (Source.Model.enter state) = some entryState →
            Exec (Source.withCall (CertiLean.Runtime.model primitives) R) .empty entryState
                body (.returned result bodyState) →
            BothRun (ClightCallRun program runtime projectionIds) P d.name function
              (GeneratedValueType · d.type) arguments state (Source.Model.leave state bodyState)
              result)
    (primitiveRuns :
      CallsRefineShapedWith (BothRun (ClightCallRun program runtime projectionIds) P) P
        signature functions primitives.call)
    (primitiveCalls :
      ∀ f ∈ tails, ∀ arguments state finalState result,
        ¬ primitives.call f.callee.declaration.name arguments state finalState result)
    (unique : ∀ f ∈ tails, ∀ d ∈ P, d.name = f.callee.declaration.name → d = f.callee.declaration)
    (mapped : ∀ f ∈ tails, functions f.callee.declaration.name = some f.callee.lowered.function) :
    BodiesRefineShapedWith (BothRun (ClightCallRun program runtime projectionIds) P) P signature
      primitives functions := by
  have knot :
      ∀ (name : Name) (arguments : List CertiLean.Runtime.Value)
        (state finalState : CertiLean.Runtime.State) (result : CertiLean.Runtime.Value),
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P primitives.call
            Source.Model.enter Source.Model.leave name arguments state finalState result →
          (ModuleArgumentsTyped P name arguments →
            ArgumentsShaped P signature name state.heap arguments → state.HeapBelowNext →
              ModuleCallRunWith (BothRun (ClightCallRun program runtime projectionIds) P) P
                functions name arguments state finalState result) ∧
          ∀ f ∈ tails, ∀ (reserved : Block → Prop) (rootMemory : Memory.State),
            f.ShapedStartRuns P signature (some ⟨reserved, rootMemory, f.callee.declaration.type⟩)
              primitives projectionIds name arguments state finalState result := by
    intro name arguments state finalState result closed
    refine Source.closedCall_induction
      (T := fun name (arguments : List CertiLean.Runtime.Value)
          (state : CertiLean.Runtime.State) finalState result =>
        (ModuleArgumentsTyped P name arguments →
          ArgumentsShaped P signature name state.heap arguments → state.HeapBelowNext →
            ModuleCallRunWith (BothRun (ClightCallRun program runtime projectionIds) P) P
              functions name arguments state finalState result) ∧
        ∀ f ∈ tails, ∀ (reserved : Block → Prop) (rootMemory : Memory.State),
          f.ShapedStartRuns P signature (some ⟨reserved, rootMemory, f.callee.declaration.type⟩)
            primitives projectionIds name arguments state finalState result)
      (fun _ _ _ _ _ primitive =>
        ⟨fun typed shaped below => primitiveRuns _ _ _ _ _ ⟨typed, primitive, shaped, below⟩,
          fun f fMem _ _ _ _ same => by
            subst same
            exact (primitiveCalls f fMem _ _ _ _ primitive).elim⟩) ?_ closed
    intro R closedR runs d member code value arguments state entryState result bodyState bound
      execution
    have callsShaped : CallsShaped P signature R :=
      CallsShaped.mono closedR (closedCall_callsShaped literal boxing primitiveShaped module)
    have closedShaped :
        ∀ name arguments state finalState result,
          shapedCalls P signature R name arguments state finalState result →
            Source.closedCall (rt := CertiLean.Runtime.model primitives) P primitives.call
              Source.Model.enter Source.Model.leave name arguments state finalState result :=
      fun _ _ _ _ _ call => closedR _ _ _ _ _ call.1
    have bothShaped :
        CallsRefineShapedWith (BothRun (ClightCallRun program runtime projectionIds) P) P
          signature functions R :=
      fun _ _ _ _ _ call => (runs _ _ _ _ _ call.2.1).1 call.1 call.2.2.1 call.2.2.2
    have refinedShaped :
        CallsRefine program runtime projectionIds P functions (shapedCalls P signature R) :=
      bothShaped.imp fun _ _ _ _ _ _ _ ran => ran.1
    have entriesShaped :
        CallsRefineEntries program runtime projectionIds P functions (shapedCalls P signature R) :=
      bothShaped.imp fun _ _ _ _ _ _ _ ran => ran.2
    have restricted :
        ParametersShaped (signature.locals d.name) state.heap d.params.toList arguments →
          state.HeapBelowNext →
            Exec (Source.withCall (CertiLean.Runtime.model primitives)
                (shapedCalls P signature R))
              .empty entryState code (.returned result bodyState) :=
      fun shaped below =>
        HeapInvariant.exec_shapedCalls (primitives := { primitives with call := R })
          (result := signature.result d.name) literal ⟨boxing.box, boxing.unbox⟩ callsShaped
          execution (module d member code value) (HeapInvariant.bindParams_enter shaped below bound)
    have startRuns :
        ∀ f ∈ tails, ∀ (reserved : Block → Prop) (rootMemory : Memory.State),
          f.ShapedStartRuns P signature (some ⟨reserved, rootMemory, f.callee.declaration.type⟩)
            primitives projectionIds d.name arguments state (Source.Model.leave state bodyState)
            result := by
      intro f fMem reserved rootMemory shaped below same
      obtain rfl := unique f fMem d member same
      have code_eq : code = f.callee.code := by
        have sameValue := value.symm.trans f.callee.value
        injection sameValue
      subst code_eq
      exact f.startRuns_of_locatedOn
        (invariant := some (HeapInvariant (signature.locals f.callee.declaration.name)))
        (fun allocated =>
          located f fMem closedShaped refinedShaped entriesShaped
            (fun _ argumentArray resultId =>
              f.restart_of_shapedCalls
                (fun _ _ _ _ _ call => (runs _ _ _ _ _ call).2 f fMem reserved rootMemory)
                argumentArray resultId)
            allocated)
        bound (HeapInvariant.bindParams_enter (shaped _ member rfl) below bound)
        (restricted (shaped _ member rfl) below) rfl
    refine ⟨fun typed shaped below function lookup => ?_, startRuns⟩
    by_cases tail : ∃ f ∈ tails, d.name = f.callee.declaration.name
    · obtain ⟨f, fMem, same⟩ := tail
      have runsF := startRuns f fMem
      obtain rfl := unique f fMem d member same
      have code_eq : code = f.callee.code := by
        have sameValue := value.symm.trans f.callee.value
        injection sameValue
      subst code_eq
      rw [mapped f fMem] at lookup
      cases lookup
      have ran :=
        f.clightCallRun_of_startRuns
          (fun reserved rootMemory => runsF reserved rootMemory shaped below)
          (typed _ member rfl)
      exact ⟨fun _ => rfl,
        (ClightCallRun.allArguments (bindParams_length_eq_of_some bound)
          f.callee.parameters_length ran).mono fun resultTyped _ => ⟨_, member, rfl, resultTyped⟩,
        .inl ⟨_, member, rfl, ran.mono fun resultTyped _ => ⟨_, member, rfl, resultTyped⟩⟩⟩
    · have other : ∀ f ∈ tails, d.name ≠ f.callee.declaration.name :=
        fun f fMem named => tail ⟨f, fMem, named⟩
      exact ⟨fun _ => rfl,
        (bodies R closedR bothShaped d member other code value function lookup arguments state
          entryState result bodyState (typed d member rfl) (shaped d member rfl) below bound
          execution).mono
          fun resultTyped _ => ⟨_, member, rfl, resultTyped⟩⟩
  intro R closedR refined d member body value function lookup arguments state entryState result
    bodyState typed shaped below bound execution
  by_cases tail : ∃ f ∈ tails, d.name = f.callee.declaration.name
  · obtain ⟨f, fMem, same⟩ := tail
    have sameDecl : ∀ e ∈ P, e.name = d.name → e = d := fun e eMem named =>
      (unique f fMem e eMem (named.trans same)).trans (unique f fMem d member same).symm
    have closed :
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P primitives.call
          Source.Model.enter Source.Model.leave d.name arguments state
          (Source.Model.leave state bodyState) result :=
      Source.closedCall_body member value bound
        (Source.exec_mono (rt := Source.withCall (CertiLean.Runtime.model primitives) R)
          (fun _ _ _ _ _ call => closedR _ _ _ _ _ call) execution)
    obtain ⟨_, run⟩ :=
      (knot _ _ _ _ _ closed).1
        (fun e eMem named => by rw [sameDecl e eMem named]; exact typed)
        (fun e eMem named => by rw [sameDecl e eMem named]; exact shaped)
        below function lookup
    exact run.mono fun resultTyped => by
      obtain ⟨e, eMem, named, typedResult⟩ := resultTyped ⟨d, member, rfl⟩
      rw [← sameDecl e eMem named]
      exact typedResult
  · exact bodies R closedR refined d member (fun f fMem named => tail ⟨f, fMem, named⟩) body
      value function lookup arguments state entryState result bodyState typed shaped below bound
      execution

/--
**The located body of a self tail recursive declaration from its shaped certificate.** When the
body of `f` is certified by the shaped validator with self tail calls at the parameter shapes of
its declaration under `signature` (`ready`, `ShapedBodyReadyWith … true`), in the checked program
`program` assembled from `certified` (`checkedProgramInput`) and in the context of the function
section `resolved` (`baseContext_eq`), the located body of `f` holds on shaped entries
(`ShapedModuleBody`): `ShapedBodyReadyWith.framedLocatedRecursiveOn` at the result type of its
declaration, with the restarts of its self tail calls that `ShapedModuleBody` assumes.
-/
theorem shapedModuleBody_of_ready
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved runtimeBoundary
        LP64ClightContext.context runtimeHeader main}
    (f : SelfTailCallee program runtime)
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {signature : ShapeSignature} {primitives : CertiLean.Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : f.callee.baseContext = resolved.context runtimeBoundary)
    (ready :
      ShapedBodyReadyWith certified program runtime projectionIds P primitives functions f.callee
        (signature.locals f.callee.declaration.name) true f.callee.code) :
    f.ShapedModuleBody projectionIds P signature primitives functions :=
  fun closed refined entries restarts allocated =>
    ready.framedLocatedRecursiveOn checkedProgramInput baseContext_eq closed refined entries
      f.callee.returnTypesReady allocated fun _ => restarts

end SelfTailCallee

end CertiLean.CompCert.V318.Concrete.Runtime
