/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.SelfTail.Module

/-!
# The call knot of a module with self tail recursive declarations

`ModuleCallee.ofSelfTail` makes a self tail recursive declaration `f` a `ModuleCallee` once the
closed calls of the other names of its module refine, and the call knot gives that refinement
once every other declaration is an `EntriesCallee`: each needs the other. This module ties both in
one induction on the closed calls of the module (`Source.closedCall_induction`), for a module with
a list `tails` of self tail recursive declarations whose other declarations are `EntriesCallee`s.
The calls refine both from all the arguments and from the arguments that the C functions take
(`BothRun`), so a body may call a declaration with a void parameter:

* `SelfTailCallee.ModuleBody` is the located body of `f` under the refinement of every call in
  both forms and the framed restarts of its self tail calls.
* `SelfTailCallee.moduleCallRun_of_closedCall`: every typed closed call of the module refines in
  both forms (`ModuleCallRunWith` at `BothRun`), and every closed call runs each member of `tails`
  from `_start` at every root frame with its declaration's result type.
* `SelfTailCallee.othersRefine`: the closed calls of the names other than `f`'s refine in both
  forms, the premise `others` of `ModuleCallee.ofSelfTail`.
* `ModuleCallee.ofSelfTailIn`: a member of `tails` is a `ModuleCallee` when the bodies of all of
  them are certified at `tails = true`, and `bodiesRefine_of_selfTail` gives the bodies of such a
  module in both forms (`BodiesRefineWith` at `BothRun`).
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.CompCert.V318.Concrete.Laws

namespace SelfTailCallee

variable {program : CheckedProgram} {runtime : Runtime.Interface}

/--
The located body of `f` in the module `P`: under every call relation `calls` contained in the
closed calls of `P` whose typed calls refine from all the arguments (`CallsRefine`) and from the
arguments that the C functions take (`CallsRefineEntries`), at every root frame with the
declaration's result type, given the framed restarts of its self tail calls (`SelfTailRestart`),
the body of `f` is a located recursive simulation (`LocatedRecursiveWith`). It is the premise
`located` of `moduleCallRun_of_closedCall`.
-/
def ModuleBody (f : SelfTailCallee program runtime)
    (projectionIds : ProjectionHeaderClight.Identifiers) (P : List (Decl .impure))
    (primitives : CertiLean.Runtime.Primitives) (functions : Name → Option Clight.Function) :
    Prop :=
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
    LocatedRecursiveWith (some ⟨reserved, rootMemory, f.callee.declaration.type⟩) none
      program runtime { primitives with call := calls } projectionIds f.callee.directContext
      f.callee.lowered continuation continuation targetLocals rootAllocation JoinEnv.empty
      sourceResult
      (RootFrame.resultRelation (some ⟨reserved, rootMemory, f.callee.declaration.type⟩)
        (ResultRelation program runtime { primitives with call := calls } projectionIds
          continuation.callContinuation targetLocals rootAllocation))
      f.callee.code

/--
**The call knot of a module with self tail recursive declarations.** In a module `P` in which the
declaration of each `f` of `tails` is the only declaration with its name (`unique`) and every
declaration whose name is none of theirs is an `EntriesCallee` of `functions` (`callees`), with
a map `functions` that sends the name of each `f` to its lowered function (`mapped`), over
primitives whose typed calls refine in both forms (`primitiveRuns`, `BothRun`) and that make no
call of those names (`primitiveCalls`), when the located body of each `f` holds under every call
relation contained in the closed calls of `P` whose calls refine in both forms, given the framed
restarts of its self tail calls (`ModuleBody`), every closed call of `P` refines in both forms
(`ModuleCallRunWith` at `BothRun`) if its arguments have the parameter types, and runs each `f`
from `_start` at every root frame with its declaration's result type. By induction on the closed
calls of `P`: a run of the body of an `f` runs from `_start` (`startRuns_of_located`, its
restarts by `restart` at the induction hypothesis) and so refines (`clightCallRun_of_startRuns`)
from its non-void entries, so from all its arguments (`ClightCallRun.allArguments`); a run of
another body refines by its `EntriesCallee` from the arguments of its C definition
(`EntriesCallee.bodyRefines`), so from all its arguments (`ClightCallRun.allArguments`).
-/
theorem moduleCallRun_of_closedCall (tails : List (SelfTailCallee program runtime))
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    (located : ∀ f ∈ tails, f.ModuleBody projectionIds P primitives functions)
    (callees :
      ∀ d ∈ P, (∀ f ∈ tails, d.name ≠ f.callee.declaration.name) →
        EntriesCallee program runtime projectionIds P primitives functions d)
    (primitiveRuns :
      CallsRefineWith (BothRun (ClightCallRun program runtime projectionIds) P) P functions
        primitives.call)
    (primitiveCalls :
      ∀ f ∈ tails, ∀ arguments state finalState result,
        ¬ primitives.call f.callee.declaration.name arguments state finalState result)
    (unique : ∀ f ∈ tails, ∀ d ∈ P, d.name = f.callee.declaration.name → d = f.callee.declaration)
    (mapped : ∀ f ∈ tails, functions f.callee.declaration.name = some f.callee.lowered.function)
    {name : Name} {arguments : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (closed :
      Source.closedCall (rt := CertiLean.Runtime.model primitives) P primitives.call
        Source.Model.enter Source.Model.leave name arguments state finalState result) :
    (ModuleArgumentsTyped P name arguments →
      ModuleCallRunWith (BothRun (ClightCallRun program runtime projectionIds) P) P functions name
        arguments state finalState result) ∧
    ∀ f ∈ tails, ∀ (reserved : Block → Prop) (rootMemory : Memory.State),
      f.StartRuns (some ⟨reserved, rootMemory, f.callee.declaration.type⟩) primitives
        projectionIds name arguments state finalState result := by
  refine Source.closedCall_induction
    (T := fun name arguments state finalState result =>
      (ModuleArgumentsTyped P name arguments →
        ModuleCallRunWith (BothRun (ClightCallRun program runtime projectionIds) P) P functions
          name arguments state finalState result) ∧
      ∀ f ∈ tails, ∀ (reserved : Block → Prop) (rootMemory : Memory.State),
        f.StartRuns (some ⟨reserved, rootMemory, f.callee.declaration.type⟩) primitives
          projectionIds name arguments state finalState result)
    (fun _ _ _ _ _ primitive =>
      ⟨fun typed => primitiveRuns _ _ _ _ _ ⟨typed, primitive⟩,
        fun f fMem _ _ same => by
          subst same
          exact (primitiveCalls f fMem _ _ _ _ primitive).elim⟩) ?_ closed
  intro R closedR runs d member code value arguments state entryState result bodyState bound
    execution
  have both : CallsRefineWith (BothRun (ClightCallRun program runtime projectionIds) P) P
      functions R :=
    fun _ _ _ _ _ call => (runs _ _ _ _ _ call.2).1 call.1
  have refined : CallsRefine program runtime projectionIds P functions R :=
    both.imp fun _ _ _ _ _ _ _ ran => ran.1
  have entries : CallsRefineEntries program runtime projectionIds P functions R :=
    both.imp fun _ _ _ _ _ _ _ ran => ran.2
  have startRuns :
      ∀ f ∈ tails, ∀ (reserved : Block → Prop) (rootMemory : Memory.State),
        f.StartRuns (some ⟨reserved, rootMemory, f.callee.declaration.type⟩) primitives
          projectionIds d.name arguments state (Source.Model.leave state bodyState) result := by
    intro f fMem reserved rootMemory same
    obtain rfl := unique f fMem d member same
    have code_eq : code = f.callee.code := by
      have sameValue := value.symm.trans f.callee.value
      injection sameValue
    subst code_eq
    exact f.startRuns_of_located
      (located f fMem closedR refined entries fun _ argumentArray resultId =>
        f.restart (fun _ _ _ _ _ call => (runs _ _ _ _ _ call).2 f fMem reserved rootMemory)
          argumentArray resultId)
      bound execution rfl
  refine ⟨fun typed function lookup => ?_, startRuns⟩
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
    have ran := f.clightCallRun_of_startRuns runsF (typed _ member rfl)
    exact ⟨fun _ => rfl,
      BothRun.mono
        ⟨ClightCallRun.allArguments (bindParams_length_eq_of_some bound)
            f.callee.parameters_length ran,
          .inl ⟨_, member, rfl, ran⟩⟩
        fun resultTyped _ => ⟨_, member, rfl, resultTyped⟩⟩
  · have other : ∀ f ∈ tails, d.name ≠ f.callee.declaration.name :=
      fun f fMem named => tail ⟨f, fMem, named⟩
    have entriesCallee := callees d member other
    have ran :=
      entriesCallee.bodyRefines closedR refined entries code value function lookup arguments state
        entryState result bodyState (typed _ member rfl) bound execution
    exact ⟨fun _ => rfl,
      BothRun.mono
        ⟨ClightCallRun.allArguments (bindParams_length_eq_of_some bound)
          (entriesCallee.parameters_length lookup) ran, .inl ⟨_, member, rfl, ran⟩⟩
        fun resultTyped _ => ⟨_, member, rfl, resultTyped⟩⟩

/--
**The other calls of a module with self tail recursive declarations refine.** Under the
hypotheses of `moduleCallRun_of_closedCall`, for `f` of `tails`, the typed closed calls of `P` of
the names other than `f`'s refine: the premise `others` of `moduleCalleeOfLocated` and
`ModuleCallee.ofSelfTail`.
-/
theorem othersRefine (tails : List (SelfTailCallee program runtime))
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    (located : ∀ f ∈ tails, f.ModuleBody projectionIds P primitives functions)
    (callees :
      ∀ d ∈ P, (∀ f ∈ tails, d.name ≠ f.callee.declaration.name) →
        EntriesCallee program runtime projectionIds P primitives functions d)
    (primitiveRuns :
      CallsRefineWith (BothRun (ClightCallRun program runtime projectionIds) P) P functions
        primitives.call)
    (primitiveCalls :
      ∀ f ∈ tails, ∀ arguments state finalState result,
        ¬ primitives.call f.callee.declaration.name arguments state finalState result)
    (unique : ∀ f ∈ tails, ∀ d ∈ P, d.name = f.callee.declaration.name → d = f.callee.declaration)
    (mapped : ∀ f ∈ tails, functions f.callee.declaration.name = some f.callee.lowered.function)
    (f : SelfTailCallee program runtime) :
    CallsRefineWith (BothRun (ClightCallRun program runtime projectionIds) P) P functions
      (callsExcept f.callee.declaration.name fun name arguments state finalState result =>
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P primitives.call
          Source.Model.enter Source.Model.leave name arguments state finalState result) :=
  fun _ _ _ _ _ call =>
    (moduleCallRun_of_closedCall tails located callees primitiveRuns primitiveCalls unique mapped
      call.2.2).1 call.1

end SelfTailCallee

/--
**A self tail recursive declaration of a module, from the body certificates.** As
`ModuleCallee.ofSelfTail`, for `f` of `tails`, in a module `P` whose declarations named by none of
`tails` are `EntriesCallee`s of `functions` (`callees`), over primitives whose typed calls refine
in both forms (`primitiveRuns`), when the body of every member of `tails` is certified at
`tails = true` (`ready`): the premise `others` of `ofSelfTail` is `SelfTailCallee.othersRefine` at
the framed simulations of the bodies (`CalleeBodyReadyWith.framedLocatedRecursive`).
-/
def ModuleCallee.ofSelfTailIn
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    (tails : List (SelfTailCallee program runtime))
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : ∀ f ∈ tails, f.callee.baseContext = resolved.context runtimeBoundary)
    (functionLookup :
      ∀ f ∈ tails, functions f.callee.declaration.name = some f.callee.lowered.function)
    (unique : ∀ f ∈ tails, ∀ d ∈ P, d.name = f.callee.declaration.name → d = f.callee.declaration)
    (primitiveCalls :
      ∀ f ∈ tails, ∀ arguments state finalState result,
        ¬ primitives.call f.callee.declaration.name arguments state finalState result)
    (callees :
      ∀ d ∈ P, (∀ f ∈ tails, d.name ≠ f.callee.declaration.name) →
        EntriesCallee program runtime projectionIds P primitives functions d)
    (primitiveRuns :
      CallsRefineWith (BothRun (ClightCallRun program runtime projectionIds) P) P functions
        primitives.call)
    (ready :
      ∀ f ∈ tails, CalleeBodyReadyWith certified program runtime projectionIds P primitives
        functions f.callee false [] [] true false f.callee.code)
    {f : SelfTailCallee program runtime}
    (member : f ∈ tails) :
    ModuleCallee program runtime projectionIds P primitives functions f.callee.declaration :=
  ModuleCallee.ofSelfTail f checkedProgramInput (baseContext_eq f member)
    (functionLookup f member) (unique f member) (primitiveCalls f member)
    (SelfTailCallee.othersRefine tails
      (fun g gMem _ _ _ _ _ _ _ closed refined entries restarts =>
        (ready g gMem).framedLocatedRecursive checkedProgramInput (baseContext_eq g gMem) closed
          (refined.warm _) (fun _ _ => entries.warm _) g.callee.returnTypesReady
          (staticValue := fun _ => .tagged 0)
          (StaticValues.placed_nil _ _ _ _ _) (fun _ member => nomatch member)
          (value := fun _ => .tagged 0) (fun _ member => nomatch member)
          (fun member => nomatch member) (fun _ member => nomatch member) (fun _ => restarts)
          (.true _ _ _))
      callees primitiveRuns primitiveCalls unique functionLookup f)
    (ready f member)

/--
**The bodies of a module with self tail recursive declarations refine.** Under the hypotheses of
`ModuleCallee.ofSelfTailIn`, the bodies of `P` refine both from all the arguments and from the
arguments that the C functions take (`BodiesRefineWith` at `BothRun`): a declaration named by a
member of `tails` is a `ModuleCallee` (`ofSelfTailIn`, `ModuleCallee.bodyRefines`) and the others
are `EntriesCallee`s (`callees`, `EntriesCallee.bodyRefines`); each refines from the non-void
entries of its arguments, so from all of them (`ClightCallRun.allArguments`).
-/
theorem bodiesRefine_of_selfTail
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    (tails : List (SelfTailCallee program runtime))
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : ∀ f ∈ tails, f.callee.baseContext = resolved.context runtimeBoundary)
    (functionLookup :
      ∀ f ∈ tails, functions f.callee.declaration.name = some f.callee.lowered.function)
    (unique : ∀ f ∈ tails, ∀ d ∈ P, d.name = f.callee.declaration.name → d = f.callee.declaration)
    (primitiveCalls :
      ∀ f ∈ tails, ∀ arguments state finalState result,
        ¬ primitives.call f.callee.declaration.name arguments state finalState result)
    (callees :
      ∀ d ∈ P, (∀ f ∈ tails, d.name ≠ f.callee.declaration.name) →
        EntriesCallee program runtime projectionIds P primitives functions d)
    (primitiveRuns :
      CallsRefineWith (BothRun (ClightCallRun program runtime projectionIds) P) P functions
        primitives.call)
    (ready :
      ∀ f ∈ tails, CalleeBodyReadyWith certified program runtime projectionIds P primitives
        functions f.callee false [] [] true false f.callee.code) :
    BodiesRefineWith (BothRun (ClightCallRun program runtime projectionIds) P) P primitives
      functions := by
  intro R closedR both d member body value function mapped arguments state entryState result
    bodyState typed bound execution
  have refined : CallsRefine program runtime projectionIds P functions R :=
    both.imp fun _ _ _ _ _ _ _ ran => ran.1
  by_cases named : ∃ f ∈ tails, d.name = f.callee.declaration.name
  · obtain ⟨f, fMem, same⟩ := named
    obtain rfl := unique f fMem d member same
    have moduleCallee :=
      ModuleCallee.ofSelfTailIn tails checkedProgramInput baseContext_eq functionLookup unique
        primitiveCalls callees primitiveRuns ready fMem
    have ran :=
      moduleCallee.bodyRefines R closedR refined body value function mapped arguments state
        entryState result bodyState typed bound execution
    exact ⟨ClightCallRun.allArguments (bindParams_length_eq_of_some bound)
      (moduleCallee.parameters_length mapped) ran, .inl ⟨_, member, rfl, ran⟩⟩
  · have entriesCallee := callees d member fun f fMem same => named ⟨f, fMem, same⟩
    have ran :=
      entriesCallee.bodyRefines closedR refined (both.imp fun _ _ _ _ _ _ _ ran => ran.2) body
        value function mapped arguments state entryState result bodyState typed bound execution
    exact ⟨ClightCallRun.allArguments (bindParams_length_eq_of_some bound)
      (entriesCallee.parameters_length mapped) ran, .inl ⟨_, member, rfl, ran⟩⟩

end CertiLean.CompCert.V318.Concrete.Runtime
