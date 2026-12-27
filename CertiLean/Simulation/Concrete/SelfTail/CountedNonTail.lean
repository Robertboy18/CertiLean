/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.SelfTail.Counted

/-!
# Counted self tail recursive bodies with non-tail self calls

A body with self tail calls may also call its own declaration outside a tail position. Such a call
is a C call of the generated function itself, so the call table maps the declaration's name to
that function.

* `SelfTailCallee.countedShapedCallRefinesWith_member`: the claim `CountedShapedCallRefines` of a
  counted shaped body with self tail calls, at a call table that maps the declaration's name to
  the generated function of the callee and whose closed calls of every other name are counted
  runs, at the entry premise `CountsReady 0`.

Its instance at the call table of the module of the declaration and the links of the header is
`Closing.Input.countedShapedCallRefines_of_validateCountedShapedTails_member`.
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
open CertiLean.Simulation.Concrete.Heap

namespace SelfTailCallee

variable {program : CheckedProgram} {runtime : Runtime.Interface}
  {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified :
    Program.Certificate moduleName declarationNames output resolved runtimeBoundary
      LP64ClightContext.context runtimeHeader main}
  {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : CertiLean.Runtime.Primitives}

/--
**The claim of a counted self tail recursive body with non-tail self calls, at a call table that
maps the declaration's name to the generated function (compiler IR → C refinement).** A body of the
generated function of `f` certified by `CountedShapedReadyWith … true` (its `body` arms may make
self tail calls) for the module `[f.callee.declaration]` over `primitives` with the partial
applications at its arity and the function map `functions` of its call table, which maps the
declaration's name to `f.callee.lowered.function` (`mapped`), so that a self call outside a tail
position is a C call of the generated function, and whose closed calls of every other name are
counted runs at headroom 0 (`refined`: every call relation of closed calls of names other than the
declaration's is `CountedCallsRefine` over `functions`), at the parameter shapes of the
declaration under `signature` (`ready`), in a module whose bodies pass the shape check
(`module`), whose primitives preserve the shapes (`primitiveShaped`, `literal`, `boxing`), do
not call the declaration's name (`primitiveCalls`) and keep counted objects counted (`keeps`), and
whose leaves pass the setter check (`guarded`), refines in the model of its closed calls from
every caller memory with the counts (`CountedShapedCallRefines`). By `startRunsAt_of_members` at
the one member `f`, whose property of each call is the counted run of the generated function from
typed shaped arguments below `next` with the result type of the declaration (`ModuleCallRunWith`
of `BothRun`): in the body, a call of the declaration's name is a call of the induction, which
gives this run, and a call of another name is a call of `refined`; the body is
`CountedShapedReadyWith.countedRecursive`, whose self tail calls restart by
`restartAt_of_shapedCalls` at the calls of the induction, and the run of a call is
`CountedClightCallReturn.of_countedReturnRecursive` at the same body under the shaped calls.
-/
theorem countedShapedCallRefinesWith_member (f : SelfTailCallee program runtime)
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : f.callee.baseContext = resolved.context runtimeBoundary)
    {signature : ShapeSignature}
    (literal : CertiLean.Runtime.LiteralRefinement
      (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration]))
      RuntimeLimits.lean64)
    (boxing : CertiLean.Runtime.BoxingRefinement
      (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])))
    (primitiveShaped : CallsShaped [f.callee.declaration] signature
      (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])).call)
    (primitiveCalls : ∀ arguments state finalState result,
      ¬ (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])).call
        f.callee.declaration.name arguments state finalState result)
    (module : ModuleShaped [f.callee.declaration] signature)
    {functions : Name → Option Clight.Function}
    (refined :
      ∀ R : Source.CallRel
          (CertiLean.Runtime.model
            (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration]))),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          name ≠ f.callee.declaration.name ∧
            Source.closedCall
              (rt := CertiLean.Runtime.model
                (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])))
              [f.callee.declaration]
              (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])).call
              Source.Model.enter Source.Model.leave name arguments state finalState result) →
          CountedCallsRefine program runtime projectionIds [f.callee.declaration] functions 0 R)
    (mapped : functions f.callee.declaration.name = some f.callee.lowered.function)
    {leaf : Code .impure → Prop}
    (ready :
      CountedShapedReadyWith certified program runtime projectionIds [f.callee.declaration]
        (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])) functions
        f.callee (signature.locals f.callee.declaration.name) true leaf f.callee.code)
    (keeps : (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])).KeepsCounted)
    (guarded : ∀ code, leaf code → Runtime.setsGuarded true [] [] code = true) :
    CountedShapedCallRefines program runtime projectionIds primitives
      (signature.locals f.callee.declaration.name) f.callee.lowered.function f.callee.declaration
      f.callee.code := by
  have single : ∀ {g}, g ∈ [f] → g = f := fun member => List.mem_singleton.1 member
  have resultTyped :
      ∀ {result}, ModuleResultTyped [f.callee.declaration] f.callee.declaration.name result →
        GeneratedValueType result f.callee.declaration.type := fun typed => by
    obtain ⟨d, member, _, generated⟩ := typed ⟨_, List.mem_cons_self, rfl⟩
    rwa [List.mem_singleton.1 member] at generated
  have knot :=
    startRunsAt_of_members [f]
      (fun _ member _ gMember _ => by rw [List.mem_singleton.1 member, single gMember])
      (fun _ gMember => by rw [single gMember]; exact primitiveCalls)
      (KeepsJump.up (CountsReady.keepsJump 0)) (frameType := fun _ => default)
      (pre := fun _ _ _ => True)
      (invariant := fun _ => HeapInvariant (signature.locals f.callee.declaration.name))
      (Q := fun _ arguments state finalState result =>
        ParametersTyped f.callee.declaration.params.toList arguments →
        ParametersShaped (signature.locals f.callee.declaration.name) state.heap
            f.callee.declaration.params.toList arguments →
        state.HeapBelowNext →
        ModuleCallRunWith
          (BothRun
            (fun function resultTyped arguments state finalState result =>
              CountedClightCallRun program runtime projectionIds function resultTyped 0 0
                arguments state finalState result)
            [f.callee.declaration])
          [f.callee.declaration] functions f.callee.declaration.name arguments state finalState
          result)
      (restricted := shapedCalls [f.callee.declaration] signature)
      (fun R closedR g gMember _ _ _ _ _ shaped below bound execution => by
        obtain rfl := single gMember
        exact HeapInvariant.exec_shapedCalls
          (primitives :=
            { primitives.withPartialApply (GlobalInfo.ofDecls [g.callee.declaration]) with
              call := R })
          (result := signature.result g.callee.declaration.name) literal ⟨boxing.box, boxing.unbox⟩
          (CallsShaped.mono closedR (closedCall_callsShaped literal boxing primitiveShaped module))
          execution (module _ (List.mem_singleton.mpr rfl) _ g.callee.value)
          (HeapInvariant.bindParams_enter (shaped _ (List.mem_singleton.mpr rfl) rfl) below bound))
      (fun _ gMember _ _ _ shaped below _ bound => by
        obtain rfl := single gMember
        exact HeapInvariant.bindParams_enter (shaped _ (List.mem_singleton.mpr rfl) rfl) below
          bound)
      (relation := fun R continuation targetLocals rootAllocation =>
        CountedResultRelation program runtime
          { primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration]) with
            call := shapedCalls [f.callee.declaration] signature R }
          projectionIds continuation targetLocals rootAllocation 0)
      (fun related => by
        obtain ⟨targetValue, finalMemory, target_eq, -, finalAllocation, extension, finalRelation,
            counts, valueRelated⟩ := CountedResultRelation.exists_returning related
        exact ⟨targetValue, finalMemory, target_eq, finalAllocation, extension, finalRelation,
          counts, valueRelated⟩)
      (fun R closedR runs g gMember => by
        obtain rfl := single gMember
        have both :
            CallsRefineWith
              (BothRun
                (fun function resultTyped arguments state finalState result =>
                  CountedClightCallRun program runtime projectionIds function resultTyped 0 0
                    arguments state finalState result)
                [g.callee.declaration])
              [g.callee.declaration] functions
              (shapedCalls [g.callee.declaration] signature R) := by
          intro name arguments state finalState result typed function lookup
          by_cases same : name = g.callee.declaration.name
          · subst same
            exact (runs _ _ _ _ _ typed.2.1 g List.mem_cons_self rfl trivial).1
              (typed.1 _ List.mem_cons_self rfl) (typed.2.2.1 _ List.mem_cons_self rfl)
              typed.2.2.2 function lookup
          · obtain ⟨reads, ran⟩ :=
              refined
                (fun name arguments state finalState result =>
                  name ≠ g.callee.declaration.name ∧
                    shapedCalls [g.callee.declaration] signature R name arguments state finalState
                      result)
                (fun _ _ _ _ _ call => ⟨call.1, closedR _ _ _ _ _ call.2.1⟩)
                name arguments state finalState result ⟨typed.1, same, typed.2⟩ function lookup
            exact ⟨reads, ran, .inr ⟨fun d member named =>
              same (by rw [← named, List.mem_singleton.1 member]), ran⟩⟩
        have counted :
            CountedCallsRefine program runtime projectionIds [g.callee.declaration] functions 0
              (shapedCalls [g.callee.declaration] signature R) :=
          CallsRefineWith.imp
            (run' := fun _ function resultTyped arguments state finalState result =>
              CountedClightCallRun program runtime projectionIds function resultTyped 0 0
                arguments state finalState result)
            both fun _ _ _ _ _ _ _ ran => ran.1
        have entries :
            CountedCallsRefineEntries program runtime projectionIds [g.callee.declaration]
              functions 0 (shapedCalls [g.callee.declaration] signature R) :=
          CallsRefineWith.imp
            (run' := fun name =>
              EntriesRun
                (fun function resultTyped arguments state finalState result =>
                  CountedClightCallRun program runtime projectionIds function resultTyped 0 0
                    arguments state finalState result)
                [g.callee.declaration] name)
            both fun _ _ _ _ _ _ _ ran => ran.2
        refine ⟨fun reserved rootMemory _ _ _ _ _ allocated =>
            ready.countedRecursive checkedProgramInput baseContext_eq counted entries
              (fun _ _ _ _ _ call => closedR _ _ _ _ _ call.1)
              (keeps.closedCall fun _ _ _ _ _ call => closedR _ _ _ _ _ call.1) guarded
              g.callee.returnTypesReady allocated
              (fun _ _ argumentArray resultId =>
                g.restartAt_of_shapedCalls (KeepsJump.up (CountsReady.keepsJump 0))
                  (fun _ _ _ held => held _ List.mem_cons_self)
                  (fun _ _ _ _ _ call shaped below same =>
                    (runs _ _ _ _ _ call g List.mem_cons_self same trivial).2 reserved rootMemory
                      shaped below same)
                  (fun extension related counts valueRelated =>
                    ⟨rfl, _, extension, related, counts, valueRelated⟩)
                  argumentArray resultId), ?_⟩
        intro arguments state entryState result bodyState _ bound execution typed shaped below
          function lookup
        cases Option.some.inj (lookup.symm.trans mapped)
        have restricted :=
          HeapInvariant.exec_shapedCalls
            (primitives :=
              { primitives.withPartialApply (GlobalInfo.ofDecls [g.callee.declaration]) with
                call := R })
            (result := signature.result g.callee.declaration.name) literal
            ⟨boxing.box, boxing.unbox⟩
            (CallsShaped.mono closedR
              (closedCall_callsShaped literal boxing primitiveShaped module))
            execution (module _ (List.mem_singleton.mpr rfl) _ g.callee.value)
            (HeapInvariant.bindParams_enter shaped below bound)
        have returned :=
          CountedClightCallReturn.of_countedReturnRecursive g.callee
            (primitives :=
              { primitives.withPartialApply (GlobalInfo.ofDecls [g.callee.declaration]) with
                call := shapedCalls [g.callee.declaration] signature R })
            (fact := HeapInvariant (signature.locals g.callee.declaration.name))
            (fun _ allocated _ reserved rootMemory => by
              intro valid avoids frontier unreserved _ _ _ _ _ located counts holds typed
                extension preserved run
              exact
                ready.countedRecursive checkedProgramInput baseContext_eq counted entries
                  (fun _ _ _ _ _ call => closedR _ _ _ _ _ call.1)
                  (keeps.closedCall fun _ _ _ _ _ call => closedR _ _ _ _ _ call.1) guarded
                  g.callee.returnTypesReady allocated
                  (fun _ _ argumentArray resultId =>
                    g.restartAt_of_shapedCalls (KeepsJump.up (CountsReady.keepsJump 0))
                      (fun _ _ _ held => held _ List.mem_cons_self)
                      (fun _ _ _ _ _ call shaped below same =>
                        (runs _ _ _ _ _ call g List.mem_cons_self same trivial).2 reserved
                          rootMemory shaped below same)
                      (fun extension related counts valueRelated =>
                        ⟨rfl, _, extension, related, counts, valueRelated⟩)
                      argumentArray resultId)
                  valid avoids frontier unreserved located counts typed holds extension preserved
                  run)
            ((Source.bindParams_withCall
              (rt := CertiLean.Runtime.model
                (primitives.withPartialApply (GlobalInfo.ofDecls [g.callee.declaration])))
              (shapedCalls [g.callee.declaration] signature R) _ _ _).trans bound)
            (SourceStateTyped.of_bindParams g.callee.parameterTypes typed
              (SourceStateTyped.enter _ _) bound)
            (HeapInvariant.bindParams_enter shaped below bound) restricted
        have moduleTyped :
            ∀ {result}, GeneratedValueType result g.callee.declaration.type →
              ModuleResultTyped [g.callee.declaration] g.callee.declaration.name result :=
          fun generated _ => ⟨_, List.mem_cons_self, rfl, generated⟩
        exact ⟨fun _ => rfl,
          ((returned.allArguments (bindParams_length_eq_of_some bound)
            g.callee.parameters_length).callRun).mono moduleTyped (Nat.le_refl _) (Nat.le_refl _),
          .inl ⟨_, List.mem_cons_self, rfl,
            returned.callRun.mono moduleTyped (Nat.le_refl _) (Nat.le_refl _)⟩⟩)
  intro arguments state entryState bodyState result typedArguments shaped bound execution
  refine CountedClightCallRun.of_heapBelowNext fun below => ?_
  have closed :=
    Source.closedCall_body
      (rt := CertiLean.Runtime.model
        (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])))
      (prim := (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])).call)
      (enter := Source.Model.enter) (leave := Source.Model.leave)
      (List.mem_singleton.mpr rfl) f.callee.value
      ((Source.bindParams_withCall
        (rt := CertiLean.Runtime.model
          (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])))
        (primitives.closeCalls [f.callee.declaration]).call _ _ _).symm.trans bound)
      execution
  obtain ⟨_, ran, _⟩ :=
    (knot _ _ _ _ _ closed f List.mem_cons_self rfl trivial).1 typedArguments shaped below _ mapped
  exact ran.mono resultTyped (Nat.le_refl _) (Nat.le_refl _)

end SelfTailCallee

end CertiLean.CompCert.V318.Concrete.Runtime
