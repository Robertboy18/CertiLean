/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Closure.OwnedBody

/-!
# The call of a body that releases owned parameters, to the closure blocks

`ClosureOwnedBodyReady.closureCountedRecursiveAt` simulates a body certified by
`ClosureOwnedBodyReady` at the closure heap relation of a code map `code` to the result relation
at that relation. This module turns it into the call of the generated function whose body is
such a body:

* `ClosureOwnedBodyReady.closureCountedCallRunAt`: from every caller whose memory has the counts
  of the caller state and relates its closure objects to their blocks by `code`, the call of the
  generated function returns with `CountsReady 0` and the closure blocks of the final state, when
  the arguments of the owned parameters are `Runtime.ArgumentsReady` and the counts are in their
  range (`CountsFit 0`).

The results hold for every program, runtime, primitives and code map.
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
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

namespace ClosureOwnedBodyReady

/--
**The counted call of a generated function that releases owned parameters before it applies
closures, to the closure blocks (compiler IR → C refinement).**

Under the premises of `closureCountedRecursiveAt` (`refined` and `entries` at the counts and the
closure heap relation at `code`, `codePointers` at every function), when the body `callee.code` is
certified by `ClosureOwnedBodyReady … paps` at the closure heap relation on the owned locals of the
parameters that `keep` selects and no borrowed local, every terminating run of it,
in the model of `primitives` with the calls `R`, entered with arguments of the parameter types
bound in the frame `Source.Model.enter state` under distinct parameter names, to `result` in
`bodyState`, is a `CountedClightCallRunAbove` of `callee.lowered.function` from headroom 0 to
headroom 0 at the closure heap relation at `code`, from the caller worlds of every `above`, from
the entries of `arguments` at the parameters that are not void (`nonvoidEntries`), from `state` to
`Source.Model.leave state bodyState` with `result`, when the selected arguments are
`Runtime.ArgumentsReady` in `state` (`entry`) and its counts are in their range (`fits`). The
other arguments, closures among them, are unconstrained. It is
`CountedClightCallRunAboveTo.of_closureCountedRecursiveAt` at `closureCountedRecursiveAt`, whose
entry fact is `OwnedLocalsReady.of_bindParamsKept` with `CountsFit` of the bound state, whose heap
is that of `state`.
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
    {code : Name → Value}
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
    {paps : List Name} (keep : Param .impure → Bool)
    (ready :
      ClosureOwnedBodyReady certified program runtime projectionIds P primitives functions callee
        paps ((callee.declaration.params.toList.filter keep).map Param.fvarId) [] callee.code
        (fun code allocation sourceState memory =>
          EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory))
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value}
    (entry :
      CertiLean.Runtime.ArgumentsReady
        (keptArguments keep callee.declaration.params.toList arguments) state true)
    (fits : CountsFit 0 state)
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
  CountedClightCallRunAboveTo.of_closureCountedRecursiveAt callee above
    (primitives := { primitives with call := R })
    (fun _ _ _ _ _ =>
      closureCountedRecursiveAt checkedProgramInput closed applications resultsObjects
        baseContext_eq refined entries codePointers ready callee.returnTypesReady)
    bound
    (SourceStateTyped.of_bindParams callee.parameterTypes typed
      (SourceStateTyped.enter callee.directContext state) bound)
    ⟨CertiLean.Runtime.OwnedLocalsReady.of_bindParamsKept keep nodup bound
        (entry.of_heap_eq (state' := Source.Model.enter state) rfl rfl),
      fits.of_heap_eq (CertiLean.Runtime.State.heap_next_of_bindParams bound).1⟩
    execution

end ClosureOwnedBodyReady

end CertiLean.CompCert.V318.Concrete.Runtime
