/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Closure.ObjTagAt
public import CertiLean.Simulation.Concrete.Closure.OwnedCalls

/-!
# The calls of callees that release owned parameters, to the closure blocks

`ClosureOwnedCallsRefine` gives the calls of a module at callees certified by `ClosureCasesReady`
as counted call runs that end at no fact about the closure blocks. This module states them at the
closure heap relation:

* `ClosureOwnedCallsRefineAt`: the calls of `calls` at the generated callees of `P` whose bodies
  are certified by `ClosureCasesReady … paps` at a last index `after callee` (by default the
  closure heap relation), and whose code map points at the emitted C function of every function,
  are call runs of their lowered functions that start and end at the closure heap relation of the
  code map.
* `ClosureOwnedBodiesReturn`: the owned bodies certified at a last index `after callee` are
  simulated to the closure blocks of the code map.
* `ClosureOwnedCallsRefineAt.of_closedCallWith`: the closed calls of a module are
  `ClosureOwnedCallsRefineAt` at every last index whose owned bodies are
  `ClosureOwnedBodiesReturn` (`ClosureCasesReadyOn.closureCountedCallRunWith`).
* `ClosureOwnedCallsRefineAt.of_closedCall`: its instance at the closure heap relation, for a
  module whose closed calls are counted runs at that relation.

All results hold for every program, runtime, module, code map, last index, predicates `keep`,
`tagged` and `shared` and closure applications. Compiler IR → C refinement.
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

/--
`ClosureOwnedBodiesReturn certified program runtime projectionIds P primitives functions code paps
R after`: for every generated callee emitted in the context of the function section of
`certified` at which `code` points at the emitted C function of every function, every owned body
certified by `ClosureOwnedBodyReady … paps` at the last index `after callee`, with return types
ready, is simulated in the model of `primitives` with the calls `R` to the result relation at the
counts and the closure heap relation of `code` (`ClosureCountedRecursive`). These are the owned
bodies of `ClosureCasesReadyOn.closureCountedCallRunWith`.

A definition of the interface, no compilation claim.
-/
def ClosureOwnedBodiesReturn
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    (certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main)
    (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (P : List (Decl .impure))
    (primitives : Runtime.Primitives) (functions : Name → Option Clight.Function)
    (code : Name → Value) (paps : List Name) (R : Source.CallRel (Runtime.model primitives))
    (after :
      GeneratedCallee program runtime → (Name → Value) → BlockAllocation → Runtime.State →
        Memory.State → Prop) : Prop :=
  ∀ (callee : GeneratedCallee program runtime),
    callee.baseContext = resolved.context runtimeBoundary →
    (∀ {f : Name} {info : Direct.FunctionInfo}
      (source :
        PartialApplicationSourceFunction callee.directContext LP64ClightContext.context f info)
      block, (clightModel program runtime).findSymbol source.identifier = some block →
        code f = .pointer block Offset.zero) →
    ∀ {owned borrowed : List FVarId} {body : Code .impure}
      {functionContinuation executionContinuation :
        ClightSemantics.Continuation (clightModel program runtime)}
      {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
      {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
      {sourceJoins : JoinEnv} {result : Runtime.Value} {bodyState : Runtime.State}
      {returnType : Expr},
      ClosureOwnedBodyReady certified program runtime projectionIds P primitives functions callee
          paps owned borrowed body (after callee) →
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
              CountsFit 0 source)
          body

/--
`ClosureOwnedCallsRefineAt certified program runtime projectionIds P primitives functions code
paps calls after`: `ClosureOwnedCallsRefine` at the closure heap relation of `code`, for callees
certified at the last index `after callee` (by default the closure heap relation).

For every generated callee `callee` whose declaration is a declaration of `P` with distinct
parameter names, emitted in the context of the function section of `certified`, at which `code`
maps every function to the block of its emitted C function, and whose body is certified by
`ClosureCasesReady … paps` at the last index `after callee` on the owned locals of the parameters
that `keep` selects, no borrowed local and the locals of the parameters that
`tagged` and `shared` select, every call of `calls` at the callee's name on arguments of its
parameter types, from a state where the arguments that `keep` selects are
`Runtime.ArgumentsReady` at `closures`, the counts are in their range, the arguments that
`tagged` selects are constructor values and the arguments that `shared` selects are
`SharedValues`, where `closures` is `false` when `shared` selects a parameter, keeps the caller's
reads and is a `CountedClightCallRunAbove` of the callee's lowered function from headroom 0 to
headroom 0 from and to the closure heap relation of `code`, whose result has the generated type
of the callee's result type.

A definition of the interface, no compilation claim.
-/
def ClosureOwnedCallsRefineAt
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    (certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main)
    (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (P : List (Decl .impure))
    (primitives : Runtime.Primitives) (functions : Name → Option Clight.Function)
    (code : Name → Value) (paps : List Name)
    (calls : Source.CallRel (Runtime.model primitives))
    (after :
        GeneratedCallee program runtime → (Name → Value) → BlockAllocation → Runtime.State →
          Memory.State → Prop :=
      fun _ code allocation sourceState memory =>
        EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory) : Prop :=
  ∀ (callee : GeneratedCallee program runtime) (keep tagged shared : Param .impure → Bool)
    {closures : Bool},
    callee.declaration ∈ P →
    (callee.declaration.params.toList.map fun param => param.fvarId.name).Nodup →
    callee.baseContext = resolved.context runtimeBoundary →
    (∀ {f : Name} {info : Direct.FunctionInfo}
      (source :
        PartialApplicationSourceFunction callee.directContext LP64ClightContext.context f info)
      block, (clightModel program runtime).findSymbol source.identifier = some block →
        code f = .pointer block Offset.zero) →
    ClosureCasesReady certified program runtime projectionIds P primitives functions callee paps
      ((callee.declaration.params.toList.filter keep).map Param.fvarId) []
      ((callee.declaration.params.toList.filter tagged).map Param.fvarId)
      ((callee.declaration.params.toList.filter shared).map Param.fvarId) callee.code
      (after callee) →
    ∀ {arguments : List Runtime.Value} {state finalState : Runtime.State}
      {result : Runtime.Value},
      calls callee.declaration.name arguments state finalState result →
      ParametersTyped callee.declaration.params.toList arguments →
      CertiLean.Runtime.ArgumentsReady
        (keptArguments keep callee.declaration.params.toList arguments) state closures →
      CountsFit 0 state →
      (∀ value ∈ keptArguments tagged callee.declaration.params.toList arguments,
        ObjectTagDiscriminant state value) →
      CertiLean.Runtime.SharedValues
        (keptArguments shared callee.declaration.params.toList arguments) state →
      (closures = true → ∀ param, shared param = false) →
      (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
        CountedClightCallRunAbove (fun _ _ _ => True)
          (fun allocation sourceState memory =>
            EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
          program runtime projectionIds callee.lowered.function
          (GeneratedValueType · callee.declaration.type) 0 0 arguments state finalState result

namespace ClosureOwnedCallsRefineAt

/--
**The closed calls of a module at callees certified at every last index whose owned bodies return
to the closure blocks refine to the closure blocks (compiler IR → C refinement).**

Let `program` be assembled from `certified` (`checkedProgramInput`), the names of the declarations
of `P` be distinct (`nodup`), no primitive call answer the name of a declaration of `P`
(`primitive`), the closure applications of `primitives` refine the external call of `lean_apply_n`
at `code` and headroom 0 (`applications`) and return objects (`resultsObjects`), and, for every
generated callee emitted in the context of the function section at which `code` points at the
emitted C function of every function, every owned body certified at the last index `after callee`
be simulated, under the closed calls of `P`, to the result relation at the counts and the closure
heap relation of `code` (`leaf`, `ClosureOwnedBodiesReturn`). Then the closed calls of `P` are
`ClosureOwnedCallsRefineAt … code paps … after`: a closed call at the name of a callee is a run of
the callee's body under the closed calls, and `ClosureCasesReadyOn.closureCountedCallRunWith` at
`leaf` is the run.
For every program, runtime, module, code map and last index.
-/
theorem of_closedCallWith
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
    {code : Name → Value} {paps : List Name}
    {after :
      GeneratedCallee program runtime → (Name → Value) → BlockAllocation → Runtime.State →
        Memory.State → Prop}
    (checkedProgramInput : program.input = certified.program)
    (leaf :
      ClosureOwnedBodiesReturn certified program runtime projectionIds P primitives functions code
        paps
        (Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave)
        after)
    (applications : CountedApplicationsRefine runtime projectionIds code primitives.applyClosure 0)
    (resultsObjects :
      ∀ {closureValue : Runtime.Value} {values : List Runtime.Value}
        {state finalState : Runtime.State} {result : Runtime.Value},
        primitives.applyClosure closureValue values state finalState result → result.IsObject)
    (nodup : (P.map (·.name)).Nodup)
    (primitive :
      ∀ name arguments state finalState result,
        primitives.call name arguments state finalState result → ∀ d ∈ P, d.name ≠ name) :
    ClosureOwnedCallsRefineAt certified program runtime projectionIds P primitives functions code
      paps
      (Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
        Source.Model.leave)
      after := by
  intro callee keep tagged shared closures member paramsNodup baseContext_eq codePointers
    ready arguments state finalState result call typed entry fits tags sharedArguments
    sharedClosures
  rcases Source.closedCall_cases call with
    called | ⟨d, mem, named, body, value, entryState, bodyState, binding, execution, rfl⟩
  · exact (primitive _ _ _ _ _ called _ member rfl).elim
  obtain rfl := Source.eq_of_mem_of_name_eq nodup mem member named
  have code_eq : DeclValue.code body = .code callee.code := value.symm.trans callee.value
  injection code_eq with body_eq
  subst body_eq
  have bound :=
    (Source.bindParams_withCall (rt := Runtime.model primitives)
      (Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
        Source.Model.leave) _ _ _).trans binding
  exact
    ⟨fun _ => rfl,
      CountedClightCallRunAboveTo.allArguments (bindParams_length_eq_of_some bound)
        callee.parameters_length
        (ClosureCasesReadyOn.closureCountedCallRunWith (fun _ _ _ => True) checkedProgramInput
          applications resultsObjects callee baseContext_eq codePointers keep tagged shared
          (spines := []) ready (leaf callee baseContext_eq codePointers) entry fits tags
          (fun _ _ _ _ member => nomatch member) nofun sharedArguments sharedClosures paramsNodup
          typed bound execution)⟩

/--
**The closed calls of a module at callees that release owned parameters before closure
applications refine to the closure blocks (compiler IR → C refinement).**

Let `program` be assembled from `certified` (`checkedProgramInput`), the closed calls of the
module `P` over `primitives.call` (`Source.closedCall`) be counted runs at headroom 0 from and to
the closure heap relation of `code` of the functions that `functions` maps, from all the
arguments (`refined`) and from the arguments that the C functions take (`entries`), the names of
the declarations of `P` be distinct (`nodup`), no primitive call answer the name of a declaration
of `P` (`primitive`), and the closure applications of `primitives` refine the external call of
`lean_apply_n` at `code` and headroom 0 (`applications`) and return objects (`resultsObjects`).
Then the closed calls of `P` are `ClosureOwnedCallsRefineAt … code paps`: as for
`ClosureOwnedCallsRefine.of_closedCall`, a closed call at the name of a callee is a run of the
callee's body under the closed calls, and `ClosureCasesReady.closureCountedCallRunAt` at those
calls is the run: `of_closedCallWith` at the default last index, whose owned bodies are
`ClosureOwnedBodyReady.closureCountedRecursiveAt`.
-/
theorem of_closedCall
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
    {code : Name → Value} {paps : List Name}
    (checkedProgramInput : program.input = certified.program)
    (refined :
      CallsRefineAt
        (WithCounts 0 fun allocation sourceState memory =>
          EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
        program runtime projectionIds P functions
        (Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave))
    (entries :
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
          Source.Model.leave))
    (applications : CountedApplicationsRefine runtime projectionIds code primitives.applyClosure 0)
    (resultsObjects :
      ∀ {closureValue : Runtime.Value} {values : List Runtime.Value}
        {state finalState : Runtime.State} {result : Runtime.Value},
        primitives.applyClosure closureValue values state finalState result → result.IsObject)
    (nodup : (P.map (·.name)).Nodup)
    (primitive :
      ∀ name arguments state finalState result,
        primitives.call name arguments state finalState result → ∀ d ∈ P, d.name ≠ name) :
    ClosureOwnedCallsRefineAt certified program runtime projectionIds P primitives functions code
      paps
      (Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
        Source.Model.leave) :=
  of_closedCallWith checkedProgramInput
    (after := fun _ code allocation sourceState memory =>
      EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
    (fun _ baseContext_eq codePointers => fun ready returnsReady =>
      ready.closureCountedRecursiveAt checkedProgramInput (fun _ _ _ _ _ closed => closed)
        applications resultsObjects baseContext_eq refined (fun _ _ => entries) codePointers
        returnsReady)
    applications resultsObjects nodup primitive

end ClosureOwnedCallsRefineAt

end CertiLean.CompCert.V318.Concrete.Runtime
