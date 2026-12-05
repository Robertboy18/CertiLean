/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Closure.LetStep

/-!
# The recursive step of a partial-application let

`ClosureLocatedRecursive site sourceResult code body clightTail root` is `LocatedRecursive … body
clightTail root` at the site `site` (`BodySite`: the primitives, projection identifiers, emitter
context, lowered function, continuations, locals, root world and join environment) with the
further entry premise that the target memory relates every closure object of the source
heap, by `ClosureBlockRelation` with the code map `code`, to the block its address maps to
(`EmbeddedClosureHeapRelation`).

`LocatedEntryRelation.papLetRecursive` extends a `ClosureLocatedRecursive`
simulation of `next` to `let x := pap f ys; next`, where the fixed arguments `ys` are variables
or erased (`lean_box(0)`, with the `lean_box` setting `PapLetBoxSetting` of the function), the
result type is an object type, and every partial application of `f` in the
primitive set allocates the closure of `f` at the arity of the emitted callee (`partialApply`;
`PartialApplication.of_closurePartialApply` gives it for `closurePartialApply globals` when
`globals` records that arity). The step runs the emitted allocation and setter calls
(`PapLetRun`, `PapLetRun.nonempty_resources`), and the located entry, the closure heap relation,
the typing of the source state and the root extension are carried to `next`
(`LocatedEntryRelation.afterPapLet`, `PapLetRun.closureRelation`).
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Simulation
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.RuntimeRefinement
open LeanCodegen.EmitC.ObjectRepresentationReadiness

/--
The site of a recursive simulation of a generated body, in the concrete Clight model of `program`
for the runtime `runtime`: everything a `ClosureLocatedRecursive` simulation fixes besides the
source result, the code map, the body, the Clight tail and the root.

* `primitives`: the primitive set of the source model `Runtime.model primitives`;
* `projectionIds`: the projection-helper identifiers of the state relations;
* `directContext`: the emitter context of the body;
* `lowered`: the lowered C function in which the body sits;
* `functionContinuation`: the continuation of the located entries of that function;
* `executionContinuation`: the continuation under which the simulation runs (that of the enclosing
  statement);
* `targetLocals`: the local environment of the function;
* `rootAllocation`: the block world of the result relation, which every entry world extends;
* `sourceJoins`: the join environment of the source runs.

It holds data only. At `pairWith`'s partial-application let, `pairWith_papLetRecursive` uses the
site `⟨base.withPartialApply pairWithGlobals, projectionIds, pairWithContext, pairWithLowered,
functionContinuation, executionContinuation, targetLocals, rootAllocation, sourceJoins⟩`.
-/
structure BodySite (program : CheckedProgram) (runtime : Runtime.Interface) : Type where
  primitives : LeanCodegen.Runtime.Primitives
  projectionIds : ProjectionHeaderClight.Identifiers
  directContext : Direct.Context
  lowered : ToClight.LoweredFunction
  functionContinuation : ClightSemantics.Continuation (clightModel program runtime)
  executionContinuation : ClightSemantics.Continuation (clightModel program runtime)
  targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)
  rootAllocation : BlockAllocation
  sourceJoins : JoinEnv

/--
`ClosureLocatedRecursive site sourceResult code body clightTail root` holds when, from every
located world-indexed entry of `body` in the generated function `site.lowered` at
`site.functionContinuation`, followed by the Clight statements `clightTail`, with lexical entries
anchored at `root`, whose target memory relates every closure object of the source heap, by
`ClosureBlockRelation` with the code map `code`, to the block its address maps to
(`EmbeddedClosureHeapRelation`), with a source state typed by `site.directContext` and a world
that `site.rootAllocation` extends, every source execution of `body` in `Runtime.model site.primitives`
with result `sourceResult` has a recursive generated-body simulation followed by `clightTail`,
running under `site.executionContinuation`, for the world-indexed result relation rooted at
`site.rootAllocation`, pinned to `sourceResult`. It is `LocatedRecursiveWith` at the fields of
`site` with no root frame and no invariant at the entry premise `EmbeddedClosureHeapRelation`.
-/
def ClosureLocatedRecursive
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    (site : BodySite program runtime)
    (sourceResult : ExecResult (LeanCodegen.Runtime.model site.primitives))
    (code : Name → Value)
    (body : Code .impure)
    (clightTail : List Clight.Statement := [])
    (root : Option LexicalRoot := none) : Prop :=
  LocatedRecursiveWith none none program runtime site.primitives site.projectionIds
    site.directContext site.lowered site.functionContinuation site.executionContinuation
    site.targetLocals site.rootAllocation site.sourceJoins sourceResult
    (ResultRelation program runtime site.primitives site.projectionIds
      site.executionContinuation.callContinuation site.targetLocals site.rootAllocation)
    body clightTail root [fun blockAllocation sourceState targetMemory =>
      EmbeddedClosureHeapRelation blockAllocation.embedding code sourceState.heap targetMemory]

/-- A partial application of `function` in `closurePartialApply globals`, where `globals` gives
`function` the arity `arity`, allocates the closure of `function` at `arity`. -/
theorem _root_.LeanCodegen.Runtime.PartialApplication.of_closurePartialApply
    {globals : LeanCodegen.GlobalInfo} {function : Name} {arity : Nat}
    {fixedArgs : List LeanCodegen.Runtime.Value} {state state' : LeanCodegen.Runtime.State}
    {result : LeanCodegen.Runtime.Value}
    (arityLookup : globals.functionArity function = some arity)
    (application :
      LeanCodegen.Runtime.closurePartialApply globals function fixedArgs state state' result) :
    LeanCodegen.Runtime.PartialApplication function arity fixedArgs state state' result := by
  obtain ⟨n, lookup, -, allocated⟩ := application
  rw [arityLookup, Option.some.injEq] at lookup
  subst lookup
  exact allocated

namespace LocatedEntryRelation

/--
A `let x := pap f ys` whose fixed arguments `ys` are variables or erased (an erased one with the
`lean_box` setting `boxSetting`) and whose result type is an object type (`objectResult`) extends a
`ClosureLocatedRecursive` simulation of its continuation `next`, for the code map `code` of the
emitted callee `callee` of `f`, to the let, with the same Clight tail and root. `setting` gives
the program, runtime and header of the let (`PapLetSetting`), and `partialApply` states that every
partial application of `f` in the primitive set allocates the closure of `f` at the arity of
`callee`. The step runs `x = lean_alloc_closure((void*)f, arity, n)` and the setter calls
`lean_closure_set(x, i, yᵢ)`, after `t = lean_box(0)` for an erased `yᵢ`.
-/
theorem papLetRecursive
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {boundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved boundary
        LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} {site : BodySite program runtime}
    {sourceResult : ExecResult (LeanCodegen.Runtime.model site.primitives)}
    {code : Name → Value} {functionName : Name} {info : Direct.FunctionInfo}
    {declaration : LetDecl .impure} {next : Code .impure} {arguments : Array (Arg .impure)}
    {clightTail : List Clight.Statement} {root : Option LexicalRoot}
    (setting : PapLetSetting certified program runtime site.directContext site.lowered.function)
    (callee : PapLetCallee program runtime site.directContext code functionName info)
    (partialApply :
      ∀ {values : List LeanCodegen.Runtime.Value} {state state' : LeanCodegen.Runtime.State}
        {result : LeanCodegen.Runtime.Value},
        site.primitives.partialApply functionName values state state' result →
          LeanCodegen.Runtime.PartialApplication functionName info.signature.params.size values
            state state' result)
    (valueShape : declaration.value = .pap functionName arguments)
    (objectResult : Direct.isObjectType declaration.type = true)
    (boxSetting :
      Arg.erased ∈ arguments.toList →
        Nonempty (PapLetBoxSetting runtimeHeader site.lowered.function))
    (nextRecursive : ClosureLocatedRecursive site sourceResult code next clightTail root) :
    ClosureLocatedRecursive site sourceResult code (.let declaration next) clightTail root := by
  intro loweringState targetTemps blockAllocation targetMemory sourceState located closures sourceTyped
    rootExtension sourceExecution
  have notTail : Direct.isTailCall site.directContext (.let declaration next) = false := by
    cases next <;> simp [Direct.isTailCall, valueShape]
  obtain ⟨evaluatedState, value, valueStep, nextExecution⟩ :=
    (Exec.let_iff _ _ _ _ _ _).mp sourceExecution
  have papStep :
      EvalLet (LeanCodegen.Runtime.model site.primitives) sourceState declaration.type
        (.pap functionName arguments) evaluatedState value := by
    simpa only [valueShape] using valueStep
  obtain ⟨values, evaluated, application⟩ :=
    (EvalLet.partialApply_iff _ _ _ _ _ _ _).mp papStep
  have allocation := (partialApply application).allocation
  have state_eq :
      evaluatedState =
        (sourceState.allocateClosure functionName info.signature.params.size values).1 := by
    rw [allocation]
  have value_eq :
      value = (sourceState.allocateClosure functionName info.signature.params.size values).2 := by
    rw [allocation]
  subst state_eq value_eq
  obtain ⟨run⟩ :=
    located.exists_papLetRun setting callee valueShape objectResult boxSetting evaluated
      sourceTyped
  have objectEmission :
      Direct.ofImpureType declaration.type = .ok Surface.CType.leanObjectPointer :=
    Direct.ofImpureType_of_isObjectType declaration.type objectResult
  have allocatedTyped :
      SourceStateTyped site.directContext
        (sourceState.allocateClosure functionName info.signature.params.size values).1 :=
    sourceTyped.ofReads (fun _ => rfl)
  have childTyped :
      SourceStateTyped site.directContext
        ((sourceState.allocateClosure functionName info.signature.params.size values).1.write
          declaration.fvarId
          (sourceState.allocateClosure functionName info.signature.params.size values).2) :=
    allocatedTyped.writeEmitted run.destination.localEmission run.destination.typeEmission
      (.heap sourceState.next declaration.type objectEmission)
  obtain ⟨child⟩ :=
    nextRecursive (located.afterPapLet run valueShape) (run.closureRelation closures) childTyped
      (rootExtension.trans (blockAllocation.extend_extends.trans run.extension)) nextExecution
  obtain ⟨resources⟩ := run.nonempty_resources notTail valueStep child.simulation
  exact
    ⟨{
      simulation := resources.toSimulation
      derivation := .successor child.derivation (.ordinaryLet notTail) resources
    }⟩

end LocatedEntryRelation

end LeanCodegen.CompCert.V318.Concrete.Runtime
