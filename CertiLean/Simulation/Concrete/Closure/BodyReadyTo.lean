/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Closure.BodyReady
import CertiLean.Simulation.Concrete.Closure.Signatures
import CertiLean.Simulation.Concrete.Closure.Return
import CertiLean.Runtime.Contract.CountedReturnAt

/-!
# Certified bodies that apply closures, to the closure blocks after the return

`ClosureBodyReady.closureCountedRecursiveTo`: every body certified by `ClosureBodyReady` has a
`ClosureCountedRecursive` simulation to the result relation at the counts and the closure heap
relation at `code` (`ResultRelationAt (WithCounts 0 …)`): a caller whose memory holds the closure
blocks of its source heap holds them again after the return. It is
`ClosureBodyReadyOn.guardedRecursive` at `after :=` the closure heap relation, whose laws are
`EmbeddedClosureHeapRelation.tieKeeps` (`Closure/Return.lean`), from the facts of the setter check
at the entry. Both tails, the counted tail and the body after a call, are
`CalleeBodyReadyWith.closureReturnAtGuarded`: every counted certified body to the closure blocks
after the return at the facts of the setter check,
`CalleeBodyReadyWith.countedReturnRecursiveAtGuarded` (`Runtime/Contract/CountedReturnAt.lean`) at
the closure heap relation; `CalleeBodyReadyWith.closureReturnAt` is its form at the fact `True`
for a body that passes the setter check. The further laws of the closure heap relation are
`EmbeddedClosureHeapRelation.keepsIncrementZero`, `.keepsReplaceStore` and `.keepsPreserveTarget`
(`Closure/Counts.lean`), the transport of the relation across a box, which adds no closure object
(`Runtime.BoxEvaluation.closure_lookup`), `EmbeddedClosureHeapRelation.replaceObject` for a tag
update and an object store, and `PapLetRun.closureRelation` for a partial application, whose step
runs at `code`: `code` sends every function to the block of its emitted C function
(`codePointers`).

`CountedClightCallRunAboveTo.of_closureCountedRecursiveAt` turns such a simulation of a callee's
body into its call run from the callers that hold the closure blocks back to such callers
(`CountedClightCallRunAbove … closureRel`), and `ClosureBodyReady.closureCountedCallRunAt` is that
call run for every body certified by `ClosureBodyReady`: the run that `ClosureCallsRefineTo` at the
closure heap relation asks of a callee whose body applies closures.
`ClosureSignaturesAt.closureCallsRefineAt` gives that premise for the closed calls of a module
(`ClosureSignaturesAt.closureCallsRefineTo` at the closure heap relation), when the counted calls
of the module return the closure blocks too. The results hold for every program, runtime and
callee and are operational refinement statements (claim level (1)).
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Correspondence
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/--
**The counted call of a generated function whose body applies closures, to the closure blocks.**

Let `callee` be a generated function whose body `callee.code` has a `ClosureCountedRecursive`
simulation called with `stop`, at `code`, headroom `headroom` and fact `fact`, to the result
relation at `CountsReady finalHeadroom` and the closure heap relation at `code`
(`ResultRelationAt (WithCounts finalHeadroom …)`, framed by the `reserved` blocks of the root
memory and the declaration's result type), for every entry locals allocated by the function entry
of `callee.lowered.function`, root world, `reserved` blocks and root memory, of the source run to
`.returned result bodyState`. When `bindParams` binds the parameters of `callee.declaration` to
`arguments` in the frame `Source.Model.enter state`, giving a source state typed by the body's
context that satisfies `fact`, and the body runs from it to `result` in `bodyState`, the Clight
function `callee.lowered.function` has, from the caller worlds of every `above`, a
`CountedClightCallRunAbove` from `headroom` to `finalHeadroom` at the closure heap relation, from
the arguments that its C definition takes (`nonvoidEntries`), from `state` to
`Source.Model.leave state bodyState` with `result`: from every caller memory with the counts and
the closure blocks of `state` at `code`, to a memory with `CountsReady finalHeadroom` and the
closure blocks of the final state (leaving the frame keeps the heap). It is
`CountedClightCallRunAboveTo.of_closureCountedRecursiveOn` at `extra := []` and `after :=` the
closure heap relation. This holds for every declaration.
-/
theorem CountedClightCallRunAboveTo.of_closureCountedRecursiveAt
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (callee : GeneratedCallee program runtime)
    {primitives : Runtime.Primitives} {code : Name → Value}
    {headroom finalHeadroom : Nat} {fact : Runtime.State → Prop}
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value}
    (above : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (recursive :
      ∀ (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)),
        ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
            callee.lowered.function entryLocals →
        ∀ (rootAllocation : BlockAllocation) (reserved : Block → Prop) (rootMemory : Memory.State),
          ClosureCountedRecursive program runtime primitives projectionIds
            callee.directContext callee.lowered .stop .stop entryLocals rootAllocation reserved
            rootMemory JoinEnv.empty (.returned result bodyState)
            (FramedResultRelation reserved rootMemory callee.declaration.type
              (ResultRelationAt
                (WithCounts finalHeadroom fun allocation sourceState memory =>
                  EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
                program runtime primitives projectionIds .stop entryLocals rootAllocation))
            code headroom fact callee.code)
    (bound :
      bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (entryFact : fact entryState)
    (execution :
      Exec (Runtime.model primitives) JoinEnv.empty entryState callee.code
        (.returned result bodyState)) :
    CountedClightCallRunAbove above
      (fun allocation sourceState memory =>
        EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
      program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type) headroom finalHeadroom
      (nonvoidEntries callee.declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result := by
  intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary aboveHolds relation counts closures valid related casted
  exact CountedClightCallRunAboveTo.of_closureCountedRecursiveOn callee above (extra := [])
    (after := fun allocation sourceState memory =>
      EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
    (fun entryLocals entry rootAllocation reserved rootMemory =>
      recursive entryLocals entry rootAllocation reserved rootMemory)
    (fun _ _ target resultRelated => by
      cases target with
      | returning resultValue returnContinuation finalMemory =>
          obtain ⟨rfl, -⟩ := resultRelated.1
          obtain ⟨finalAllocation, extension, finalRelation, valueRelated, finalCounts,
              finalClosures⟩ := resultRelated.2 _ _ _ _ _ rfl rfl
          exact
            ⟨resultValue, finalMemory, finalAllocation, rfl, extension, finalRelation,
              ⟨fun address object lookup => finalCounts address object lookup, finalClosures⟩,
              valueRelated⟩
      | _ => cases resultRelated.1)
    (fun _ member => nomatch member) (fun _ member => nomatch member) bound typed entryFact
    execution reserved allocation memory argumentValues caller callerLocals callerTemps
    continuation temporary aboveHolds relation counts ⟨closures, fun _ member => nomatch member⟩
    valid related casted

section

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified :
    Program.Certificate moduleName declarationNames output resolved
      runtimeBoundary LP64ClightContext.context runtimeHeader main}
  {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
  {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}

/--
**A counted certified body, to the closure blocks after the return, at the facts of the setter
check.**

Let `callee` be a generated function of the module `P` in the checked program `program` assembled
from `certified` (`checkedProgramInput`), emitted in the context of the function section `resolved`
(`baseContext_eq`), and `R` a call relation contained in the closed calls of `P` over `primitives`
whose typed calls are runs at headroom 0 from the callers whose memory holds the closure blocks of
the source heap at `code` back to such callers (`refined`, and `entries` for the calls of other
declarations of the module from the arguments that their C functions take). Let `code` map every
function to the block of its emitted C function (`codePointers`). Then every body certified by
`CalleeBodyReadyAt … counted []`, for either value of `counted`, whose returns have the
representation of `returnType`, has a simulation in `callee.lowered` over the primitives with
calls `R` at the entry premises `CountsReady 0`, the facts `Q → GuardedAt calls sourceJoins state
body` of the setter check and the closure heap relation at `code`, to
the result relation at headroom 0 and the closure heap relation framed by the `reserved` blocks of
the root memory and `returnType`, for every returned source result, at every function and
execution continuation, entry locals, root world, `reserved` blocks, root memory and join
environment, for every proposition `Q` under which the primitives with calls `R` keep counted
objects counted (`keepsOf`, calls and closure applications too at `calls = true`) and which holds
when the body is counted (`qOf`). It is `CalleeBodyReadyWith.countedReturnRecursiveAtGuarded` at
the closure heap relation,
whose laws are `EmbeddedClosureHeapRelation.tieKeeps`, `.keepsIncrementZero`, `.keepsReplaceStore`
and `.keepsPreserveTarget`, the transport across a box (`Runtime.BoxEvaluation.closure_lookup`),
`EmbeddedClosureHeapRelation.replaceObject` for a tag update and an object store, and
`PapLetRun.closureRelation` for a partial application.
-/
theorem CalleeBodyReadyWith.closureReturnAtGuarded
    {callee : GeneratedCallee program runtime}
    {code : Name → Value}
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {R : Source.CallRel (Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name arguments state finalState result)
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
    {calls : Bool}
    {Q : Prop}
    (keepsOf : Q → ({ primitives with call := R } : Runtime.Primitives).KeepsCountedAt calls)
    {counted : Bool}
    (qOf : counted = true → Q)
    {body : Code .impure}
    (ready :
      CalleeBodyReadyAt certified program runtime projectionIds P primitives functions callee
        counted [] body)
    {returnType : Expr}
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType body)
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {result : Runtime.Value}
    {bodyState : Runtime.State} :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
      { primitives with call := R } projectionIds callee.directContext callee.lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      (.returned result bodyState)
      (FramedResultRelation reserved rootMemory returnType
        (ResultRelationAt
          (WithCounts 0 fun allocation sourceState memory =>
            EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
          program runtime { primitives with call := R } projectionIds
          executionContinuation.callContinuation targetLocals rootAllocation))
      body
      (entryPremises :=
        [CountsReady 0, fun _ sourceState _ => Q → Runtime.GuardedAt calls sourceJoins sourceState body,
          fun allocation sourceState memory =>
            EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory]) := by
  refine
    CalleeBodyReadyWith.countedReturnRecursiveAtGuarded checkedProgramInput baseContext_eq closed
      keepsOf (EmbeddedClosureHeapRelation.tieKeeps projectionIds code)
      (EmbeddedClosureHeapRelation.keepsIncrementZero code)
      (EmbeddedClosureHeapRelation.keepsReplaceStore code)
      (EmbeddedClosureHeapRelation.keepsPreserveTarget code) ?_ ?_ ?_
      (fun _ _ _ papCallee =>
        ⟨code, codePointers papCallee.source, fun _ _ _ _ _ run holds => by
          rw [CertiLean.Runtime.State.write_heap]
          exact run.closureRelation holds⟩)
      refined entries (by decide) (Nat.le_refl 0) (fun _ => rfl) qOf ready returnsReady
      (statics := ⟨[], fun _ => .tagged 0⟩) (value := fun _ => .tagged 0)
      (fun _ member => nomatch member) (fun member => nomatch member)
      (fun _ member => nomatch member) (fun _ member => nomatch member)
      (fun _ member => nomatch member)
  · intro _ _ _ _ _ _ _ _ _ _ holds relation extension preservation box
      address object function arity fixedArgs lookup payload
    exact
      (holds.transport (fun _ _ found => relation.heapAddressBelow found) extension
          preservation)
        address object function arity fixedArgs (box.closure_lookup lookup payload) payload
  · intro _ _ _ _ _ _ _ _ holds relation step _ others
    cases step with
    | constructor lookup payload =>
        exact EmbeddedClosureHeapRelation.replaceObject relation.runtime lookup
          ⟨_, _, _, payload⟩ others holds
  · intro _ _ _ _ _ _ _ _ _ _ holds relation step _ _ others
    cases step with
    | constructor lookup payload =>
        refine EmbeddedClosureHeapRelation.replaceObject relation.runtime lookup ?_ others holds
        simp [CertiLean.Runtime.HeapObject.withObjectField, payload]

/--
**A counted certified body, to the closure blocks after the return.**

Let `callee` be a generated function of the module `P` in the checked program `program` assembled
from `certified` (`checkedProgramInput`), emitted in the context of the function section `resolved`
(`baseContext_eq`), and `R` a call relation contained in the closed calls of `P` over `primitives`
whose typed calls are runs at headroom 0 from the callers whose memory holds the closure blocks of
the source heap at `code` back to such callers (`refined`, and `entries` for the calls of other
declarations of the module from the arguments that their C functions take). Let `code` map every
function to the block of its emitted C function (`codePointers`). Then every body certified by
`CalleeBodyReadyAt … counted []`, for either value of `counted`, whose returns have the
representation of `returnType`, has a simulation in `callee.lowered` over the primitives with
calls `R` at the entry premises `CountsReady 0`, `True` and the closure heap relation at `code`, to
the result relation at headroom 0 and the closure heap relation framed by the `reserved` blocks of
the root memory and `returnType`, for every returned source result, at every function and
execution continuation, entry locals, root world, `reserved` blocks, root memory and join
environment, when the primitives with calls `R` keep counted objects counted at a counted body
(`keepsCounted`, calls and closure applications too at `calls = true`) and a counted body passes
the setter check from no facts (`guarded`). It is `CalleeBodyReadyWith.closureReturnAtGuarded` at
`Q := counted = true`, whose facts hold at the entry (`LocatedRecursiveWith.of_setsGuarded`).
-/
theorem CalleeBodyReadyWith.closureReturnAt
    {callee : GeneratedCallee program runtime}
    {code : Name → Value}
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {R : Source.CallRel (Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name arguments state finalState result)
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
    {counted : Bool}
    {body : Code .impure}
    (ready :
      CalleeBodyReadyAt certified program runtime projectionIds P primitives functions callee
        counted [] body)
    {calls : Bool}
    (keepsCounted :
      counted = true → ({ primitives with call := R } : Runtime.Primitives).KeepsCountedAt calls)
    (guarded : counted = true → Runtime.setsGuarded calls [] [] body = true)
    {returnType : Expr}
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType body)
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {result : Runtime.Value}
    {bodyState : Runtime.State} :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
      { primitives with call := R } projectionIds callee.directContext callee.lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      (.returned result bodyState)
      (FramedResultRelation reserved rootMemory returnType
        (ResultRelationAt
          (WithCounts 0 fun allocation sourceState memory =>
            EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
          program runtime { primitives with call := R } projectionIds
          executionContinuation.callContinuation targetLocals rootAllocation))
      body
      (entryPremises :=
        [CountsReady 0, fun _ _ _ => True,
          fun allocation sourceState memory =>
            EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory]) :=
  LocatedRecursiveWith.of_setsGuarded guarded
    (CalleeBodyReadyWith.closureReturnAtGuarded checkedProgramInput baseContext_eq closed refined
      entries codePointers keepsCounted id ready returnsReady)

namespace ClosureBodyReady

/--
**The simulation of a certified body that applies closures, to the closure blocks.**

Let `callee` be a generated function of the module `P` in the checked program `program` assembled
from `certified` (`checkedProgramInput`), emitted in the context of the function section
`resolved` (`baseContext_eq`), `R` a call relation contained in the closed calls of `P` over
`primitives` whose typed calls are runs at headroom 0 from the callers whose memory holds the
closure blocks of the source heap at `code` back to such callers (`refined`, and `entries` for the
calls of other declarations of the module from the arguments that their C functions take), and
whose typed calls of the functions that `closures` maps are such call runs (`ClosureCallsRefineTo
… closures code … R` at the closure heap relation). Let every source closure application of
`primitives` refine the external call of `lean_apply_n` at headroom 0 (`applications`) and return
an object (`resultsObjects`), and let `code` map every function to the block of its emitted C
function (`codePointers`). Then every body certified by `ClosureBodyReady … paps closures` whose
returns have the representation of `returnType` has a `ClosureCountedRecursive` simulation in
`callee.lowered` over the primitives with calls `R`, at `code`, headroom 0 and the fact `True`, to
the result relation at headroom 0 and the closure heap relation at `code` framed by the `reserved`
blocks of the root memory and `returnType`, for every returned source result, at every function
and execution continuation, entry locals, root world, `reserved` blocks, root memory and join
environment. It is `ClosureBodyReadyOn.guardedRecursive` with the tails
`CalleeBodyReadyWith.closureReturnAtGuarded` at `calls := false` and `Q := True`, from the facts of
the setter check at the entry (`ClosureLeafReady`).
-/
theorem closureCountedRecursiveTo
    {callee : GeneratedCallee program runtime}
    {paps : List Name}
    {closures : Name → Option Clight.Function}
    {code : Name → Value}
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {R : Source.CallRel (Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name arguments state finalState result)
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
    (closureRefined :
      ClosureCallsRefineTo program runtime projectionIds P closures code
        (fun allocation sourceState memory =>
          EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
        R)
    (applications : CountedApplicationsRefine runtime projectionIds code primitives.applyClosure 0)
    (resultsObjects :
      ∀ {closureValue : Runtime.Value} {values : List Runtime.Value}
        {state finalState : Runtime.State} {result : Runtime.Value},
        primitives.applyClosure closureValue values state finalState result → result.IsObject)
    (codePointers :
      ∀ {f : Name} {info : Direct.FunctionInfo}
        (source :
          PartialApplicationSourceFunction callee.directContext LP64ClightContext.context f info)
        block, (clightModel program runtime).findSymbol source.identifier = some block →
          code f = .pointer block Offset.zero)
    {body : Code .impure}
    (ready :
      ClosureBodyReady certified program runtime projectionIds P primitives functions callee
        paps closures body)
    {returnType : Expr}
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType body)
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {result : Runtime.Value}
    {bodyState : Runtime.State} :
    ClosureCountedRecursive program runtime { primitives with call := R } projectionIds
      callee.directContext callee.lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory sourceJoins (.returned result bodyState)
      (FramedResultRelation reserved rootMemory returnType
        (ResultRelationAt
          (WithCounts 0 fun allocation sourceState memory =>
            EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
          program runtime { primitives with call := R } projectionIds
          executionContinuation.callContinuation targetLocals rootAllocation))
      code 0 (fun _ => True) body :=
  have keeps : ({ primitives with call := R } : Runtime.Primitives).KeepsCountedSteps :=
    ready.2.2.withCalls R primitives.applyClosure
  LocatedEntryRelation.ClosureCountedRecursive.strengthen
    (ClosureBodyReadyOn.guardedRecursive checkedProgramInput baseContext_eq
      (EmbeddedClosureHeapRelation.tieKeeps projectionIds code) closureRefined applications
      resultsObjects (fun _ => codePointers) keeps
      (fun nextReady nextReturns => by
        unfold ClosureCountedRecursive ClosureCountedRecursiveWith
        exact
          LocatedRecursiveWith.of_entryPremises_imp
            (fun _ _ _ held premise member => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at member
              rcases member with rfl | rfl | rfl
              · exact held _ (.head _)
              · exact fun _ => held _ (.tail _ (.head _))
              · exact held _ (.tail _ (.tail _ (.head _))))
            (CalleeBodyReadyWith.closureReturnAtGuarded checkedProgramInput baseContext_eq closed
              refined entries codePointers (calls := false) (Q := True) (fun _ => keeps)
              (fun _ => trivial) nextReady nextReturns))
      (fun nextReady nextReturns =>
        CalleeBodyReadyWith.closureReturnAtGuarded checkedProgramInput baseContext_eq closed
          refined entries codePointers (calls := false) (Q := True) (fun _ => keeps)
          (fun _ => trivial) nextReady nextReturns)
      ready.1 returnsReady)
    fun _ _ => ⟨[], [], trivial, ready.2.1, fun _ absent => nomatch absent⟩

/--
**The counted call of a generated function whose body applies closures, to the closure blocks
(claim level (1)).**

Under the premises of `closureCountedRecursiveTo`, every terminating run of the body `callee.code`
certified by `ClosureBodyReady`, in the model of `primitives` with the calls `R`, entered with
arguments of the parameter types bound in the frame `Source.Model.enter state`, to `result` in
`bodyState`, is a `CountedClightCallRunAbove` of `callee.lowered.function` from headroom 0 to
headroom 0 at the closure heap relation at `code`, from the caller worlds of every `above`, from
the entries of `arguments` at the parameters that are not void (`nonvoidEntries`), from `state` to
`Source.Model.leave state bodyState` with `result`, which has the generated type of the
declaration's result type: from every caller whose memory has the counts of `state` and relates
its closure objects to their blocks by `code`, the call returns with `CountsReady 0` and the
closure blocks of the final state. It is `CountedClightCallRunAboveTo.of_closureCountedRecursiveAt`
at `closureCountedRecursiveTo`: the run that `ClosureCallsRefineTo` at the closure heap relation
asks of a callee whose body applies closures.
-/
theorem closureCountedCallRunAt
    {paps : List Name} {closures : Name → Option Clight.Function}
    (above : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (checkedProgramInput : program.input = certified.program)
    {R : Source.CallRel (Runtime.model primitives)} {code : Name → Value}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name arguments state finalState result)
    (refined :
      CallsRefineAt
        (WithCounts 0 fun allocation sourceState memory =>
          EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
        program runtime projectionIds P functions R)
    (callee : GeneratedCallee program runtime)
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
    (closureRefined :
      ClosureCallsRefineTo program runtime projectionIds P closures code
        (fun allocation sourceState memory =>
          EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
        R)
    (applications : CountedApplicationsRefine runtime projectionIds code primitives.applyClosure 0)
    (resultsObjects :
      ∀ {closureValue : Runtime.Value} {values : List Runtime.Value}
        {state finalState : Runtime.State} {result : Runtime.Value},
        primitives.applyClosure closureValue values state finalState result → result.IsObject)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    (codePointers :
      ∀ {f : Name} {info : Direct.FunctionInfo}
        (source :
          PartialApplicationSourceFunction callee.directContext LP64ClightContext.context f info)
        block, (clightModel program runtime).findSymbol source.identifier = some block →
          code f = .pointer block Offset.zero)
    (ready :
      ClosureBodyReady certified program runtime projectionIds P primitives functions callee
        paps closures callee.code)
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value}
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
    (primitives := { primitives with call := R }) (fact := fun _ => True)
    (fun _ _ _ _ _ =>
      ready.closureCountedRecursiveTo checkedProgramInput baseContext_eq closed refined entries
        closureRefined applications resultsObjects codePointers callee.returnTypesReady)
    bound
    (SourceStateTyped.of_bindParams callee.parameterTypes typed
      (SourceStateTyped.enter callee.directContext state) bound)
    trivial execution

end ClosureBodyReady

/--
**The closed calls of a module whose callees apply closures, to the closure blocks.**

For the callees of `ClosureSignaturesAt`, let the typed closed calls of the module `P` over
`primitives.call` be runs at headroom 0 of the functions that `functions` maps from the callers
whose memory holds the closure blocks of the source heap at `code` back to such callers
(`refined`, and `entries` from the arguments that the C functions take), and let `code` map every
function to the block of its emitted C function in the context of every callee (`codePointers`).
Then the typed closed calls of the functions that `closures` maps are call runs from headroom 0 to
headroom 0 from such callers back to such callers (`ClosureCallsRefineTo` at the closure heap
relation): `ClosureSignaturesAt.closureCallsRefineTo` at the closure heap relation, with the run
of a callee's body `ClosureBodyReady.closureCountedCallRunAt`.
-/
theorem ClosureSignaturesAt.closureCallsRefineAt
    {counted : Bool} {closures : Name → Option Clight.Function} {code : Name → Value}
    {paps : List Name} {signatures : Name → Option (CallSignature program runtime)}
    {callees : Name → Option (GeneratedCallee program runtime)}
    (readies :
      ClosureSignaturesAt certified program runtime projectionIds P primitives functions counted
        closures code paps signatures callees)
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
    (codePointers :
      ∀ {name callee}, callees name = some callee →
        ∀ {f : Name} {info : Direct.FunctionInfo}
          (source :
            PartialApplicationSourceFunction callee.directContext LP64ClightContext.context f info)
          block, (clightModel program runtime).findSymbol source.identifier = some block →
            code f = .pointer block Offset.zero) :
    ClosureCallsRefineTo program runtime projectionIds P closures code
      (fun allocation sourceState memory =>
        EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
      (Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
        Source.Model.leave) :=
  readies.closureCallsRefineTo
    fun {_} closed inner {_ _} callee_eq {_ _ _ _ _} typed bound execution =>
      ClosureBodyReady.closureCountedCallRunAt _ readies.signaturesReady.checkedProgramInput closed
        (fun name arguments state finalState result typedCall =>
          refined name arguments state finalState result
            ⟨typedCall.1, closed _ _ _ _ _ typedCall.2⟩)
        _
        (fun _ _ name arguments state finalState result typedCall =>
          entries name arguments state finalState result
            ⟨typedCall.1, closed _ _ _ _ _ typedCall.2⟩)
        inner readies.applications readies.resultsObjects (readies.baseContext_eq callee_eq)
        (codePointers callee_eq) (readies.ready callee_eq) typed bound execution

end

end CertiLean.CompCert.V318.Concrete.Runtime
