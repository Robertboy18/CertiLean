/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.GroundRead
public import CertiLean.Simulation.Concrete.Body.Once.ReadLet
public import CertiLean.Simulation.Concrete.Body.Scalar.Shaped
public import CertiLean.Simulation.Concrete.Closure.ApplyNode
public import CertiLean.Simulation.Concrete.Closure.RefCountWith
public import CertiLean.Simulation.Concrete.Data.IsSharedLet
public import CertiLean.Simulation.Concrete.Heap.Call.Let
public import CertiLean.Simulation.Concrete.Heap.Counted.ObjTag
public import CertiLean.Simulation.Contract.Counted
public import CertiLean.Simulation.Contract.OwnedBigRun

import all Lean.Compiler.LCNF.Basic

/-!
# The counted route of a callee body at the counts and a further invariant

`BodyReadyWith.countedReturnRecursiveAtGuarded`: every body certified by
`CalleeBodyReadyWith … counted statics.pointers cells false false code` has a simulation under the
entry premises `CountsReady headroom`, the facts `Q → GuardedAt calls sourceJoins state code` of
the setter check (for a proposition `Q` under which the primitives keep counted objects counted
and which holds when the body is counted) and a further invariant `extra` of the world, the
source state and the memory, to the result relation `ResultRelationAt (WithCounts finalHeadroom
extra)` of the call continuation, for every `extra` that the steps of the body keep: the laws of
`TieKeeps` (the setup of a call, the write of a local, the release of the local blocks, the reads
through the heap and the allocation of a constructor), an increment at headroom `0`
(`KeepsIncrementZero`), the stores of scalar fields (`KeepsReplaceStore`, `KeepsPreserveTarget`),
and the box, tag-update, object-store and partial-application steps (`keepsBox`, `keepsSetTag`,
`keepsObjectSet`, `keepsPap`; a tag update or an object store keeps every block but the object's
own; for each partial-application callee the law picks the code map of the run, one that sends the
function to the block of its emitted C function). The calls are runs at `WithCounts headroom extra`
(`CallsRefineAt`, and `EntriesRun` for the calls of other declarations of the module from the
arguments that their C functions take).

Each construct is one step at the further entry premise `extra`, the `…With` form of the step of
`CalleeBodyReadyWith.countedReturnRecursiveAbove` (`Simulation/Concrete/Heap/Counted/Steps.lean`),
and the return is `LocatedEntryRelation.countedReturnRecursiveAt`. At `extra := True` every law
holds trivially.

`CalleeBodyReadyWith.countedReturnRecursiveAt` is its form under the entry premises
`CountsReady headroom`, `True` and `extra`: when the body is counted, its primitives keep counted
objects counted (`keepsCounted`) and the setter check accepts the body (`guarded`), so the facts
hold at the entry from no contract and no guard.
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
open CertiLean.EmitC.Correspondence
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.GeneratedMain

/-- A call run at `WithCounts headroom good` is a counted run from every caller world at `good`, to
`good`, at the same headroom, whose result has every weaker property than its type (`weaken`). -/
private theorem countedAboveTo {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {function : Clight.Function}
    {headroom : Nat}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {resultTyped weaker : CertiLean.Runtime.Value → Prop}
    {arguments : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (run :
      ClightCallRunAt (WithCounts headroom good) program runtime projectionIds function
        resultTyped arguments state finalState result)
    (weaken : resultTyped result → weaker result) :
    CountedClightCallRunAboveTo above good good program runtime projectionIds function weaker
      headroom headroom arguments state finalState result := by
  intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary _ relation counts holds valid related casted
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, final,
      ⟨finalCounts, finalHolds⟩, valueRelated, typed⟩ :=
    run reserved allocation memory argumentValues caller callerLocals callerTemps continuation
      temporary relation ⟨counts, holds⟩ valid related casted
  exact ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, final,
    finalCounts, finalHolds, valueRelated, weaken typed⟩

/--
**The counted route of a callee body at a further invariant and the facts of the setter check.** For a callee `callee` of the
module `P` in the checked program `program` assembled from `certified` (`checkedProgramInput`),
emitted in the context of the function section `resolved` (`baseContext_eq`), and a call relation
`R` contained in the closed calls of `P` over `primitives` (`closed`): every body `code` certified
by `BodyReadyWith … counted statics.pointers cells false false applies code` whose returns have the
representation of `returnType`, at headroom `0` when `counted = true` (`atZero`), has a simulation
in `callee.lowered` under the entry premises `CountsReady headroom`, the facts
`Q → GuardedAt calls sourceJoins state code` of the setter check and `extra` to the
framed result relation `ResultRelationAt (WithCounts finalHeadroom extra)` of the call
continuation, for every final headroom `finalHeadroom ≤ headroom` and every invariant `extra` that
the steps keep (`keeps`, `keepsIncrement`, `keepsStore`, `keepsPreserve`, `keepsBox`,
`keepsSetTag`, `keepsObjectSet`, and `keepsPap` at a code map that it picks for each
partial-application callee), when the typed calls of `R` are runs at `WithCounts headroom extra`
(`refined`, and `entries` from the arguments that the C functions take), a new object's count `1`
has room for `headroom` (`room`), and the once cells and statics are filled and placed at the root
frame (`valueTyped`, `filled`, `onceReads`, `placed`, `staticReads`), as in
`CalleeBodyReadyWith.countedReturnRecursiveAbove`, for every proposition `Q` under which the
primitives of the body keep counted objects counted (`keepsOf`, calls and closure applications
too at `calls = true`) and which holds when the body is counted (`qOf`): each step keeps the facts
(`GuardedAt.letStep`, `GuardedAt.write`, `GuardedAt.cases`, `GuardedAt.increment`), and a tag
update or object store reads a counted object from them (`GuardedAt.counted`), as in
`CalleeBodyReadyWith.countedReturnRecursiveGuarded`. A body with closure applications
(`applies = true`) also asks that the applications of the primitives keep `extra` at `headroom`
(`applications`, `ApplicationsKeep`), so `extra` holds the closure blocks of the source heap. The
proof is an induction on `ready`, one `…With` step per construct.
-/
theorem BodyReadyWith.countedReturnRecursiveAtGuarded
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
    {primitives : Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    {callee : GeneratedCallee program runtime}
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {headroom finalHeadroom : Nat}
    {extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {R : Source.CallRel (Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name arguments state finalState result)
    {calls : Bool}
    {Q : Prop}
    (keepsOf : Q → ({ primitives with call := R } : Runtime.Primitives).KeepsCountedAt calls)
    (keeps : TieKeeps projectionIds extra)
    (keepsIncrement : KeepsIncrementZero extra)
    (keepsStore : KeepsReplaceStore extra)
    (keepsPreserve : KeepsPreserveTarget extra)
    (keepsBox :
      ∀ ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
        ⦃state evaluatedState : CertiLean.Runtime.State⦄ ⦃memory laterMemory : Memory.State⦄
        ⦃type : Expr⦄ ⦃input boxed : CertiLean.Runtime.Value⦄,
        extra allocation state memory →
          AllocationStateRelation projectionIds reserved allocation state memory →
          allocation.Extends laterAllocation → memory.PreservesExistingBlocks laterMemory →
          CertiLean.Runtime.BoxEvaluation .little type input state evaluatedState boxed →
          extra laterAllocation evaluatedState laterMemory)
    (keepsSetTag :
      ∀ ⦃locals : ClightSemantics.LocalEnvironment (clightModel program runtime)⦄
        ⦃allocation : BlockAllocation⦄ ⦃source later : CertiLean.Runtime.State⦄
        ⦃memory laterMemory : Memory.State⦄ ⦃address : SourceAddress⦄ ⦃tag : Nat⦄,
        extra allocation source memory →
          GeneratedFunctionStateRelation projectionIds program.composites locals allocation
            source memory →
          CertiLean.Runtime.SetTag (.heap address) tag source later →
          runtime.externalCall (ScalarSetRuntimeLayer.setTagExternal LP64ClightContext.context)
              [.pointer (allocation.embedding address) Offset.zero, .int (UInt32.ofNat tag)]
              memory runtime.emptyTrace .undefined laterMemory →
          memory.PreservesReservedBlocks (fun block => block ≠ allocation.embedding address)
              laterMemory →
          extra allocation later laterMemory)
    (keepsObjectSet :
      ∀ ⦃locals : ClightSemantics.LocalEnvironment (clightModel program runtime)⦄
        ⦃allocation : BlockAllocation⦄ ⦃source later : CertiLean.Runtime.State⦄
        ⦃memory laterMemory : Memory.State⦄ ⦃address : SourceAddress⦄ ⦃index : Nat⦄
        ⦃value : SourceValue⦄ ⦃targetValue : Value⦄,
        extra allocation source memory →
          GeneratedFunctionStateRelation projectionIds program.composites locals allocation
            source memory →
          CertiLean.Runtime.ObjectSet (.heap address) index value source later →
          EmbeddedValueRelation allocation.embedding value targetValue →
          runtime.externalCall (Clight1.ObjectSet.setterExternal LP64ClightContext.context)
              [.pointer (allocation.embedding address) Offset.zero, constructorNaturalValue index,
                targetValue]
              memory runtime.emptyTrace .undefined laterMemory →
          memory.PreservesReservedBlocks (fun block => block ≠ allocation.embedding address)
              laterMemory →
          extra allocation later laterMemory)
    (keepsPap :
      ∀ ⦃functionName : Name⦄ ⦃info : Direct.FunctionInfo⦄ ⦃code : Name → Value⦄
        (papCallee : PapLetCallee program runtime callee.directContext code functionName info),
        ∃ papCode : Name → Value,
          (∀ block,
            (clightModel program runtime).findSymbol papCallee.source.identifier = some block →
              papCode functionName = .pointer block Offset.zero) ∧
          ∀ ⦃header :
              PartialApplicationHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
                runtimeHeader⦄
            ⦃state : PapLetState program runtime⦄ ⦃declaration : LetDecl .impure⦄
            ⦃arguments : Array (Arg .impure)⦄ ⦃values : List CertiLean.Runtime.Value⦄,
            ∀ run : PapLetRun program runtime projectionIds header papCallee.source papCode state
                declaration arguments values,
              extra state.allocation state.sourceState state.memory →
                extra run.finalAllocation
                  ((state.sourceState.allocateClosure functionName info.signature.params.size
                      values).1.write declaration.fvarId
                    (state.sourceState.allocateClosure functionName info.signature.params.size
                      values).2)
                  run.finalMemory)
    (refined :
      CallsRefineAt (WithCounts headroom extra) program runtime projectionIds P functions R)
    (entries :
      (∃ d ∈ P, d.name = callee.declaration.name) → (∃ d ∈ P, d.name ≠ callee.declaration.name) →
        CallsRefineWith
          (fun name =>
            EntriesRun (ClightCallRunAt (WithCounts headroom extra) program runtime projectionIds)
              P name)
          P functions R)
    (room : 1 + headroom < 2 ^ 31)
    (le : finalHeadroom ≤ headroom)
    {counted : Bool}
    (atZero : counted = true → headroom = 0)
    (qOf : counted = true → Q)
    {applies : Bool}
    {code : Code .impure}
    {statics : StaticValues}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (ready :
      BodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted statics.pointers cells false false applies code)
    {returnType : Expr}
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType code)
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {result : Runtime.Value}
    {bodyState : Runtime.State}
    {value : Name → SourceValue}
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    (filled :
      ∀ {name : Name} {type : Expr} {slot cell : Clight.Ident}, (name, type, slot, cell) ∈ cells →
        ∀ {init : Clight.Ident} {initBlock : Block},
          (Global.ofProgram program.input).findSymbol init = some initBlock →
            RootFrame.OnceFilled (some ⟨reserved, rootMemory, default⟩) program.input
              rootAllocation (value name) slot cell init)
    (onceReads :
      ∀ entry ∈ cells, ∀ {arguments state finalState result},
        R entry.1 arguments state finalState result →
          finalState = state ∧ result = value entry.1)
    (placed :
      statics.PlacedAt callee.directContext program.input reserved rootAllocation rootMemory)
    (staticReads :
      ∀ entry ∈ statics.pointers, ∀ {arguments state finalState result},
        R entry.1 arguments state finalState result →
          finalState = state ∧ result = statics.value entry.1)
    (applications :
      applies = true →
        ApplicationsKeep runtime projectionIds primitives.applyClosure headroom extra := by
      exact fun allowed => absurd allowed Bool.false_ne_true) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
      { primitives with call := R } projectionIds callee.directContext callee.lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      (.returned result bodyState)
      (FramedResultRelation reserved rootMemory returnType
        (ResultRelationAt (WithCounts finalHeadroom extra) program runtime
          { primitives with call := R } projectionIds executionContinuation.callContinuation
          targetLocals rootAllocation))
      code
      (entryPremises :=
        [CountsReady headroom,
          fun _ sourceState _ => Q → Runtime.GuardedAt calls sourceJoins sourceState code,
          extra]) := by
  have directContext_eq :
      callee.directContext = {
        resolved.context runtimeBoundary with
        currentFunction := callee.declaration.name
        currentParameters := callee.declaration.params
      } := by
    rw [callee.context_eq, baseContext_eq]
  have namesNodup : (program.input.definitions.map Prod.fst).Nodup := by
    rw [checkedProgramInput]
    exact certified.definitionNamesNodup
  have compatibility :
      NatLiteralTargetCompatibility callee.directContext LP64ClightContext.context :=
    programNatLiteralTargetCompatibilityAtDeclaration certified directContext_eq rfl
  have pairOfThree :
      ∀ {fact : Runtime.State → Prop} allocation sourceState targetMemory,
        (∀ premise ∈ [CountsReady headroom, fun _ sourceState _ => fact sourceState, extra],
            premise allocation sourceState targetMemory) →
          ∀ premise ∈ [fun allocation sourceState targetMemory =>
              CountsReady headroom allocation sourceState targetMemory ∧ fact sourceState ∧
                extra allocation sourceState targetMemory],
            premise allocation sourceState targetMemory := by
    intro fact allocation sourceState targetMemory held premise member
    simp only [List.mem_singleton] at member
    subst member
    exact ⟨held _ (.head _), held _ (.tail _ (.head _)), held _ (.tail _ (.tail _ (.head _)))⟩
  have threeOfPair :
      ∀ {fact : Runtime.State → Prop} allocation sourceState targetMemory,
        (∀ premise ∈ [fun allocation sourceState targetMemory =>
              CountsReady headroom allocation sourceState targetMemory ∧ fact sourceState ∧
                extra allocation sourceState targetMemory],
            premise allocation sourceState targetMemory) →
          ∀ premise ∈ [CountsReady headroom, fun _ sourceState _ => fact sourceState, extra],
            premise allocation sourceState targetMemory := by
    intro fact allocation sourceState targetMemory held premise member
    have all : CountsReady headroom allocation sourceState targetMemory ∧ fact sourceState ∧
        extra allocation sourceState targetMemory := held _ (.head _)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact all.1
    · exact all.2.1
    · exact all.2.2
  induction ready generalizing executionContinuation with
  | «return» fvarId =>
      exact LocatedEntryRelation.countedReturnRecursiveAt keeps fvarId returnsReady.returned le
  | unreachable type _ =>
      intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps allocation
        targetMemory sourceState located
      exact withEntryPremises_append [_]
        (LocatedEntryRelation.countedUnreachableRecursive (fact := fun state => Q → Runtime.GuardedAt calls sourceJoins state _) type reservedValid
          rootAvoids rootBelow localsUnreserved located)
  | arrayCall _ call _ _ _ outside stuck =>
      exact LocatedRecursiveWith.of_stuckCall call.value_eq fun _ _ _ _ called =>
        stuck _ _ _ _ (Source.prim_of_closedCall_outside outside (closed _ _ _ _ _ called))
  | natural literalHeader literalRefinement valueShape range objectType _ nextRecursive =>
      exact
        LocatedEntryRelation.countedNaturalLetRecursiveWith (certified := certified)
          (primitives := { primitives with call := R })
          (functionDeclaration := callee.declaration)
          ⟨checkedProgramInput, directContext_eq, callee.functionNames⟩ literalHeader
          literalRefinement valueShape range objectType (fun holds evaluation q => (holds q).letStep (keepsOf q) evaluation)
          (fun located edge holds =>
            keeps.write
              (keeps.preserve holds located.entry.invariant.state.runtime
                edge.execution.targetExecution.allocationExtension
                edge.execution.targetExecution.callPreservation)
              edge.child.entry.invariant.state
              edge.execution.targetExecution.destinationLookup
              edge.execution.targetExecution.assignment.assignResult)
          (nextRecursive returnsReady.letDecl_next)
  | erased boxHeader literalRefinement valueShape objectType _ nextRecursive =>
      exact
        LocatedEntryRelation.countedBoxedScalarLetRecursiveWith (certified := certified)
          (primitives := { primitives with call := R })
          (functionDeclaration := callee.declaration)
          ⟨checkedProgramInput, directContext_eq, callee.functionNames⟩ boxHeader
          literalRefinement (.of_erased valueShape) (by decide) objectType (fun holds evaluation q => (holds q).letStep (keepsOf q) evaluation)
          (fun located edge holds =>
            keeps.write
              (keeps.preserve holds located.entry.invariant.state.runtime
                edge.execution.targetExecution.allocationExtension
                edge.execution.targetExecution.callPreservation)
              edge.child.entry.invariant.state
              edge.execution.targetExecution.destinationLookup
              edge.execution.targetExecution.assignment.assignResult)
          (nextRecursive returnsReady.letDecl_next)
  | scalarConstructor boxHeader literalRefinement valueShape scalar fit objectType _
      nextRecursive =>
      exact
        LocatedEntryRelation.countedBoxedScalarLetRecursiveWith (certified := certified)
          (primitives := { primitives with call := R })
          (functionDeclaration := callee.declaration)
          ⟨checkedProgramInput, directContext_eq, callee.functionNames⟩ boxHeader
          literalRefinement (by rw [valueShape]; exact .constructor scalar) fit objectType
          (fun holds evaluation q => (holds q).letStep (keepsOf q) evaluation)
          (fun located edge holds =>
            keeps.write
              (keeps.preserve holds located.entry.invariant.state.runtime
                edge.execution.targetExecution.allocationExtension
                edge.execution.targetExecution.callPreservation)
              edge.child.entry.invariant.state
              edge.execution.targetExecution.destinationLookup
              edge.execution.targetExecution.assignment.assignResult)
          (nextRecursive returnsReady.letDecl_next)
  | projection projectionIds_eq certificate composites_eq valueShape objectType _
      nextRecursive =>
      subst projectionIds_eq
      exact
        LocatedEntryRelation.countedProjectionLetRecursiveWith
          (primitives := { primitives with call := R }) certificate composites_eq
          callee.functionNames compatibility valueShape objectType (fun holds _ _ q => (holds q).write _ (by intro _ h; rw [valueShape] at h; cases h)
            (by intro _ _ h; rw [valueShape] at h; cases h) (.refl _))
          (fun located outcome preservation holds =>
            keeps.write
              (keeps.preserve holds located.entry.invariant.state.runtime
                outcome.allocationExtension preservation)
              outcome.finalRelation outcome.destinationLookup outcome.assignment)
          (nextRecursive returnsReady.letDecl_next)
  | unboxUInt32 projectionIds_eq certificate boxingRefinement valueShape declarationType _
      nextRecursive =>
      subst projectionIds_eq
      exact
        LocatedEntryRelation.countedUnboxLetRecursiveWith
          (primitives := { primitives with call := R }) certificate callee.functionNames
          ⟨boxingRefinement.box, boxingRefinement.unbox⟩ .uint32 valueShape declarationType
          (fun holds evaluation q => (holds q).letStep (keepsOf q) evaluation)
          (fun located outcome preservation holds =>
            keeps.write
              (keeps.preserve holds located.entry.invariant.state.runtime
                outcome.allocationExtension preservation)
              outcome.finalRelation outcome.destinationLookup outcome.assignment)
          (nextRecursive returnsReady.letDecl_next)
  | inc counted_eq includes header small _ nextRecursive =>
      obtain rfl := atZero counted_eq
      have directTarget : callee.directContext.target = Surface.TargetModel.lp64 := by
        rw [callee.context_eq, baseContext_eq]
        exact certified.clight.source.envelope.functionSection.directTarget_eq
      exact
        LocatedEntryRelation.countedIncRecursiveWith_zero (certified := certified) includes
          checkedProgramInput header directTarget callee.functionNames small
          (fun holds _ step q => (holds q).increment step) keepsIncrement (nextRecursive returnsReady.increment_next)
  | constructor includes setterHeader valueShape reference _ nextRecursive =>
      exact
        LocatedEntryRelation.countedReferenceConstructorLetRecursiveWith
          (certified := certified) (functionDeclaration := callee.declaration) includes
          checkedProgramInput directContext_eq callee.functionNames setterHeader valueShape
          reference room (fun holds _ evaluation q => (holds q).letStep (keepsOf q) evaluation)
          (fun allocated extension frames related holds => by
            obtain ⟨_, relation⟩ := related
            have evaluated := congrArg Prod.fst allocated
            simp only at evaluated
            subst evaluated
            exact keeps.allocateConstructor holds relation extension
              fun _ _ found => (frames _ _ found).2)
          (nextRecursive returnsReady.letDecl_next)
  | checkedDec allowed | mixedDec allowed | externalDec allowed =>
      exact absurd allowed Bool.false_ne_true
  | apply allowed header value_eq size_eq objectType bounded argumentTypes erasedBox _
      nextRecursive =>
      exact
        LocatedRecursiveWith.applyLet (primitives := { primitives with call := R })
          checkedProgramInput compatibility (applications allowed) keepsPreserve header value_eq size_eq objectType bounded argumentTypes erasedBox
          (fun holds _ evaluation q => (holds q).letStep (keepsOf q) evaluation)
          (nextRecursive returnsReady.letDecl_next)
  | natCall _ call _ _ _ outside stuck =>
      exact LocatedRecursiveWith.of_stuckCall call.value_eq fun _ _ _ _ called =>
        stuck _ _ _ _ (Source.prim_of_closedCall_outside outside (closed _ _ _ _ _ called))
  | unboxNarrow projectionIds_eq certificate boxingRefinement valueShape narrow _ nextRecursive =>
      subst projectionIds_eq
      exact
        LocatedEntryRelation.countedUnboxLetRecursiveWith
          (primitives := { primitives with call := R }) certificate callee.functionNames
          ⟨boxingRefinement.box, boxingRefinement.unbox⟩ (.narrow narrow) valueShape rfl
          (fun holds evaluation q => (holds q).letStep (keepsOf q) evaluation)
          (fun located outcome preservation holds =>
            keeps.write
              (keeps.preserve holds located.entry.invariant.state.runtime
                outcome.allocationExtension preservation)
              outcome.finalRelation outcome.destinationLookup outcome.assignment)
          (nextRecursive returnsReady.letDecl_next)
  | selfTail allowed | selfTailBuffered allowed | presentedPrimitiveCall allowed =>
      exact absurd allowed Bool.false_ne_true
  | exactCall _ call _ _ _ outside stuck =>
      exact LocatedRecursiveWith.of_stuckCall call.value_eq fun _ _ _ _ called =>
        stuck _ _ _ _ (Source.prim_of_closedCall_outside outside (closed _ _ _ _ _ called))
  | runtimeCall _ call _ _ _ outside stuck =>
      exact LocatedRecursiveWith.of_stuckCall call.value_eq fun _ _ _ _ called =>
        stuck _ _ _ _ (Source.prim_of_closedCall_outside outside (closed _ _ _ _ _ called))
  | @persistentInc objectId count check next _ nextRecursive =>
      intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps
        allocation targetMemory sourceState located counts holds extraHolds sourceTyped
        rootExtension rootFrame sourceExecution
      obtain ⟨value, laterState, valueRead, step, nextExecution⟩ :=
        (Exec.increment_iff _ _ _ _ _ _ _ _ _).mp sourceExecution
      obtain rfl := CertiLean.Runtime.model_persistent_increment_state_eq _ step
      obtain ⟨child⟩ :=
        nextRecursive returnsReady.increment_next reservedValid rootAvoids rootBelow
          localsUnreserved (located.afterPersistent (.inl ⟨objectId, count, check, rfl⟩)) counts
          holds extraHolds sourceTyped rootExtension rootFrame nextExecution
      exact ⟨child.persistentIncrement valueRead step⟩
  | @persistentDec objectId count check objects next decrementRefinement _ nextRecursive =>
      intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps
        allocation targetMemory sourceState located counts holds extraHolds sourceTyped
        rootExtension rootFrame sourceExecution
      obtain ⟨value, laterState, valueRead, step, nextExecution⟩ :=
        (Exec.decrement_iff _ _ _ _ _ _ _ _ _ _).mp sourceExecution
      obtain rfl :=
        (show CertiLean.Runtime.DecrementRefinement { primitives with call := R } from
          ⟨decrementRefinement.decrement, decrementRefinement.delete⟩).persistent_state_eq step
      obtain ⟨child⟩ :=
        nextRecursive returnsReady.decrement_next reservedValid rootAvoids rootBelow
          localsUnreserved
          (located.afterPersistent (.inr ⟨objectId, count, check, objects, rfl⟩)) counts holds
          extraHolds sourceTyped rootExtension rootFrame nextExecution
      exact ⟨child.persistentDecrement valueRead step⟩
  | scalarLiteral literalRefinement valueShape scalarLiteral _ nextRecursive =>
      intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps
        allocation targetMemory sourceState located counts holds extraHolds sourceTyped
        rootExtension rootFrame sourceExecution
      exact
        LocatedEntryRelation.scalarLiteralLetSimulation (certified := certified)
          (primitives := { primitives with call := R })
          (functionDeclaration := callee.declaration) ⟨directContext_eq⟩ literalRefinement
          valueShape scalarLiteral located sourceTyped sourceExecution
          fun edge evaluation childTyped nextExecution =>
            nextRecursive returnsReady.letDecl_next reservedValid rootAvoids rootBelow
              localsUnreserved edge.child
              (counts.assignLocation (by rw [CertiLean.Runtime.State.write_heap])
                edge.execution.targetExecution.finalRelation.runtime
                edge.execution.targetExecution.destinationLookup
                edge.execution.targetExecution.assignment)
              (fun q => (holds q).letStep (keepsOf q) evaluation)
              (keeps.write extraHolds edge.execution.targetExecution.finalRelation
                edge.execution.targetExecution.destinationLookup
                edge.execution.targetExecution.assignment)
              childTyped rootExtension
              (rootFrame.assignLocation
                (localsUnreserved edge.execution.targetExecution.destinationLookup)
                edge.execution.targetExecution.assignment)
              nextExecution
  | scalarIf discriminantType route armsReady armsRecursive =>
      intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps
        allocation targetMemory sourceState located counts holds extraHolds sourceTyped
        rootExtension rootFrame execution
      obtain ⟨_, _, _, shape⟩ := OptimizedIfAlternatives.of_route route
      refine
        LocatedEntryRelation.scalarIfJoinsSimulationSelected shape compatibility discriminantType
          located sourceTyped execution
          fun alternative member ⟨_, read, selection⟩ _ _ _ _ _ lowering armLocated armExecution =>
            ?_
      rw [lowering.clightJoins_eq_nil (armsReady alternative member).emitJoinPoints_eq]
        at armLocated ⊢
      exact
        armsRecursive alternative member (returnsReady.alternative member) reservedValid
          rootAvoids rootBelow localsUnreserved armLocated counts
          (fun q => (holds q).cases read rfl selection) extraHolds sourceTyped rootExtension
          rootFrame armExecution
  | scalarSwitch route discriminantLookup uint8 armsReady armsRecursive =>
      intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps
        allocation targetMemory sourceState located counts holds extraHolds sourceTyped
        rootExtension rootFrame sourceExecution
      exact
        LocatedEntryRelation.scalarSwitchSimulationSelected
          (functionEntry := Clight1FunctionEntry program runtime)
          (executionContinuation := executionContinuation)
          located route discriminantLookup uint8 sourceTyped sourceExecution
          (by
            intro armLoweringState armContinuation armTail byte armCode read selection
              armJoins armLocated armExecution armReturn
            obtain ⟨alternative, membership, code_eq⟩ := selectAlt?_mem selection
            subst code_eq
            have armTail_eq : armTail = [] := by
              obtain ⟨surfaceJoins, initialState, finalState, emission, lowering⟩ := armJoins
              have surfaceJoins_eq : surfaceJoins = [] :=
                Except.ok.inj
                  (emission.symm.trans (armsReady alternative membership).emitJoinPoints_eq)
              subst surfaceJoins_eq
              rw [ToClight.lowerStatements] at lowering
              exact
                (congrArg Prod.fst
                  (Except.ok.inj
                    (show Except.ok ([], initialState) = _ from lowering))).symm
            subst armTail_eq
            have arm :=
              armsRecursive alternative membership (executionContinuation := armContinuation)
                (returnsReady.alternative membership)
            rw [armReturn] at arm
            exact
              arm reservedValid rootAvoids rootBelow localsUnreserved armLocated counts
                (fun q => (holds q).cases read rfl selection) extraHolds sourceTyped
                rootExtension rootFrame armExecution)
  | isShared _ ids projectionIds_eq exclusive objectLayout namesNodup valueShape declarationType _
      nextRecursive =>
      subst projectionIds_eq
      intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps
        allocation targetMemory sourceState located counts holds extraHolds sourceTyped
        rootExtension rootFrame sourceExecution
      have premises :
          RootFrame.Premises (some ⟨reserved, rootMemory, default⟩) targetLocals rootAllocation :=
        ⟨reservedValid, rootAvoids, rootBelow, localsUnreserved⟩
      exact
        LocatedEntryRelation.isSharedLetSimulation checkedProgramInput exclusive objectLayout
          namesNodup callee.functionNames valueShape declarationType located counts sourceTyped
          sourceExecution
          fun outcome valueStep preservation childLocated childTyped nextExecution =>
            nextRecursive returnsReady.letDecl_next reservedValid rootAvoids rootBelow
              localsUnreserved childLocated (outcome.countsReady preservation counts rfl)
              (fun q => (holds q).letStep (keepsOf q) valueStep)
              (keeps.write
                (keeps.preserve extraHolds located.entry.invariant.state.runtime
                  outcome.allocationExtension preservation)
                outcome.finalRelation outcome.destinationLookup outcome.assignment)
              childTyped (rootExtension.trans outcome.allocationExtension)
              ((RootFrame.Preserves.existing (frame := some ⟨reserved, rootMemory, default⟩)
                  premises rootFrame preservation).assignLocation
                (assignedMemory := outcome.finalMemory) premises outcome.destinationLookup
                outcome.assignment)
              nextExecution
  | call call notTail parameterTypes variables resultType _ nextRecursive =>
      exact
        LocatedEntryRelation.countedCallLetRecursiveWith_of_lowering keepsPreserve
          (by
            intro _ _ _ _ _ _ _ outcome kept
            exact keeps.write kept outcome.finalRelation outcome.destinationLookup
              outcome.assignment)
          (above := fun _ _ _ => True) (fun _ _ => trivial) call.toCallLetTarget notTail
          (AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.argumentTypes
            variables)
          (by
            intro _ _ destination _ _ _ argumentsEmission argumentsLength argumentsLowering fresh
            exact ⟨_, _, call.lowering_setup destination argumentsEmission argumentsLength
              argumentsLowering fresh⟩)
          (fun _ sourceTyped evaluation called => by
            obtain ⟨reads, run⟩ :=
              refined _ _ _ _ _
                (CallParameterTypes.typedCall (CallParameterTypes.of_checkModule parameterTypes)
                  sourceTyped evaluation called)
                _ call.functionLookup
            exact ⟨reads, countedAboveTo run (CallResultType.of_checkModule resultType _)⟩)
          (fun holds _ evaluation q => (holds q).letStep (keepsOf q) evaluation)
          (nextRecursive returnsReady.letDecl_next)
  | externCall call notTail parameterTypes variables externCalls resultType _ nextRecursive =>
      exact
        LocatedEntryRelation.countedCallLetRecursiveWith_of_lowering keepsPreserve
          (by
            intro _ _ _ _ _ _ _ outcome kept
            exact keeps.write kept outcome.finalRelation outcome.destinationLookup
              outcome.assignment)
          (above := fun _ _ _ => True) (fun _ _ => trivial) call.toCallLetTarget notTail
          (AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.argumentTypes
            variables)
          (by
            intro _ _ destination surfaceArguments _ _ argumentsEmission argumentsLength
              argumentsLowering fresh
            obtain rfl : surfaceArguments = call.surfaceArguments :=
              Except.ok.inj (argumentsEmission.symm.trans call.argumentsEmission)
            exact ⟨_, _, call.lowering_setup destination argumentsLength argumentsLowering fresh⟩)
          (fun _ sourceTyped evaluation called => by
            obtain ⟨reads, run⟩ :=
              refined _ _ _ _ _
                (CallParameterTypes.typedCall (CallParameterTypes.of_checkModule parameterTypes)
                  sourceTyped evaluation called)
                _ call.functionLookup
            exact
              ⟨reads,
                countedAboveTo run fun _ =>
                  CallResultType.of_checkExtern resultType externCalls (closed _ _ _ _ _ called)⟩)
          (fun holds _ evaluation q => (holds q).letStep (keepsOf q) evaluation)
          (nextRecursive returnsReady.letDecl_next)
  | rowCall call notTail outside variables resultTyped _ nextRecursive =>
      exact
        LocatedEntryRelation.countedCallLetRecursiveWith_of_lowering keepsPreserve
          (by
            intro _ _ _ _ _ _ _ outcome kept
            exact keeps.write kept outcome.finalRelation outcome.destinationLookup
              outcome.assignment)
          (above := fun _ _ _ => True) (fun _ _ => trivial) call.toCallLetTarget notTail
          (AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.argumentTypes
            variables)
          (by
            intro _ _ destination _ _ _ argumentsEmission argumentsLength argumentsLowering fresh
            exact ⟨_, _, call.lowering_setup destination argumentsEmission argumentsLength
              argumentsLowering fresh⟩)
          (fun _ sourceTyped evaluation called => by
            obtain ⟨reads, run⟩ :=
              refined _ _ _ _ _
                (CallParameterTypes.typedCall
                  (fun d member same => absurd same (outside d member)) sourceTyped evaluation
                  called)
                _ call.functionLookup
            exact
              ⟨reads,
                countedAboveTo run fun _ =>
                  resultTyped _ _ _ _
                    (.inl (Source.prim_of_closedCall_outside outside (closed _ _ _ _ _ called)))⟩)
          (fun holds _ evaluation q => (holds q).letStep (keepsOf q) evaluation)
          (nextRecursive returnsReady.letDecl_next)
  | ordinaryMemberCall call found internal notTail parameterTypes variables declared mask
      resultType caller other _ nextRecursive =>
      exact
        LocatedEntryRelation.countedPresentCallLetRecursiveWith_of_lowering keepsPreserve
          (by
            intro _ _ _ _ _ _ _ outcome kept
            exact keeps.write kept outcome.finalRelation outcome.destinationLookup
              outcome.assignment)
          (above := fun _ _ _ => True) (fun _ _ => trivial) call.toPresentLetTarget internal
          notTail
          (AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.argumentTypes
            variables)
          (by
            intro _ _ destination _ _ _ argumentsEmission _ argumentsLowering fresh
            exact ⟨_, _, call.lowering_setup destination argumentsEmission argumentsLowering
              fresh⟩)
          (fun _ sourceTyped evaluation called => by
            obtain ⟨reads, run⟩ :=
              entries caller
                (declared.imp fun _ ⟨member, named⟩ =>
                  ⟨member, fun same => other (named.symm.trans same)⟩) _ _ _ _ _
                (CallParameterTypes.typedCall (CallParameterTypes.of_checkModule parameterTypes)
                  sourceTyped evaluation called)
                _ found
            exact
              ⟨reads,
                countedAboveTo (EntriesRun.present declared mask run)
                  (CallResultType.of_checkModule resultType _)⟩)
          (fun holds _ evaluation q => (holds q).letStep (keepsOf q) evaluation)
          (nextRecursive returnsReady.letDecl_next)
  | groundRead member valueShape objectType notCurrent infoRequired callMode referenceMode
      parameters signatureObject identifierResolution notLocal _ nextRecursive =>
      exact
        LocatedRecursiveWith.of_entryPremises_imp pairOfThree
          (LocatedRecursiveWith.groundReadLetStep_entryPremise
            (frame := some ⟨reserved, rootMemory, default⟩) (invariant := none)
            (nextInvariant := none) valueShape
            objectType notCurrent infoRequired callMode referenceMode parameters signatureObject
            identifierResolution notLocal member placed (staticReads _ member)
            (fun _ _ _ _ _ => trivial)
            (fun _ _ _ _ _ _ _ execution relation premise =>
              ⟨premise.1.assignLocation (CertiLean.Runtime.State.write_heap _ _ _)
                  relation.runtime execution.destinationLookup execution.assignment,
                fun q => (premise.2.1 q).write _ (by intro _ h; rw [valueShape] at h; cases h)
                  (by intro _ _ h; rw [valueShape] at h; cases h) (.refl _),
                keeps.write premise.2.2 relation execution.destinationLookup
                  execution.assignment⟩)
            (LocatedRecursiveWith.of_entryPremises_imp threeOfPair
              (nextRecursive returnsReady.letDecl_next)))
  | scalarGroundRead member valueShape surfaceEmission slotLowering notCurrent infoRequired
      callMode referenceMode parameters signature identifierResolution notLocal _
      nextRecursive =>
      exact
        LocatedRecursiveWith.of_entryPremises_imp pairOfThree
          (LocatedRecursiveWith.scalarGroundReadLetStep_entryPremise
            (frame := some ⟨reserved, rootMemory, default⟩) (invariant := none)
            (nextInvariant := none) valueShape
            surfaceEmission slotLowering notCurrent infoRequired callMode referenceMode parameters
            signature identifierResolution notLocal member placed (staticReads _ member)
            (fun _ _ _ _ _ => trivial)
            (fun _ _ _ _ _ _ _ execution relation premise =>
              ⟨premise.1.assignLocation (CertiLean.Runtime.State.write_heap _ _ _)
                  relation.runtime execution.destinationLookup execution.assignment,
                fun q => (premise.2.1 q).write _ (by intro _ h; rw [valueShape] at h; cases h)
                  (by intro _ _ h; rw [valueShape] at h; cases h) (.refl _),
                keeps.write premise.2.2 relation execution.destinationLookup
                  execution.assignment⟩)
            (LocatedRecursiveWith.of_entryPremises_imp threeOfPair
              (nextRecursive returnsReady.letDecl_next)))
  | onceRead member valueShape surfaceEmission slotLowering readName notCurrent infoRequired
      callMode referenceMode parameters onceResolution cellIdentifiers slotResolution
      cellResolution initResolution notLocal onceMember separated stateOffset initDefined _
      nextRecursive =>
      obtain ⟨_, initSymbol⟩ :=
        Global.ofDefinitions_findSymbol_of_name_mem program.input.publicNames
          program.input.definitions _ initDefined
      exact
        LocatedRecursiveWith.of_entryPremises_imp pairOfThree
          (LocatedRecursiveWith.onceReadLet_entryPremise
            (frame := some ⟨reserved, rootMemory, default⟩) (invariant := none) valueShape
            (valueTyped _ member) surfaceEmission slotLowering readName notCurrent infoRequired
            callMode referenceMode parameters onceResolution cellIdentifiers slotResolution
            cellResolution initResolution notLocal namesNodup onceMember separated stateOffset
            (filled member initSymbol) (onceReads _ member) trivial
            (fun _ _ _ _ _ relation extension preservation premise =>
              ⟨premise.1.preserveTarget relation.runtime extension preservation,
                premise.2.1, keeps.preserve premise.2.2 relation.runtime extension preservation⟩)
            (fun _ _ _ _ _ outcome premise =>
              ⟨premise.1.assignLocation (CertiLean.Runtime.State.write_heap _ _ _)
                  outcome.finalRelation.runtime outcome.destinationLookup outcome.assignment,
                fun q => (premise.2.1 q).write _ (by intro _ h; rw [valueShape] at h; cases h)
                  (by intro _ _ h; rw [valueShape] at h; cases h) (.refl _),
                keeps.write premise.2.2 outcome.finalRelation outcome.destinationLookup
                  outcome.assignment⟩)
            (LocatedRecursiveWith.of_entryPremises_imp threeOfPair
              (nextRecursive returnsReady.letDecl_next)))
  | box includes scalarBoxHeader boxingRefinement littleEndian valueShape _ nextRecursive =>
      exact
        LocatedEntryRelation.countedBoxLetRecursiveWith (certified := certified)
          (primitives := { primitives with call := R }) includes scalarBoxHeader
          checkedProgramInput callee.functionNames
          ⟨boxingRefinement.box, boxingRefinement.unbox⟩ littleEndian valueShape room
          (fun holds evaluation q => (holds q).letStep (keepsOf q) evaluation)
          (fun located execution holds =>
            keeps.write
              (keepsBox holds located.entry.invariant.state.runtime
                execution.targetExecution.runtimeOutcome.allocationExtension
                execution.targetExecution.runtimeOutcome.preservation
                execution.concreteEvaluation)
              execution.targetExecution.finalRelation
              execution.targetExecution.destinationLookup
              execution.targetExecution.assignment)
          (nextRecursive returnsReady.letDecl_next)
  | @constructorSetters declaration next _ _ includes setterIncludes setterHeader setters
      littleEndian valueShape reference _ nextRecursive =>
      exact
        LocatedEntryRelation.countedReferenceConstructorLetStripRecursiveWith
          (certified := certified) (primitives := { primitives with call := R })
          (functionDeclaration := callee.declaration) includes setterIncludes
          ⟨checkedProgramInput, directContext_eq, callee.functionNames⟩ setterHeader setters
          littleEndian valueShape reference room
          (nextFact := fun state => Q →
            Runtime.GuardedAt calls sourceJoins state
              (ScalarSetChain.strip declaration.fvarId next))
          (fun holds _ evaluation q =>
            guardedAt_strip _ ((holds q).letStep (keepsOf q) evaluation))
          (fun allocated extension frames related holds => by
            obtain ⟨_, relation⟩ := related
            have evaluated := congrArg Prod.fst allocated
            simp only at evaluated
            subst evaluated
            exact keeps.allocateConstructor holds relation extension
              fun _ _ found => (frames _ _ found).2)
          keepsStore keepsPreserve
          (fun holds set q => (holds q).keep (Runtime.ScalarSet.keepsCounted set))
          (fun holds set q => (holds q).keep (Runtime.USizeSet.keepsCounted set))
          (nextRecursive
            ((ScalarSetChain.strip_chain declaration.fvarId next).codeReady_tail
              returnsReady.letDecl_next))
  | pap _ includes header allocationAbsent setterAbsent papCallee partialApply valueShape
      objectResult erasedBox _ nextRecursive =>
      obtain ⟨papCode, papPointer, papKeeps⟩ := keepsPap papCallee
      exact
        LocatedEntryRelation.countedPapLetRecursiveWith
          (primitives := { primitives with call := R })
          ⟨checkedProgramInput, includes, header, compatibility, allocationAbsent, setterAbsent⟩
          ⟨papCallee.source, papCallee.arityFit, papPointer⟩ partialApply valueShape objectResult
          (fun member =>
            let ⟨boxHeader⟩ := erasedBox member
            ⟨boxHeader,
              callee.functionNames.runtimeIdentifierAbsent Clight1.BoxHeader.boxName
                boxHeader.boxIdentifier BoxFunctionNames.boxGeneratedNameSeparation
                boxHeader.runtime.initialization.boxIdentifier_eq⟩)
          room (fun holds evaluation q => (holds q).letStep (keepsOf q) evaluation) (fun _ run holds => papKeeps run holds)
          (nextRecursive returnsReady.letDecl_next)
  | setTag countedEq includes header _ nextRecursive =>
      exact
        LocatedEntryRelation.countedSetTagRecursive (certified := certified)
          (primitives := { primitives with call := R })
          (functionDeclaration := callee.declaration) includes
          ⟨checkedProgramInput, directContext_eq, callee.functionNames⟩ header
          (fun holds _ set q => ((holds q).setTag set).2)
          (fun holds => (holds (qOf countedEq)).counted fun _ _ checked => by
            simpa [Runtime.setsGuarded] using checked)
          (fun _ _ _ _ _ _ holds relation step call others _ =>
            keepsSetTag holds relation step call others)
          (nextRecursive (by cases returnsReady; assumption))
  | @objectSet _ _ value _ countedEq includes header _ nextRecursive =>
      cases value with
      | erased =>
          exact
            LocatedEntryRelation.countedErasedObjectSetRecursive (certified := certified)
              (primitives := { primitives with call := R })
              (functionDeclaration := callee.declaration) includes
              ⟨checkedProgramInput, directContext_eq, callee.functionNames⟩ header
              (fun holds _ set q => ((holds q).objectSet set).2)
              (fun holds => (holds (qOf countedEq)).counted fun _ _ checked => by
                simpa [Runtime.setsGuarded] using checked)
              keepsPreserve
              (fun _ _ _ _ _ _ _ _ holds relation step represented call others _ =>
                keepsObjectSet holds relation step represented call others)
              (nextRecursive (by cases returnsReady; assumption))
      | fvar =>
          exact
            LocatedEntryRelation.countedObjectSetRecursive (certified := certified)
              (primitives := { primitives with call := R })
              (functionDeclaration := callee.declaration) includes
              ⟨checkedProgramInput, directContext_eq, callee.functionNames⟩ header
              (fun holds _ _ set q => ((holds q).objectSet set).2)
              (fun holds => (holds (qOf countedEq)).counted fun _ _ checked => by
                simpa [Runtime.setsGuarded] using checked)
              (fun _ _ _ _ _ _ _ _ holds relation step represented call others _ =>
                keepsObjectSet holds relation step represented call others)
              (nextRecursive (by cases returnsReady; assumption))
      | type _ impure => cases impure

/--
**The facts of the setter check from no facts.** A located simulation of `code` under the entry
premises `CountsReady headroom`, `counted = true → GuardedAt calls sourceJoins state code` and
`extra` is one under `CountsReady headroom`, `True` and `extra` when `code` passes the setter check
from no facts at `counted = true` (`guarded`): the facts then hold at every entry state from the
empty contracts and guards. Every frame, invariant, code, Clight tail and lexical root.
-/
theorem LocatedRecursiveWith.of_setsGuarded
    {frame : Option RootFrame} {invariant : Option (Runtime.State → Prop)}
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {code : Code .impure} {clightTail : List Clight.Statement} {root : Option LexicalRoot}
    {headroom : Nat} {extra : BlockAllocation → Runtime.State → Memory.State → Prop}
    {counted calls : Bool}
    (guarded : counted = true → Runtime.setsGuarded calls [] [] code = true)
    (recursive :
      LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
        sourceResult resultRelation code clightTail root
        [CountsReady headroom,
          fun _ sourceState _ => counted = true → Runtime.GuardedAt calls sourceJoins sourceState code,
          extra]) :
    LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult resultRelation code clightTail root
      [CountsReady headroom, fun _ _ _ => True, extra] :=
  LocatedRecursiveWith.of_entryPremises_imp
    (fun _ _ _ held premise member => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl
      · exact held _ (.head _)
      · exact fun allowed => ⟨[], [], trivial, guarded allowed, fun _ absent => nomatch absent⟩
      · exact held _ (.tail _ (.tail _ (.head _))))
    recursive

/--
**The counted route of a callee body at a further invariant**, under the entry premises
`CountsReady headroom`, `True` and `extra`: `BodyReadyWith.countedReturnRecursiveAtGuarded`
at `Q := counted = true`, when the primitives keep counted objects counted at a counted body
(`keepsCounted`) and a counted body passes the setter check from no facts (`guarded`); the facts of
the check then hold at the entry from no facts (`LocatedRecursiveWith.of_setsGuarded`).
-/
theorem CalleeBodyReadyWith.countedReturnRecursiveAt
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
    {primitives : Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    {callee : GeneratedCallee program runtime}
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {headroom finalHeadroom : Nat}
    {extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {R : Source.CallRel (Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name arguments state finalState result)
    (keeps : TieKeeps projectionIds extra)
    (keepsIncrement : KeepsIncrementZero extra)
    (keepsStore : KeepsReplaceStore extra)
    (keepsPreserve : KeepsPreserveTarget extra)
    (keepsBox :
      ∀ ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
        ⦃state evaluatedState : CertiLean.Runtime.State⦄ ⦃memory laterMemory : Memory.State⦄
        ⦃type : Expr⦄ ⦃input boxed : CertiLean.Runtime.Value⦄,
        extra allocation state memory →
          AllocationStateRelation projectionIds reserved allocation state memory →
          allocation.Extends laterAllocation → memory.PreservesExistingBlocks laterMemory →
          CertiLean.Runtime.BoxEvaluation .little type input state evaluatedState boxed →
          extra laterAllocation evaluatedState laterMemory)
    (keepsSetTag :
      ∀ ⦃locals : ClightSemantics.LocalEnvironment (clightModel program runtime)⦄
        ⦃allocation : BlockAllocation⦄ ⦃source later : CertiLean.Runtime.State⦄
        ⦃memory laterMemory : Memory.State⦄ ⦃address : SourceAddress⦄ ⦃tag : Nat⦄,
        extra allocation source memory →
          GeneratedFunctionStateRelation projectionIds program.composites locals allocation
            source memory →
          CertiLean.Runtime.SetTag (.heap address) tag source later →
          runtime.externalCall (ScalarSetRuntimeLayer.setTagExternal LP64ClightContext.context)
              [.pointer (allocation.embedding address) Offset.zero, .int (UInt32.ofNat tag)]
              memory runtime.emptyTrace .undefined laterMemory →
          memory.PreservesReservedBlocks (fun block => block ≠ allocation.embedding address)
              laterMemory →
          extra allocation later laterMemory)
    (keepsObjectSet :
      ∀ ⦃locals : ClightSemantics.LocalEnvironment (clightModel program runtime)⦄
        ⦃allocation : BlockAllocation⦄ ⦃source later : CertiLean.Runtime.State⦄
        ⦃memory laterMemory : Memory.State⦄ ⦃address : SourceAddress⦄ ⦃index : Nat⦄
        ⦃value : SourceValue⦄ ⦃targetValue : Value⦄,
        extra allocation source memory →
          GeneratedFunctionStateRelation projectionIds program.composites locals allocation
            source memory →
          CertiLean.Runtime.ObjectSet (.heap address) index value source later →
          EmbeddedValueRelation allocation.embedding value targetValue →
          runtime.externalCall (Clight1.ObjectSet.setterExternal LP64ClightContext.context)
              [.pointer (allocation.embedding address) Offset.zero, constructorNaturalValue index,
                targetValue]
              memory runtime.emptyTrace .undefined laterMemory →
          memory.PreservesReservedBlocks (fun block => block ≠ allocation.embedding address)
              laterMemory →
          extra allocation later laterMemory)
    (keepsPap :
      ∀ ⦃functionName : Name⦄ ⦃info : Direct.FunctionInfo⦄ ⦃code : Name → Value⦄
        (papCallee : PapLetCallee program runtime callee.directContext code functionName info),
        ∃ papCode : Name → Value,
          (∀ block,
            (clightModel program runtime).findSymbol papCallee.source.identifier = some block →
              papCode functionName = .pointer block Offset.zero) ∧
          ∀ ⦃header :
              PartialApplicationHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
                runtimeHeader⦄
            ⦃state : PapLetState program runtime⦄ ⦃declaration : LetDecl .impure⦄
            ⦃arguments : Array (Arg .impure)⦄ ⦃values : List CertiLean.Runtime.Value⦄,
            ∀ run : PapLetRun program runtime projectionIds header papCallee.source papCode state
                declaration arguments values,
              extra state.allocation state.sourceState state.memory →
                extra run.finalAllocation
                  ((state.sourceState.allocateClosure functionName info.signature.params.size
                      values).1.write declaration.fvarId
                    (state.sourceState.allocateClosure functionName info.signature.params.size
                      values).2)
                  run.finalMemory)
    (refined :
      CallsRefineAt (WithCounts headroom extra) program runtime projectionIds P functions R)
    (entries :
      (∃ d ∈ P, d.name = callee.declaration.name) → (∃ d ∈ P, d.name ≠ callee.declaration.name) →
        CallsRefineWith
          (fun name =>
            EntriesRun (ClightCallRunAt (WithCounts headroom extra) program runtime projectionIds)
              P name)
          P functions R)
    (room : 1 + headroom < 2 ^ 31)
    (le : finalHeadroom ≤ headroom)
    {counted : Bool}
    (atZero : counted = true → headroom = 0)
    {code : Code .impure}
    {statics : StaticValues}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (ready :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted statics.pointers cells false false code)
    {calls : Bool}
    (keepsCounted :
      counted = true → ({ primitives with call := R } : Runtime.Primitives).KeepsCountedAt calls)
    (guarded : counted = true → Runtime.setsGuarded calls [] [] code = true)
    {returnType : Expr}
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType code)
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {result : Runtime.Value}
    {bodyState : Runtime.State}
    {value : Name → SourceValue}
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    (filled :
      ∀ {name : Name} {type : Expr} {slot cell : Clight.Ident}, (name, type, slot, cell) ∈ cells →
        ∀ {init : Clight.Ident} {initBlock : Block},
          (Global.ofProgram program.input).findSymbol init = some initBlock →
            RootFrame.OnceFilled (some ⟨reserved, rootMemory, default⟩) program.input
              rootAllocation (value name) slot cell init)
    (onceReads :
      ∀ entry ∈ cells, ∀ {arguments state finalState result},
        R entry.1 arguments state finalState result →
          finalState = state ∧ result = value entry.1)
    (placed :
      statics.PlacedAt callee.directContext program.input reserved rootAllocation rootMemory)
    (staticReads :
      ∀ entry ∈ statics.pointers, ∀ {arguments state finalState result},
        R entry.1 arguments state finalState result →
          finalState = state ∧ result = statics.value entry.1) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
      { primitives with call := R } projectionIds callee.directContext callee.lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      (.returned result bodyState)
      (FramedResultRelation reserved rootMemory returnType
        (ResultRelationAt (WithCounts finalHeadroom extra) program runtime
          { primitives with call := R } projectionIds executionContinuation.callContinuation
          targetLocals rootAllocation))
      code (entryPremises := [CountsReady headroom, fun _ _ _ => True, extra]) :=
  LocatedRecursiveWith.of_setsGuarded guarded
    (BodyReadyWith.countedReturnRecursiveAtGuarded checkedProgramInput baseContext_eq closed keepsCounted keeps
      keepsIncrement keepsStore keepsPreserve keepsBox keepsSetTag keepsObjectSet keepsPap refined
      entries room le atZero id ready returnsReady valueTyped filled onceReads placed staticReads)

end CertiLean.CompCert.V318.Concrete.Runtime
