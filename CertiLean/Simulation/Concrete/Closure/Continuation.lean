/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Closure.CallStep
public import CertiLean.Simulation.Concrete.Closure.ObjTagAt

/-!
# Using a constructor returned by a counted call

The caller can keep a frame across the call. The source obligations concern the
returned heap only. The target run, local store, constructor tag read and subsequent
reference-count operations follow from the call and branch certificates.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean Lean.Compiler.LCNF CertiLean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge CertiLean.EmitC.Simulation

/-- The returned value and caller frame together must have enough references,
including when they alias. Only the returned value needs a constructor tag. The
counts need no source condition: the C run keeps them. -/
def ClosureReturnReady (frame : List FVarId)
    (state : Runtime.State) (result : Runtime.Value) : Prop :=
  CertiLean.Runtime.ArgumentsReady (result :: frame.filterMap state.read) state true ∧
  ObjectTagDiscriminant state result

/-- Storing the result in a fresh local keeps every root, including duplicates.
The empty list of recursive field indices requires a tag only at the root. -/
theorem ClosureReturnReady.write {frame : List FVarId}
    {state : Runtime.State} {result : Runtime.Value} {x : FVarId}
    (ready : ClosureReturnReady frame state result)
    (fresh : ∀ y ∈ frame, y.name ≠ x.name) :
    let s := state.write x result
    CertiLean.Runtime.OwnedLocalsReady (x :: frame) [] s true ∧
      LiveSpines [(x, [])] (x :: frame) [] s := by
  obtain ⟨owned, tag⟩ := ready
  refine ⟨.of_arguments ?_, ?_⟩
  · rw [List.filterMap_cons_some (CertiLean.Runtime.State.read_write_self _ _ _),
      CertiLean.Runtime.State.filterMap_read_write fresh]
    exact owned.of_heap_eq rfl rfl
  · intro y indices mem _ value read
    cases List.mem_singleton.mp mem
    cases Option.some.inj (read.symm.trans (CertiLean.Runtime.State.read_write_self _ _ _))
    cases tag with
    | tagged n h => exact .tagged n h
    | heap a o lookup fields words bytes payload =>
      exact .heap a o lookup fields words bytes payload (fun _ h => nomatch h)

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified : Program.Certificate moduleName declarationNames output resolved
    runtimeBoundary LP64ClightContext.context runtimeHeader main}
  {program : CheckedProgram} {runtime : Runtime.Interface}
  {ids : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
  {prim : Runtime.Primitives} {functions : Name → Option Clight.Function}
  {code : Name → Value} {R : Source.CallRel (Runtime.model prim)}
  {callee : GeneratedCallee program runtime}
  {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
  {root : BlockAllocation} {reserved : Block → Prop} {memory : Memory.State}
  {result : Runtime.Value} {finalState : Runtime.State}

/-- Simulate the checked ordinary call and the continuation separately.
The call rule supplies the C result and preserves the closure blocks. The
source return condition permits object cases and owned projections in the suffix.
The suffix runs, whose counts the C relation after the call gives. -/
theorem BodyModule.closureContinuation
    (checked : program.input = certified.program)
    (base : callee.baseContext = resolved.context runtimeBoundary)
    (closed : ∀ name args s t v, R name args s t v →
      Source.closedCall (rt := Runtime.model prim) P prim.call Source.Model.enter
        Source.Model.leave name args s t v)
    (applications : CountedApplicationsRefine runtime ids code prim.applyClosure 0)
    (objects : ∀ {c vs s t v}, prim.applyClosure c vs s t v → v.IsObject)
    (refined : CallsRefineAt (WithCounts 0 fun a s m =>
      EmbeddedClosureHeapRelation a.embedding code s.heap m) program runtime ids P functions R)
    (entries : CallsRefineWith (fun name => EntriesRun
      (ClightCallRunAt (WithCounts 0 fun a s m =>
        EmbeddedClosureHeapRelation a.embedding code s.heap m) program runtime ids) P name)
      P functions R)
    (pointers : ∀ {f : Name} {info : Direct.FunctionInfo}
      (source : PartialApplicationSourceFunction callee.directContext LP64ClightContext.context f info)
      block, (clightModel program runtime).findSymbol source.identifier = some block →
        code f = .pointer block Offset.zero)
    {profile : BodyProfile program runtime ids runtimeHeader prim}
    {table : BodyModule program functions} {index : Nat}
    {d : LetDecl .impure} {k : Code .impure} {frame : List FVarId}
    (called : table.checkCall profile P callee index d k = true)
    (ordinary : ordinaryCall callee.directContext d.value = true)
    (fresh : ∀ y ∈ frame, y.name ≠ d.fvarId.name)
    (suffix : ClosureCasesReadyOn certified program runtime ids P prim functions callee
      [] false [] false [(d.fvarId, [])] (fun _ => none) (d.fvarId :: frame) [] [] [] k
      (fun c a s m => EmbeddedClosureHeapRelation a.embedding c s.heap m))
    (returns : ReturnTypeReadiness.CodeReady callee.directContext callee.declaration.type k)
    (allocated : ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
      callee.lowered.function locals)
    {entry : Runtime.State}
    (post : ∀ t v, EvalLet (Runtime.model { prim with call := R }) entry d.type d.value t v →
      ClosureReturnReady frame t v) :
    ClosureCountedRecursive program runtime { prim with call := R } ids callee.directContext
      callee.lowered .stop .stop locals root reserved memory .empty (.returned result finalState)
      (FramedResultRelation reserved memory callee.declaration.type
        (ResultRelationAt (WithCounts 0 fun a s m =>
            EmbeddedClosureHeapRelation a.embedding code s.heap m)
          program runtime { prim with call := R } ids .stop locals root))
      code 0 (fun s => s = entry) (.let d k) := by
  refine BodyModule.checkCall_elim called ?_ ?_
  · intro call types variables resultType
    refine LocatedEntryRelation.countedCallLetRecursiveWith_of_lowering
      (primitives := { prim with call := R }) (headroom := 0) (nextHeadroom := 0)
      (fact := fun s => s = entry)
      (nextFact := fun s =>
        CertiLean.Runtime.OwnedLocalsReady (d.fvarId :: frame) [] s true ∧
          LiveSpines [(d.fvarId, [])] (d.fvarId :: frame) [] s)
      (extra := fun a s m => EmbeddedClosureHeapRelation a.embedding code s.heap m)
      (nextExtra := fun a s m => EmbeddedClosureHeapRelation a.embedding code s.heap m)
      (above := fun _ _ _ => True) (EmbeddedClosureHeapRelation.keepsPreserveTarget code)
      (fun {_ _ _ _ _ _ _} outcome kept => (EmbeddedClosureHeapRelation.tieKeeps ids code).write kept
        outcome.finalRelation outcome.destinationLookup outcome.assignment)
      (fun _ _ => trivial) call.toCallLetTarget
      (BodyModule.checkCall_isTailCall_eq_false called)
      (AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.argumentTypes variables)
      (by
        intro _ _ dest _ _ _ emitted len lowered tmp
        exact ⟨_, _, call.lowering_setup dest emitted len lowered tmp⟩)
      ?_ (by rintro _ _ _ rfl _ eval; exact (post _ _ eval).write fresh) ?_
    · intro s t vs v _ typed eval step
      obtain ⟨reads, run⟩ := refined _ _ _ _ _
        (CallParameterTypes.typedCall (primitives := { prim with call := R })
          (CallParameterTypes.of_checkModule types) typed eval step) _ call.functionLookup
      refine ⟨reads, ?_⟩
      intro blocks a m args caller ls temps cont tmp _ related counts heap valid rel casted
      obtain ⟨rv, mem, alloc, trace, steps, ext, preserved, relation, ⟨fits, held⟩, value, type⟩ :=
        run blocks a m args caller ls temps cont tmp related ⟨counts, heap⟩ valid rel casted
      exact ⟨rv, mem, alloc, trace, steps, ext, preserved, relation, fits, held, value,
        CallResultType.of_checkModule resultType _ type⟩
    · exact LocatedEntryRelation.ClosureCountedRecursive.strengthenFits
        (ClosureCasesReadyOn.closureCountedRecursiveAt checked objects base
          (fun _ => pointers) suffix returns (closures := true) (fun _ => rfl) allocated
          (extra := []) applications (fun _ h => nomatch h) (fun _ h => nomatch h)
          (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h)
          (fun _ h => nomatch h) (fun _ h => nomatch h) (fun ne => absurd rfl ne)
          (relation := fun cont => ResultRelationAt
            (WithCounts 0 fun a s m => EmbeddedClosureHeapRelation a.embedding code s.heap m)
            program runtime { prim with call := R } ids cont locals root)
          (fun _ {_ _ _ _} leaf ret => leaf.closureCountedRecursiveAt checked closed applications objects
            base refined (fun _ _ => entries) pointers ret)
          (fun x _ _ ret => LocatedEntryRelation.countedReturnRecursiveAt
            (EmbeddedClosureHeapRelation.tieKeeps ids code) x ret (Nat.le_refl 0))
          (fun h => nomatch h))
        (fun _ h fits => ⟨⟨h.1, fits⟩, (fun _ m => nomatch m), (fun _ m => nomatch m), nofun,
          KindedBounded.nil, h.2⟩)
  · intro ext _ _ _ _
    rw [ext.value_eq] at ordinary
    simp [ordinaryCall, ext.infoRequired, ext.callMode] at ordinary

/-- Initialize a scalar argument before a call. Record its exact source write so
the call can use the caller's argument order and return condition. The C store
only touches its destination and preserves the closure heap relation. -/
theorem GeneratedCallee.scalarBeforeCall
    (checked : program.input = certified.program)
    (base : callee.baseContext = resolved.context runtimeBoundary)
    (boxHeader : Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (literal : Runtime.LiteralRefinement prim RuntimeLimits.lean64)
    {d : LetDecl .impure} {k : Code .impure} {info : CtorInfo} {xs : Array (Arg .impure)}
    (value : d.value = .ctor info xs) (scalar : info.isScalar = true)
    (size : info.size = 0 ∧ info.usize = 0 ∧ info.ssize = 0)
    (fit : info.cidx < 2 ^ 31) (obj : Direct.isObjectType d.type = true)
    {entry : Runtime.State} {relation : ExecResult (Runtime.model prim) →
      ClightSemantics.State (clightModel program runtime) → Prop}
    (next : ClosureCountedRecursive program runtime prim ids callee.directContext
      callee.lowered .stop .stop locals root reserved memory .empty (.returned result finalState)
      relation code 0 (fun s => s = entry.write d.fvarId (.tagged info.cidx)) k) :
    ClosureCountedRecursive program runtime prim ids callee.directContext
      callee.lowered .stop .stop locals root reserved memory .empty (.returned result finalState)
      relation code 0 (fun s => s = entry) (.let d k) := by
  refine LocatedEntryRelation.countedBoxedScalarLetRecursiveWith (certified := certified)
    (functionDeclaration := callee.declaration) (primitives := prim)
    (fact := fun s => s = entry)
    (nextFact := fun s => s = entry.write d.fvarId (.tagged info.cidx))
    ⟨checked, by rw [callee.context_eq, base], callee.functionNames⟩ boxHeader literal
    (by rw [value]; exact .constructor size) fit obj
    (extra := fun a s m => EmbeddedClosureHeapRelation a.embedding code s.heap m)
    ?_ ?_ next
  · rintro _ t v rfl ev
    rw [value] at ev
    obtain ⟨_, _, alloc⟩ := (EvalLet.constructor_iff _ _ _ _ _ _ _).mp ev
    obtain ⟨rfl, rfl⟩ := (CertiLean.Runtime.ConstructorAllocation.scalar_iff scalar).mp alloc
    rfl
  · intro _ _ _ _ _ located edge holds
    show EmbeddedClosureHeapRelation _ code _ _
    rw [CertiLean.Runtime.State.write_heap]
    exact holds.transportAssign (fun _ _ h => located.entry.invariant.state.runtime.heapAddressBelow h)
      edge.execution.targetExecution.allocationExtension
      edge.execution.targetExecution.callPreservation
      edge.execution.targetExecution.assignment.assignResult
      edge.execution.targetExecution.destinationLookup edge.execution.targetExecution.finalRelation

end CertiLean.CompCert.V318.Concrete.Runtime
