/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Closure.BodyReady

/-!
# The closure application of a certified body

The constructor `BodyReadyWith.apply` of the body certificates (`Body/Ready.lean`) is a
`let x := f y₁ … yₙ` between the other nodes of a body. Its step runs `lean_apply_n` from a memory
that holds the closure blocks of the source heap, which the simulation of a body carries as its
further invariant:

* `ApplicationsKeep runtime projectionIds applyClosure headroom good`: at some code map, `good`
  gives the closure heap relation, and every application of `applyClosure` returns an object and is
  a run of `lean_apply_n` that keeps `CountsReady headroom` and `good`; its case at the closure heap
  relation itself is `ApplicationsKeep.closureHeap`;
* `LocatedRecursiveWith.applyLetWithin`: under applications that keep `good`, a simulation of `next`
  at the counts, a fact of the source state and `good` extends to the `let` before it, before every
  Clight tail and at every lexical root. The called functions may also read what every memory of the
  body has (`within`), for example the once cells of the program;
* `LocatedRecursiveWith.applyLet`: its case at `ApplicationsKeep`, without `within`.

Both hold for every program, runtime, code map and call relation. Compiler IR → C refinement.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/--
`ApplicationsKeep runtime projectionIds applyClosure headroom good`: for some code map `code`, the
entry premise `good` gives the closure heap relation at `code`, survives the assignment of a local
block after a call (`KeepsLetAssign`), and every application of `applyClosure` returns an object
and refines the external call of `lean_apply_n` at `code` and `headroom`, from `good` to `good`
(`CountedApplicationsRefineWith`). No claim level: a premise of the apply step.
-/
def ApplicationsKeep (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (applyClosure :
      Runtime.Value → List Runtime.Value → Runtime.State → Runtime.State → Runtime.Value → Prop)
    (headroom : Nat) (good : BlockAllocation → Runtime.State → Memory.State → Prop) : Prop :=
  ∃ code : Name → Value,
    (∀ {allocation : BlockAllocation} {state : Runtime.State} {memory : Memory.State},
      good allocation state memory →
        EmbeddedClosureHeapRelation allocation.embedding code state.heap memory) ∧
    KeepsLetAssign good ∧
    CountedApplicationsRefineWith runtime projectionIds code applyClosure headroom [good] ∧
    ∀ {closureValue : Runtime.Value} {values : List Runtime.Value}
      {state finalState : Runtime.State} {result : Runtime.Value},
      applyClosure closureValue values state finalState result → result.IsObject

/-- The closure heap relation at `code` survives a `let` run as a call and an assignment into a
local block. -/
theorem EmbeddedClosureHeapRelation.keepsLetAssign (code : Name → Value) :
    KeepsLetAssign fun allocation state memory =>
      EmbeddedClosureHeapRelation allocation.embedding code state.heap memory := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ relation final heap_eq extension preservation lookup
    assignment holds
  show EmbeddedClosureHeapRelation _ code _ _
  rw [heap_eq]
  refine
    (holds.transport (fun _ _ found => relation.heapAddressBelow found) extension
      preservation).ofAgreesAt (Memory.nextBlock_assignLocation assignment)
      fun address object found =>
        Memory.assignLocation_agreesAt_of_ne (fun same => ?_) assignment
  exact
    final.heapBlock_not_reserved (address := address) (object := object)
      (by rw [heap_eq]; exact found) ⟨_, _, by rw [same]; exact lookup⟩

/-- Applications that refine `lean_apply_n` at `code` (`CountedApplicationsRefine`) and return
objects keep the closure heap relation at `code`. -/
theorem ApplicationsKeep.closureHeap {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {code : Name → Value}
    {applyClosure :
      Runtime.Value → List Runtime.Value → Runtime.State → Runtime.State → Runtime.Value → Prop}
    {headroom : Nat}
    (applications : CountedApplicationsRefine runtime projectionIds code applyClosure headroom)
    (resultsObjects :
      ∀ {closureValue : Runtime.Value} {values : List Runtime.Value}
        {state finalState : Runtime.State} {result : Runtime.Value},
        applyClosure closureValue values state finalState result → result.IsObject) :
    ApplicationsKeep runtime projectionIds applyClosure headroom
      fun allocation state memory =>
        EmbeddedClosureHeapRelation allocation.embedding code state.heap memory := by
  refine ⟨code, id, EmbeddedClosureHeapRelation.keepsLetAssign code, ?_, resultsObjects⟩
  intro closure arguments state finalState result applied
  obtain ⟨reads, run⟩ := applications closure arguments state finalState result applied
  refine ⟨reads, fun arity size reserved allocation memory closureValue argumentValues relation
    counts closures _ valid related => ?_⟩
  obtain ⟨resultValue, finalMemory, finalAllocation, called, extension, frame, final, finalCounts,
      finalClosures, _, rest⟩ :=
    run arity size reserved allocation memory closureValue argumentValues relation counts closures
      (fun _ member => nomatch member) valid related
  exact ⟨resultValue, finalMemory, finalAllocation, called, extension, frame, final, finalCounts,
    finalClosures, List.forall_mem_singleton.mpr finalClosures, rest⟩

/--
**The closure application of a certified body, whose called functions read the frame of the body
(compiler IR → C refinement).**

Let `callee` be a generated callee of the program assembled from `certified`
(`checkedProgramInput`), `declaration` a `let` of the application of `closure` to `arguments` with
the premises of `BodyReadyWith.apply`, and `good` an entry premise that gives the closure heap
relation at `code` (`closuresOf`) and that target-only activity that preserves every existing block
(`preserves`) and the assignment of a local block (`letAssigns`) keep. Let every member of `within`
hold at every world and memory that a body in the root frame reaches (`rooted`), and every
application of the primitives return an object (`resultsObjects`) and refine the external call of
`lean_apply_n` from `good` and `within` to `good` and `within` (`applications`). Then every
simulation of `next` under the entry premises `CountsReady headroom`, `nextFact` and `good` extends
to `.let declaration next` under `CountsReady headroom`, `fact` and `good`, when an evaluation of
the application leads from `fact` to `nextFact` (`transport`), at every result relation,
continuation, Clight tail, lexical root, return type of the root frame and join environment. It is
`LocatedRecursiveWith.closureApplicationLet` at the further entry premise `good`.
-/
theorem LocatedRecursiveWith.applyLetWithin
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {callee : JoinedCallee program runtime}
    (checkedProgramInput : program.input = certified.program)
    (compatibility :
      NatLiteralTargetCompatibility callee.directContext LP64ClightContext.context)
    {headroom : Nat} {code : Name → Value}
    {good : BlockAllocation → Runtime.State → Memory.State → Prop}
    {within : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    (closuresOf :
      ∀ {allocation : BlockAllocation} {state : Runtime.State} {memory : Memory.State},
        good allocation state memory →
          EmbeddedClosureHeapRelation allocation.embedding code state.heap memory)
    (applications :
      CountedApplicationsRefineWith runtime projectionIds code primitives.applyClosure headroom
        (good :: within))
    (resultsObjects :
      ∀ {closureValue : Runtime.Value} {values : List Runtime.Value}
        {state finalState : Runtime.State} {result : Runtime.Value},
        primitives.applyClosure closureValue values state finalState result → result.IsObject)
    (preserves : KeepsPreserveTarget good) (letAssigns : KeepsLetAssign good)
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {returnType : Expr} {clightTail : List Clight.Statement} {root : Option LexicalRoot}
    {sourceJoins : JoinEnv} {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    (rooted :
      ∀ premise ∈ within, ∀ ⦃allocation : BlockAllocation⦄ ⦃state : Runtime.State⦄
        ⦃memory : Memory.State⦄,
        RootFrame.Premises (some ⟨reserved, rootMemory, returnType⟩) targetLocals
            rootAllocation →
          rootAllocation.Extends allocation →
          rootMemory.PreservesReservedBlocks reserved memory → premise allocation state memory)
    {declaration : LetDecl .impure} {next : Code .impure} {closure : FVarId}
    {arguments : Array (Arg .impure)} {arity : ClosureApplicationHeaderClight.FixedArity}
    (header :
      ClosureApplicationHeaderClight.FixedHeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader arity)
    (value_eq : declaration.value = .fvar closure arguments)
    (size_eq : arguments.size = arity.value)
    (objectType : Direct.ofImpureType declaration.type = .ok Surface.CType.leanObjectPointer)
    (bounded : arguments.size ≤ callee.directContext.closureMaxArgs)
    (argumentTypes :
      CallArgumentTypes callee.directContext (.fvar closure :: arguments.toList)
        (List.replicate (arity.value + 1)
          (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)))
    (erasedBox :
      Arg.erased ∈ arguments.toList →
        Nonempty
          (Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader))
    {fact nextFact : Runtime.State → Prop}
    (transport :
      ∀ {sourceState evaluatedState : Runtime.State} {value : Runtime.Value},
        fact sourceState → CountsFit headroom sourceState →
        EvalLet (Runtime.model primitives) sourceState declaration.type declaration.value
          evaluatedState value →
        nextFact (evaluatedState.write declaration.fvarId value))
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) none program runtime primitives
        projectionIds callee.directContext callee.lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
        next clightTail root
        (entryPremises :=
          [CountsReady headroom, fun _ sourceState _ => nextFact sourceState, good])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) none program runtime primitives
      projectionIds callee.directContext callee.lowered functionContinuation executionContinuation
      targetLocals rootAllocation sourceJoins sourceResult resultRelation (.let declaration next)
      clightTail root
      (entryPremises := [CountsReady headroom, fun _ sourceState _ => fact sourceState, good]) := by
  refine LocatedRecursiveWith.of_entryPremises_imp
    (entryPremises :=
      CountsReady headroom :: (fun _ sourceState _ => fact sourceState) ::
        (fun allocation sourceState targetMemory =>
          EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap targetMemory) ::
          [good]) ?_ ?_
  · intro allocation sourceState targetMemory held
    simp only [List.forall_mem_cons] at held ⊢
    exact ⟨held.1, held.2.1, closuresOf held.2.2.1, held.2.2⟩
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps allocation
    targetMemory sourceState located
  have functionAllocation := located.entry.invariant.localEntry.functionAllocation
  exact
    LocatedRecursiveWith.closureApplicationLet (within := within) header value_eq size_eq objectType
      (by cases next <;> simp [Direct.isTailCall, value_eq])
      (fun temps memory =>
        Closure.applicationTarget_of_function_entry certified program checkedProgramInput
          runtime arity header (temps := temps) (memory := memory) functionAllocation
          (callee.functionNames.runtimeIdentifierAbsent _ header.identifier
            (ClosureApplicationFunctionNames.fixedGeneratedNameSeparation _ arity)
            header.identifier_eq))
      (closureApplicationArgumentsSetups checkedProgramInput compatibility functionAllocation
        argumentTypes erasedBox)
      bounded argumentTypes applications resultsObjects transport
      (List.forall_mem_singleton.mpr preserves) (List.forall_mem_singleton.mpr letAssigns) rooted
      (LocatedRecursiveWith.of_entryPremises_imp
        (fun allocation sourceState targetMemory held => by
          simp only [List.forall_mem_cons] at held ⊢
          exact ⟨held.1, held.2.1, held.2.2.2⟩)
        nextRecursive)
      reservedValid rootAvoids rootBelow localsUnreserved located

/--
**The closure application of a certified body (compiler IR → C refinement).**

Let `callee` be a generated callee of the program assembled from `certified`
(`checkedProgramInput`), `declaration` a `let` of the application of `closure` to `arguments` with
the premises of `BodyReadyWith.apply`, and let the applications of the primitives keep the entry
premise `good` at `headroom` (`applications`, `ApplicationsKeep`), which target-only activity that
preserves every existing block keeps too (`preserves`). Then every simulation of `next` under the
entry premises `CountsReady headroom`, `nextFact` and `good` extends to `.let declaration next`
under `CountsReady headroom`, `fact` and `good`, when an evaluation of the application leads from
`fact` to `nextFact` (`transport`), at every result relation, continuation, Clight tail, lexical
root, return type of the root frame and join environment. It is
`LocatedRecursiveWith.applyLetWithin` at no premise on the frame.
-/
theorem LocatedRecursiveWith.applyLet
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {callee : JoinedCallee program runtime}
    (checkedProgramInput : program.input = certified.program)
    (compatibility :
      NatLiteralTargetCompatibility callee.directContext LP64ClightContext.context)
    {headroom : Nat} {good : BlockAllocation → Runtime.State → Memory.State → Prop}
    (applications :
      ApplicationsKeep runtime projectionIds primitives.applyClosure headroom good)
    (preserves : KeepsPreserveTarget good)
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {returnType : Expr} {clightTail : List Clight.Statement} {root : Option LexicalRoot}
    {sourceJoins : JoinEnv} {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {declaration : LetDecl .impure} {next : Code .impure} {closure : FVarId}
    {arguments : Array (Arg .impure)} {arity : ClosureApplicationHeaderClight.FixedArity}
    (header :
      ClosureApplicationHeaderClight.FixedHeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader arity)
    (value_eq : declaration.value = .fvar closure arguments)
    (size_eq : arguments.size = arity.value)
    (objectType : Direct.ofImpureType declaration.type = .ok Surface.CType.leanObjectPointer)
    (bounded : arguments.size ≤ callee.directContext.closureMaxArgs)
    (argumentTypes :
      CallArgumentTypes callee.directContext (.fvar closure :: arguments.toList)
        (List.replicate (arity.value + 1)
          (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)))
    (erasedBox :
      Arg.erased ∈ arguments.toList →
        Nonempty
          (Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader))
    {fact nextFact : Runtime.State → Prop}
    (transport :
      ∀ {sourceState evaluatedState : Runtime.State} {value : Runtime.Value},
        fact sourceState → CountsFit headroom sourceState →
        EvalLet (Runtime.model primitives) sourceState declaration.type declaration.value
          evaluatedState value →
        nextFact (evaluatedState.write declaration.fvarId value))
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) none program runtime primitives
        projectionIds callee.directContext callee.lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
        next clightTail root
        (entryPremises :=
          [CountsReady headroom, fun _ sourceState _ => nextFact sourceState, good])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) none program runtime primitives
      projectionIds callee.directContext callee.lowered functionContinuation executionContinuation
      targetLocals rootAllocation sourceJoins sourceResult resultRelation (.let declaration next)
      clightTail root
      (entryPremises := [CountsReady headroom, fun _ sourceState _ => fact sourceState, good]) := by
  obtain ⟨code, closuresOf, letAssigns, refined, resultsObjects⟩ := applications
  exact LocatedRecursiveWith.applyLetWithin (within := []) checkedProgramInput compatibility
    closuresOf refined resultsObjects preserves letAssigns (fun _ listed => nomatch listed) header
    value_eq size_eq objectType bounded argumentTypes erasedBox transport nextRecursive

end CertiLean.CompCert.V318.Concrete.Runtime
